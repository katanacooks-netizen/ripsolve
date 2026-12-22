//! `ripsolve prove`: read the goals at every `by ripsolve` with Lean, look for the proofs, and let Lean check the finished file.
use crate::arith::{hash, keep_whole, lean_run, lean_side, modules_key, script_file, side_by_side, solve, Dump, Scratch, Verdict};
use crate::parse::Res;
use crate::place::{computations, mask, read, MARK};
use serde_json::Value as V;

/// One message of Lean: line and column (from 0) in the file, whether it is an error, its text. Only errors and warnings have a position;
/// what the tool prints is known by its first word, and an axiom list by the name in front.
struct Msg { line: usize, col: usize, error: bool, text: String }
/// The first JSON value in `s`, however deep: a long condition is one level per part.
fn deep(s: &str) -> Result<V, String> {
    let mut d = serde_json::Deserializer::from_str(s); d.disable_recursion_limit();
    d.into_iter::<V>().next().ok_or("no goal")?.map_err(|e| e.to_string())
}

fn messages(txt: &str, file: &str) -> Vec<Msg> {
    let mut out: Vec<Msg> = vec![];
    // the last line is that of lean/gen.sh
    for l in txt.trim_end().lines().rev().skip(1).collect::<Vec<_>>().into_iter().rev() {
        let new = l.strip_prefix(file).and_then(|r| r.strip_prefix(':')).and_then(|r| {
            let mut p = r.splitn(3, ':');
            let (line, col, rest) = (p.next()?.parse().ok()?, p.next()?.parse().ok()?, p.next()?.trim_start());
            Some(Msg { line, col, error: rest.starts_with("error"), text: rest.split_once(": ").map_or(rest, |x| x.1).to_string() })
        });
        let new = new.or_else(|| ["LEAF ", "FLAT ", "'", "[Hygiene"].iter().any(|k| l.starts_with(k)).then(|| Msg { line: 0, col: 0, error: false, text: l.to_string() }));
        match new { Some(m) => out.push(m), None => if let Some(m) = out.last_mut() { m.text.push('\n'); m.text.push_str(l) } }
    }
    out
}
/// The first lines of an error, short.
fn brief(t: &str) -> String { t.lines().take(3).map(|l| l.chars().take(200).collect::<String>()).collect::<Vec<_>>().join("\n") }
fn seconds() -> String { std::env::var("T").unwrap_or_else(|_| "120".into()) }

/// What became of one place.
enum Answer { Script(String, f64), No(String) }

/// Replace every `by ripsolve` in `target`, let Lean check the result, and say one thing per place. The second value is the exit code:
/// 0 if all is proved; 3 if `partial` and only some is, with the file written and the rest left as it was; else 1, and nothing is written.
pub fn prove(root: &str, target: &str, out: &str, partial: bool) -> Res<(String, i32)> {
    lean_side(root);
    let given = std::fs::read_to_string(target).map_err(|e| e.to_string())?;
    // lean/step.py asks for all scripts and checks the finished file itself
    let unchecked = std::env::var("RIPSOLVE_UNCHECKED").is_ok();
    // Lean's work limit is per theorem; a script has many small steps
    let masked = mask(&given);
    let at = masked.match_indices('\n').map(|(i, _)| i + 1).chain([0]).filter(|i| masked[*i..].starts_with("import ")).max().unwrap_or(0);
    let at = at + given[at..].find('\n').ok_or("empty file")? + 1;
    const LIMITS: [&str; 2] = ["set_option autoImplicit false\n", "set_option maxHeartbeats 4000000\n"];
    let src = format!("{}{}{}{}", &given[..at], LIMITS[1], LIMITS[0], &given[at..]);
    let masked = mask(&src);
    let (decls, mut places) = read(&src);
    if places.is_empty() { return Err(format!("no `{MARK}` in {target}")); }
    // lines of `src` before the two options are as given, the others two further down
    let first = src[..at].matches('\n').count();
    let own = |l: usize| if l > first { l.saturating_sub(2) } else { l };
    for p in &mut places { if unchecked { p.who = decls[p.decl].short.clone(); p.col = 2 } else if !p.whole { let mut w = p.who[decls[p.decl].short.len() + 1..].splitn(2, ':'); let l = w.next().and_then(|l| l.parse().ok()).unwrap_or(0); p.who = format!("{}:{}{}", decls[p.decl].short, own(l), w.next().map_or(String::new(), |c| format!(":{c}"))) } }
    let (places, count) = (&places, places.len());
    let scratch = Scratch::new(root)?;
    let dir = scratch.0.display().to_string();
    let cache = format!("{root}/.state/scripts");
    let _ = std::fs::create_dir_all(&cache);
    let stem = std::path::Path::new(target).file_stem().unwrap().to_str().unwrap().to_string();
    let t = std::time::Instant::now();
    let times = std::env::var("RIPSOLVE_TIMES").is_ok();
    let stage = |what: &str| if times { eprintln!("{:6.1}s {what}", t.elapsed().as_secs_f64()) };
    // `src` with a text at every place, and the byte range of each text
    let fill = |put: &dyn Fn(usize) -> String| -> (String, Vec<(usize, usize)>) {
        let (mut o, mut from, mut at) = (String::new(), 0, vec![]);
        for (n, p) in places.iter().enumerate() {
            o.push_str(&src[from..p.at]);
            let a = o.len();
            if p.tactic { o.push_str("exact ") }
            o.push_str(&put(n));
            at.push((a, o.len()));
            from = p.at + MARK.len();
        }
        o.push_str(&src[from..]);
        (o, at)
    };
    // what a statement may depend on: all above it but the other theorems proved here, whose names no tactic uses unless they carry an
    // attribute; for a place inside a proof also that proof
    let plain = !masked.contains("@[") && !masked.contains("attribute ");
    let above = |n: usize| -> String {
        let (mut t, mut from) = (String::new(), 0);
        if plain { for p in places[..n].iter().filter(|p| p.whole) { t.push_str(&src[from..decls[p.decl].at]); from = p.at + MARK.len(); } }
        t.push_str(&src[from..places[n].at]);
        if !places[n].whole { t.push_str(&src[places[n].at..decls[places[n].decl].end]); t.push_str(&places[n].who) }
        t
    };
    // one Lean run that prints the goals at `want`: for each its goal or why there is none (Err(None): another place in its proof failed first); Err: nothing can be judged
    type Read = Vec<Result<Dump, Option<String>>>;
    let look = |open: &str, aside: bool, want: &[usize], tag: &str| -> Res<Result<Option<Read>, String>> {
        let file = format!("{dir}/{stem}.{tag}.lean");
        let (text, at) = fill(&|n| if want.contains(&n) { format!("by ({}{open}_with tell_leaves {n}; flat_dump {n}; sorry)", if aside { format!("tell_others {n}; only_numbers; ") } else { String::new() }) } else { "by sorry".into() });
        std::fs::write(&file, text.replacen("import ", "import RipsolveDump\nimport ", 1)).map_err(|e| e.to_string())?;
        let raw = lean_run(root, &file, false)?;
        if raw.trim_end().lines().last().unwrap_or("").contains(" rc=124 ") { return Ok(Ok(None)); }
        // the same line and column in the file that Lean saw, one line further down
        let spot = |b: usize| { let s = text[..b].rfind('\n').map_or(0, |k| k + 1); (text[..b].matches('\n').count() + 2, text[s..b].chars().count()) };
        let spans: Vec<_> = at.iter().map(|(a, b)| (spot(*a), spot(*b))).collect();
        let (mut leaves, mut got): (Vec<_>, Vec<Option<Result<Dump, Option<String>>>>) = (want.iter().map(|_| std::collections::HashMap::new()).collect(), want.iter().map(|_| None).collect());
        let mut wrong: Vec<(usize, String)> = vec![];
        for m in messages(&raw, &file) {
            // LEAF and FLAT carry the number of their place
            let (word, rest) = m.text.split_once(' ').unwrap_or((&m.text, ""));
            let told = m.line == 0 && (word == "LEAF" || word == "FLAT");
            let (number, rest) = if told { rest.split_once(' ').ok_or("a goal without a place")? } else { ("", rest) };
            let here = if told { let n: usize = number.parse().map_err(|_| "a goal without a place")?; Some(want.iter().position(|x| *x == n).ok_or("a goal of another place")?) }
                else { want.iter().position(|n| (m.line, m.col) >= spans[*n].0 && (m.line, m.col) < spans[*n].1) };
            let line = own(m.line.saturating_sub(1));
            if let Some(i) = here {
                if told && word == "FLAT" {
                    let v = deep(rest)?;
                    let d: Dump = (v, Default::default());
                    if matches!(&got[i], Some(Ok(o)) if o.0 != d.0) { got[i] = Some(Err(Some("UNSUPPORTED: Lean tries this place on several goals (inside `first`, `repeat` or `<;>`); give each its own".into()))) }
                    else if got[i].is_none() { got[i] = Some(Ok(d)) }
                } else if let (true, Some((n, j))) = (told, rest.split_once(' ')) {
                    if let Some(Ok(s)) = serde_json::Deserializer::from_str(j).into_iter::<String>().next() { leaves[i].insert(n.to_string(), s); }
                } else if m.error && !matches!(got[i], Some(Err(_))) {
                    let why = if m.text.contains("recursion depth") || m.text.contains("heartbeats") { "UNSUPPORTED: too large for the tool: " } else { "" };
                    got[i] = Some(Err(Some(format!("{why}line {line} of the file: {}", brief(&m.text)))));
                }
            } else if m.error {
                let b: usize = text.split_inclusive('\n').take(m.line.saturating_sub(2)).map(|l| l.len()).sum();
                // the declaration that holds this byte: places only move text to the right
                let moved: usize = b.saturating_sub(at.iter().zip(places).filter(|(x, _)| x.1 <= b).map(|(x, _)| x.1 - x.0).sum::<usize>()) + at.iter().filter(|x| x.1 <= b).count() * MARK.len();
                let d = decls.iter().rposition(|d| d.at <= moved);
                if d.is_some_and(|d| decls[d].query) { continue; }
                match d { Some(d) if decls[d].name.is_some() || decls[d].short == "example" => wrong.push((d, format!("line {line} of the file: {}", brief(&m.text)))), _ => return Ok(Err(format!("line {line} of the file: {}", brief(&m.text)))) }
            }
        }
        if raw.trim().is_empty() { return Err("Lean did not run".into()); }
        // Lean does not print in order: the names belong to their goal by number
        for (g, l) in got.iter_mut().zip(leaves) { if let Some(Ok(d)) = g { d.1 = l } }
        Ok(Ok(Some(got.into_iter().enumerate().map(|(i, g)| {
            let d = places[want[i]].decl;
            // an error in the statement itself comes first
            let g = if matches!(g, Some(Err(_))) && places[want[i]].whole && wrong.iter().any(|w| w.0 == d) { None } else { g };
            g.unwrap_or_else(|| {
            // the first error of its proof: another place, or something written by hand
            Err(wrong.iter().find(|w| w.0 == d).map(|w| w.1.clone()).or_else(|| if want.iter().any(|n| *n != want[i] && places[*n].decl == d) { None } else { Some("Lean does not reach this place".into()) }))
        }) }).collect())))
    };
    let mut modules: Option<u64> = None;
    // the goals at `want`; from the last time if nothing that they depend on has changed
    let mut flat = |open: &str, aside: bool, want: &[usize]| -> Res<Result<Vec<Result<Dump, String>>, String>> {
        let lib = *modules.get_or_insert_with(|| modules_key(root));
        let kept = |n: usize| format!("{root}/.state/dumps/{:016x}", hash(&(open, aside, above(n), lib, lean_side(root))));
        let mut got: Vec<Option<Result<Dump, String>>> = want.iter().map(|n| std::fs::read_to_string(kept(*n)).ok().and_then(|t| deep(&t).ok()).and_then(|v| Some((v[0].clone(), serde_json::from_value(v[1].clone()).ok()?))).map(Ok)).collect();
        let mut round = 0;
        loop {
            let miss: Vec<usize> = (0..want.len()).filter(|i| got[*i].is_none()).collect();
            if miss.is_empty() { break; }
            let ask: Vec<usize> = miss.iter().map(|i| want[*i]).collect();
            let slow = |n: usize| { let d = &decls[places[n].decl]; let c = computations(&masked[d.at..places[n].at]); format!("UNSUPPORTED: reading the statement took over {} s{}", seconds(), if c.is_empty() { String::new() } else { format!(": {}", c.join(", ")) }) };
            let read: Read = match look(open, aside, &ask, &format!("{open}{round}{aside}"))? {
                Err(e) => return Ok(Err(e)),
                Ok(Some(r)) => r,
                Ok(None) if ask.len() == 1 => vec![Err(Some(slow(ask[0])))],
                // out of time: each one alone
                Ok(None) => side_by_side(ask.len(), |i, _| look(open, aside, &ask[i..i + 1], &format!("{open}{round}{aside}-{i}")))?.into_iter().zip(&ask).map(|(r, n)| match r.0 { Ok(Some(mut r)) => r.remove(0).map_err(|e| e.or(Some("Lean does not reach this place".into()))), Ok(None) => Err(Some(slow(*n))), Err(e) => Err(Some(e)) }).collect(),
            };
            let _ = std::fs::create_dir_all(format!("{root}/.state/dumps"));
            let stuck = read.iter().all(|r| matches!(r, Err(None)));
            for (i, r) in miss.into_iter().zip(read) {
                match r {
                    Ok(d) => { keep_whole(&kept(want[i]), &serde_json::to_string(&d).map_err(|e| e.to_string())?); got[i] = Some(Ok(d)) }
                    Err(Some(e)) => got[i] = Some(Err(e)),
                    // again without the places that failed before it
                    Err(None) => if stuck { got[i] = Some(Err("Lean does not reach this place".into())) },
                }
            }
            round += 1;
        }
        Ok(Ok(got.into_iter().flatten().collect()))
    };
    let every: Vec<usize> = (0..count).collect();
    // inside a proof the facts in reach are about anything: only those about numbers count
    let mut read: Vec<Result<Dump, String>> = every.iter().map(|_| Err(String::new())).collect();
    for aside in [false, true] {
        let k: Vec<usize> = every.iter().copied().filter(|n| aside != (unchecked || places[*n].whole)).collect();
        if k.is_empty() { continue; }
        match flat("flatten", aside, &k)? { Ok(d) => for (n, r) in k.into_iter().zip(d) { read[n] = r }, Err(e) => return Ok((format!("invalid statement, nothing judged: {e}"), 1)) }
    }
    // the statement of a theorem with facts about something else: again without them
    let odd: Vec<usize> = every.iter().copied().filter(|n| matches!(&read[*n], Err(e) if e.contains("UNSUPPORTED ") && !unchecked && places[*n].whole)).collect();
    if !odd.is_empty() { if let Ok(r) = flat("flatten", true, &odd)? { for (n, r) in odd.into_iter().zip(r) { if matches!(&r, Ok(d) if d.1.get("!").is_some_and(|x| !x.is_empty())) { read[n] = r } } } }
    stage("dump");
    if let (true, Some(Err(e))) = (unchecked || read.iter().all(|r| r.is_err()) && count == 1 && !partial, read.iter().find(|r| r.is_err())) {
        return Ok((if e.starts_with("UNSUPPORTED") { format!("{e}\nnothing judged") } else { format!("invalid statement, nothing judged: {e}") }, 1));
    }
    let mut found: Vec<Option<Answer>> = read.iter().map(|r| r.as_ref().err().map(|e| Answer::No(if e.contains("UNSUPPORTED") { format!("UNSUPPORTED @: {}", e.replacen("UNSUPPORTED: ", "", 1).replacen("UNSUPPORTED ", "", 1)) } else { format!("invalid @: {e}") }))).collect();
    let mut dumps: Vec<(usize, Dump)> = read.into_iter().enumerate().filter_map(|(n, r)| Some((n, r.ok()?))).collect();
    // the names of the facts that were set aside, if any
    let unused: Vec<Option<String>> = dumps.iter_mut().map(|d| d.1.1.remove("!").filter(|x| !x.is_empty())).collect();
    let how = |i: usize, open: &str| if unused[i].is_some() { format!("only_numbers\n{open}") } else { open.to_string() };
    let z3 = std::env::var("Z3").unwrap_or_else(|_| format!("{root}/.venv/bin/z3"));
    let mut first_try: Vec<(Verdict, f64)> = side_by_side(dumps.len(), |i, w| { let (d, leaf) = &dumps[i].1; solve(d, &z3, leaf, &cache, &how(i, "flatten"), false, w) })?;
    stage("solve");
    let gaps: Vec<usize> = (0..dumps.len()).filter(|i| matches!(first_try[*i].0, Verdict::Gap(_))).collect();
    if !gaps.is_empty() {
        // once more with the products multiplied out, at last with products of the known inequalities
        let mut wide: Vec<Option<Dump>> = gaps.iter().map(|_| None).collect();
        for aside in [false, true] {
            let k: Vec<usize> = (0..gaps.len()).filter(|k| unused[gaps[*k]].is_some() == aside).collect();
            if let (false, Ok(r)) = (k.is_empty(), flat("expand", aside, &k.iter().map(|k| dumps[gaps[*k]].0).collect::<Vec<_>>())?) { for (k, r) in k.into_iter().zip(r) { wide[k] = r.ok() } }
        }
        stage("dump with products multiplied out");
        let more = side_by_side(gaps.len(), |i, w| {
            let (d, leaf) = &dumps[gaps[i]].1;
            if let Some((e, leaf)) = &wide[i] { if e != d { match solve(e, &z3, leaf, &cache, &how(gaps[i], "expand"), false, w)? { Verdict::Gap(_) => {} v => return Ok(v) } } }
            solve(d, &z3, leaf, &cache, &how(gaps[i], "flatten"), true, w)
        })?;
        for (i, (v, s)) in gaps.into_iter().zip(more) {
            // next time without the first attempt
            if let Verdict::Script(t) = &v { keep_whole(&script_file(&cache, &how(i, "flatten"), &dumps[i].1.0), t) }
            first_try[i].1 += s;
            if !matches!(v, Verdict::Gap(_)) { first_try[i].0 = v }
        }
        stage("solve again");
    }
    for (((n, _), (v, s)), unused) in dumps.iter().zip(first_try).zip(&unused) {
        found[*n] = Some(match v {
            // inputs that ignore a fact refute nothing
            Verdict::False(x) | Verdict::Gap(x) if unused.is_some() => Answer::No(format!("gap @: {x}\n  this looks only at the facts about numbers; set aside: {}", unused.as_ref().unwrap())),
             Verdict::Script(x) => Answer::Script(x, s), Verdict::False(x) => Answer::No(format!("false @: {x}")), Verdict::Gap(x) => Answer::No(format!("gap @: {x}")) });
    }
    let mut found: Vec<Answer> = found.into_iter().flatten().collect();
    let theirs = std::env::var("RIPSOLVE_THEIRS").ok().map(std::fs::read_to_string).transpose().map_err(|e| e.to_string())?;
    let say = |found: &[Answer]| -> Vec<String> { found.iter().zip(places).map(|(a, p)| match a { Answer::Script(_, s) => format!("ok {} {s:.0}s", p.who), Answer::No(x) => x.replacen('@', &p.who, 1) }).collect() };
    // theorems with a place that is still open, or with a `sorry` of their own
    let sorry = |d: usize| { let t = &masked[decls[d].at..decls[d].end]; t.match_indices("sorry").any(|(i, _)| !t[..i].ends_with(|c: char| c.is_alphanumeric() || "_.".contains(c)) && !t[i + 5..].starts_with(|c: char| c.is_alphanumeric() || c == '_')) };
    let theorems: Vec<usize> = (0..decls.len()).filter(|d| decls[*d].name.is_some()).collect();
    let line_of = |s: &str, b: usize| s[..b].matches('\n').count();
    let mut tries = 0;
    loop {
        tries += 1;
        let is_open = |d: usize| sorry(d) || places.iter().zip(&found).any(|(p, a)| p.decl == d && matches!(a, Answer::No(_)));
        let all = found.iter().all(|a| matches!(a, Answer::Script(..)));
        let some = found.iter().any(|a| matches!(a, Answer::Script(..)));
        let script = |n: usize| if let Answer::Script(s, _) = &found[n] {
            let pad = " ".repeat(places[n].col.saturating_sub(2));
            Some(format!("by\n{}", s.lines().map(|l| if l.is_empty() { String::new() } else { format!("{pad}{l}") }).collect::<Vec<_>>().join("\n")))
        } else { None };
        // the file as it is written, or with `sorry` in open places for Lean
        let build = |open: &str| -> Res<Result<(String, Vec<(usize, usize)>), String>> {
            let (mut o, at) = fill(&|n| script(n).unwrap_or_else(|| open.into()));
            let mut spans: Vec<(usize, usize)> = at.iter().map(|(a, b)| (line_of(&o, *a), line_of(&o, *b) + 1)).collect();
            // a short proof does not need the raised work limit; an unused name guard is only for judging the statement
            let short = spans.iter().all(|s| s.1 - s.0 < 40) && places.iter().all(|p| p.whole);
            for n in LIMITS { if n == LIMITS[0] || short { o = o.replacen(n, "", 1); for s in spans.iter_mut() { *s = (s.0 - 1, s.1 - 1) } } }
            if all || unchecked {
                o = format!("/- Generated by ripsolve (https://github.com/aeyakovenko/ripsolve); do not edit; review the statement only.\n   Regenerate: ripsolve prove {} -/\n{o}", target.rfind("targets/").map_or(target, |i| &target[i..]));
                for s in spans.iter_mut() { *s = (s.0 + 2, s.1 + 2) }
            }
            // the helper of the project, if it is another one
            if let (Some(t), false) = (&theirs, unchecked) { match crate::carry::carry(&o, &mut spans, &lean_side(root).0, t) { Ok(n) => o = n, Err(d) => return Ok(Err(d)) } }
            Ok(Ok((o, spans)))
        };
        if unchecked {
            if let Ok((o, _)) = build("by sorry")? { std::fs::write(out, o).map_err(|e| e.to_string())?; }
            return Ok((say(&found).join("\n"), !all as i32));
        }
        if !some { let mut s = say(&found); s.push(format!("{:.0}s, nothing written", t.elapsed().as_secs_f64())); return Ok((s.join("\n"), 1)); }
        let (o, spans) = match build("by sorry")? { Ok(x) => x, Err(d) => return Ok((format!("{}\nnothing written: this needs `{d}`, which the helper in PROJECT lacks; copy {root}/lean/Percolator/Verify/Ripsolve.lean there and rebuild", say(&found).join("\n")), 1)) };
        let as_left = if partial && !all { build(MARK)?.ok().map(|x| x.0) } else { None };
        // for Lean only: the axioms of every theorem, and of the proof at a place in a theorem that is still open; the hygiene audit
        let file = format!("{dir}/{stem}.check.lean");
        let mut lines: Vec<String> = o.lines().map(String::from).collect();
        for (n, s) in spans.iter().enumerate() { if matches!(found[n], Answer::Script(..)) && is_open(places[n].decl) { let l = &mut lines[s.0]; if let Some(k) = l.rfind("by") { l.replace_range(k..k + 2, "by audit_place =>") } } }
        let imports = lines.iter().rposition(|l| l.starts_with("import ")).unwrap_or(0);
        lines[imports].push_str("\nopen Lean Elab Tactic in elab \"audit_place \" \"=> \" t:tacticSeq : tactic => do { let g ← getMainGoal; evalTactic t; let e ← instantiateMVars (.mvar g); for c in e.getUsedConstants do { for a in (← collectAxioms c) do { unless [``propext, ``Classical.choice, ``Quot.sound].contains a do { throwError \"this proof uses {a}\" } } } }");
        let lead = lines.iter().position(|l| l.starts_with("import ")).ok_or("no import")?;
        lines[lead].insert_str(0, "import LeanSVM.Verify.Hygiene\n");
        let mut text = lines.join("\n") + "\n";
        let start = text.matches('\n').count();
        let full = |d: usize| decls[d].name.as_deref().unwrap_or("");
        for d in &theorems { text.push_str(&format!("#print axioms {}\n", full(*d))) }
        // one that is open is not called proved: it is not audited
        for d in &theorems { text.push_str(&if is_open(*d) { "\n".to_string() } else { format!("#eval LeanSVM.Verify.Hygiene.auditCurrentModule \"{}\"\n", full(*d)) }) }
        std::fs::write(&file, &text).map_err(|e| e.to_string())?;
        let raw = lean_run(root, &file, theirs.is_some())?;
        stage("Lean check");
        let msgs = messages(&raw, &file);
        let late = raw.trim_end().lines().last().unwrap_or("").contains(" rc=124 ");
        // a line of the checked text as a line of `o`, from 0
        let back = |l: usize| l.saturating_sub(1).saturating_sub(if l > imports + 2 { 2 } else { 1 });
        let mut new: Vec<(usize, String)> = vec![];
        let mut other: Vec<(usize, String)> = vec![];
        for m in msgs.iter().filter(|m| m.error && m.line <= start) {
            let l = back(m.line);
            match spans.iter().position(|s| l >= s.0 && l < s.1) {
                Some(n) if matches!(found[n], Answer::Script(..)) => if !new.iter().any(|x| x.0 == n) { new.push((n, format!("gap @: z3 agrees but Lean could not replay one step: {}\n  {}", o.lines().nth(l).unwrap_or("").trim(), brief(&m.text)))) },
                _ => other.push((l, brief(&m.text))),
            }
        }
        // what Lean says about each theorem
        let standard = |ax: &str| ax.contains("does not depend on any axioms") || ax.split_once('[').is_some_and(|(h, l)| h.contains("depends on axioms") && l.split_whitespace().collect::<String>().trim_end_matches(']').split(',').all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
        let mut lacks: Vec<(usize, String)> = vec![];
        for (i, d) in theorems.iter().enumerate() {
            let own = places.iter().any(|p| p.decl == *d && matches!(p.whole, true)) && places.iter().zip(&found).any(|(p, a)| p.decl == *d && matches!(a, Answer::No(_)));
            let ax = msgs.iter().find(|m| m.line == 0 && m.text.strip_prefix('\'').and_then(|t| t.split_once("' ")).is_some_and(|(n, _)| n == full(*d) || n.starts_with("_private.") && n.ends_with(&format!(".0.{}", full(*d))))).map(|m| m.text.split_whitespace().collect::<Vec<_>>().join(" "));
            let audit = msgs.iter().find(|m| m.line == start + 1 + theorems.len() + i && m.error);
            if own { continue; } // said already
            if sorry(*d) { lacks.push((*d, "has a `sorry` of its own".into())); continue; }
            if is_open(*d) { continue; }
            let Some(ax) = ax else { lacks.push((*d, if late { format!("Lean's check took over {} s", seconds()) } else { "Lean did not accept it".into() })); continue };
            if !standard(&ax) { lacks.push((*d, if ax.contains("sorryAx") { "it uses a theorem that has no proof yet".into() } else { format!("Lean says it {}", ax.split_once("' ").map_or(&ax[..], |x| x.1)) })); continue; }
            // the prefix may match other theorems too: only its own lines count
            if let Some(m) = audit { let mine: Vec<&str> = m.text.lines().filter(|l| l.contains(full(*d)) && !l[l.find(full(*d)).unwrap() + full(*d).len()..].starts_with(|c: char| c.is_alphanumeric() || "_.'".contains(c))).collect();
                if !mine.is_empty() || !m.text.contains("audit FAILED") { lacks.push((*d, format!("the hygiene audit rejects it: {}", if mine.is_empty() { brief(&m.text) } else { brief(&mine.join("\n")) }))) } }
        }
        // a proof that rests on something open is not a proof; places inside a theorem were looked at one by one
        for (d, why) in &lacks { if sorry(*d) || new.iter().any(|x| places[x.0].decl == *d) { continue; } for (n, p) in places.iter().enumerate() { if p.decl == *d && !new.iter().any(|x| x.0 == n) && matches!(found[n], Answer::Script(..)) {
            let outside = other.first().filter(|_| why == "Lean did not accept it").map(|(l, e)| format!("Lean rejects the file outside the proof: {} ({e})", o.lines().nth(*l).unwrap_or("").trim()));
            new.push((n, format!("gap @: {}", outside.unwrap_or_else(|| why.clone()))));
        } } }
        let failed = !new.is_empty();
        for (n, e) in new { found[n] = Answer::No(e) }
        // the file changes if a script goes: Lean looks at it again
        if failed && partial && tries < 4 { continue; }
        let mut s = say(&found);
        for (d, why) in &lacks { if !places.iter().any(|p| p.decl == *d) || sorry(*d) { s.push(format!("{} {}, not written by the tool: {why}", if partial { "open" } else { "gap" }, decls[*d].short)) } }
        if lacks.is_empty() && !failed { if let (true, Some((l, e))) = (all, other.first()) { s.push(format!("gap: Lean rejects line {}: {e}", l + 1)) } }
        let proved = found.iter().filter(|a| matches!(a, Answer::Script(..))).count();
        let done = all && !failed && lacks.is_empty() && other.is_empty() && !late;
        let write = done || partial && proved > 0 && !failed && !late;
        if write {
            let o = as_left.unwrap_or(o);
            if let Some(d) = std::path::Path::new(out).parent() { let _ = std::fs::create_dir_all(d); }
            std::fs::write(out, o).map_err(|e| e.to_string())?;
        }
        s.push(format!("{:.0}s, {}", t.elapsed().as_secs_f64(), if done { format!("checked by Lean: {out}") } else if write { format!("partial: {proved} of {count} proved and checked by Lean, the rest left as it was: {out}") } else { "nothing written".into() }));
        return Ok((s.join("\n"), if done { 0 } else if write { 3 } else { 1 }));
    }
}
