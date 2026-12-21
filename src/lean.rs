//! The Lean side: rules dumped from Lean come in, generated proofs go out. Fixed templates only; what they do not
//! cover is refused by name. Lean checks the result, so a mistake here cannot produce a wrong theorem about the handler.
use crate::db;
use crate::ir::{self, *};
use crate::parse::*;
use crate::smt::*;
use serde_json::Value;
use std::collections::HashMap;

fn short(v: &Value) -> String { v.as_str().unwrap_or("?").rsplit('.').next().unwrap().trim_end_matches("Spec").into() }
fn n(v: &Value) -> u64 { v.as_u64().unwrap_or(0) }

/// A dumped expression in the rule language.
fn lp(e: &Value, acc: &[String]) -> Res<String> {
    let a = |i: usize| lp(&e[i], acc);
    let ac = |i: usize| acc.get(n(&e[i]) as usize).cloned().ok_or("account without a spec");
    let word = |o: u64| -> Res<String> { Ok(format!("{}.w{}", ac(1)?, o / 8 * 8)) };
    Ok(match e[0].as_str().ok_or("bad expression")? {
        "num" => n(&e[1]).to_string(),
        "word" if n(&e[2]) % 8 == 0 => word(n(&e[2]))?,
        "byte" => format!("({} >> {} & 255)", word(n(&e[2]))?, n(&e[2]) % 8 * 8),
        "tag" if n(&e[2]) % 8 <= 4 => format!("({} >> {} & 4294967295)", word(n(&e[2]))?, n(&e[2]) % 8 * 8),
        "size" => format!("{}Acct.size", ac(1)?), "ours" => format!("{}Acct.ours", ac(1)?),
        "writable" => format!("writable{}", n(&e[1])), "signer" => format!("signer{}", n(&e[1])),
        "arg" => format!("arg{}", n(&e[1])), "ixLen" => "ixLen".into(), "slot" => "clock.slot".into(),
        "not" => format!("(not {})", a(1)?), "bnot" => format!("(~{})", a(1)?),
        "ite" => format!("({} if {} else {})", a(2)?, a(1)?, a(3)?),
        o @ ("+" | "-" | "*" | "//" | "&" | "|" | "<<" | ">>" | "==" | "<=" | "<" | "and" | "or") => format!("({} {o} {})", a(1)?, a(2)?),
        "var" => e[1].as_str().unwrap().into(), "key" => format!("key{}_{}", n(&e[1]), n(&e[2])),
        // total here: whether it fits is its own requirement in the dump
        o @ ("mulDiv" | "mulDivCeil") => format!("({o}({0}, {1}, {2}) if {o}Fits({0}, {1}, {2}) else 0)", a(1)?, a(2)?, a(3)?),
        o @ ("mulDivFits" | "mulDivCeilFits") => format!("{o}({}, {}, {})", a(1)?, a(2)?, a(3)?),
        o @ ("addFits" | "mulFits") => format!("{o}({}, {})", a(1)?, a(2)?),
        o => return Err(format!("the rule language has no {o}: {e}")),
    })
}
fn accounts(r: &Value) -> Vec<String> { r["accounts"].as_array().unwrap().iter().map(|a| short(&a["spec"])).collect() }

fn op_text(r: &Value, op: &str) -> Res<String> {
    let acc = accounts(r);
    let mut body = String::new();
    for q in r["requires"].as_array().unwrap() {
        if let Some(x) = q["let"].as_str() { body += &format!("    {x} = {}\n", lp(&q["value"], &acc)?); continue; }
        body += &format!("    require({}, '{}')\n", lp(&q["cond"], &acc)?, q["err"].to_string().trim_matches('"')) }
    // every value is read before the first write
    let w = r["writes"].as_array().unwrap();
    for (i, x) in w.iter().enumerate() { body += &format!("    new{i} = {}\n", lp(&x["value"], &acc)?) }
    for (i, x) in w.iter().enumerate() {
        if n(&x["off"]) % 8 != 0 { return Err(format!("write at offset {} is not a whole word", x["off"])); }
        body += &format!("    {}.w{} = new{i}\n", acc[n(&r["target"]) as usize], n(&x["off"]))
    }
    let mut args = vec![];
    for t in body.split(|c: char| !c.is_alphanumeric() && c != '_') {
        let ty = if t.starts_with("writable") || t.starts_with("signer") { "bool" } else if t == "ixLen" || t.starts_with("arg") || t.starts_with("key") { "u64" } else { continue };
        let a = format!("{t}: {ty}");
        if !args.contains(&a) { args.push(a) }
    }
    Ok(format!("op {op}({}):\n{body}", args.join(", ")))
}
/// Replace the block of `op` in a rule file.
fn replace(src: &str, op: &str, new: &str) -> String {
    let (mut out, mut skip, mut done) = (String::new(), false, false);
    for l in src.lines() {
        if l.starts_with(&format!("op {op}(")) { out += new; skip = true; done = true; continue; }
        if skip && (l.starts_with(' ') || l.is_empty()) { continue; }
        if skip { skip = false; out += "\n" }
        out += l;
        out.push('\n');
    }
    if !done { out += &format!("\n{new}") }
    out
}

fn diff(root: &str, lp_src: &str, spec: &str, rule: &Value, op: &str) -> Res<String> {
    let a = Program::parse(lp_src, spec)?;
    let b = Program::parse(&replace(lp_src, op, &op_text(rule, op)?), spec)?;
    let at = |p: &Program| p.ops.iter().position(|x| x.0 == op).ok_or(format!("no op {op}"));
    let (fa, fb) = (&a.flats[at(&a)?], &b.flats[at(&b)?]);
    let ((ra, pa), (rb, pb)) = (fa.inline(), fb.inline());
    let (ok_a, ok_b) = (conj(ra), conj(rb));
    let mut base: Vec<(Sym, Ty)> = a.fields.iter().map(|(f, t)| (sym(f), *t)).collect();
    for x in fa.args.iter().chain(&fb.args) { if !base.contains(x) { base.push(*x) } }
    let kinds = base.iter().map(|(s, t)| (*s, if *t == Ty::Bool { Kind::Bool } else { Kind::Int })).collect();
    let mut z = Z3::new(&format!("{root}/.venv/bin/z3"), 20_000);
    let mut enc = Enc::new(a.bv, kinds, false, &mut z);
    enc.bounds(&mut z, &base);
    let not = |e: Id| mk(Op::Not, &[e]);
    let mut qs = vec![("the hand copy accepts it, the dumped rule does not".to_string(), mk(Op::And, &[ok_a, not(ok_b)])), ("the dumped rule accepts it, the hand copy does not".to_string(), mk(Op::And, &[ok_b, not(ok_a)]))];
    for (f, _) in &a.fields { if pa[f] != pb[f] { qs.push((format!("both accept it, and {f} ends up different"), conj([ok_a, ok_b, not(mk(Op::Eq, &[pa[f], pb[f]]))]))) } }
    let mut out = vec![];
    for (what, e) in &qs {
        let l = enc.lit(&mut z, *e);
        match z.check(&[l]) {
            Ans::Unsat => {}
            Ans::Unknown => out.push(format!("UNDECIDED: {what}")),
            Ans::Sat => {
                let v = z.values(&base.iter().map(|b| format!("v{}", b.0)).collect::<Vec<_>>());
                out.push(format!("DIFFERENT: {what}: {}", base.iter().zip(v).filter(|x| x.1 != 0).map(|((s, _), v)| format!("{}={v}", name(*s))).collect::<Vec<_>>().join(", ")));
            }
        }
    }
    if out.is_empty() { Ok(format!("SAME: {} questions, for every 64-bit state and argument (error codes are not compared)", qs.len())) } else { Err(out.join("\n")) }
}

// ------------------------------------------------------------------ Lean text
struct L<'a> { p: &'a Program, lay: String }
impl L<'_> {
    /// `old`: the world inside old(), `now`: outside.
    fn e(&self, e: Id, now: &str, old: &str) -> Res<String> {
        let nd = node(e);
        if let Some(v) = self.p.views.iter().find(|v| v.1 == e) { return Ok(format!("{} {now}", v.0.replace('.', "_"))); }
        // the length check is about the exact length, not its low 64 bits
        if nd.op == Op::Le && node(nd.a[0]).op == Op::Num && nd.a[1] == ir::v("ixLen") { return Ok(format!("{} ≤ x.ix.size", node(nd.a[0]).x)); }
        let k = |i: usize| -> Res<String> { let s = self.e(nd.a[i], now, old)?; Ok(if s.contains(' ') && node(nd.a[i]).op != Op::Num { format!("({s})") } else { s }) };
        let b = |o: &str| -> Res<String> { Ok(format!("{} {o} {}", k(0)?, k(1)?)) };
        Ok(match nd.op {
            Op::Num => format!("({} : UInt64)", nd.x),
            Op::Bool => if nd.x == 1 { "True" } else { "False" }.into(),
            Op::Var => {
                let v = name(nd.x as Sym);
                if v == "clock.slot" { format!("{now}.slot") }
                else if v == format!("{}Acct.size", self.lay) { format!("{now}.size") }
                else if let Some(o) = v.strip_prefix(&format!("{}.w", self.lay)) { format!("{now}.word {o}") }
                else if v == format!("{}Acct.ours", self.lay) { "(x.acct 0).owner = x.pid".into() }
                else if let Some(i) = v.strip_prefix("writable") { format!("x.writable {i} = true") }
                else if let Some(i) = v.strip_prefix("signer") { format!("x.signer {i} = true") }
                else if let Some(o) = v.strip_prefix("arg") { format!("byteArrayReadU64 x.ix {o}") }
                else if let Some(h) = v.strip_prefix("h.") { format!("{now}.{h} = true") }
                else { return Err(format!("no Lean form for {v}")); }
            }
            Op::Old => self.e(nd.a[0], old, old)?,
            Op::Add => b("+")?, Op::Sub => b("-")?, Op::Mul => b("*")?, Op::Udiv => b("/")?, Op::BAnd => b("&&&")?, Op::BOr => b("|||")?,
            Op::Shl => b("<<<")?, Op::Shr => b(">>>")?, Op::BNot => format!("~~~{}", k(0)?), Op::Le => b("≤")?, Op::Lt => b("<")?, Op::Eq => b("=")?,
            Op::And => b("∧")?, Op::Or => b("∨")?, Op::Imp => b("→")?, Op::Not => format!("¬{}", k(0)?),
            Op::Ite => format!("if {} then {} else {}", k(0)?, k(1)?, k(2)?),
            Op::Ext => format!("({} >>> {}) &&& {}", k(0)?, nd.x >> 8, (1u128 << (nd.x & 255)) - 1),
            Op::AddOk => format!("{}.toNat + {}.toNat < 18446744073709551616", k(0)?, k(1)?),
            o => return Err(format!("no Lean form for {o:?}")),
        })
    }
    fn words(&self, e: Id) -> Vec<u64> {
        let mut w: Vec<u64> = names(e).into_iter().filter_map(|s| name(s).strip_prefix(&format!("{}.w", self.lay)).and_then(|o| o.parse().ok())).collect();
        w.sort();
        w
    }
}

/// What `svm_query_ok` needs besides its own list.
const OPEN: &str = "Scalar.eval_ok_require";

/// A dumped rule with every named value put back in place.
fn unlet(r: &Value) -> Value {
    fn sub(v: &Value, m: &HashMap<String, Value>) -> Value {
        match v { Value::Array(a) if a.first().is_some_and(|x| x == "var") => m[a[1].as_str().unwrap()].clone(), Value::Array(a) => a.iter().map(|x| sub(x, m)).collect(), v => v.clone() }
    }
    let (mut m, mut req, mut r) = (HashMap::new(), vec![], r.clone());
    for q in r["requires"].as_array().unwrap() {
        if let Some(x) = q["let"].as_str() { let v = sub(&q["value"], &m); m.insert(x.to_string(), v); } else { let mut q = q.clone(); q["cond"] = sub(&q["cond"], &m); req.push(q) }
    }
    r["requires"] = req.into();
    for w in r["writes"].as_array_mut().unwrap() { w["value"] = sub(&w["value"], &m) }
    r
}

const TRUST: &str = "WHAT YOU TRUST when you rely on this file (everything else is checked by Lean):
  1. Lean's kernel, and the axioms printed at the end of this file.
  2. The promises: each `theorem foo : Foo` under PROMISES at the end proves the hand-written `Foo` exactly as its author wrote it. Read
     `Foo` and the definitions it uses. Nothing else in this file needs reading: all other statements are internal lemmas.
  3. The definitions `Foo` uses from lean-svm: how a transaction runs on accounts (`executeChainTxn`, `serializeTx`).
  4. The step from the Lean program to the deployed bytes, which is certified separately.
Not trusted: ripsolve, z3, the rule dump, the generator of this file.";

fn generate(d: &mut db::DB, rule: &Value, op: &str) -> Res<String> {
    let nodes = d.nodes()?;
    let p = d.p.clone();
    let (_, h, module) = p.handlers.iter().find(|x| x.0 == op).ok_or(format!("no handler line for {op}"))?;
    if h != rule["handler"].as_str().unwrap_or("") { return Err("the rule file is about another handler".into()); }
    let acc = accounts(rule);
    let l = L { p: &p, lay: acc[n(&rule["target"]) as usize].clone() };
    let size = p.layouts.iter().find(|x| x.0 == l.lay).ok_or("no layout")?.1.len() as u64;
    let _ = size;
    let bytes = p.fields.iter().filter(|f| f.0.starts_with(&format!("{}.w", l.lay))).count() as u64 * 8;
    let oi = p.ops.iter().position(|x| x.0 == op).unwrap();
    // the other ops must be the clock
    let mut tick = false;
    for (i, f) in p.flats.iter().enumerate() {
        if i == oi { continue; }
        let (r, post) = f.inline();
        let a = f.args.first().map(|x| var(x.0)).unwrap_or(0);
        let ch: Vec<&String> = p.fields.iter().map(|x| &x.0).filter(|n| !n.starts_with("h.") && post[*n] != ir::v(n)).collect();
        if r != [mk(Op::Le, &[ir::v("clock.slot"), a])] || ch != ["clock.slot"] || post["clock.slot"] != a { return Err(format!("template missing: op {} next to {op}", f.name)); }
        tick = true;
    }
    let (_, post) = p.flats[oi].inline();
    let mut o = String::new();
    macro_rules! w { ($($t:tt)*) => { { o += &format!($($t)*); o.push('\n'); } } }
    let link = p.links.iter().find(|x| x[0] == op);
    let foos: Vec<&[String; 3]> = p.leans.iter().filter(|x| x[0] == op).collect();
    let mut mods = vec!["Ripsolve", module];
    if let Some(k) = link { mods.extend(["RipsolveTx", &k[3]]) }
    mods.extend(foos.iter().map(|x| x[2].as_str()));
    mods.dedup();
    w!("{}\n\n/-!\nGENERATED by ripsolve from `{h}` and {}.spec. Do not edit.\n\n{TRUST}\n-/", mods.iter().map(|m| format!("import {m}\n")).collect::<String>(), d.name);
    w!("namespace Ripsolve.{}\nopen LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.HandlerContract", cap(&d.name));
    w!("open {}\nset_option linter.unusedSimpArgs false\nset_option linter.unusedVariables false\n", h.rsplit_once('.').unwrap().0);
    let hn = h.rsplit('.').next().unwrap();
    let mut views = vec![];
    for (v, e, _) in &p.views {
        let nd = node(*e);
        let b = if nd.op == Op::Ext { format!("(s.word {} >>> {}) &&& {}", l.words(*e)[0], nd.x >> 8, (1u128 << (nd.x & 255)) - 1) } else { format!("s.word {}", l.words(*e)[0]) };
        w!("/-- `{v}` -/\nabbrev {} (s : World) : UInt64 := {b}", v.replace('.', "_"));
        views.push(v.replace('.', "_"));
    }
    let views = views.join(", ");
    // ---- the rule: exactly when does `eval` succeed, and with what
    let rule = &unlet(rule);
    let tgt = n(&rule["target"]) as usize;
    let specs: Vec<&str> = rule["accounts"].as_array().unwrap().iter().map(|a| a["spec"].as_str().unwrap().rsplit('.').next().unwrap()).collect();
    let mut stated = vec![]; // text of each check
    let mut fwd = vec![]; // proof of it from the opened handler
    let (mut rd, mut co) = (vec![], vec![]); // back: reads and computations
    let mut sat: Vec<HashMap<&str, String>> = vec![HashMap::new(); acc.len()];
    let mut min = None;
    for q in rule["requires"].as_array().unwrap() {
        let c = &q["cond"];
        let i = stated.len() + 1;
        let what = c[0].as_str().unwrap();
        let from = q["from"].as_str().unwrap();
        let elsewhere = (0..acc.len()).any(|a| a != tgt && ["word", "byte", "tag", "size"].iter().any(|w| c.to_string().contains(&format!("[\"{w}\",{a}"))));
        if elsewhere { return Err(format!("template missing: reads the data of a second account: {c}")); }
        let t = p.expr(&lp(c, &acc)?)?;
        stated.push(l.e(t, "s", "s")?);
        // a byte or tag compared with a constant is read narrow by the handler and stated on the whole word
        let narrow = (what == "==" && (c[1][0] == "byte" || c[1][0] == "tag") && c[2][0] == "num").then(|| { let o = n(&c[1][2]); if c[1][0] == "byte" { format!("byte_iff s.data {} {} (by decide) {}", o / 8 * 8, o % 8, c[2][1]) } else { format!("tag_iff s.data {o} {}", c[2][1]) } });
        if narrow.is_none() && (c.to_string().contains("\"byte\"") || c.to_string().contains("\"tag\"")) || c[1][0] == "tag" && n(&c[1][2]) % 8 != 0 { return Err(format!("template missing: narrow read in {c}")); }
        let wrap = |pf: String, d: &str| match &narrow { Some(k) => format!("({k}).{d} {pf}"), None => pf };
        let slot = n(&c[1]) as usize;
        fwd.push(match (from, what) {
            ("length", _) => "hi".to_string(),
            ("spec", "writable") => { sat[slot].insert("writable", format!("fun _ => k{i}")); format!("s{slot}.writable rfl") }
            ("spec", "signer") => { sat[slot].insert("signer", format!("fun _ => k{i}")); format!("s{slot}.signer rfl") }
            ("spec", "ours") => { sat[slot].insert("owner", format!("k{i}")); format!("s{slot}.owner") }
            ("spec", "<=") => { min = Some(i); sat[tgt].insert("minSize", format!("fun _ => (by rw [hd]; exact k{i})")); "m0".into() }
            ("spec", "==") if c[1][0] == "tag" => { sat[tgt].insert("tag", format!("fun _ _ h => by\n          simp only [{}, Option.some.injEq, Prod.mk.injEq] at h\n          obtain ⟨rfl, rfl⟩ := h\n          rw [hd]\n          exact {}", specs[tgt], wrap(format!("k{i}"), "mpr"))); wrap("g0".into(), "mp") }
            ("read", _) => { rd.push(wrap(format!("k{i}"), "mpr")); wrap(format!("r{}", rd.len()), "mp") }
            ("compute", _) => { co.push(format!("k{i}")); format!("c{}", co.len()) }
            _ => return Err(format!("template missing: requirement {c}")),
        });
    }
    let min = min.ok_or("template missing: no minimum size for the target account")?;
    let ws: Vec<(u64, String)> = rule["writes"].as_array().unwrap().iter().map(|x| Ok((n(&x["off"]), l.e(p.expr(&lp(&x["value"], &acc)?)?, "s", "s")?))).collect::<Res<_>>()?;
    let list = format!("[{}]", ws.iter().map(|(o, e)| format!("(({o} : UInt64), {e})")).collect::<Vec<_>>().join(", "));
    let k = stated.len();
    let dom = format!("Query.Inputs (Fin {})", acc.len());
    let pat = |c: &str, n: usize| (1..=n).map(|i| format!("{c}{i}, ")).collect::<String>();
    let ks = (1..=k).map(|i| format!("k{i}")).collect::<Vec<_>>().join(", ");
    w!("\n/-- Everything `{hn}` checks, on the transaction `x`, the target account's bytes and the clock `s`. -/\ndef {op}_checks (x : {dom}) (s : World) : Prop :=\n    {}", stated.iter().map(|x| format!("({x})")).collect::<Vec<_>>().join(" ∧\n    "));
    w!("\n/-- The words it writes. -/\ndef {op}_writes (s : World) : Contract.Words :=\n    {list}");
    w!("\n/-- The handler succeeds EXACTLY when the checks hold, and then writes exactly these words and logs nothing. -/");
    w!("theorem {op}_iff {{x : {dom}}} {{s : World}} (hd : (x.acct {tgt}).data = s.data) (fs : Contract.Words) (ev : DeclEvent) :\n    {hn}.toUpdateEv.eval x s.slot = .ok (fs, ev) ↔ {op}_checks x s ∧ fs = {op}_writes s ∧ ev = none := by\n  rw [eval_iff]\n  constructor");
    w!("  · rintro ⟨hi, a, ⟨hsat, _, hr⟩, b, hc, rfl, rfl⟩");
    for (i, s) in specs.iter().enumerate() { w!("    have s{i} := hsat ({i}, {s}) (by simp [{hn}])") }
    w!("    have m0 := s{tgt}.minSize (by decide)");
    let tag = fwd.iter().any(|x| x.contains("g0"));
    if tag { w!("    have g0 := s{tgt}.tag _ _ rfl") }
    w!("    simp only [{hn}] at hr hc\n    svm_query_ok [{OPEN}] at hr hc\n    simp only [hd] at hr m0{}", if tag { " g0" } else { "" });
    w!("    obtain ⟨{}rfl⟩ := hr\n    obtain ⟨{}rfl⟩ := hc", pat("r", rd.len()), pat("c", co.len()));
    w!("    exact ⟨⟨{}⟩, rfl, rfl⟩", fwd.join(",\n      "));
    w!("  · rintro ⟨⟨{ks}⟩, rfl, rfl⟩\n    refine ⟨k1, ?_⟩");
    for (i, s) in specs.iter().enumerate() {
        let f = |f: &str, none: &str| format!("        {f} := {}", sat[i].get(f).cloned().unwrap_or(none.into()));
        let dead = "fun _ _ h => (by cases h)";
        w!("    have s{i} : AccountSpec.Sat x {i} {s} := by\n      refine {{\n{}\n      }}{}", [f("writable", "fun h => (by cases h)"), f("signer", "fun h => (by cases h)"), f("owner", "trivial"), f("minSize", if i == tgt { "?_" } else { "fun h => absurd h (by decide)" }), f("magic", dead), f("tag", dead)].join(",\n"), "");
    }
    w!("    have hs : ∀ p ∈ {hn}.specs, p.2.Sat x p.1 := by\n      intro p hp\n      simp only [{hn}, List.mem_cons, List.not_mem_nil, or_false] at hp\n      rcases hp with {} <;> first {}", vec!["rfl"; specs.len()].join(" | "), (0..specs.len()).map(|i| format!("| exact s{i} ")).collect::<String>());
    w!("    simp only [{hn}] at hs ⊢\n    svm_query_ok [{OPEN}]\n    simp only [hd]");
    w!("    refine ⟨_, ⟨hs, fun p hp => (List.not_mem_nil hp).elim, {}rfl⟩, _, ⟨{}rfl⟩, ?_⟩\n    first | rfl | exact ⟨rfl, rfl⟩", rd.iter().map(|x| format!("{x}, ")).collect::<String>(), co.iter().map(|x| format!("{x}, ")).collect::<String>());
    w!("\ntheorem {op}_rule {{s t : World}} (h : Call {hn} s t) :\n    ∃ x, {op}_checks x s ∧ t.slot = s.slot ∧ t.data = put s.data ({op}_writes s) := by");
    w!("  obtain ⟨x, fs, ev, hd, he, ht, hs⟩ := h.spec\n  obtain ⟨hc, rfl, _⟩ := ({op}_iff hd fs ev).mp he\n  exact ⟨x, hc, hs, ht⟩");
    let rules = (1..=k).map(|i| format!("q{i}, ")).collect::<String>().trim_end_matches(", ").to_string();
    w!("\ntheorem {op}_word {{s t : World}} (h : Call {hn} s t) (p : Nat) (h8 : p % 8 = 0) (hp : p + 8 ≤ {bytes}) :\n    t.word p = look p ({op}_writes s) (s.word p) := by");
    w!("  obtain ⟨x, ⟨{rules}⟩, _, ht⟩ := {op}_rule h\n  have hsz : {bytes} ≤ s.data.size := u64_le_ofNat_le q{min}\n  rw [World.word, ht]\n  refine word_put ⟨h8, by omega⟩ _ ?_\n  intro f hf\n  simp only [{op}_writes, List.mem_cons, List.not_mem_nil, or_false] at hf\n  rcases hf with {} <;> exact ⟨rfl, Nat.le_trans (Nat.le_of_ble_eq_true rfl) hsz⟩\n", vec!["rfl"; ws.len()].join(" | "));
    let word_facts = |e: &[Id]| { let mut v: Vec<u64> = e.iter().flat_map(|e| l.words(*e)).collect(); v.sort(); v.dedup(); v.iter().map(|o| format!("  have w{o} := {op}_word h {o} (by decide) (by decide)\n")).collect::<String>() + &if v.is_empty() { String::new() } else { format!("  simp only [{op}_writes, look, UInt64.reduceToNat, Nat.reduceEqDiff, ite_true, ite_false] at {}\n", v.iter().map(|o| format!("w{o}")).collect::<Vec<_>>().join(" ")) } };
    let _ = post;
    let ok = |n: &str| nodes.iter().any(|x| x.name == n && x.st == db::St::Proved);
    let (mut thms, mut skipped) = (vec![format!("{op}_iff")], vec![]);
    // ---- promises about the op
    for (po, pn, e, txt) in &p.promises {
        if po != op { continue; }
        if !ok(&format!("{po}.{pn}")) { skipped.push(format!("{po} {pn}")); continue; }
        w!("/-- promise {po} {pn}: {} -/", txt.trim());
        w!("theorem {po}_{pn} {{s t : World}} (h : Call {hn} s t) :\n    {} := by", l.e(*e, "t", "s")?);
        o += &word_facts(&[*e]);
        w!("  obtain ⟨x, ⟨{rules}⟩, hs, _⟩ := {op}_rule h\n  simp only [{views}] at *\n  refine_ands <;> rip\n");
        thms.push(format!("{po}_{pn}"));
    }
    // ---- when a call must go through, and when it must not
    for (yes, po, pn, e, txt) in &p.calls {
        if po != op { continue; }
        let kind = if *yes { "succeeds" } else { "rejects" };
        let nd = nodes.iter().find(|x| x.name == format!("{kind}.{po}.{pn}"));
        if !nd.is_some_and(|x| x.st == db::St::Proved && !x.uses.iter().any(|u| u.starts_with("invariant "))) { skipped.push(format!("{kind} {po} {pn}")); continue; }
        w!("/-- {kind} {po} {pn}: {} -/", txt.trim());
        let c = l.e(*e, "s", "s")?;
        w!("theorem {po}_{kind}_{pn} {{x : {dom}}} {{s : World}} (hd : (x.acct {tgt}).data = s.data)\n    (h : {c}) :");
        if *yes { w!("    {hn}.toUpdateEv.eval x s.slot = .ok ({op}_writes s, none) := by\n  refine ({op}_iff hd _ _).mpr ⟨?_, rfl, rfl⟩\n  simp only [{op}_checks, {views}] at *\n  refine_ands <;> rip\n") }
        else { w!("    Rejected {hn} x s.slot := by\n  refine rejected _ _ _ fun fs ev e => ?_\n  obtain ⟨⟨{rules}⟩, _, _⟩ := ({op}_iff hd _ _).mp e\n  simp only [{views}] at *\n  exfalso\n  rip\n") }
        thms.push(format!("{po}_{kind}_{pn}"));
    }
    // ---- promises about every reachable state
    let invs: Vec<(String, Id, String)> = d.accepted.iter().map(|(n, t)| Ok((n.clone(), p.spec_expr(t)?, t.clone()))).collect::<Res<_>>()?;
    let flags: Vec<(String, Id, String)> = p.history.iter().map(|(h, k, t)| match k { Hist::Now(e) => Ok((h.trim_start_matches("h.").to_string(), *e, t.clone())), _ => Err("template missing: `history ... after OP`".to_string()) }).collect::<Res<_>>()?;
    let alw: Vec<_> = p.promises.iter().filter(|x| x.0 == "always").collect();
    if !alw.is_empty() {
        w!("/-- The world, plus one flag per `history` line: has the condition been true at some point? -/\nstructure St extends World where");
        for (f, _, t) in &flags { w!("  /-- {} -/\n  {f} : Bool", t.trim()) }
        let flag = |s: &str, old: &str| -> Res<String> { Ok(flags.iter().map(|(f, e, _)| Ok(format!(" ∧\n    ({s}.{f} = true ↔ {old}{})", l.e(*e, &format!("{s}.toWorld"), "")?).replace("OLD", f))).collect::<Res<Vec<_>>>()?.concat()) };
        let init = conj(p.init.iter().copied().map(|e| rewrite_post(e, &mut |n, _| (n.op == Op::Var && name(n.x as Sym).ends_with(".ours")).then(|| boolean(true)))));
        w!("\n/-- init {} -/\ndef Init (s : St) : Prop :=\n    ({}){}", p.init.iter().map(|e| show(*e)).collect::<Vec<_>>().join("; ").chars().take(300).collect::<String>(), l.e(init, "s.toWorld", "")?, flag("s", "")?);
        w!("\n/-- One successful call of the handler, or time passing. -/\ndef Step (s t : St) : Prop :=\n    (Call {hn} s.toWorld t.toWorld{}){}", if tick { " ∨ Tick s.toWorld t.toWorld" } else { "" }, flag("t", "s.OLD = true ∨ ")?);
        let need: Vec<&(String, Id, String)> = invs.iter().collect();
        let mut seen = vec![init];
        seen.extend(need.iter().map(|x| x.1));
        seen.extend(flags.iter().map(|x| x.1));
        let inv_on = |s: &str| -> Res<String> { Ok(need.iter().map(|x| Ok(format!("({})", l.e(x.1, &format!("{s}.toWorld"), "")?.replace(&format!("{s}.toWorld."), &format!("{s}."))))).collect::<Res<Vec<_>>>()?.join(" ∧\n    ")) };
        w!("\n/-- The accepted invariants: {}. -/\ndef Inv (s : St) : Prop :=\n    {}\n", need.iter().map(|x| x.0.as_str()).collect::<Vec<_>>().join(", "), if need.is_empty() { "True".into() } else { inv_on("s")? });
        let fl = flags.iter().map(|f| format!("f_{}", f.0)).collect::<Vec<_>>().join(", ");
        let un = format!("simp only [Inv, Init, {views}] at *");
        w!("theorem inv_init (s : St) (h : Init s) : Inv s := by\n  {un}\n  obtain ⟨_, {fl}⟩ := h\n  refine_ands <;> rip\n");
        w!("theorem inv_step (s t : St) (i : Inv s) (h : Step s t) : Inv t := by\n  obtain ⟨h | h, {fl}⟩ := h");
        let wf = word_facts(&seen[1..]).replace("\n  ", "\n    ");
        w!("  · {}    obtain ⟨x, ⟨{rules}⟩, hs, _⟩ := {op}_rule h\n    clear h\n    {un}\n    refine_ands <;> rip", wf.trim_start().trim_end_matches(' ').to_string());
        if tick {
            let mut v: Vec<u64> = seen[1..].iter().flat_map(|e| l.words(*e)).collect();
            v.sort();
            v.dedup();
            let ws: String = v.iter().map(|o| format!("    have w{o} : t.word {o} = s.word {o} := by rw [World.word, h2]\n")).collect();
            w!("  · obtain ⟨h1, h2⟩ := h\n{ws}    clear h2\n    {un}\n    refine_ands <;> rip")
        }
        w!("");
        for (_, pn, e, txt) in alw {
            if !ok(&format!("always.{pn}")) { skipped.push(format!("always {pn}")); continue; }
            w!("/-- promise always {pn}: {} -/\ntheorem always_{pn} {{s : St}} (r : Reach Init Step s) :\n    {} := by", txt.trim(), l.e(*e, "s.toWorld", "")?.replace("s.toWorld.", "s."));
            w!("  have i := r.inv inv_init inv_step\n  simp only [Inv, {views}] at *\n  refine_ands <;> rip\n");
            thms.push(format!("always_{pn}"));
        }
    }
    // ---- not vacuous: a real state sequence from the search in which the handler succeeds
    if tick && !flags.is_empty() {
        let r = &d.e.reach;
        let at = |i: usize, f: &str| r.st[r.vars.iter().position(|v| v == f).unwrap()][i];
        let hit = (0..r.len()).filter(|i| r.from[*i].parent != u32::MAX && r.from[*i].op as usize == oi && r.trace(*i)[1..].iter().filter(|j| r.from[**j].op as usize == oi).count() == 1).min_by_key(|i| r.from[*i].depth).ok_or("no concrete run of the op found")?;
        let (first, pre) = (r.trace(hit)[0], r.from[hit].parent as usize);
        let data = (0..bytes / 8).map(|k| at(pre, &format!("{}.w{}", l.lay, k * 8)).to_string()).collect::<Vec<_>>().join(", ");
        let none = flags.iter().map(|_| "false").collect::<Vec<_>>().join(", ");
        w!("/-- Not vacuous: from Init, after some time, the handler really succeeds. -/\ntheorem {op}_happens : ∃ s t : St, Reach Init Step s ∧ Call {hn} s.toWorld t.toWorld := by");
        w!("  let d := ofWords [{data}]\n  have i : Init ⟨⟨d, {}⟩, {none}⟩ := by unfold Init; decide +kernel", at(first, "clock.slot"));
        w!("  have r : Step ⟨⟨d, {}⟩, {none}⟩ ⟨⟨d, {}⟩, {none}⟩ := ⟨Or.inr (by unfold Tick; decide +kernel), by decide +kernel⟩", at(first, "clock.slot"), at(pre, "clock.slot"));
        w!("  obtain ⟨t, c⟩ := Call.exists {hn} ⟨d, {}⟩ {} (by decide +kernel)\n  exact ⟨_, ⟨t, {none}⟩, .next (.start i) r, c⟩\n", at(pre, "clock.slot"), 1.max(rule["requires"][0]["cond"][1][1].as_u64().unwrap_or(1)));
        thms.push(format!("{op}_happens"));
    }
    // ---- whole transactions, and the hand-written promises
    if let Some([_, disp, tag, _, term]) = link {
        let at = |w: &str| rule["requires"].as_array().unwrap().iter().position(|q| q["cond"][0] == w && n(&q["cond"][1]) as usize == tgt).map(|i| i + 1).ok_or(format!("template missing: target not checked `{w}`"));
        let (wr, own, nacc) = (at("writable")?, at("ours")?, acc.len());
        w!("theorem {op}_safe : {hn}.toUpdateEv.Safe := by\n  intro x slot fs ev e\n  obtain ⟨⟨{rules}⟩, rfl, _⟩ := ({op}_iff (s := ⟨(x.acct {tgt}).data, slot⟩) rfl fs ev).mp e");
        w!("  have hsz : {bytes} ≤ (x.acct {tgt}).data.size := u64_le_ofNat_le q{min}\n  refine ⟨q{wr}, q{own}, fun f hf => ?_⟩\n  simp only [{op}_writes, List.mem_cons, List.not_mem_nil, or_false] at hf");
        w!("  rcases hf with {} <;> exact Nat.le_trans (Nat.le_of_ble_eq_true rfl) hsz\n", vec!["rfl"; ws.len()].join(" | "));
        w!("/-- The program's dispatch runs this handler. -/\ntheorem {op}_link {{c : Chain}} {{ms : List TxAccMeta}} {{sg : List Pubkey}} {{ix : ByteArray}} {{pid : Pubkey}}\n    (S : ConstructiveChainAuto.LocalTxSetup c ms sg ix pid) (hl : {nacc} ≤ ms.length) (hi : 0 < ix.size) (ho : byteArrayRead ix 0 = {tag}) :");
        w!("    ({hn}.model (Query.inputs c ms sg ix pid (VerifiedHandler.prefixIndex {nacc} hl)) c.slot).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c\n      (Contract.succeeded ({disp} ACC_MEM_LO (serializeTx c ms sg ix pid))) (executeChainTxn c pid {disp} ms sg ix).accts :=\n  {term}\n");
        w!("/-- A transaction either passes every check, and then exactly the written words land, or it changes nothing. -/\ntheorem {op}_tx {{c : Chain}} {{ms : List TxAccMeta}} {{sg : List Pubkey}} {{ix : ByteArray}} {{pid : Pubkey}}\n    (S : ConstructiveChainAuto.LocalTxSetup c ms sg ix pid) (hl : {nacc} ≤ ms.length) (hi : 0 < ix.size) (ho : byteArrayRead ix 0 = {tag}) :");
        w!("    let x := Query.inputs c ms sg ix pid (VerifiedHandler.prefixIndex {nacc} hl)\n    let s : World := ⟨(c.acctOrEmpty ms[{tgt}].key).data, c.slot⟩\n    let ok := Contract.succeeded ({disp} ACC_MEM_LO (serializeTx c ms sg ix pid))\n    let after := (executeChainTxn c pid {disp} ms sg ix).accts");
        w!("    (ok = true ∧ {op}_checks x s ∧ ∀ k, after k = landed c ms ms[{tgt}].key ({op}_writes s) k) ∨\n    (ok = false ∧ ¬ {op}_checks x s ∧ after = c.accts) := by\n  intro x s ok after");
        w!("  rcases outcome {op}_safe ({op}_link S hl hi ho) with ⟨h, fs, ev, e, r⟩ | ⟨h, e, r⟩\n  · obtain ⟨q, rfl, _⟩ := ({op}_iff (s := s) rfl fs ev).mp e\n    exact .inl ⟨h, q, r⟩\n  · exact .inr ⟨h, fun q => e _ _ (({op}_iff (s := s) rfl _ _).mpr ⟨q, rfl, rfl⟩), r⟩\n");
        w!("/-! ## PROMISES -/\n");
        thms.clear();
        for [_, foo, _] in &foos {
            let t = foo.rsplit('.').next().unwrap();
            let t = t[..1].to_lowercase() + &t[1..];
            let go = format!("promise [{op}_checks, {op}_writes, {views}] {op}_tx {bytes}");
            w!("theorem {t} : {foo} := by\n  unfold {foo}\n  first\n    | (refine ⟨fun c pid ms sg ix hl _ S hi ho => {op}_link S hl hi ho, ?_⟩\n       {go})\n    | {go}\n");
            thms.push(t);
        }
    } else if !foos.is_empty() { return Err(format!("a `lean {op}` promise needs a `link {op}` line")); }
    for s in &skipped { w!("-- NOT PROVED by ripsolve, so not stated here: {s}") }
    for t in &thms { w!("#print axioms {t}") }
    w!("end Ripsolve.{}", cap(&d.name));
    Ok(o)
}
fn cap(s: &str) -> String { s[..1].to_uppercase() + &s[1..] }

pub fn command(root: &str, a: &[String]) -> Res<String> {
    let (f, op) = (a.get(2).ok_or("which rule file?")?, a.get(3).ok_or("which op?")?);
    let rule: Value = serde_json::from_str(&std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?).map_err(|e| format!("{f}: {e}"))?;
    let (lp_src, spec) = db::DB::read(root, &a[0])?;
    match a[1].as_str() {
        "import" => {
            let m = a.get(4).ok_or("which Lean module?")?;
            let base: String = lp_src.lines().filter(|l| !l.starts_with(&format!("handler {op} "))).map(|l| format!("{l}\n")).collect();
            let new = replace(&base, op, &format!("handler {op} = {} in {m}\n{}", rule["handler"].as_str().unwrap(), op_text(&rule, op)?));
            Program::parse(&new, &spec)?;
            std::fs::write(format!("{root}/programs/{}.lp", a[0]), new).map_err(|e| e.to_string())?;
            Ok(format!("programs/{}.lp: op {op} now comes from {f}", a[0]))
        }
        "diff" => diff(root, &lp_src, &spec, &rule, op),
        _ => generate(&mut db::DB::open(root, &a[0], false)?, &rule, op),
    }
}
