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
        o => return Err(format!("the rule language has no {o}: {e}")),
    })
}
fn accounts(r: &Value) -> Vec<String> { r["accounts"].as_array().unwrap().iter().map(|a| short(&a["spec"])).collect() }

fn op_text(r: &Value, op: &str) -> Res<String> {
    let acc = accounts(r);
    let mut body = String::new();
    for q in r["requires"].as_array().unwrap() { body += &format!("    require({}, '{}')\n", lp(&q["cond"], &acc)?, q["err"].to_string().trim_matches('"')) }
    // every value is read before the first write
    let w = r["writes"].as_array().unwrap();
    for (i, x) in w.iter().enumerate() { body += &format!("    new{i} = {}\n", lp(&x["value"], &acc)?) }
    for (i, x) in w.iter().enumerate() {
        if n(&x["off"]) % 8 != 0 { return Err(format!("write at offset {} is not a whole word", x["off"])); }
        body += &format!("    {}.w{} = new{i}\n", acc[n(&r["target"]) as usize], n(&x["off"]))
    }
    let mut args = vec![];
    for t in body.split(|c: char| !c.is_alphanumeric()) {
        let ty = if t.starts_with("writable") || t.starts_with("signer") { "bool" } else if t == "ixLen" || t.starts_with("arg") { "u64" } else { continue };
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

/// One op without lets: requirements and final values over the state before and the arguments.
fn inline(f: &Flat) -> (Vec<Id>, HashMap<String, Id>) {
    let (mut m, mut req) = (HashMap::new(), vec![]);
    let sub = |e: Id, m: &HashMap<Id, Id>| rewrite(e, &mut m.clone(), &mut |_, _| None);
    for i in &f.items { match i { Item::Let(s, e) => { let v = sub(*e, &m); m.insert(var(*s), v); } Item::Req(e, _, _) | Item::Ob(e, _, _) => req.push(sub(*e, &m)) } }
    (req, f.cur.iter().map(|(k, e)| (k.clone(), sub(*e, &m))).collect())
}

fn diff(root: &str, lp_src: &str, spec: &str, rule: &Value, op: &str) -> Res<String> {
    let a = Program::parse(lp_src, spec)?;
    let b = Program::parse(&replace(lp_src, op, &op_text(rule, op)?), spec)?;
    let at = |p: &Program| p.ops.iter().position(|x| x.0 == op).ok_or(format!("no op {op}"));
    let (fa, fb) = (&a.flats[at(&a)?], &b.flats[at(&b)?]);
    let ((ra, pa), (rb, pb)) = (inline(fa), inline(fb));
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

const TRUST: &str = "WHAT YOU TRUST when you rely on this file (everything else is checked by Lean):
  1. Lean's kernel, and the axioms printed at the end of this file.
  2. lean-svm's model of the runtime: `Query.Inputs`, `eval` and `Contract.apply` say what a transaction does.
  3. The text of the promises below, and the definitions they use (World, Call, Tick, Reach, Step, Init).
  4. The environment assumptions: the tracked account's data changes only through the handlers listed in `Step`, and the
     clock never goes backwards. Init is an assumption about how the market starts.
  5. The step from this Lean definition to the deployed bytes. NOT covered here: the theorems are about the Lean
     handler, not about `dispatch` or the ELF.
Not trusted: ripsolve, z3, the rule dump, the generator of this file.";

fn generate(d: &mut db::DB, rule: &Value, op: &str) -> Res<String> {
    let nodes = d.nodes()?;
    let p = d.p.clone();
    let (_, h, module) = p.handlers.iter().find(|x| x.0 == op).ok_or(format!("no handler line for {op}"))?;
    if h != rule["handler"].as_str().unwrap_or("") { return Err("the rule file is about another handler".into()); }
    let acc = accounts(rule);
    if acc.len() != 1 { return Err("template missing: more than one account".into()); }
    let l = L { p: &p, lay: acc[0].clone() };
    let size = p.layouts.iter().find(|x| x.0 == acc[0]).ok_or("no layout")?.1.len() as u64;
    let _ = size;
    let bytes = p.fields.iter().filter(|f| f.0.starts_with(&format!("{}.w", l.lay))).count() as u64 * 8;
    let oi = p.ops.iter().position(|x| x.0 == op).unwrap();
    // the other ops must be the clock
    let mut tick = false;
    for (i, f) in p.flats.iter().enumerate() {
        if i == oi { continue; }
        let (r, post) = inline(f);
        let a = f.args.first().map(|x| var(x.0)).unwrap_or(0);
        let ch: Vec<&String> = p.fields.iter().map(|x| &x.0).filter(|n| !n.starts_with("h.") && post[*n] != ir::v(n)).collect();
        if r != [mk(Op::Le, &[ir::v("clock.slot"), a])] || ch != ["clock.slot"] || post["clock.slot"] != a { return Err(format!("template missing: op {} next to {op}", f.name)); }
        tick = true;
    }
    let (_, post) = inline(&p.flats[oi]);
    let mut o = String::new();
    macro_rules! w { ($($t:tt)*) => { { o += &format!($($t)*); o.push('\n'); } } }
    w!("import Ripsolve\nimport {module}\n\n/-!\nGENERATED by ripsolve from `{h}` and {}.spec. Do not edit.\n\n{TRUST}\n-/", d.name);
    w!("namespace Ripsolve.{}\nopen LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent", cap(&d.name));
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
    // ---- the rule
    let (mut stated, mut from) = (vec![], vec![]);
    let (mut rd, mut co) = (0, 0);
    let mut left_out = vec![];
    for q in rule["requires"].as_array().unwrap() {
        let c = &q["cond"];
        let t = p.expr(&lp(c, &acc)?)?;
        let has_arg = names(t).iter().any(|s| { let s = name(*s); !s.contains('.') || s.ends_with(".ours") });
        let src = match q["from"].as_str().unwrap() { "read" => { rd += 1; format!("r{rd}") } "compute" => { co += 1; format!("c{co}") } "spec" if c[0] == "<=" => "hm".into(), "spec" if c[1][0] == "tag" => "hg".into(), _ => String::new() };
        if has_arg { left_out.push(lp(c, &acc)?); continue; }
        let narrow = |k: &Value| k[0] == "byte" || k[0] == "tag";
        if src.is_empty() { return Err(format!("template missing: requirement {c}")); }
        let pf = if c[0] == "==" && narrow(&c[1]) && c[2][0] == "num" {
            let (off, by) = (n(&c[1][2]), c[1][0] == "byte");
            if by { format!("(byte_word s.data {} {} (by decide)).symm.trans (congrArg UInt8.toUInt64 {src})", off / 8 * 8, off % 8) }
            else if off % 8 == 0 { format!("tag_eq (tag_word s.data {off}) (congrArg UInt32.toUInt64 {src})") } else { return Err(format!("template missing: tag at offset {off}")); }
        } else if c.to_string().contains("\"byte\"") || c.to_string().contains("\"tag\"") { return Err(format!("template missing: narrow read in {c}")); } else { src };
        stated.push(l.e(t, "s", "s")?);
        from.push(pf);
    }
    let ws: Vec<(u64, String)> = rule["writes"].as_array().unwrap().iter().map(|x| Ok((n(&x["off"]), l.e(p.expr(&lp(&x["value"], &acc)?)?, "s", "s")?))).collect::<Res<_>>()?;
    let list = format!("[{}]", ws.iter().map(|(o, e)| format!("(({o} : UInt64), {e})")).collect::<Vec<_>>().join(", "));
    let k = stated.len();
    w!("\n/-- What a successful `{hn}` did, read off the handler itself. Also required, and not used below:\n    {} -/", left_out.join("; "));
    w!("theorem {op}_rule {{s t : World}} (h : Call {hn} s t) :\n    {} ∧\n    {bytes} ≤ s.data.size ∧ t.slot = s.slot ∧ t.data = put s.data {list} := by", stated.iter().map(|x| format!("({x})")).collect::<Vec<_>>().join(" ∧\n    "));
    w!("  obtain ⟨x, hd, hi, hsat, a, hr, b, hc, ht, hs⟩ := h.spec\n  replace hsat := hsat (0, {}) (by simp [{hn}])", rule["accounts"][0]["spec"].as_str().unwrap().rsplit('.').next().unwrap());
    w!("  simp only [{hn}] at hd hr hc ht hsat\n  svm_query_ok [Scalar.eval_ok_require] at hr hc\n  have hm := hsat.minSize (by decide)\n{}  rw [hd] at *", if from.iter().any(|x| x.contains("hg")) { "  have hg := hsat.tag _ _ rfl\n" } else { "" });
    let pat = |c: &str, n: usize| (1..=n).map(|i| format!("{c}{i}, ")).collect::<String>();
    w!("  obtain ⟨{}rfl⟩ := hr\n  obtain ⟨{}rfl⟩ := hc", pat("r", rd), pat("c", co));
    w!("  exact ⟨{}, u64_le_ofNat_le hm, hs, ht⟩", from.join(",\n    "));
    w!("\ntheorem {op}_word {{s t : World}} (h : Call {hn} s t) (p : Nat) (h8 : p % 8 = 0) (hp : p + 8 ≤ {bytes}) :\n    t.word p = look p {list} (s.word p) := by");
    w!("  obtain ⟨{}hsz, _, ht⟩ := {op}_rule h\n  rw [World.word, ht]\n  refine word_put ⟨h8, by omega⟩ _ ?_\n  intro f hf\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf\n  rcases hf with {} <;> exact ⟨rfl, Nat.le_trans (Nat.le_of_ble_eq_true rfl) hsz⟩\n", "_, ".repeat(k), vec!["rfl"; ws.len()].join(" | "));
    let rules = (1..=k).map(|i| format!("q{i}, ")).collect::<String>();
    let word_facts = |e: &[Id]| { let mut v: Vec<u64> = e.iter().flat_map(|e| l.words(*e)).collect(); v.sort(); v.dedup(); v.iter().map(|o| format!("  have w{o} := {op}_word h {o} (by decide) (by decide)\n")).collect::<String>() + &if v.is_empty() { String::new() } else { format!("  simp only [look, UInt64.reduceToNat, Nat.reduceEqDiff, ite_true, ite_false] at {}\n", v.iter().map(|o| format!("w{o}")).collect::<Vec<_>>().join(" ")) } };
    let _ = post;
    let ok = |n: &str| nodes.iter().any(|x| x.name == n && x.st == db::St::Proved);
    let (mut thms, mut skipped) = (vec![format!("{op}_rule")], vec![]);
    // ---- promises about the op
    for (po, pn, e, txt) in &p.promises {
        if po != op { continue; }
        if !ok(&format!("{po}.{pn}")) { skipped.push(format!("{po} {pn}")); continue; }
        w!("/-- promise {po} {pn}: {} -/", txt.trim());
        w!("theorem {po}_{pn} {{s t : World}} (h : Call {hn} s t) :\n    {} := by", l.e(*e, "t", "s")?);
        o += &word_facts(&[*e]);
        w!("  obtain ⟨{rules}_, hs, _⟩ := {op}_rule h\n  simp only [{views}] at *\n  refine_ands <;> rip\n");
        thms.push(format!("{po}_{pn}"));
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
        w!("  · {}    obtain ⟨{rules}_, hs, _⟩ := {op}_rule h\n    clear h\n    {un}\n    refine_ands <;> rip", wf.trim_start().trim_end_matches(' ').to_string());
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
