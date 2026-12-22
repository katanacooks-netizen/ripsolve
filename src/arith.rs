//! `ripsolve prove TARGET.lean OUT.lean`: replace every `by ripsolve` in TARGET by a proof script.
//! Lean flattens the statement into named one-operation steps (lean/Flat.lean) and prints them. Here they are run on samples, and z3 finds
//! for every conjunct the few facts it follows from. A nonlinear step is opaque to z3 except through facts that have a Lean lemma, so what
//! z3 accepts, Lean can replay. If a conjunct is false, the inputs that break it are printed and no proof is written.
use crate::parse::Res;
use crate::smt::{Ans, Solver, Z3};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};

type V = Value;
const TOP: u128 = u64::MAX as u128;
fn op(e: &V) -> &str { e[0].as_str().unwrap_or("") }
fn lit(e: &V) -> Option<u128> { if op(e) == "num" { e[1].as_str()?.parse().ok() } else { None } }
fn atom(e: &V) -> Option<&str> { if ["u64", "u8", "var", "bool"].contains(&op(e)) { e[1].as_str() } else { None } }
fn opaque(e: &V) -> bool { op(e) == "*" && lit(&e[1]).is_none() && lit(&e[2]).is_none() || (op(e) == "/" || op(e) == "%") && lit(&e[2]).is_none() }
fn conj(e: &V) -> Vec<V> { if op(e) == "and" { let mut a = conj(&e[1]); a.extend(conj(&e[2])); a } else { vec![e.clone()] } }
fn walk<'a>(e: &'a V, f: &mut dyn FnMut(&'a V)) { f(e); if let Some(a) = e.as_array() { for x in a.iter().skip(1) { if x.is_array() { walk(x, f) } } } }

fn smt(e: &V) -> String {
    if let Some(a) = atom(e) { return format!("|{a}|"); }
    let b = |o: &str| format!("({o} {} {})", smt(&e[1]), smt(&e[2]));
    match op(e) {
        "num" => e[1].as_str().unwrap().into(), "true" => "true".into(), "false" => "false".into(), "not" => format!("(not {})", smt(&e[1])),
        "+" => b("+"), "*" => b("*"), "/" => b("div"), "%" => b("mod"), "<=" => b("<="), "<" => b("<"), "=" | "iff" => b("="), "and" => b("and"), "or" => b("or"), "=>" => b("=>"),
        "-" => { let (x, y) = (smt(&e[1]), smt(&e[2])); format!("(ite (<= {y} {x}) (- {x} {y}) 0)") }
        "min" => { let (x, y) = (smt(&e[1]), smt(&e[2])); format!("(ite (<= {x} {y}) {x} {y})") }
        "max" => { let (x, y) = (smt(&e[1]), smt(&e[2])); format!("(ite (<= {x} {y}) {y} {x})") }
        o => panic!("no meaning for {o}"),
    }
}
fn lean(e: &V) -> String {
    let b = |o: &str| format!("({} {o} {})", lean(&e[1]), lean(&e[2]));
    match op(e) {
        "num" => e[1].as_str().unwrap().into(), "u64" | "u8" => format!("{}.toNat", e[1].as_str().unwrap()), "var" | "bool" => e[1].as_str().unwrap().into(),
        "true" => "True".into(), "false" => "False".into(), "not" => format!("¬{}", lean(&e[1])), "min" | "max" => format!("({} {} {})", op(e), lean(&e[1]), lean(&e[2])),
        "<=" => b("≤"), "and" => b("∧"), "or" => b("∨"), "=>" => b("→"), "iff" => b("↔"), o => b(o),
    }
}

// ------------------------------------------------------------------ running it
type Env = HashMap<String, u128>;
fn val(e: &V, m: &Env) -> Option<u128> {
    if let Some(a) = atom(e) { return m.get(a).copied(); }
    if let Some(n) = lit(e) { return Some(n); }
    let k = |i: usize| val(&e[i], m);
    Some(match op(e) {
        "true" => 1, "false" => 0, "not" => 1 - k(1)?,
        "and" => match (k(1), k(2)) { (Some(0), _) | (_, Some(0)) => 0, (a, b) => { a?; b? } },
        "or" => match (k(1), k(2)) { (Some(1), _) | (_, Some(1)) => 1, (a, b) => { a?; b? } },
        "=>" => match (k(1), k(2)) { (Some(0), _) | (_, Some(1)) => 1, (a, b) => { a?; b? } },
        o => { let (a, b) = (k(1)?, k(2)?); match o {
            "+" => a.checked_add(b)?, "-" => a.saturating_sub(b), "*" => a.checked_mul(b)?, "/" => a.checked_div(b).unwrap_or(0), "%" => if b == 0 { a } else { a % b },
            "min" => a.min(b), "max" => a.max(b), "<=" => (a <= b) as u128, "<" => (a < b) as u128, "=" | "iff" => (a == b) as u128, _ => return None } }
    })
}
fn show(e: &V, names: &HashMap<String, String>) -> String {
    let mut t = lean(e);
    let mut k: Vec<_> = names.iter().collect();
    k.sort_by_key(|x| std::cmp::Reverse(x.0.len()));
    for (v, n) in k { t = t.replace(&format!("{v}.toNat"), n) }
    t.replace(".toNat", "")
}
/// The values a defining fact offers for `x`: the other side of every equation with `x`.
fn offers<'a>(f: &'a V, x: &str) -> Vec<&'a V> {
    let mut out = vec![];
    walk(f, &mut |e| if op(e) == "=" || op(e) == "iff" { for (a, b) in [(1, 2), (2, 1)] { if atom(&e[a]) == Some(x) && !(op(e) == "iff" && ["true", "false"].contains(&op(&e[b]))) { out.push(&e[b]) } } });
    out
}

fn vars_of(smt: &str) -> BTreeSet<String> { smt.split('|').skip(1).step_by(2).map(String::from).collect() }
struct Fact { name: String, smt: String, have: Option<String>, stmt: String }
struct Step { name: String, op: String, a: V, b: V }
pub struct Goal { facts: Vec<(String, V)>, left: Vec<V>, right: Vec<V>, iff: bool, vars: BTreeMap<String, String>, order: Vec<(String, usize)>, inputs: Vec<String>, names: HashMap<String, String>, lits: BTreeSet<u128> }
impl Goal {
    fn read(j: &V) -> Res<Goal> {
        let facts: Vec<(String, V)> = j["facts"].as_array().ok_or("no facts")?.iter().map(|f| (f[0].as_str().unwrap().into(), f[1].clone())).collect();
        let g = &j["goal"];
        let iff = op(g) == "iff";
        let (left, right) = if iff { (conj(&g[1]), conj(&g[2])) } else { (vec![], conj(g)) };
        let (mut vars, mut lits) = (BTreeMap::new(), BTreeSet::new());
        for e in facts.iter().map(|f| &f.1).chain(&left).chain(&right) { walk(e, &mut |e| { if let Some(a) = atom(e) { vars.insert(a.to_string(), op(e).to_string()); } if let Some(n) = lit(e) { lits.insert(n); } }) }
        // defined names, in the order they can be computed
        let def: HashMap<&str, usize> = facts.iter().enumerate().filter_map(|(i, f)| f.0.strip_prefix('d').filter(|x| vars.contains_key(*x)).map(|x| (x, i))).collect();
        let inputs = vars.keys().filter(|v| !def.contains_key(v.as_str())).cloned().collect();
        fn visit(x: &str, def: &HashMap<&str, usize>, facts: &[(String, V)], done: &mut BTreeSet<String>, out: &mut Vec<(String, usize)>) {
            let Some(&i) = def.get(x) else { return };
            if !done.insert(x.into()) { return; }
            let mut below = vec![];
            walk(&facts[i].1, &mut |e| if let Some(a) = atom(e) { if a != x { below.push(a.to_string()) } });
            for b in below { visit(&b, def, facts, done, out) }
            out.push((x.into(), i));
        }
        let (mut done, mut order) = (BTreeSet::new(), vec![]);
        for x in def.keys().copied().collect::<BTreeSet<_>>() { visit(x, &def, &facts, &mut done, &mut order) }
        Ok(Goal { facts, left, right, iff, vars, order, inputs, names: HashMap::new(), lits })
    }
    fn run(&self, m: &mut Env) -> Option<()> {
        for (x, i) in &self.order {
            let f = &self.facts[*i].1;
            let mut c: Vec<u128> = if self.vars[x] == "bool" { vec![0, 1] } else { offers(f, x).into_iter().filter_map(|e| val(e, m)).collect() };
            c.dedup();
            let ok = c.into_iter().find(|v| { m.insert(x.clone(), *v); val(f, m) == Some(1) });
            if ok.is_none() { return None; }
        }
        self.facts.iter().all(|f| val(&f.1, m) == Some(1)).then_some(())
    }
    fn top(&self, x: &str) -> u128 { match self.vars[x].as_str() { "bool" => 1, "u8" => 255, _ => TOP } }
    fn samples(&self, n: usize) -> Vec<Env> {
        let mut s = 0x9e3779b97f4a7c15u64;
        let mut rnd = move || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
        let lits: Vec<u128> = self.lits.iter().copied().collect();
        (0..n * 4).filter_map(|_| {
            let mut m = Env::new();
            let wide = rnd() % 3;
            for x in &self.inputs {
                let old: Vec<u128> = m.values().copied().collect();
                let v = match rnd() % 8 {
                    0 => 0, 1 => rnd() as u128 % 3, 2 if !old.is_empty() => old[rnd() as usize % old.len()],
                    3 if !old.is_empty() => (old[rnd() as usize % old.len()] + rnd() as u128 % 3).saturating_sub(1),
                    4 if !lits.is_empty() => (lits[rnd() as usize % lits.len()] + rnd() as u128 % 3).saturating_sub(1),
                    _ => (rnd() >> (rnd() % 64).max(wide * 24)) as u128 };
                m.insert(x.clone(), v.min(self.top(x)));
            }
            self.run(&mut m).map(|_| m)
        }).take(n).collect()
    }
    /// Samples that satisfy `hyps`: start from the random ones, change an input or two, keep what satisfies no fewer. An input that a failing
    /// equation determines is set to the value the equation asks for.
    fn guided(&self, runs: &[Env], hyps: &[V], tries: usize) -> Vec<Env> {
        let score = |m: &Env| hyps.iter().filter(|h| val(h, m) == Some(1)).count();
        let mut pool: Vec<(usize, Env)> = runs.iter().map(|m| (score(m), m.clone())).collect();
        pool.sort_by_key(|x| std::cmp::Reverse(x.0));
        pool.truncate(48);
        let lits: Vec<u128> = self.lits.iter().copied().collect();
        let (mut s, mut good) = (0x2545f4914f6cdd1du64, vec![]);
        let mut rnd = move || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
        if pool.is_empty() { return good; }
        for _ in 0..tries {
            let i = rnd() as usize % pool.len();
            let mut m = pool[i].1.clone();
            for _ in 0..1 + rnd() % 2 {
                let x = &self.inputs[rnd() as usize % self.inputs.len()];
                let old = m[x];
                let other = m[&self.inputs[rnd() as usize % self.inputs.len()]];
                let v = match rnd() % 7 { 0 => 0, 1 => rnd() as u128 % 3, 2 => other, 3 => (old + rnd() as u128 % 5).saturating_sub(2), 4 if !lits.is_empty() => lits[rnd() as usize % lits.len()],
                    5 => old / 2, _ => (rnd() >> (rnd() % 64)) as u128 };
                m.insert(x.clone(), v.min(self.top(x)));
            }
            if self.run(&mut m).is_none() { continue; }
            for h in hyps { if val(h, &m) != Some(1) { for x in &self.inputs { if let Some(v) = offers(h, x).iter().find_map(|e| val(e, &m)) { if v <= self.top(x) { m.insert(x.clone(), v); } } } } }
            if self.run(&mut m).is_none() { continue; }
            let k = score(&m);
            if k == hyps.len() { good.push(m.clone()) }
            if k >= pool[i].0 { pool[i] = (k, m) } else if rnd() % 64 == 0 { let j = (0..pool.len()).max_by_key(|j| pool[*j].0).unwrap(); pool[i] = pool[j].clone() }
        }
        good
    }
    fn say(&self, m: &Env) -> String { self.inputs.iter().map(|x| format!("{} = {}", self.names.get(x).unwrap_or(x), m[x])).collect::<Vec<_>>().join(", ") }
}

// ------------------------------------------------------------------ the prover
struct Prover<'a> { path: String, runs: &'a [Env], vars: Vec<BTreeSet<String>>, hyp: HashMap<String, BTreeSet<String>>, log: Vec<(String, f64, usize)>, g: &'a Goal, z: Z3, facts: Vec<Fact>, steps: Vec<Step>, n: usize, dead: BTreeSet<usize>, used: BTreeSet<usize> }
impl<'a> Prover<'a> {
    fn new(g: &'a Goal, path: &str, runs: &'a [Env]) -> Prover<'a> {
        let mut z = Z3::new(path, 20000);
        for (v, k) in &g.vars { z.say(&if k == "bool" { format!("(declare-const |{v}| Bool)") } else { format!("(declare-const |{v}| Int)(assert (<= 0 |{v}|))") }) }
        let mut p = Prover { path: path.into(), runs, vars: vec![], hyp: HashMap::new(), log: vec![], g, z, facts: vec![], steps: vec![], n: 0, dead: BTreeSet::new(), used: BTreeSet::new() };
        for (n, f) in &g.facts {
            if op(f) == "=" && opaque(&f[1]) { p.steps.push(Step { name: n[1..].into(), op: op(&f[1]).into(), a: f[1][1].clone(), b: f[1][2].clone() }) }
            else { p.add(n.clone(), smt(f), None, lean(f)) }
        }
        for (v, k) in &g.vars {
            if k == "u64" { p.add(format!("b_{v}"), format!("(<= |{v}| {TOP})"), Some(format!("{v}.toNat_lt")), String::new()) }
            if k == "u8" { p.add(format!("b_{v}"), format!("(<= |{v}| 255)"), Some(format!("{v}.toNat_lt")), String::new()) }
        }
        p.step_facts();
        p.mark("facts and bounds");
        p
    }
    /// The same facts in a solver of its own.
    fn twin(&self) -> Prover<'a> {
        let mut z = Z3::new(&self.path, 20000);
        for (v, k) in &self.g.vars { z.say(&if k == "bool" { format!("(declare-const |{v}| Bool)") } else { format!("(declare-const |{v}| Int)(assert (<= 0 |{v}|))") }) }
        let mut p = Prover { path: self.path.clone(), runs: self.runs, vars: vec![], hyp: HashMap::new(), log: vec![], g: self.g, z, facts: vec![], steps: vec![], n: 0, dead: self.dead.clone(), used: BTreeSet::new() };
        for f in &self.facts { p.add(f.name.clone(), f.smt.clone(), f.have.clone(), f.stmt.clone()) }
        for s in &self.steps { p.steps.push(Step { name: s.name.clone(), op: s.op.clone(), a: s.a.clone(), b: s.b.clone() }) }
        p
    }
    fn mark(&mut self, what: &str) { let (t, n) = self.log.iter().fold((0., 0), |a, x| (a.0 + x.1, a.1 + x.2)); let (ms, k) = (self.z.ms - t, self.z.n - n); self.log.push((what.into(), ms, k)) }
    fn add(&mut self, name: String, smt: String, have: Option<String>, stmt: String) {
        self.z.say(&format!("(declare-const f{} Bool)(assert (=> f{} {smt}))", self.facts.len(), self.facts.len()));
        self.vars.push(vars_of(&smt));
        self.facts.push(Fact { name, smt, have, stmt });
    }
    /// What is known about a nonlinear step. Every line has its lemma in lean/Flat.lean.
    fn step_facts(&mut self) {
        let st = std::mem::take(&mut self.steps);
        for (i, s) in st.iter().enumerate() {
            let (n, a, b) = (&s.name, smt(&s.a), smt(&s.b));
            if s.op == "*" {
                self.add(format!("z_{n}"), format!("(=> (or (= {a} 0) (= {b} 0)) (= |{n}| 0))"), Some(format!("Ripsolve.Flat.mul_zero_or d{n}")), String::new());
                if let (Some(x), Some(y)) = (self.upper(&s.a), self.upper(&s.b)) {
                    if let Some(xy) = x.checked_mul(y) {
                        self.add(format!("m_{n}"), format!("(=> (and (<= {a} {x}) (<= {b} {y})) (<= |{n}| {xy}))"), Some(format!("Ripsolve.Flat.mul_le {x} {y} d{n}")),
                            format!("{} ≤ {x} ∧ {} ≤ {y} → {n} ≤ {xy}", lean(&s.a), lean(&s.b)));
                    }
                }
            }
            // a rounded-down share a * b / d
            if let (Some(m), "/") = (st.iter().find(|t| t.op == "*" && atom(&s.a) == Some(&t.name)), s.op.as_str()) {
                let (x, y, w) = (smt(&m.a), smt(&m.b), format!("d{} d{n}", m.name));
                for (k, l, f) in [("s", "share_le", format!("(=> (<= {y} {b}) (<= |{n}| {x}))")), ("t", "share_le'", format!("(=> (<= {x} {b}) (<= |{n}| {y}))")),
                    ("u", "share_all", format!("(=> (and (= {y} {b}) (not (= {b} 0))) (= |{n}| {x}))")), ("v", "share_all'", format!("(=> (and (= {x} {b}) (not (= {b} 0))) (= |{n}| {y}))")),
                    ("w", "share_loss", format!("(=> (and (<= {x} {b}) (<= {y} {b})) (<= (+ {x} {y}) (+ {b} |{n}|)))"))] {
                    self.add(format!("{k}_{n}"), f, Some(format!("Ripsolve.Flat.{l} {w}")), String::new());
                }
            }
            if s.op == "/" {
                self.add(format!("z_{n}"), format!("(=> (= {b} 0) (= |{n}| 0))"), Some(format!("Ripsolve.Flat.div_zero_of d{n}")), String::new());
                self.add(format!("m_{n}"), format!("(<= |{n}| {a})"), Some(format!("Ripsolve.Flat.div_le d{n}")), String::new());
            }
            for t in st[..i].iter().filter(|t| t.op == s.op) {
                let (c, d) = (smt(&t.a), smt(&t.b));
                self.add(format!("a_{n}_{}", t.name), format!("(=> (and (= {a} {c}) (= {b} {d})) (= |{n}| |{}|))", t.name), Some(format!("Ripsolve.Flat.same2 (· {} ·) d{n} d{}", s.op, t.name)), String::new());
                if s.op == "*" { self.add(format!("c_{n}_{}", t.name), format!("(=> (and (= {a} {d}) (= {b} {c})) (= |{n}| |{}|))", t.name), Some(format!("Ripsolve.Flat.same2' d{n} d{}", t.name)), String::new()) }
            }
        }
        self.steps = st;
    }
    /// A constant that a linear term never exceeds; for a name, the least constant of the problem that works.
    fn upper(&mut self, e: &V) -> Option<u128> {
        if let Some(n) = lit(e) { return Some(n); }
        match op(e) {
            "+" => return self.upper(&e[1])?.checked_add(self.upper(&e[2])?), "*" => return self.upper(&e[1])?.checked_mul(self.upper(&e[2])?), "-" => return self.upper(&e[1]),
            _ => {}
        }
        let c: BTreeSet<u128> = self.g.lits.iter().flat_map(|n| [n.saturating_sub(1), *n]).chain([TOP]).collect();
        let t = smt(e);
        let seen = self.runs.iter().filter_map(|m| val(e, m)).max().unwrap_or(0);
        c.into_iter().filter(|c| *c > 1 && *c >= seen).find(|c| self.core(&[], &format!("(<= {t} {c})")).is_some())
    }
    fn check(&mut self, facts: &[usize], extra: &[String]) -> Ans { let l: Vec<String> = facts.iter().map(|f| format!("f{f}")).chain(extra.iter().cloned()).collect(); self.z.check(&l) }
    fn literal(&mut self, t: &str) -> String { self.n += 1; let l = format!("g{}", self.n); self.z.say(&format!("(declare-const {l} Bool)(assert (=> {l} {t}))")); self.hyp.insert(l.clone(), vars_of(t)); l }
    /// The facts (and the assumptions, counted from 0) that prove `goal`, with none to spare; None if they do not.
    fn core(&mut self, hyps: &[String], goal: &str) -> Option<(Vec<usize>, Vec<usize>)> {
        let g = self.literal(&format!("(not {goal})"));
        let all: Vec<usize> = (0..self.facts.len()).collect();
        let mut ex = hyps.to_vec();
        ex.push(g.clone());
        // the nearest facts first: definitions of the names in the goal, then of the names in those
        let mut near: Vec<usize> = vec![];
        let mut ok = false;
        let mut v = vars_of(goal);
        for _ in 0..6 {
            for h in hyps { let w = &self.hyp[h]; if w.iter().any(|x| v.contains(x) && !x.starts_with('v')) { v.extend(w.iter().cloned()) } }
            let f: Vec<usize> = all.iter().copied().filter(|i| { let f = &self.facts[*i]; let n = f.name.as_str(); let own = |x: &str| v.contains(x);
                if let Some(x) = n.strip_prefix('d') { own(x) } else { n.split('_').skip(1).all(own) } }).collect();
            if f.len() > near.len() { near = f; if self.check(&near, &ex) == Ans::Unsat { ok = true; break; } }
            for i in &near { v.extend(self.vars[*i].iter().cloned()) }
        }
        // then without the definitions of names already known to equal another one
        let live: Vec<usize> = all.iter().copied().filter(|i| !self.dead.contains(i)).collect();
        if !ok && (self.dead.is_empty() || self.check(&live, &ex) != Ans::Unsat) && self.check(&all, &ex) != Ans::Unsat { return None; }
        let keep = |c: Vec<String>| -> Vec<String> { c.into_iter().filter(|x| *x != g).collect() };
        let mut c = keep(self.z.core());
        // drop what is not needed: definitions first, found equalities and assumptions last
        c.sort_by_key(|x| (hyps.contains(x), x.strip_prefix('f').and_then(|i| i.parse::<usize>().ok()).is_some_and(|i| self.facts[i].name.starts_with("l_"))));
        let mut i = 0;
        while i < c.len() {
            let mut d = c.clone();
            d.remove(i);
            d.push(g.clone());
            if self.z.check(&d) == Ans::Unsat { let k = keep(self.z.core()); c.retain(|x| k.contains(x)); } else { i += 1 }
        }
        let fs: Vec<usize> = c.iter().filter_map(|x| x.strip_prefix('f')?.parse().ok()).collect();
        Some((fs, c.iter().filter_map(|x| hyps.iter().position(|h| h == x)).collect()))
    }
    fn names(&mut self, c: &(Vec<usize>, Vec<usize>), h: &str) -> String {
        self.used.extend(&c.0);
        c.0.iter().map(|i| self.facts[*i].name.clone()).chain(c.1.iter().map(|i| format!("{h}{i}"))).collect::<Vec<_>>().join(" ")
    }
    /// Names that agree on every sample, proved equal in the order they are computed.
    fn sweep(&mut self, runs: &[Env], script: &mut Vec<(usize, String)>) {
        let g = self.g;
        let mut class: HashMap<(bool, Vec<u128>), String> = HashMap::new();
        for x in g.inputs.iter().chain(g.order.iter().map(|o| &o.0)) {
            let sig: Vec<u128> = runs.iter().map(|m| m[x]).collect();
            if sig.iter().all(|v| *v == sig[0]) { continue; }
            let k = (g.vars[x] == "bool", sig);
            let Some(y) = class.get(&k).cloned() else { class.insert(k, x.clone()); continue };
            let Some(c) = self.core(&[], &format!("(= |{x}| |{y}|)")) else { continue };
            let t = |v: &str| if ["u64", "u8"].contains(&g.vars[v].as_str()) { format!("{v}.toNat") } else { v.to_string() };
            if c.0.len() <= 1 && c.0.iter().all(|i| self.facts[*i].smt == format!("(= |{y}| |{x}|)")) { continue; }
            let s = format!("have l_{x} : {} = {} := by keep {}; closer", t(x), t(&y), self.names(&c, ""));
            let i = self.facts.len();
            self.add(format!("l_{x}"), format!("(= |{x}| |{y}|)"), None, String::new());
            script.push((i, s));
            for (k, f) in self.facts.iter().enumerate() { if f.name == format!("d{x}") || !f.name.starts_with("l_") && !f.name.starts_with("b_") && f.name.split('_').skip(1).any(|t| t == x) { self.dead.insert(k); } }
        }
    }
    /// Inputs that satisfy `hyps` and break `goal`, checked by running the statement. z3 proposes; each wrong value of a nonlinear step is corrected.
    fn refute(&mut self, path: &str, hyps: &[V], goal: &V) -> Result<Env, String> {
        let mut z = Z3::new(path, 5000);
        for (v, k) in &self.g.vars { z.say(&if k == "bool" { format!("(declare-const |{v}| Bool)") } else { format!("(declare-const |{v}| Int)(assert (<= 0 |{v}|))") }) }
        for f in &self.facts { z.say(&format!("(assert {})", f.smt)) }
        for h in hyps { z.say(&format!("(assert {})", smt(h))) }
        for s in &self.steps { z.say(&format!("(declare-const |{0}!a| Int)(declare-const |{0}!b| Int)(assert (= |{0}!a| {1}))(assert (= |{0}!b| {2}))", s.name, smt(&s.a), smt(&s.b))) }
        z.say(&format!("(assert (not {}))", smt(goal)));
        let mut why = "z3 cannot decide it".to_string();
        for _ in 0..150 {
            if z.check(&[]) != Ans::Sat { return Err(why); }
            let names: Vec<String> = self.g.inputs.iter().map(|x| format!("|{x}|")).collect();
            let v = z.values(&names);
            let mut m: Env = self.g.inputs.iter().cloned().zip(v).collect();
            if self.g.run(&mut m).is_some() && hyps.iter().all(|h| val(h, &m) == Some(1)) && val(goal, &m) == Some(0) { return Ok(m); }
            let mut fixed = false;
            for s in &self.steps {
                let (a, b) = (smt(&s.a), smt(&s.b));
                let k = z.values(&[format!("|{}!a|", s.name), format!("|{}!b|", s.name), format!("|{}|", s.name)]);
                let real = match s.op.as_str() { "*" => k[0].checked_mul(k[1]), "/" => Some(k[0].checked_div(k[1]).unwrap_or(0)), _ => Some(if k[1] == 0 { k[0] } else { k[0] % k[1] }) };
                if real == Some(k[2]) { continue; }
                fixed = true;
                why = format!("it needs a fact about {} = {} {} {} that has no lemma", s.name, lean(&s.a), s.op, lean(&s.b));
                z.say(&match s.op.as_str() {
                    "*" => format!("(assert (=> (= {a} {0}) (= |{2}| (* {0} {b}))))(assert (=> (= {b} {1}) (= |{2}| (* {1} {a}))))", k[0], k[1], s.name),
                    o => format!("(assert (=> (= {b} {}) (= |{}| {})))", k[1], s.name, if k[1] == 0 { if o == "/" { "0".into() } else { a.clone() } } else { format!("({} {a} {})", if o == "/" { "div" } else { "mod" }, k[1]) }),
                });
                break;
            }
            if !fixed { return Err(why); }
        }
        Err(why)
    }
}

fn solve(j: &V, z3: &str, who: &str, names: &HashMap<String, String>) -> Res<(String, String)> {
    let t = std::time::Instant::now();
    let mut g = Goal::read(j)?;
    g.names = names.clone();
    let g = g;
    let runs = g.samples(3000);
    let sides: Vec<(&[V], &[V], &str)> = if g.iff { vec![(&g.left, &g.right, "→"), (&g.right, &g.left, "←")] } else { vec![(&g.left, &g.right, "⊢")] };
    let mut gaps = vec![];
    let mut met = 0;
    for (hy, go, arrow) in &sides {
        let good = if hy.is_empty() { runs.clone() } else { g.guided(&runs, hy, 12000) };
        met += good.len();
        for (i, c) in go.iter().enumerate() {
            if let Some(m) = good.iter().find(|m| val(c, m) == Some(0)) { gaps.push(format!("{who}: FALSE {arrow} conjunct {}: {}\n  inputs: {}", i + 1, show(c, &g.names), g.say(m))) }
        }
    }
    let tried = t.elapsed();
    if !gaps.is_empty() { return Err(gaps.join("\n")); }
    let mut p = Prover::new(&g, z3, &runs);
    let mut lemmas = vec![];
    p.sweep(&runs, &mut lemmas);
    p.mark("equalities");
    // the conjuncts do not depend on each other: four solvers share them
    let jobs: Vec<(usize, usize)> = sides.iter().enumerate().flat_map(|(s, x)| (0..x.1.len()).map(move |i| (s, i))).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let (sides, jobs, gr, next) = (&sides, &jobs, &g, &next);
    let done: Vec<(Vec<(usize, Result<String, String>)>, BTreeSet<usize>, f64, usize)> = std::thread::scope(|sc| {
        let ts: Vec<_> = (0..4).map(|_| { let mut p = p.twin(); sc.spawn(move || {
            let hl: Vec<Vec<String>> = sides.iter().map(|s| s.0.iter().map(|h| p.literal(&smt(h))).collect()).collect();
            let mut out = vec![];
            loop {
                let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(&(s, i)) = jobs.get(k) else { break };
                let (hy, go, arrow) = &sides[s];
                out.push((k, match p.core(&hl[s], &smt(&go[i])) {
                    Some(c) => Ok(format!("· keep {}; closer", p.names(&c, "h"))),
                    None => Err(match p.refute(z3, hy, &go[i]) {
                        Ok(m) => format!("{who}: FALSE {arrow} conjunct {}: {}\n  inputs: {}", i + 1, show(&go[i], &gr.names), gr.say(&m)),
                        Err(why) => format!("{who}: GAP {arrow} conjunct {}: {}\n  {why}", i + 1, show(&go[i], &gr.names)) }) }));
            }
            (out, p.used, p.z.ms, p.z.n)
        }) }).collect();
        ts.into_iter().map(|t| t.join().expect("worker")).collect()
    });
    let mut lines = vec![String::new(); jobs.len()];
    let (mut wms, mut wn) = (0., 0);
    for (out, used, ms, n) in done { p.used.extend(used); wms += ms; wn += n; for (k, r) in out { match r { Ok(l) => lines[k] = l, Err(e) => gaps.push(e) } } }
    if !gaps.is_empty() { return Err(gaps.join("\n")); }
    p.log.push(("conjuncts on 4 solvers".into(), wms, wn));
    let mut parts: Vec<String> = vec![];
    for (s, (hy, go, _)) in sides.iter().enumerate() {
        let refine = if go.len() > 1 { format!("refine ⟨{}⟩\n", vec!["?_"; go.len()].join(", ")) } else { String::new() };
        let intro = if g.iff { let n: Vec<String> = (0..hy.len()).map(|i| format!("h{i}")).collect(); format!("rintro ⟨{}⟩\n", n.join(", ")) } else { String::new() };
        parts.push(format!("{intro}{refine}{}", jobs.iter().zip(&lines).filter(|(j, _)| j.0 == s).map(|x| x.1.clone()).collect::<Vec<_>>().join("\n")));
    }
    // only what is used, lemmas first to last
    let mut need = p.used.clone();
    let mut body = vec!["flatten".to_string()];
    for i in 0..p.facts.len() { if need.contains(&i) { if let Some(h) = &p.facts[i].have { let f = &p.facts[i]; body.push(format!("have {}{} := {h}", f.name, if f.stmt.is_empty() { String::new() } else { format!(" : {}", f.stmt) })) } } }
    need.retain(|i| p.facts[*i].name.starts_with("l_"));
    for (i, s) in &lemmas { if need.contains(i) { body.push(s.clone()) } }
    let ind = |s: &str, n: usize| s.lines().map(|l| format!("{}{l}", " ".repeat(n))).collect::<Vec<_>>().join("\n");
    let mut o = ind(&body.join("\n"), 2);
    if g.iff { o.push_str("\n  constructor"); for x in &parts { let x = ind(x, 4); o.push_str(&format!("\n  · {}", x.trim_start())) } } else { o.push('\n'); o.push_str(&ind(&parts[0], 2)) }
    let info = format!("{who}: {} steps, {} facts, {} equalities used, {} + {} conjuncts; samples {} ms ({met} satisfied a side), all {} ms; z3:{}", g.order.len(), p.facts.len(), need.len(), g.left.len(), g.right.len(),
        tried.as_millis(), t.elapsed().as_millis(), p.log.iter().map(|x| format!(" {} {:.0} ms / {} calls;", x.0, x.1, x.2)).collect::<String>());
    Ok((o, info))
}

pub fn prove(root: &str, target: &str, out: &str) -> Res<String> {
    let src = std::fs::read_to_string(target).map_err(|e| e.to_string())?;
    // Lean's work limit is per theorem; a script has many small steps
    let at = src.match_indices('\n').map(|(i, _)| i + 1).take_while(|i| src[*i..].starts_with("import ")).last().unwrap_or(0);
    let at = at + src[at..].find('\n').ok_or("empty target")? + 1;
    let src = format!("{}set_option maxHeartbeats 4000000\n{}", &src[..at], &src[at..]);
    let mark = "by ripsolve";
    let probe = format!("{root}/.state/gen/{}.probe.lean", std::path::Path::new(target).file_stem().unwrap().to_str().unwrap());
    std::fs::write(&probe, src.replace(mark, "by\n  flatten_with tell_leaves\n  flat_dump\n  sorry")).map_err(|e| e.to_string())?;
    let t = std::time::Instant::now();
    let r = std::process::Command::new("sh").arg(format!("{root}/lean/gen.sh")).arg(&probe).env("N", "1000000").env("W", "100000000").output().map_err(|e| e.to_string())?;
    let txt = String::from_utf8_lossy(&r.stdout).into_owned();
    let lean_ms = t.elapsed().as_millis();
    let dumps: Vec<V> = txt.match_indices("FLAT {").map(|(i, _)| serde_json::Deserializer::from_str(&txt[i + 5..]).into_iter::<V>().next().unwrap().unwrap()).collect();
    let mut leaves: Vec<HashMap<String, String>> = vec![];
    let mut from = 0;
    for (i, _) in txt.match_indices("FLAT {") {
        leaves.push(txt[from..i].match_indices("LEAF ").filter_map(|(k, _)| { let (n, t) = txt[from + k + 5..].split_once(' ')?; Some((n.into(), serde_json::Deserializer::from_str(t).into_iter::<String>().next()?.ok()?)) }).collect());
        from = i;
    }
    if let Some(e) = txt.lines().find(|l| l.contains(": error")) { return Err(format!("Lean rejects the statement, so nothing was judged:\n{e}")); }
    if dumps.len() != src.matches(mark).count() { return Err(format!("Lean could not flatten the statement:\n{}", txt.lines().filter(|l| !l.contains("FLAT {")).take(30).collect::<Vec<_>>().join("\n"))); }
    let z3 = std::env::var("Z3").unwrap_or_else(|_| format!("{root}/.venv/bin/z3"));
    let (mut o, mut rest, mut info, mut bad) = (String::new(), src.as_str(), vec![format!("Lean flattened in {lean_ms} ms")], vec![]);
    for (d, names) in dumps.iter().zip(&leaves) {
        let i = rest.find(mark).unwrap();
        let who = rest[..i].rfind("theorem ").map(|k| rest[k + 8..].split_whitespace().next().unwrap()).unwrap_or("?").to_string();
        o.push_str(&rest[..i]);
        rest = &rest[i + mark.len()..];
        match solve(d, &z3, &who, names) { Ok((s, n)) => { o.push_str("by\n"); o.push_str(&s); info.push(n) } Err(e) => bad.push(e) }
    }
    o.push_str(rest);
    if !bad.is_empty() { return Err(bad.join("\n")); }
    std::fs::write(out, o).map_err(|e| e.to_string())?;
    Ok(info.join("\n"))
}
