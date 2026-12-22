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
/// A term with the promise's own names: leaves by name, steps and choices by definition while it stays short.
struct Names { leaf: HashMap<String, String>, def: HashMap<String, V> }
impl Names {
    fn term(&self, e: &V, depth: usize) -> String {
        if let Some(a) = atom(e) {
            if let Some(n) = self.leaf.get(a) { return if n.contains(' ') && n.len() > 24 { format!("({n})") } else { n.clone() }; }
            if let (Some(d), true) = (self.def.get(a), depth > 0) { let t = self.term(d, depth - 1); if t.len() < 120 { return t; } }
            return a.into();
        }
        let b = |o: &str| format!("({} {o} {})", self.term(&e[1], depth), self.term(&e[2], depth));
        match op(e) {
            "num" => match e[1].as_str().unwrap() { "18446744073709551616" => "2^64".into(), n => n.into() }, "true" => "true".into(), "false" => "false".into(),
            "not" => format!("¬{}", self.term(&e[1], depth)), "<=" => b("≤"), "and" => b("∧"), "or" => b("∨"), "=>" => b("→"), "iff" => b("="),
            "ite" => format!("(if {} then {} else {})", self.term(&e[1], depth), self.term(&e[2], depth), self.term(&e[3], depth)), "min" | "max" => format!("{}{}", op(e), b(",").replace(" ,", ",")), o => b(o),
        }
    }
    /// `text`, with a line for every short name in it that the promise does not have.
    fn explain(&self, text: String) -> String {
        let (mut out, mut seen, mut i) = (text, BTreeSet::new(), 0);
        while seen.len() < 5 {
            let Some(w) = out[i..].split(|c: char| !c.is_alphanumeric() && c != '_' && c != '.').find(|w| self.def.contains_key(*w) && !seen.contains(*w)).map(String::from) else { break };
            let d = &self.def[&w];
            let t = [3, 2, 1, 0].iter().map(|k| self.term(d, *k)).find(|t| t.len() < 160).unwrap_or_else(|| self.term(d, 0));
            out.push_str(&format!("\n  where {w} = {}", t.chars().take(300).collect::<String>()));
            seen.insert(w); i = 0;
        }
        out
    }
    fn show(&self, e: &V) -> String { for d in [6, 4, 2, 1, 0] { let t = self.term(e, d); if t.len() < 260 || d == 0 { return t.chars().take(400).collect(); } } String::new() }
}
/// The term a defining fact gives to `x`.
fn definition(f: &V, x: &str) -> Option<V> {
    let of = |e: &V| -> Option<V> { if op(e) != "=" && op(e) != "iff" { return None; } if atom(&e[2]) == Some(x) { Some(e[1].clone()) } else if op(&e[2]) == "true" { None } else { None } };
    if let Some(d) = of(f) { return Some(d); }
    if op(f) == "and" && op(&f[1]) == "=>" && op(&f[2]) == "=>" { return Some(serde_json::json!(["ite", f[1][1], of(&f[1][2])?, of(&f[2][2])?])); }
    None
}
/// The values a defining fact offers for `x`: the other side of every equation with `x`.
fn offers<'a>(f: &'a V, x: &str) -> Vec<&'a V> {
    let mut out = vec![];
    walk(f, &mut |e| if op(e) == "=" || op(e) == "iff" { for (a, b) in [(1, 2), (2, 1)] { if atom(&e[a]) == Some(x) && !(op(e) == "iff" && ["true", "false"].contains(&op(&e[b]))) { out.push(&e[b]) } } });
    out
}

fn vars_of(smt: &str) -> BTreeSet<String> { smt.split('|').skip(1).step_by(2).map(String::from).collect() }
/// Names of the facts that are tried only when the rest is not enough.
const RARE: [&str; 4] = ["p_", "q_", "r_", "o_"];
struct Fact { name: String, smt: String, have: Option<String>, stmt: String }
struct Step { name: String, op: String, a: V, b: V }
pub struct Goal { facts: Vec<(String, V)>, given: Vec<V>, left: Vec<V>, right: Vec<V>, iff: bool, vars: BTreeMap<String, String>, order: Vec<(String, usize)>, inputs: Vec<String>, names: Names, lits: BTreeSet<u128> }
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
        let names = Names { leaf: HashMap::new(), def: facts.iter().filter_map(|f| { let x = f.0.strip_prefix('d')?; Some((x.to_string(), definition(&f.1, x)?)) }).collect() };
        let given = facts.iter().filter(|f| f.0.starts_with('g')).map(|f| f.1.clone()).collect();
        Ok(Goal { given, facts, left, right, iff, vars, order, inputs, names, lits })
    }
    fn run(&self, m: &mut Env) -> Option<()> {
        for (x, i) in &self.order {
            let f = &self.facts[*i].1;
            let mut c: Vec<u128> = if self.vars[x] == "bool" { vec![0, 1] } else { offers(f, x).into_iter().filter_map(|e| val(e, m)).collect() };
            c.dedup();
            let ok = c.into_iter().find(|v| { m.insert(x.clone(), *v); val(f, m) == Some(1) });
            if ok.is_none() { return None; }
        }
        self.facts.iter().all(|f| f.0.starts_with('g') || val(&f.1, m) == Some(1)).then_some(())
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
    /// Smaller inputs that still satisfy `hyps` and break `goal`.
    fn shrink(&self, m: &Env, hyps: &[V], goal: &V) -> Env {
        let mut best = m.clone();
        let bad = |m: &Env| val(goal, m) == Some(0) && hyps.iter().all(|h| val(h, m) == Some(1));
        for _ in 0..12 {
            let mut better = false;
            for x in &self.inputs {
                let v = best[x];
                for w in [0, 1, 2, 10, 100, v / 1000, v / 2, v.saturating_sub(1)] {
                    if w >= v { continue; }
                    let mut t = best.clone();
                    t.insert(x.clone(), w);
                    if self.run(&mut t).is_none() { continue; }
                    if !bad(&t) {
                        for h in hyps { if val(h, &t) != Some(1) { for y in self.inputs.iter().filter(|y| *y != x) { if let Some(v) = offers(h, y).iter().find_map(|e| val(e, &t)) { if v <= self.top(y) { t.insert(y.clone(), v); } } } } }
                        if self.run(&mut t).is_none() || !bad(&t) { continue; }
                    }
                    best = t; better = true; break;
                }
            }
            if !better { break; }
        }
        best
    }
    fn say(&self, m: &Env) -> String { self.inputs.iter().map(|x| format!("{} = {}", self.names.leaf.get(x).map(|n| n.replace("pre.", "")).unwrap_or(x.clone()), m[x])).collect::<Vec<_>>().join(", ") }
}

// ------------------------------------------------------------------ the prover
struct Prover<'a> { path: String, runs: &'a [Env], vars: Vec<BTreeSet<String>>, hyp: HashMap<String, BTreeSet<String>>, log: Vec<(String, f64, usize)>, g: &'a Goal, z: Z3, facts: Vec<Fact>, steps: Vec<Step>, n: usize, dead: BTreeSet<usize>, used: BTreeSet<usize>, rare: bool, wait: Vec<String> }
impl<'a> Prover<'a> {
    fn new(g: &'a Goal, path: &str, runs: &'a [Env]) -> Prover<'a> {
        let mut z = Z3::new(path, 20000);
        for (v, k) in &g.vars { z.say(&if k == "bool" { format!("(declare-const |{v}| Bool)") } else { format!("(declare-const |{v}| Int)(assert (<= 0 |{v}|))") }) }
        let mut p = Prover { path: path.into(), runs, vars: vec![], hyp: HashMap::new(), log: vec![], g, z, facts: vec![], steps: vec![], n: 0, dead: BTreeSet::new(), used: BTreeSet::new(), rare: false, wait: vec![] };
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
        let mut p = Prover { path: self.path.clone(), runs: self.runs, vars: vec![], hyp: HashMap::new(), log: vec![], g: self.g, z, facts: vec![], steps: vec![], n: 0, dead: self.dead.clone(), used: BTreeSet::new(), rare: true, wait: vec![] };
        for f in &self.facts { p.add(f.name.clone(), f.smt.clone(), f.have.clone(), f.stmt.clone()) }
        for s in &self.steps { p.steps.push(Step { name: s.name.clone(), op: s.op.clone(), a: s.a.clone(), b: s.b.clone() }) }
        p
    }
    fn mark(&mut self, what: &str) { let (t, n) = self.log.iter().fold((0., 0), |a, x| (a.0 + x.1, a.1 + x.2)); let (ms, k) = (self.z.ms - t, self.z.n - n); self.log.push((what.into(), ms, k)) }
    fn add(&mut self, name: String, smt: String, have: Option<String>, stmt: String) {
        // the solver hears of a rarely needed fact only when it is needed
        let t = format!("(declare-const f{} Bool)(assert (=> f{} {smt}))", self.facts.len(), self.facts.len());
        if RARE.iter().any(|k| name.starts_with(k)) { self.wait.push(t) } else { self.z.say(&t) }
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
        // rarely needed, so tried only when the rest is not enough: larger factors give a larger product; a product with a quotient
        for s in st.iter().filter(|s| s.op == "*") {
            let (n, a, b) = (&s.name, smt(&s.a), smt(&s.b));
            self.add(format!("p_{n}_zero"), format!("(=> (= |{n}| 0) (or (= {a} 0) (= {b} 0)))"), Some(format!("Ripsolve.Flat.zero_factor d{n}")), String::new());
            for t in st.iter().filter(|t| t.name != s.name) {
                let (m, c, d) = (&t.name, smt(&t.a), smt(&t.b));
                if t.op == "*" {
                    self.add(format!("p_{n}_{m}"), format!("(=> (and (<= {a} {c}) (<= {b} {d})) (<= |{n}| |{m}|))"), Some(format!("Ripsolve.Flat.mul_mono d{n} d{m}")), String::new());
                    self.add(format!("q_{n}_{m}"), format!("(=> (and (<= {a} {d}) (<= {b} {c})) (<= |{n}| |{m}|))"), Some(format!("Ripsolve.Flat.mul_mono' d{n} d{m}")), String::new());
                } else if t.op == "/" {
                    for (k, l, x, y) in [("r", "", &a, &b), ("o", "'", &b, &a)] {
                        self.add(format!("{k}_{n}_{m}"), format!("(=> (= {y} {d}) (and (=> (<= {x} |{m}|) (<= |{n}| {c})) (=> (and (not (= {d} 0)) (<= |{n}| {c})) (<= {x} |{m}|)) (=> (<= {c} |{n}|) (<= |{m}| {x})) (=> (< {c} |{n}|) (< |{m}| {x})) (=> (and (not (= {d} 0)) (<= |{m}| {x})) (< {c} (+ |{n}| {d})))))"),
                            Some(format!("Ripsolve.Flat.mul_quot{l} d{n} d{m}")), String::new());
                    }
                }
            }
        }
        // constants as factors, when there are few of them
        let k: Vec<u128> = self.g.lits.iter().copied().filter(|n| (2..1 << 32).contains(n)).collect();
        if k.len() <= 6 {
            let side = |t: &Step| [(t.a.clone(), t.b.clone(), format!("d{}", t.name)), (t.b.clone(), t.a.clone(), format!("(Ripsolve.Flat.swap d{})", t.name))];
            for t in st.iter().filter(|t| t.op == "*") { for (i, (a, b, d)) in side(t).into_iter().enumerate() { for n in &k {
                self.add(format!("p_{}_{n}_{i}", t.name), format!("(and (=> (<= {n} {0}) (<= (* {n} {1}) |{2}|)) (=> (<= {0} {n}) (<= |{2}| (* {n} {1}))))", smt(&a), smt(&b), t.name), Some(format!("Ripsolve.Flat.mul_const {n} {d}")), String::new());
            } } }
            for t in st.iter().filter(|t| t.op == "*") { for u in st.iter().filter(|u| u.op == "*" && u.name != t.name) {
                for (a, b, d) in side(t) { for (c, e, f) in side(u) { if b == e { for n in &k { for l in &k {
                    self.add(format!("p_{}_{}_{n}_{l}", t.name, u.name), format!("(=> (<= (* {n} {}) (* {l} {})) (<= (* {n} |{}|) (* {l} |{}|)))", smt(&a), smt(&c), t.name, u.name), Some(format!("Ripsolve.Flat.mul_scale {n} {l} {d} {f}")), String::new());
                } } } } }
            } }
        }
        // two shares of the same amount: the one with the larger ratio is larger. The ratios are compared by products that the statement has.
        let prod = |a: &V, b: &V| st.iter().filter(|t| t.op == "*").find_map(|t| if t.a == *a && t.b == *b { Some((t.name.clone(), format!("d{}", t.name))) } else if t.a == *b && t.b == *a { Some((t.name.clone(), format!("(Ripsolve.Flat.swap d{})", t.name))) } else { None });
        // a quotient by a sum, multiplied out
        for q in st.iter().filter(|q| q.op == "/" && op(&q.b) == "+") {
            let with = |d: &V| -> Vec<(V, String, String)> { st.iter().filter(|t| t.op == "*").flat_map(|t| [(&t.a, &t.b, format!("d{}", t.name)), (&t.b, &t.a, format!("(Ripsolve.Flat.swap d{})", t.name))].into_iter().filter(|x| x.1 == d).map(|x| (x.0.clone(), t.name.clone(), x.2)).collect::<Vec<_>>()).collect() };
            for (x, u, du) in with(&q.b[1]) { for (y, v, dv) in with(&q.b[2]) { if x == y {
                self.add(format!("p_{}_{u}_{v}", q.name), format!("(and (=> (<= {0} |{1}|) (<= (+ |{u}| |{v}|) {2})) (=> (and (not (= {3} 0)) (<= |{1}| {0})) (< {2} (+ |{u}| |{v}| {3}))))", smt(&x), q.name, smt(&q.a), smt(&q.b)), Some(format!("Ripsolve.Flat.quot_sum d{} {du} {dv}", q.name)), String::new());
            } } }
        }
        let share: Vec<(&Step, &Step)> = st.iter().filter(|q| q.op == "/").filter_map(|q| Some((q, st.iter().find(|t| t.op == "*" && atom(&q.a) == Some(&t.name))?))).collect();
        for (q, m) in &share { for (r, n) in &share { if q.name != r.name {
            for (i, (a, x)) in [(&m.a, &m.b), (&m.b, &m.a)].into_iter().enumerate() { for (j, (b, y)) in [(&n.a, &n.b), (&n.b, &n.a)].into_iter().enumerate() {
                if let (Some((u, du)), Some((v, dv))) = (prod(x, &r.b), prod(y, &q.b)) {
                    let w = |t: &Step, k: usize| if k == 0 { format!("d{}", t.name) } else { format!("(Ripsolve.Flat.swap d{})", t.name) };
                    self.add(format!("p_{}_{}_{u}_{v}", q.name, r.name), format!("(=> (and (= {} {}) (not (= {} 0)) (<= |{u}| |{v}|)) (<= |{}| |{}|))", smt(a), smt(b), smt(&r.b), q.name, r.name),
                        Some(format!("Ripsolve.Flat.share_ratio {} d{} {} d{} {du} {dv}", w(m, i), q.name, w(n, j), r.name)), String::new());
                }
            } }
        } } }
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
        let every: Vec<usize> = (0..self.facts.len()).collect();
        let all: Vec<usize> = every.iter().copied().filter(|i| !RARE.iter().any(|k| self.facts[*i].name.starts_with(k))).collect();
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
        let known = !ok && (self.dead.is_empty() && self.check(&all, &ex) == Ans::Unsat || !self.dead.is_empty() && (self.check(&live, &ex) == Ans::Unsat || self.check(&all, &ex) == Ans::Unsat));
        if !ok && !known && self.rare { for t in std::mem::take(&mut self.wait) { self.z.say(&t) } }
        if !ok && !known && (!self.rare || every.len() == all.len() || self.check(&every, &ex) != Ans::Unsat) { return None; }
        let keep = |c: Vec<String>| -> Vec<String> { c.into_iter().filter(|x| *x != g).collect() };
        let mut c = keep(self.z.core());
        // drop what is not needed: definitions first, found equalities and assumptions last
        c.sort_by_key(|x| (hyps.contains(x), x.strip_prefix('f').and_then(|i| i.parse::<usize>().ok()).is_some_and(|i| self.facts[i].name.starts_with("l_"))));
        for step in [4, 1] { let mut i = 0;
        while i < c.len() {
            let mut d = c.clone();
            d.drain(i..(i + step).min(c.len()));
            d.push(g.clone());
            if self.z.check(&d) == Ans::Unsat { let k = keep(self.z.core()); c.retain(|x| k.contains(x)); } else { i += step }
        } }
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
                why = format!("missing: a bound on {} {} {}, stated as a theorem of its own", self.g.names.show(&s.a), s.op, self.g.names.show(&s.b));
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

enum Verdict { Script(String), False(String), Gap(String) }
/// Statements that hold on every sample and would close the goal, at most three.
// ------------------------------------------------------------------ products of inequalities
type Poly = BTreeMap<Vec<String>, u128>;
fn times(a: &Poly, b: &Poly) -> Option<Poly> {
    let mut r = Poly::new();
    for (m, c) in a { for (n, d) in b { let mut k = [&m[..], &n[..]].concat(); k.sort(); let e = r.entry(k).or_insert(0); *e = e.checked_add(c.checked_mul(*d)?)?; } }
    Some(r)
}
/// `e` as a sum of products of names; a named product is written out, and `used` collects its name.
fn poly(st: &[Step], e: &V, used: &mut BTreeSet<String>) -> Option<Poly> {
    if let Some(n) = lit(e) { return Some(if n == 0 { Poly::new() } else { [(vec![], n)].into() }); }
    if let Some(a) = atom(e) {
        if let Some(s) = st.iter().find(|s| s.name == a && s.op == "*") { used.insert(a.into()); return times(&poly(st, &s.a, used)?, &poly(st, &s.b, used)?); }
        return (op(e) != "bool").then(|| [(vec![a.to_string()], 1)].into());
    }
    let (a, b) = match op(e) { "+" | "*" => (poly(st, &e[1], used)?, poly(st, &e[2], used)?), "-" => return Some([(vec![lean(e)], 1)].into()), "/" if !opaque(e) => return Some([(vec![lean(e)], 1)].into()), "min" | "max" | "ite" => return Some([(vec![lean(e)], 1)].into()), _ => return None };
    if op(e) == "*" { return times(&a, &b); }
    let mut r = a;
    for (m, c) in b { let k = r.entry(m).or_insert(0); *k = k.checked_add(c)?; }
    Some(r)
}
fn typed(g: &Goal, x: &str) -> String { if g.vars.get(x).is_some_and(|k| k == "u64" || k == "u8") { format!("{x}.toNat") } else { x.into() } }
/// Is `q` named in the definition `d` of a choice, or in the choices that it names?
fn stands(n: &Names, d: &V, q: &str, depth: usize) -> bool {
    let mut yes = false;
    walk(d, &mut |e| if let Some(a) = atom(e) { yes |= a == q || depth > 0 && n.def.get(a).is_some_and(|d| !opaque(d) && stands(n, d, q, depth - 1)) });
    yes
}
/// A script for `goal` from products of the known inequalities with small factors: z3 looks for a sum of them that gives the goal, or a
/// positive multiple of it, when every monomial is a number of its own. Lean only multiplies out and adds up. With `refute` the opposite of the
/// goal is one of the known inequalities, so that it can be multiplied by a sum.
fn combine(p: &mut Prover, hl: &[String], hyps: &[V], goal: &V, refute: bool) -> Option<String> {
    if !["<=", "<"].contains(&op(goal)) { return None; }
    let g = p.g;
    let mut used = BTreeSet::new();
    let st: Vec<Step> = p.steps.iter().map(|s| Step { name: s.name.clone(), op: s.op.clone(), a: s.a.clone(), b: s.b.clone() })
        .chain(p.g.facts.iter().filter(|f| f.0.starts_with('d') && op(&f.1) == "=" && ["*", "/"].contains(&op(&f.1[1])) && !opaque(&f.1[1])).map(|f| Step { name: f.0[1..].into(), op: op(&f.1[1]).into(), a: f.1[1][1].clone(), b: f.1[1][2].clone() })).collect();
    let (l, r) = (poly(&st, &goal[1], &mut used)?, poly(&st, &goal[2], &mut used)?);
    // what is known: smaller side, larger side, proof, named products in it
    let mut rows: Vec<(Poly, Poly, String, BTreeSet<String>)> = vec![];
    let mut known = |a: &V, b: &V, strict: bool, proof: String| {
        let mut u = BTreeSet::new();
        if let (Some(mut x), Some(y)) = (poly(&st, a, &mut u), poly(&st, b, &mut u)) { if strict { *x.entry(vec![]).or_insert(0) += 1; } if x != y { rows.push((x, y, proof, u)) } }
    };
    let given: Vec<(String, V)> = p.g.facts.iter().filter(|f| !opaque(&f.1[1]) && !st.iter().any(|s| f.0[1..] == s.name)).cloned().chain(hyps.iter().enumerate().map(|(i, h)| (format!("h{i}"), h.clone()))).collect();
    for (n, f) in &given { match op(f) {
        "<=" | "<" => known(&f[1], &f[2], op(f) == "<", n.clone()),
        "=" => { known(&f[1], &f[2], false, format!("(Nat.le_of_eq {n})")); known(&f[2], &f[1], false, format!("(Nat.le_of_eq {n}.symm)")) }
        _ => {}
    } }
    let by = |p: &mut Prover, t: &str| -> Option<String> { p.core(hl, t).map(|c| format!("by keep {}; closer", p.names(&c, "h"))) };
    if refute { known(&goal[2], &goal[1], op(goal) == "<=", "no".into()) }
    // a difference is a name of its own; when nothing is cut off, it adds up again. So are a quotient by a number and a choice
    let mut minus: BTreeMap<String, V> = BTreeMap::new();
    for e in st.iter().flat_map(|s| [&s.a, &s.b]).chain([goal]).chain(given.iter().map(|g| &g.1)) { walk(e, &mut |e| if ["-", "min", "max", "ite"].contains(&op(e)) || op(e) == "/" && !opaque(e) { minus.insert(lean(e), e.clone()); }) }
    for (t, e) in &minus {
        if op(e) == "/" {
            let d = lean(&e[2]);
            known(&serde_json::json!(["*", e, e[2]]), &e[1], false, format!("(Nat.div_mul_le_self {} {d})", lean(&e[1])));
            known(&e[1], &serde_json::json!(["*", ["+", e, ["num", "1"]], e[2]]), true, format!("(Ripsolve.Flat.quot_high (rfl : {t} = _) (by decide))"));
            continue;
        }
        if op(e) != "-" {
            for x in if op(e) == "ite" { [&e[2], &e[3]] } else { [&e[1], &e[2]] } { for (a, b) in [(e, x), (x, e)] {
                if let Some(why) = by(p, &format!("(<= {} {})", smt(a), smt(b))) { known(a, b, false, format!("(show {} ≤ {} from {why})", lean(a), lean(b))) }
            } }
            continue;
        }
        known(e, &e[1], false, format!("(Nat.sub_le _ _ : {t} ≤ _)"));
        if let Some(why) = by(p, &format!("(<= {} {})", smt(&e[2]), smt(&e[1]))) {
            let (sum, eq) = (serde_json::json!(["+", e, e[2]]), format!("Nat.sub_add_cancel (show {} ≤ {} from {why})", lean(&e[2]), lean(&e[1])));
            known(&e[1], &sum, false, format!("(Nat.le_of_eq ({eq}).symm : _ ≤ {t} + _)"));
            known(&sum, &e[1], false, format!("(Nat.le_of_eq ({eq}) : {t} + _ ≤ _)"));
        }
    }
    for q in st.iter().filter(|q| q.op == "/") {
        let me = serde_json::json!(["var", q.name]);
        known(&serde_json::json!(["*", me, q.b]), &q.a, false, format!("(Ripsolve.Flat.quot_low d{})", q.name));
        if let Some(pos) = by(p, &format!("(< 0 {})", smt(&q.b))) { known(&q.a, &serde_json::json!(["*", ["+", me, ["num", "1"]], q.b]), true, format!("(Ripsolve.Flat.quot_high d{} ({pos}))", q.name)) }
        for (x, d) in &p.g.names.def {
            if stands(&p.g.names, d, &q.name, 4) {
                let Some(kind) = p.g.vars.get(x) else { continue };
                let y = serde_json::json!([kind, x]);
                for (a, b) in [(&y, &me), (&me, &y)] { let t = format!("(<= {} {})", smt(a), smt(b)); if let Some(why) = by(p, &t) { known(a, b, false, format!("(show {} ≤ {} from {why})", lean(a), lean(b))) } }
            }
        }
    }
    // the nearest names first: those of the goal, then those that an inequality puts next to them
    let of = |a: &Poly, b: &Poly| -> Vec<String> { a.keys().chain(b.keys()).flatten().cloned().collect() };
    let mut names: Vec<String> = vec![];
    for x in of(&l, &r) { if !names.contains(&x) { names.push(x) } }
    let mut k = 0;
    while k < names.len() { for w in &rows { let v = of(&w.0, &w.1); if v.contains(&names[k]) { for x in v { if !names.contains(&x) { names.push(x) } } } } k += 1; }
    names.truncate(if refute { 14 } else { 10 });
    if refute {
        // a factor with a known value
        let text = |p_: &Poly| if p_.is_empty() { "0".to_string() } else { p_.iter().map(|(m, c)| std::iter::once(c.to_string()).chain(m.iter().map(|x| typed(g, x))).collect::<Vec<_>>().join(" * ")).collect::<Vec<_>>().join(" + ") };
        for (h, f) in &given { let (Some(x), Some(v)) = (atom(&f[1]), lit(&f[2])) else { continue }; if op(f) != "=" { continue; }
            let put = |q: &Poly| -> Option<Poly> { let mut r = Poly::new(); for (m, c) in q { let n = m.iter().filter(|y| *y == x).count() as u32; let e = r.entry(m.iter().filter(|y| *y != x).cloned().collect()).or_insert(0); *e = e.checked_add(c.checked_mul(v.checked_pow(n)?)?)?; } r.retain(|_, c| *c != 0); Some(r) };
            for i in 0..rows.len() {
                if !rows[i].0.keys().chain(rows[i].1.keys()).any(|m| m.len() > 1 && m.iter().any(|y| y == x)) { continue; }
                let (Some(a), Some(b)) = (put(&rows[i].0), put(&rows[i].1)) else { continue };
                let d: Vec<String> = rows[i].3.iter().map(|x| format!(" d{x}")).collect();
                let t = format!("(show {} ≤ {} from by have k := {}; keep k {h}{}; simp only [{h}] at *; monomials)", text(&a), text(&b), rows[i].2, d.concat());
                rows.push((a, b, t, BTreeSet::new()));
            }
        }
        // one input below another, when the assumptions say so together
        let good: Vec<&Env> = p.runs.iter().filter(|m| p.g.given.iter().chain(hyps).all(|h| val(h, m) == Some(1))).collect();
        let v: Vec<V> = names.iter().filter(|x| p.g.inputs.contains(x)).map(|x| serde_json::json!([p.g.vars[x], x])).collect();
        for a in &v { for b in &v { if a != b && good.iter().all(|m| val(a, m) <= val(b, m)) {
            if let Some(why) = by(p, &format!("(<= {} {})", smt(a), smt(b))) { let one = |e: &V| -> Poly { [(vec![atom(e).unwrap().to_string()], 1)].into() }; rows.push((one(a), one(b), format!("(show {} ≤ {} from {why})", lean(a), lean(b)), BTreeSet::new())) }
        } } }
    }
    let show = |m: &[String]| if m.is_empty() { "1".to_string() } else { m.iter().map(|x| typed(g, x)).collect::<Vec<_>>().join(" * ") };
    let mut factors: Vec<Vec<String>> = vec![vec![]];
    for (i, x) in names.iter().enumerate() { factors.push(vec![x.clone()]); for y in &names[i..] { let mut m = vec![x.clone(), y.clone()]; m.sort(); factors.push(m) } }
    let mut scales: Vec<(Vec<String>, String)> = vec![(vec![], String::new())];
    for x in &names { let t = minus.get(x).map_or(format!("|{x}|"), smt);
        if let Some(why) = by(p, &format!("(< 0 {t})")) { scales.push((vec![x.clone()], why)) } }
    if refute { for (x, why) in &scales[1..] { let one: Poly = [(vec![], 1)].into(); let p: Poly = [(x.clone(), 1)].into(); if !rows.iter().any(|w| w.0 == one && w.1 == p) { rows.push((one, p, format!("({why})"), BTreeSet::new())) } } scales.truncate(1); }
    let all: Vec<(usize, &Vec<String>, Poly, Poly)> = rows.iter().enumerate().flat_map(|(i, w)| factors.iter().filter_map(move |f| { let one: Poly = [(f.clone(), 1)].into(); Some((i, f, times(&w.0, &one)?, times(&w.1, &one)?)) })).collect();
    let single: Vec<_> = scales[1..].iter().take(5).cloned().collect();
    for (i, (x, a)) in single.iter().enumerate() { for (y, b) in &single[i + 1..] { scales.push(([&x[..], &y[..]].concat(), format!("Nat.mul_pos ({a}) ({b})"))) } }
    for (m, why) in scales {
        let one: Poly = [(m.clone(), 1)].into();
        let (a, b) = (times(&l, &one)?, times(&r, &one)?);
        let deg = if refute { rows.iter().flat_map(|w| w.0.keys().chain(w.1.keys())).map(|k| k.len()).max()? } else { a.keys().chain(b.keys()).map(|k| k.len()).max()? };
        // the opposite of the goal: the right side is smaller
        let (small, mut large) = if op(goal) == "<=" { (times(&r, &one)?, times(&l, &one)?) } else { (b.clone(), a.clone()) };
        large.retain(|_, c| *c != 0);
        let mut z = Z3::new(&p.path, 4000);
        let use_rows: Vec<usize> = (0..all.len()).filter(|i| all[*i].2.keys().chain(all[*i].3.keys()).all(|k| k.len() <= deg)).collect();
        let mut seen: BTreeSet<Vec<String>> = small.keys().chain(large.keys()).cloned().collect();
        for i in &use_rows { seen.extend(all[*i].2.keys().chain(all[*i].3.keys()).cloned()) }
        let id: BTreeMap<&Vec<String>, usize> = seen.iter().enumerate().map(|(i, k)| (k, i)).collect();
        for (k, i) in &id { z.say(&if k.is_empty() { format!("(define-fun m{i} () Real 1.0)") } else { format!("(declare-const m{i} Real)(assert (<= 0.0 m{i}))") }) }
        let sum = |p: &Poly| format!("(+ 0.0 {})", p.iter().map(|(k, c)| format!("(* {c}.0 m{})", id[k])).collect::<Vec<_>>().join(" "));
        if !refute { z.say(&format!("(assert ({} {} {}))", if op(goal) == "<=" { "<" } else { "<=" }, sum(&small), sum(&large))) }
        for i in &use_rows { z.say(&format!("(declare-const r{i} Bool)(assert (=> r{i} (<= {} {})))", sum(&all[*i].2), sum(&all[*i].3))) }
        let lits: Vec<String> = use_rows.iter().map(|i| format!("r{i}")).collect();
        if z.check(&lits) != Ans::Unsat { continue; }
        let mut core = z.core();
        if core.len() > 24 { continue; }
        for x in core.clone() { let less: Vec<String> = core.iter().filter(|y| **y != x).cloned().collect(); if z.check(&less) == Ans::Unsat { core = less } }
        let mut s = String::from(if !refute { "·" } else if op(goal) == "<=" { "· refine Nat.le_of_not_lt fun no => ?_;" } else { "· refine Nat.lt_of_not_le fun no => ?_;" });
        for (k, x) in core.iter().enumerate() { let (i, f, ..) = &all[x[1..].parse::<usize>().ok()?]; used.extend(rows[*i].3.iter().cloned()); s.push_str(&format!(" have k{k} := Nat.mul_le_mul_right ({}) {};", show(f), rows[*i].2)); }
        if !m.is_empty() { s.push_str(&if op(goal) == "<=" { format!(" refine Ripsolve.Flat.scale_le ({}) ({why}) ?_;", show(&m)) } else { format!(" refine Nat.lt_of_mul_lt_mul_right (a := {}) ?_;", show(&m)) }) }
        s.push_str(&format!(" keep {} {}; monomials", used.iter().map(|x| format!("d{x}")).collect::<Vec<_>>().join(" "), (0..core.len()).map(|k| format!("k{k}")).collect::<Vec<_>>().join(" ")));
        return Some(s);
    }
    None
}
/// A script for `goal` when its choices are taken one after the other: in every case the goal without `if`, `min` and `max`.
fn products(p: &mut Prover, hl: &[String], hyps: &[V], goal: &V) -> Option<String> {
    combine(p, hl, hyps, goal, false).or_else(|| {
        if !["<=", "<", "=>", "and"].contains(&op(goal)) { return None; }
        p.z.say("(set-option :timeout 2000)");
        let s = cases(p, hl, hyps, goal, &mut vec![], &mut 40).map(|s| format!("· {}", s.replace('\n', "\n  ")));
        p.z.say("(set-option :timeout 20000)");
        s
    })
}
type Truth = Vec<(V, bool)>;
fn truth(c: &V, t: &Truth) -> Option<bool> {
    if let Some(x) = t.iter().find(|x| x.0 == *c) { return Some(x.1); }
    match op(c) {
        "true" => Some(true), "false" => Some(false), "not" => truth(&c[1], t).map(|x| !x),
        "and" => match (truth(&c[1], t), truth(&c[2], t)) { (Some(false), _) | (_, Some(false)) => Some(false), (Some(true), x) => x, _ => None },
        "or" => match (truth(&c[1], t), truth(&c[2], t)) { (Some(true), _) | (_, Some(true)) => Some(true), (Some(false), x) => x, _ => None },
        _ => None,
    }
}
/// The first atomic condition that a choice in `e`, or below it, still depends on. A divisor may be 0.
fn undecided(p: &Prover, e: &V, t: &Truth, seen: &mut BTreeSet<String>) -> Option<V> {
    fn atomic(c: &V, t: &Truth) -> Option<V> {
        if truth(c, t).is_some() { return None; }
        match op(c) { "not" => atomic(&c[1], t), "and" | "or" => atomic(&c[1], t).or_else(|| atomic(&c[2], t)), _ => Some(c.clone()) }
    }
    if let Some(x) = atom(e) {
        if !seen.insert(x.into()) { return None; }
        if let Some(s) = p.steps.iter().find(|s| s.name == x) {
            let zero = serde_json::json!(["=", s.b, ["num", "0"]]);
            return undecided(p, &s.b, t, seen).or_else(|| undecided(p, &s.a, t, seen)).or_else(|| if s.op == "/" { atomic(&zero, t) } else { None });
        }
        if let Some(d) = p.g.names.def.get(x) { return undecided(p, d, t, seen); }
        // no definition: a value that a hypothesis gives
        return p.g.given.iter().flat_map(conj).filter(|f| op(f) == "=").find_map(|f| if f[1] == *e { undecided(p, &f[2], t, seen) } else if f[2] == *e { undecided(p, &f[1], t, seen) } else { None });
    }
    match op(e) {
        "ite" => match truth(&e[1], t) { Some(b) => undecided(p, &e[if b { 2 } else { 3 }], t, seen), None => atomic(&e[1], t) },
        "min" | "max" => atomic(&serde_json::json!(["<=", e[1], e[2]]), t).or_else(|| undecided(p, &e[1], t, seen)).or_else(|| undecided(p, &e[2], t, seen)),
        "num" => None,
        _ => e.as_array()?.iter().skip(1).find_map(|x| if x.is_array() { undecided(p, x, t, seen) } else { None }),
    }
}
/// `e` with every decided choice made.
fn chosen(p: &Prover, e: &V, t: &Truth) -> V {
    if let Some(d) = atom(e).and_then(|x| p.g.names.def.get(x)) { if ["ite", "min", "max"].contains(&op(d)) { return chosen(p, d, t); } }
    if atom(e).is_some() || lit(e).is_some() { return e.clone(); }
    let side = match op(e) { "ite" => truth(&e[1], t).map(|b| if b { 2 } else { 3 }), "min" => truth(&serde_json::json!(["<=", e[1], e[2]]), t).map(|b| if b { 1 } else { 2 }), "max" => truth(&serde_json::json!(["<=", e[1], e[2]]), t).map(|b| if b { 2 } else { 1 }), _ => None };
    if let Some(i) = side { return chosen(p, &e[i], t); }
    V::Array(e.as_array().unwrap().iter().enumerate().map(|(i, x)| if i > 0 && x.is_array() { chosen(p, x, t) } else { x.clone() }).collect())
}
fn cases(p: &mut Prover, hl: &[String], hyps: &[V], goal: &V, t: &mut Truth, left: &mut usize) -> Option<String> {
    *left = left.checked_sub(1)?;
    let h = format!("h{}", hyps.len());
    if op(goal) == "=>" {
        let new = conj(&goal[1]);
        let names: Vec<String> = (0..new.len()).map(|i| format!("h{}", hyps.len() + i)).collect();
        let l: Vec<String> = new.iter().map(|x| p.literal(&smt(x))).collect();
        let s = cases(p, &[hl, &l].concat(), &[hyps, &new].concat(), &goal[2], t, left)?;
        return Some(format!("rintro {}\n{s}", if names.len() == 1 { names[0].clone() } else { format!("⟨{}⟩", names.join(", ")) }));
    }
    if op(goal) == "and" {
        let mut s = String::from("constructor");
        for i in [1, 2] { let b = cases(p, hl, hyps, &goal[i], &mut t.clone(), left)?; s.push_str(&format!("\n· {}", b.replace('\n', "\n  "))); }
        return Some(s);
    }
    let every: Vec<usize> = (0..p.facts.len()).collect();
    while let Some(c) = undecided(p, goal, t, &mut BTreeSet::new()) {
        let known = |p: &mut Prover, x: String| { let l = p.literal(&x); p.check(&every, &[hl, &[l]].concat()) == Ans::Unsat };
        if known(p, format!("(not {})", smt(&c))) { t.push((c, true)); continue; }
        if known(p, smt(&c)) { t.push((c, false)); continue; }
        // both are possible
        let (a, b) = (lean(&c[1]), if c[2].is_null() { String::new() } else { lean(&c[2]) });
        let (split, yes, no) = match op(&c) {
            "=" if lit(&c[2]) == Some(0) => (format!("rcases Nat.eq_zero_or_pos {a} with {h} | {h}"), c.clone(), serde_json::json!(["<", c[2], c[1]])),
            "<=" => (format!("rcases Nat.lt_or_ge {b} {a} with {h} | {h}"), c.clone(), serde_json::json!(["<", c[2], c[1]])),
            "<" => (format!("rcases Nat.lt_or_ge {a} {b} with {h} | {h}"), c.clone(), serde_json::json!(["<=", c[2], c[1]])),
            _ => (format!("by_cases {h} : {}", lean(&c)), c.clone(), serde_json::json!(["not", c])),
        };
        let mut s = split;
        for (v, x) in if op(&c) == "<=" { [(false, no), (true, yes)] } else { [(true, yes), (false, no)] } {
            let l = p.literal(&smt(&x));
            let mut u = t.clone();
            u.push((c.clone(), v));
            let b = cases(p, &[hl, &[l]].concat(), &[hyps, &[x]].concat(), goal, &mut u, left)?;
            s.push_str(&format!("\n· {}", b.replace('\n', "\n  ")));
        }
        return Some(s);
    }
    if !hl.is_empty() { if let Some(c) = p.core(hl, &smt(goal)) { return Some(format!("keep {}; closer", p.names(&c, "h"))); } }
    let g = chosen(p, goal, t);
    let s = combine(p, hl, hyps, &g, false).or_else(|| combine(p, hl, hyps, &g, true))?;
    if g == *goal { return Some(s); }
    let l = p.literal(&smt(&g));
    let c = p.core(&[hl, &[l]].concat(), &smt(goal))?;
    Some(format!("have {h} : {} := by\n  {}\nkeep {}; closer", lean(&g), s.replace('\n', "\n  "), p.names(&c, "h")))
}
/// The quotients that `e` may stand for.
fn quotients(n: &Names, e: &V, depth: usize, out: &mut Vec<(V, V)>) {
    if let Some(d) = atom(e).and_then(|a| n.def.get(a)) { if depth > 0 { quotients(n, d, depth - 1, out) } return; }
    match op(e) { "/" => out.push((e[1].clone(), e[2].clone())), "ite" => { quotients(n, &e[2], depth, out); quotients(n, &e[3], depth, out) } _ => {} }
}
fn suggest(p: &mut Prover, hl: &[String], goal: &V, good: &[Env]) -> Vec<String> {
    // `l ≤ n / d` follows from `l * d ≤ n`, which has one rounding less
    if op(goal) == "<=" && !good.is_empty() {
        let mut q = vec![];
        quotients(&p.g.names, &goal[2], 4, &mut q);
        for (n, d) in q {
            let e = serde_json::json!(["<=", ["*", goal[1], d], n]);
            let known = p.g.given.iter().any(|g| p.g.names.show(g) == p.g.names.show(&e));
            if !known && good.iter().all(|m| val(&d, m) == Some(0) || val(&e, m) == Some(1)) { return vec![p.g.names.show(&e)]; }
        }
    }
    let mut near = vars_of(&smt(goal));
    for _ in 0..2 { for s in &p.steps { if near.contains(&s.name) { near.extend(vars_of(&smt(&s.a))); near.extend(vars_of(&smt(&s.b))); } } }
    let v: Vec<String> = near.into_iter().filter(|x| p.g.vars[x] != "bool").take(12).collect();
    let ev = |x: &String| serde_json::json!([p.g.vars[x], x]);
    let mut c: Vec<V> = vec![];
    for x in &v { for y in &v { if x != y { c.push(serde_json::json!(["<=", ev(x), ev(y)])); if x < y { c.push(serde_json::json!(["=", ev(x), ev(y)])) } } } }
    for x in &v { for y in &v { for z in &v { for w in &v { if x < y && z < w && x != z && x != w && y != z && y != w { c.push(serde_json::json!(["<=", ["+", ev(x), ev(y)], ["+", ev(z), ev(w)]])) } } } } }
    let mut out: Vec<String> = vec![];
    let ng = p.literal(&format!("(not {})", smt(goal)));
    let all: Vec<usize> = (0..p.facts.len()).collect();
    for e in c {
        if good.is_empty() || !good.iter().all(|m| val(&e, m) == Some(1)) { continue; }
        let l = p.literal(&smt(&e));
        let mut ex = hl.to_vec(); ex.extend([ng.clone(), l]);
        if e != *goal && p.check(&all, &ex) == Ans::Unsat { let t = p.g.names.show(&e); if !out.contains(&t) { out.push(t) } if !out.is_empty() { break; } }
    }
    out
}
/// A named value that cannot be just any number, because others in the statement come from the same thing: the sums over one list.
/// Inputs that rest on one refute nothing.
fn tied(leaf: &str) -> bool { leaf.contains(".sum") || leaf.contains("List.length") || leaf.ends_with(".length") }
/// State, base of the address, offset and width of a memory read.
fn read_of(leaf: &str) -> Option<(&str, String, u64, u64)> {
    let (at, width) = [("readU8 ", 1), ("readU16 ", 2), ("readU32 ", 4), ("readU64 ", 8)].iter().find_map(|(r, w)| leaf.rfind(&format!(".{r}")).map(|i| (i, *w)))?;
    let address = leaf[at..].split_once(' ')?.1.trim();
    let inner = address.strip_prefix('(').and_then(|a| a.strip_suffix(')')).unwrap_or(address);
    let (base, off) = match inner.rsplit_once(" + ") { Some((b, o)) if o.parse::<u64>().is_ok() => (b, o.parse().unwrap()), _ => (inner, 0) };
    Some((&leaf[..at], base.to_string(), off, width))
}
/// Reads that may be of the same bytes: of a state after a write, or of one state at addresses that are not visibly apart.
fn overlap<'a>(mut leaves: impl Iterator<Item = &'a String> + Clone) -> bool {
    let reads: Vec<_> = leaves.clone().filter_map(|l| read_of(l)).collect();
    leaves.any(|l| l.contains(".write") || l.contains("mem :="))
        || reads.iter().enumerate().any(|(i, a)| reads[..i].iter().any(|b| a.0 == b.0 && (a.1 != b.1 || (a.2 < b.2 + b.3 && b.2 < a.2 + a.3))))
}
fn solve(j: &V, z3: &str, names: &HashMap<String, String>, cache: &str, open: &str, deep: bool, workers: usize) -> Res<Verdict> {
    Ok(match solve_free(j, z3, names, cache, open, deep, workers)? {
        Verdict::False(s) if names.values().any(|l| tied(l)) => Verdict::Gap(format!("{s}\n  not decided: the tool knows nothing about how sums over one list are related, and no list may have these. If it is true, add the relation that is missing as a hypothesis or prove it first by induction.")),
        Verdict::False(s) if overlap(names.values()) => Verdict::Gap(format!("{s}\n  not decided: these memory reads may be of the same bytes, and the tool does not relate them. If it is true, add the relation between them as a hypothesis.")),
        v => v,
    })
}
fn solve_free(j: &V, z3: &str, names: &HashMap<String, String>, cache: &str, open: &str, deep: bool, workers: usize) -> Res<Verdict> {
    // the same flattened statement as last time: the same script
    let file = script_file(cache, open, j);
    if let Ok(s) = std::fs::read_to_string(&file) { return Ok(Verdict::Script(s)); }
    let mut g = Goal::read(j)?;
    g.names.leaf = names.clone();
    let g = &g;
    let runs = g.samples(3000);
    let runs = if g.given.is_empty() { runs } else { g.guided(&runs, &g.given, 9000) };
    let sides: Vec<(&[V], &[V], &str)> = if g.iff { vec![(&g.left, &g.right, "→"), (&g.right, &g.left, "←")] } else { vec![(&g.left, &g.right, "")] };
    let say = |arrow: &str, hy: &[V], c: &V, m: &Env| format!("{arrow} {}\n  at {}", g.names.show(c), g.say(&g.shrink(m, &[&g.given[..], hy].concat(), c)));
    let goods: Vec<Vec<Env>> = std::thread::scope(|sc| { let (g, runs) = (&g, &runs); let t: Vec<_> = sides.iter().map(|s| sc.spawn(move || if s.0.is_empty() { runs.to_vec() } else { g.guided(runs, &[&g.given[..], s.0].concat(), 9000) })).collect(); t.into_iter().map(|t| t.join().unwrap()).collect() });
    for ((hy, go, arrow), good) in sides.iter().zip(&goods) { for c in go.iter() { if let Some(m) = good.iter().find(|m| val(c, m) == Some(0)) { return Ok(Verdict::False(say(arrow, hy, c, m))); } } }
    let mut p = Prover::new(&g, z3, &runs);
    let mut lemmas = vec![];
    p.sweep(&runs, &mut lemmas);
    // the conjuncts do not depend on each other: four solvers share them
    let jobs: Vec<(usize, usize)> = sides.iter().enumerate().flat_map(|(s, x)| (0..x.1.len()).map(move |i| (s, i))).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let (sides, jobs, next, say, goods) = (&sides, &jobs, &next, &say, &goods);
    let done: Vec<(Vec<(usize, Result<String, Verdict>)>, BTreeSet<usize>)> = std::thread::scope(|sc| {
        let ts: Vec<_> = (0..workers.min(jobs.len())).map(|_| { let mut p = p.twin(); sc.spawn(move || {
            let hl: Vec<Vec<String>> = sides.iter().map(|s| s.0.iter().map(|h| p.literal(&smt(h))).collect()).collect();
            let mut out = vec![];
            loop {
                let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(&(s, i)) = jobs.get(k) else { break };
                let (hy, go, arrow) = &sides[s];
                let r = match p.core(&hl[s], &smt(&go[i])) {
                    Some(c) => Ok(format!("· keep {}; closer", p.names(&c, "h"))),
                    None => match p.refute(z3, &[&g.given[..], hy].concat(), &go[i]) {
                        Ok(m) => Err(Verdict::False(say(arrow, hy, &go[i], &m))),
                        Err(why) => if let Some(s) = if deep { products(&mut p, &hl[s], hy, &go[i]) } else { None } { Ok(s) } else { let f = suggest(&mut p, &hl[s], &go[i], &goods[s]); Err(Verdict::Gap(p.g.names.explain(format!("{arrow} {}{}", p.g.names.show(&go[i]), f.first().map_or(format!("\n  {why}"), |x| format!("\n  prove this first, it is enough and holds in every sample: {x}")))))) } } };
                if r.is_err() { next.store(jobs.len(), std::sync::atomic::Ordering::Relaxed) }
                out.push((k, r));
            }
            (out, p.used)
        }) }).collect();
        ts.into_iter().map(|t| t.join().expect("worker")).collect()
    });
    let mut lines = vec![String::new(); jobs.len()];
    let mut gap = None;
    for (out, used) in done { p.used.extend(used); for (k, r) in out { match r { Ok(l) => lines[k] = l, Err(v @ Verdict::False(_)) => return Ok(v), Err(v) => gap = Some(v) } } }
    if let Some(v) = gap { return Ok(v); }
    let mut parts: Vec<String> = vec![];
    for (s, (hy, go, _)) in sides.iter().enumerate() {
        let refine = if go.len() > 1 { format!("refine ⟨{}⟩\n", vec!["?_"; go.len()].join(", ")) } else { String::new() };
        let intro = if g.iff { let n: Vec<String> = (0..hy.len()).map(|i| format!("h{i}")).collect(); if n.len() == 1 { "intro h0\n".into() } else { format!("rintro ⟨{}⟩\n", n.join(", ")) } } else { String::new() };
        parts.push(format!("{intro}{refine}{}", jobs.iter().zip(&lines).filter(|(j, _)| j.0 == s).map(|x| x.1.clone()).collect::<Vec<_>>().join("\n")));
    }
    // only what is used, lemmas first to last
    let mut need = p.used.clone();
    let mut body = vec![open.to_string()];
    for i in 0..p.facts.len() { if need.contains(&i) { if let Some(h) = &p.facts[i].have { let f = &p.facts[i]; body.push(format!("have {}{} := {h}", f.name, if f.stmt.is_empty() { String::new() } else { format!(" : {}", f.stmt) })) } } }
    need.retain(|i| p.facts[*i].name.starts_with("l_"));
    for (i, s) in &lemmas { if need.contains(i) { body.push(s.clone()) } }
    let ind = |s: &str, n: usize| s.lines().map(|l| format!("{}{l}", " ".repeat(n))).collect::<Vec<_>>().join("\n");
    let mut o = ind(&body.join("\n"), 2);
    if g.iff { o.push_str("\n  constructor"); for x in &parts { let x = ind(x, 4); o.push_str(&format!("\n  · {}", x.trim_start())) } } else { o.push('\n'); o.push_str(&ind(&parts[0], 2)) }
    keep_whole(&file, &o);
    Ok(Verdict::Script(o))
}

type Dump = (V, HashMap<String, String>);
/// The helper and the printer of this clone, read once per run: a pull needs no rebuild for them, and what depends on them is not reused.
fn lean_side(root: &str) -> &'static (String, String) {
    static T: std::sync::OnceLock<(String, String)> = std::sync::OnceLock::new();
    T.get_or_init(|| { let read = |f: &str| std::fs::read_to_string(format!("{root}/lean/{f}")).unwrap_or_else(|e| panic!("lean/{f}: {e}")); (read("Percolator/Verify/Ripsolve.lean"), read("RipsolveDump.lean")) })
}
fn script_file(cache: &str, open: &str, j: &V) -> String { format!("{cache}/{:016x}", hash(&(open, j.to_string(), include_str!("arith.rs"), lean_side("")))) }
/// Other runs read the caches: a file appears whole or not at all.
fn keep_whole(file: &str, text: &str) { let part = format!("{file}.{}", std::process::id()); let _ = std::fs::write(&part, text).and_then(|()| std::fs::rename(&part, file)); }
fn hash(x: &impl std::hash::Hash) -> u64 { use std::hash::Hasher; let mut h = std::collections::hash_map::DefaultHasher::new(); x.hash(&mut h); h.finish() }
/// Changes when any compiled module that Lean can import here changes.
fn modules_key(root: &str) -> u64 {
    fn walk(d: &std::path::Path, out: &mut Vec<(String, u64, u128)>) {
        for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
            let p = e.path();
            let Ok(m) = std::fs::metadata(&p) else { continue };
            if m.is_dir() { walk(&p, out) } else if p.extension().is_some_and(|x| x == "olean") { out.push((p.display().to_string(), m.len(), m.modified().ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map_or(0, |d| d.as_nanos()))) }
        }
    }
    let mut all = vec![];
    for d in std::env::var("LIB").unwrap_or_else(|_| format!("{root}/.state/lib")).split(':') { walk(std::path::Path::new(d), &mut all) }
    all.sort();
    hash(&all)
}
/// `f(i, threads it may use)` for all i below n, four at a time, results in order, each with its seconds.
fn side_by_side(n: usize, f: impl Fn(usize, usize) -> Res<Verdict> + Sync) -> Res<Vec<(Verdict, f64)>> {
    let (outer, next) = (n.clamp(1, 4), std::sync::atomic::AtomicUsize::new(0));
    let mut out: Vec<(usize, Res<(Verdict, f64)>)> = std::thread::scope(|s| {
        let t: Vec<_> = (0..outer).map(|_| s.spawn(|| { let mut out = vec![]; loop {
            let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if i >= n { return out; }
            let t = std::time::Instant::now();
            out.push((i, f(i, 4 / outer).map(|v| (v, t.elapsed().as_secs_f64()))));
        } })).collect();
        t.into_iter().flat_map(|t| t.join().expect("solver")).collect()
    });
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}
/// Scratch files of one run. `RIPSOLVE_DUMP_DIR` is a directory with `RipsolveDump.olean`, shared and only read here.
struct Scratch(std::path::PathBuf);
impl Scratch {
    fn new(root: &str) -> Res<Scratch> {
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        let dir = std::path::PathBuf::from(format!("{root}/.state/run/{}-{nanos}", std::process::id()));
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        Ok(Scratch(dir))
    }
}
impl Drop for Scratch { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
fn lean_run(root: &str, file: &str, theirs: bool) -> Res<String> {
    let dump = std::env::var("RIPSOLVE_DUMP_DIR").unwrap_or_else(|_| format!("{root}/.state/gen"));
    let r = std::process::Command::new("sh").arg(format!("{root}/lean/gen.sh")).arg(file).env("LIB", if theirs { std::env::var("THEIRS") } else { std::env::var("LIB") }.unwrap_or_else(|_| format!("{root}/.state/lib"))).env("GEN", dump).env("LEAN_J", std::env::var("LEAN_J").unwrap_or_else(|_| "4".into())).env("N", "1000000").env("W", "100000000").output().map_err(|e| e.to_string())?;
    Ok(String::from_utf8_lossy(&r.stdout).into_owned())
}
/// Replace every `by ripsolve` in `target`, let Lean check the result, and say one thing per theorem. True if all are proved.
pub fn prove(root: &str, target: &str, out: &str) -> Res<(String, bool)> {
    lean_side(root);
    let src = std::fs::read_to_string(target).map_err(|e| e.to_string())?;
    // Lean's work limit is per theorem; a script has many small steps
    let at = src.match_indices('\n').map(|(i, _)| i + 1).take_while(|i| src[*i..].starts_with("import ")).last().unwrap_or(0);
    let at = at + src[at..].find('\n').ok_or("empty file")? + 1;
    let src = format!("{}set_option maxHeartbeats 4000000\nset_option autoImplicit false\n{}", &src[..at], &src[at..]);
    let mark = "by ripsolve";
    let scratch = Scratch::new(root)?;
    let dir = scratch.0.display();
    let cache = format!("{root}/.state/scripts");
    let _ = std::fs::create_dir_all(&cache);
    let stem = std::path::Path::new(target).file_stem().unwrap().to_str().unwrap().to_string();
    let probe = format!("{dir}/{stem}.probe.lean");
    let t = std::time::Instant::now();
    let times = std::env::var("RIPSOLVE_TIMES").is_ok();
    let stage = |what: &str| if times { eprintln!("{:6.1}s {what}", t.elapsed().as_secs_f64()) };
    let names: Vec<String> = src.match_indices(mark).map(|(i, _)| { let k = src[..i].rfind("theorem ").map_or(0, |k| k + 8); src[k..].split_whitespace().next().unwrap().into() }).collect();
    let error = |l: &str| -> Option<(usize, String)> { let i = l.find(": error")?; let mut c = l[..i].rsplit(':'); c.next()?; Some((c.next()?.parse().ok()?, l[i + 2..].chars().take(200).collect())) };
    let spot: Vec<usize> = src.match_indices(mark).map(|(i, _)| i).collect();
    // what a statement may depend on: all above it but the other theorems proved here, whose names no tactic uses unless they carry an attribute
    let plain = !src.contains("@[") && !src.contains("attribute ");
    let above = |n: usize| -> String {
        let (mut t, mut from) = (String::new(), 0);
        if plain { for &e in &spot[..n] { let k = src[from..e].rfind("theorem ").map_or(e, |k| from + k); t.push_str(&src[from..k]); from = e + mark.len(); } }
        t + &src[from..spot[n]]
    };
    let mut modules: Option<u64> = None;
    // the statements `want` as named steps, or Lean's complaint; from the last time if nothing that they depend on has changed
    let mut flat = |open: &str, want: &[usize]| -> Res<Result<Vec<Dump>, String>> {
        let lib = *modules.get_or_insert_with(|| modules_key(root));
        let kept: Vec<String> = want.iter().map(|n| format!("{root}/.state/dumps/{:016x}", hash(&(open, above(*n), lib, lean_side(root))))).collect();
        let mut got: Vec<Option<Dump>> = kept.iter().map(|f| std::fs::read_to_string(f).ok().and_then(|t| serde_json::from_str(&t).ok())).collect();
        let miss: Vec<usize> = (0..want.len()).filter(|i| got[*i].is_none()).collect();
        if !miss.is_empty() {
            let (mut text, mut from) = (String::new(), 0);
            for (n, &e) in spot.iter().enumerate() {
                text.push_str(&src[from..e]);
                text.push_str(&if miss.iter().any(|i| want[*i] == n) { format!("by ({open}_with tell_leaves; flat_dump; sorry)") } else { "by sorry".into() });
                from = e + mark.len();
            }
            text.push_str(&src[from..]);
            std::fs::write(&probe, text.replacen("import ", "import RipsolveDump\nimport ", 1)).map_err(|e| e.to_string())?;
            let txt = lean_run(root, &probe, false)?;
            if let Some((l, e)) = txt.lines().find_map(error) { return Ok(Err(format!("{}, nothing judged: line {} of the file: {e}\n{}", if e.contains("recursion depth") || e.contains("heartbeats") { "UNSUPPORTED: too large for the tool" } else { "invalid statement" }, l.saturating_sub(3), txt.lines().skip_while(|l| !l.contains(": error")).skip(1).take(2).map(|l| l.chars().take(160).collect::<String>()).collect::<Vec<_>>().join("\n")))); }
            let mut dumps: Vec<Dump> = vec![];
            let mut from = 0;
            for (i, _) in txt.match_indices("FLAT {") {
                let leaves = txt[from..i].match_indices("LEAF ").filter_map(|(k, _)| { let (n, t) = txt[from + k + 5..].split_once(' ')?; Some((n.into(), serde_json::Deserializer::from_str(t).into_iter::<String>().next()?.ok()?)) }).collect();
                dumps.push((serde_json::Deserializer::from_str(&txt[i + 5..]).into_iter::<V>().next().unwrap().map_err(|e| e.to_string())?, leaves));
                from = i;
            }
            if dumps.len() != miss.len() { return Err(format!("{} theorems but {} flattened statements: {}", miss.len(), dumps.len(), txt.lines().last().unwrap_or(""))); }
            let _ = std::fs::create_dir_all(format!("{root}/.state/dumps"));
            for (i, d) in miss.into_iter().zip(dumps) {
                keep_whole(&kept[i], &serde_json::to_string(&d).map_err(|e| e.to_string())?);
                got[i] = Some(d);
            }
        }
        Ok(Ok(got.into_iter().flatten().collect()))
    };
    let every: Vec<usize> = (0..names.len()).collect();
    let dumps = match flat("flatten", &every)? { Ok(d) => d, Err(e) => return Ok((e, false)) };
    stage("dump");
    let z3 = std::env::var("Z3").unwrap_or_else(|_| format!("{root}/.venv/bin/z3"));
    let mut found: Vec<(Verdict, f64)> = side_by_side(every.len(), |n, w| solve(&dumps[n].0, &z3, &dumps[n].1, &cache, "flatten", false, w))?;
    stage("solve");
    let gaps: Vec<usize> = every.iter().copied().filter(|n| matches!(found[*n].0, Verdict::Gap(_))).collect();
    if !gaps.is_empty() {
        // once more with the products multiplied out, at last with products of the known inequalities
        let wide = flat("expand", &gaps)?.unwrap_or_default();
        stage("dump with products multiplied out");
        let more = side_by_side(gaps.len(), |i, w| {
            let (d, leaf) = &dumps[gaps[i]];
            if let Some((e, leaf)) = wide.get(i) { if e != d { match solve(e, &z3, leaf, &cache, "expand", false, w)? { Verdict::Gap(_) => {} v => return Ok(v) } } }
            solve(d, &z3, leaf, &cache, "flatten", true, w)
        })?;
        for (n, (v, s)) in gaps.into_iter().zip(more) {
            // next time without the first attempt
            if let Verdict::Script(t) = &v { keep_whole(&script_file(&cache, "flatten", &dumps[n].0), t) }
            let first = std::mem::replace(&mut found[n], (v, 0.)); found[n].1 = first.1 + s; if let Verdict::Gap(_) = found[n].0 { found[n].0 = first.0 }
        }
        stage("solve again");
    }
    let (mut o, mut rest, mut say, mut all) = (String::new(), src.as_str(), vec![], true);
    let mut spans = vec![];
    for ((v, ms), who) in found.into_iter().zip(&names) {
        let i = rest.find(mark).unwrap();
        o.push_str(&rest[..i]);
        rest = &rest[i + mark.len()..];
        let from = o.lines().count();
        match v {
            Verdict::Script(s) => { o.push_str("by\n"); o.push_str(&s); say.push(format!("ok {who} {ms:.0}s")) }
            Verdict::False(s) => { all = false; o.push_str("by sorry"); say.push(format!("false {who}: {s}")) }
            Verdict::Gap(s) => { all = false; o.push_str("by sorry"); say.push(format!("gap {who}: {s}")) }
        }
        spans.push((from, o.lines().count()));
    }
    o.push_str(rest);
    // a short proof does not need the raised work limit; an unused name guard is only for judging the statement
    let short = spans.iter().all(|s| s.1 - s.0 < 40);
    for n in ["set_option autoImplicit false\n", "set_option maxHeartbeats 4000000\n"] { if n.contains("auto") || short { o = o.replacen(n, "", 1); for s in spans.iter_mut() { *s = (s.0 - 1, s.1 - 1) } } }
    let o = format!("/- Generated by ripsolve (https://github.com/aeyakovenko/ripsolve); do not edit; review the statement only.\n   Regenerate: ripsolve prove {} -/\n{o}", target.rfind("targets/").map_or_else(|| target.rsplit('/').next().unwrap(), |i| &target[i..]));
    for s in spans.iter_mut() { *s = (s.0 + 2, s.1 + 2) }
    // lean/step.py asks for all scripts and checks the finished file itself
    if std::env::var("RIPSOLVE_UNCHECKED").is_ok() { std::fs::write(out, o).map_err(|e| e.to_string())?; return Ok((say.join("\n"), all)); }
    // the helper of the project, if it is another one
    let theirs = std::env::var("RIPSOLVE_THEIRS").ok().map(std::fs::read_to_string).transpose().map_err(|e| e.to_string())?;
    // axioms of each theorem, for the check only
    let ns = src.lines().find_map(|l| l.strip_prefix("namespace ")).map(|n| format!("{}.", n.trim())).unwrap_or_default();
    let done = format!("{dir}/{stem}.check.lean");
    let others: Vec<String> = src.match_indices("\ntheorem ").map(|(i, _)| src[i + 9..].split_whitespace().next().unwrap().to_string()).filter(|n| !names.contains(n)).collect();
    let judge = |o: &str| -> Res<String> {
    std::fs::write(&done, format!("{}\n#eval LeanSVM.Verify.Hygiene.auditNamespaces [{}]\n{}", o.replacen("import ", "import LeanSVM.Verify.Hygiene\nimport ", 1),
        if ns.is_empty() { names.iter().chain(&others).map(|n| format!("\"{n}\"")).collect::<Vec<_>>().join(", ") } else { format!("\"{ns}\"") }, names.iter().chain(&others).map(|n| format!("#print axioms {ns}{n}\n")).collect::<String>())).map_err(|e| e.to_string())?;
    lean_run(root, &done, theirs.is_some())
    };
    let mut o = o;
    if let Some(t) = &theirs {
        match crate::carry::carry(&o, &mut spans, &lean_side(root).0, t) { Ok(n) => o = n, Err(d) => return Ok((format!("{}\nnothing written: this needs `{d}`, which the helper in PROJECT lacks; copy {root}/lean/Percolator/Verify/Ripsolve.lean there and rebuild", say.join("\n")), false)) }
    }
    let txt = judge(&o)?;
    stage("Lean check");
    let standard = |ax: &str| ax.starts_with("does not depend") || ax.starts_with("depends on axioms") && ax.split('[').nth(1).is_some_and(|l| l.trim_end_matches(']').split(", ").all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)));
    let axioms = |who: &str| txt.split(&format!("'{ns}{who}' ")).nth(1).map(|a| a.split_inclusive(|c| c == ']' || c == '\'').next().unwrap_or("").split_whitespace().collect::<Vec<_>>().join(" ")).unwrap_or("was not accepted".into());
    if all { for who in &others { let ax = axioms(who); if !standard(&ax) { all = false; say.push(format!("gap {who}, not written by the tool: Lean says it {ax}")) } } }
    for (i, who) in names.iter().enumerate() {
        if !say[i].starts_with("ok") { continue; }
        let ax = txt.split(&format!("'{ns}{who}' ")).nth(1).map(|a| a.split_inclusive(|c| c == ']' || c == '\'').next().unwrap_or("").split_whitespace().collect::<Vec<_>>().join(" ")).unwrap_or("was not accepted".into());
        let bad = txt.lines().filter_map(error).map(|e| (e.0 - 1, e.1)).find(|e| e.0 > spans[i].0.saturating_sub(1) && e.0 <= spans[i].1);
        if let Some((l, e)) = &bad { all = false; say[i] = format!("gap {who}: z3 agrees but Lean could not replay one step: {}\n  {}", o.lines().nth(l - 1).unwrap_or("").trim(), e.lines().next().unwrap_or("")); }
        else if !(ax.starts_with("does not depend") || ax.starts_with("depends on axioms") && ax.split('[').nth(1).is_some_and(|l| l.trim_end_matches(']').split(", ").all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a)))) { all = false; say[i] = match txt.lines().find_map(error) { Some((l, e)) if ax == "was not accepted" => format!("gap {who}: Lean rejects the file outside the proof: {} ({e})", o.lines().nth(l - 1).unwrap_or("").trim()), _ => format!("gap {who}: Lean says it {ax}") } }
    }
    if let (true, Some(e)) = (all, txt.lines().find_map(error)) { all = false; say.push(format!("gap: Lean or its audit rejects line {}: {}", e.0 - 1, e.1)) }
    if all { if let Some(d) = std::path::Path::new(out).parent() { let _ = std::fs::create_dir_all(d); } std::fs::write(out, o).map_err(|e| e.to_string())?; }
    say.push(format!("{:.0}s{}", t.elapsed().as_secs_f64(), if all { format!(", checked by Lean: {out}") } else { ", nothing written".into() }));
    Ok((say.join("\n"), all))
}

/// Which hypotheses (binders `(h.. : ..)`) can go: every theorem again, once without each, judged together.
pub fn needed(root: &str, target: &str) -> Res<String> {
    let src = std::fs::read_to_string(target).map_err(|e| e.to_string())?;
    let (mut out, mut names, mut rest) = (String::new(), vec![], src.as_str());
    let mut by_hand: Vec<String> = vec![];
    while let Some(i) = rest.find("theorem ") {
        // a theorem proved by hand stays as it is
        let stop = rest[i + 8..].find("theorem ").map_or(rest.len(), |k| i + 8 + k);
        let Some(end) = rest[i..stop].find("by ripsolve").map(|k| k + i + 11) else {
            if out.is_empty() { out.push_str(rest[..i].rfind("/--").map_or(&rest[..i], |k| &rest[..k])) } else { by_hand.push(rest[i + 8..].split_whitespace().next().unwrap().to_string()) }
            rest = &rest[stop..];
            continue;
        };
        let (head, thm) = (&rest[..i], &rest[i..end]);
        if out.is_empty() { out.push_str(head.rfind("/--").map_or(head, |k| &head[..k])) }
        let who = thm[8..].split_whitespace().next().unwrap();
        let (mut depth, mut from) = (0, 0);
        for (k, c) in thm.char_indices() {
            if "([{".contains(c) { if depth == 0 { from = k } depth += 1; }
            if ")]}".contains(c) {
                depth -= 1;
                if depth == 0 && (thm[from..].starts_with("(h") || thm[from..].starts_with("(_h")) {
                    let h = thm[from + 1..k].split(':').next().unwrap().trim();
                    out.push_str(&format!("{}{}\n", thm[..from].replacen(who, &format!("{who}_without_{h}"), 1), &thm[k + 1..]));
                    names.push((format!("{who}_without_{h}"), who, h));
                }
            }
            if depth == 0 && c == ':' { break; }
        }
        rest = &rest[end..];
    }
    if names.is_empty() { return Ok("no hypotheses".into()); }
    if let Some(ns) = src.lines().find(|l| l.starts_with("namespace ")) { out.push_str(&format!("end {}\n", &ns[10..])) }
    let scratch = Scratch::new(root)?;
    let file = format!("{}/{}.needed.lean", scratch.0.display(), std::path::Path::new(target).file_stem().unwrap().to_str().unwrap());
    std::fs::write(&file, out).map_err(|e| e.to_string())?;
    let (t, _) = prove(root, &file, &format!("{file}.out"))?;
    if t.starts_with("invalid") { return Err(t); }
    let idle: Vec<String> = names.iter().filter(|n| t.lines().any(|l| l.starts_with(&format!("ok {} ", n.0)))).map(|n| format!("{} of {}", n.2, n.1)).collect();
    Ok(if idle.is_empty() { "every hypothesis is needed, or the tool cannot do without it".into() } else { format!("not needed: {}", idle.join(", ")) } + &if by_hand.is_empty() { String::new() } else { format!("; not looked at: {}", by_hand.join(", ")) })
}
