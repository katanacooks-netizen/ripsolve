//! The question database: promises, invariants, per-op preservation questions; status and cached answers.
use crate::ir::*;
use crate::parse::*;
use crate::search::*;
use crate::smt::*;
use crate::vc::*;
use serde_json::{json, Map, Value};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::time::Instant;

pub const ENGINE: &str = "r1";
pub const THREADS: usize = 4;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum St { Proved, False, Undecided }
#[derive(Clone)]
pub struct Node {
    pub name: String, pub st: St, pub goal: Goal, pub uses: Vec<String>, pub state: Option<Vec<u64>>,
    pub trace: Option<Vec<Step>>, pub why: &'static str, pub kids: Vec<String>, pub ms: f64,
}
/// One transaction: op, acting account, arguments, state after it (state variables only).
#[derive(Clone)]
pub struct Step { pub op: Option<usize>, pub second: bool, pub args: Vec<u64>, pub st: Vec<u64> }
#[derive(Clone)]
pub struct Verdict { pub text: String, pub v: &'static str, pub why: String, pub op: Option<usize>, pub state: Option<Vec<u64>>, pub trace: Option<Vec<Step>> }

pub struct Worker { z: Z3, enc: Enc, items: Vec<Option<String>> }
pub struct Engine {
    pub g: Goals, pub reach: Reach, pub trans: Vec<Trans>, pub exec: Vec<Exec>, pub setup_ms: f64,
    work: Vec<Worker>, hunt: HashMap<usize, Worker>, sup: Vec<HashMap<Id, BTreeSet<Sym>>>, z3: String, bv: bool,
}
#[derive(Default, Clone)]
pub struct Prof { pub eval: f64, pub solve: f64, pub queries: usize, pub states: u64, pub hits: usize, pub misses: usize }
enum Ans2 { Proved(Vec<String>), Open(Option<Vec<u64>>, bool) } // state; true = solver gave up

fn new_worker(z3: &str, c: &Ctx, p: &Program, exact: bool) -> Worker {
    let mut z = Z3::new(z3, if exact { 1500 } else { 4000 });
    let mut enc = Enc::new(p.bv, c.kinds_all(p), exact, &mut z);
    enc.bounds(&mut z, &c.base);
    Worker { z, enc, items: vec![None; c.items.len()] }
}

impl Engine {
    pub fn new(p: &Program, sums: Vec<Id>, z3: &str) -> Res<Engine> {
        let t = Instant::now();
        let g = Goals::new(p, sums)?;
        let reach = Reach::new(p, &g, 700, 60_000, 7);
        let exec: Vec<Exec> = g.ctx.iter().map(|c| Exec::new(p, c, &[])).collect();
        // symbols and expressions live on this thread; building the pools only reads compiled code
        let trans = (0..g.ctx.len()).map(|c| Trans::new(p, &g, c, &reach, if c < p.ops.len() { 40_000 } else { 10_000 }, 150, 11 + c as u64)).collect();
        let work = g.ctx.iter().map(|c| new_worker(z3, c, p, false)).collect();
        let sup = g.ctx.iter().map(|_| HashMap::new()).collect();
        Ok(Engine { g, reach, trans, exec, work, hunt: HashMap::new(), sup, z3: z3.into(), bv: p.bv, setup_ms: t.elapsed().as_secs_f64() * 1e3 })
    }

    /// Base variables a term depends on, looking through definitions.
    fn support(&mut self, c: usize, e: Id) -> BTreeSet<Sym> {
        if let Some(s) = self.sup[c].get(&e) { return s.clone(); }
        let n = node(e);
        let r = if n.op == Op::Var {
            let d = self.g.ctx[c].items.iter().find_map(|i| match i { It::Let(s, x) if *s as u64 == n.x => Some(*x), _ => None });
            match d { Some(d) => self.support(c, d), None => [n.x as Sym].into() }
        } else { kids(e).into_iter().flat_map(|k| self.support(c, k)).collect() };
        self.sup[c].insert(e, r.clone());
        r
    }
    /// Literals for the facts of context c before `upto`; `only`: just those about these base variables.
    fn facts(&mut self, c: usize, upto: usize, only: Option<&BTreeSet<Sym>>, exact: bool) -> Vec<(String, String)> {
        let mut out = vec![];
        for i in 0..upto {
            let (l, e, is_let) = match self.g.ctx[c].items[i].clone() { It::Let(s, e) => ("def".to_string(), mk(Op::Eq, &[var(s), e]), Some(e)), It::Asm(l, e, _) => (l, e, None) };
            if let Some(o) = only { let s = self.support(c, is_let.unwrap_or(e)); if !s.is_subset(o) { continue; } }
            let w = if exact { self.hunt.get_mut(&c).unwrap() } else { &mut self.work[c] };
            if w.items[i].is_none() { w.items[i] = Some(w.enc.lit(&mut w.z, e)) }
            out.push((w.items[i].clone().unwrap(), l));
        }
        out
    }
    fn model(&mut self, c: usize, exact: bool) -> Vec<u64> {
        let t: Vec<String> = self.g.ctx[c].base.iter().map(|b| format!("v{}", b.0)).collect();
        let w = if exact { self.hunt.get_mut(&c).unwrap() } else { &mut self.work[c] };
        w.z.values(&t).into_iter().map(|v| v.min(MAX as u128) as u64).collect()
    }
    fn shrunk(&self, c: usize, upto: usize, invs: &[(String, Id)], goal: Id, s: &[u64]) -> Option<Vec<u64>> {
        let mut es: Vec<Id> = invs.iter().map(|x| x.1).collect();
        es.push(goal);
        let (x, r) = self.exec[c].with(&es);
        shrink(&x, upto, &r[..r.len() - 1], r[r.len() - 1], s)
    }

    fn ask(&mut self, p: &Program, c: usize, upto: usize, invs: &[(String, Id)], goal: Id, pf: &mut Prof) -> Ans2 {
        // 1. a stored concrete transition that breaks it
        let t = Instant::now();
        let full = upto == self.g.ctx[c].items.len();
        if full {
            let mut es: Vec<Id> = invs.iter().map(|x| x.1).collect();
            es.push(goal);
            let (x, r) = self.exec[c].with(&es);
            let (b, ok) = self.trans[c].eval(&x, &r);
            pf.states += self.trans[c].n as u64;
            let hit = (0..ok.len()).find_map(|w| { let m = b[..b.len() - 1].iter().fold(ok[w], |a, x| a & x[w]) & !b[b.len() - 1][w]; (m != 0).then(|| w * 64 + m.trailing_zeros() as usize) });
            pf.eval += t.elapsed().as_secs_f64() * 1e3;
            if let Some(i) = hit { return Ans2::Open(self.shrunk(c, upto, invs, goal, &self.trans[c].get(i)), false); }
        }
        // 2. solver: first only the facts about the variables in question, then all of them
        let ng = mk(Op::Not, &[goal]);
        let mut sup = self.support(c, goal);
        for i in invs { let s = self.support(c, i.1); if !s.is_disjoint(&sup) { sup.extend(s) } }
        let mut last = Ans::Unknown;
        for slice in [true, false] {
            let f = self.facts(c, upto, slice.then_some(&sup), false);
            let w = &mut self.work[c];
            let mut lab: HashMap<String, String> = f.into_iter().collect();
            for (n, e) in invs { let l = w.enc.lit(&mut w.z, *e); lab.insert(l, format!("invariant {n}")); }
            let g = w.enc.lit(&mut w.z, ng);
            let ls: Vec<String> = lab.keys().cloned().chain([g]).collect();
            let m0 = w.z.ms;
            last = w.z.check(&ls);
            pf.solve += w.z.ms - m0;
            pf.queries += 1;
            if last == Ans::Unsat {
                let mut u: Vec<String> = w.z.core().iter().filter_map(|l| lab.get(l)).filter(|l| *l != "def").cloned().collect();
                u.sort();
                u.dedup();
                return Ans2::Proved(u);
            }
        }
        if last == Ans::Sat { let m = self.model(c, false); if let Some(s) = self.shrunk(c, upto, invs, goal, &m) { if full { self.trans[c].push(&s) } return Ans2::Open(Some(s), false); } }
        // 3. the abstract state was not real: ask again with the exact meaning of mulDiv
        if !self.hunt.contains_key(&c) { let w = new_worker(&self.z3, &self.g.ctx[c], p, true); self.hunt.insert(c, w); }
        let f = self.facts(c, upto, None, true);
        let w = self.hunt.get_mut(&c).unwrap();
        let mut ls: Vec<String> = f.into_iter().map(|x| x.0).collect();
        for (_, e) in invs { ls.push(w.enc.lit(&mut w.z, *e)) }
        ls.push(w.enc.lit(&mut w.z, ng));
        let m0 = w.z.ms;
        let r = w.z.check(&ls);
        pf.solve += w.z.ms - m0;
        pf.queries += 1;
        if r == Ans::Sat { let m = self.model(c, true); if let Some(s) = self.shrunk(c, upto, invs, goal, &m) { return Ans2::Open(Some(s), false); } }
        Ans2::Open(None, last == Ans::Unknown)
    }

    pub fn steps(&self, i: usize) -> Vec<Step> {
        self.reach.trace(i).into_iter().map(|k| { let f = &self.reach.from[k]; Step { op: (f.parent != u32::MAX).then_some(f.op as usize), second: f.second, args: f.args.clone(), st: self.reach.state(k) } }).collect()
    }
    fn next_state(&self, p: &Program, c: usize, second: bool, parent: usize, args: &[u64]) -> Vec<u64> {
        let nv = self.reach.vars.len();
        let x = &self.exec[c];
        let mut f = x.file();
        for k in 0..nv { f[x.base[k].0 as usize] = [self.reach.st[if second { self.reach.swap[k] } else { k }][parent] as i128; LANES] }
        for (k, a) in args.iter().enumerate() { f[x.base[nv + self.g.sums.len() + k].0 as usize] = [*a as i128; LANES] }
        run(&x.code, &mut f, x.bv);
        let _ = p;
        (0..nv).map(|k| { let k2 = if second { self.reach.swap[k] } else { k }; let v = &self.reach.vars[k2]; f[x.regs.reg[&self.g.ctx[c].post.get(v).copied().unwrap_or(crate::ir::v(v))] as usize][0] as u64 }).collect()
    }
}

pub struct DB {
    pub name: String, pub root: String, pub p: Program, pub e: Engine, pub accepted: Vec<(String, String)>, pub src: (String, String),
    cache: Map<String, Value>, pub feeds: Vec<Value>, pub last: Vec<(String, Verdict)>, pub prof: Prof, pub known: Vec<Node>, z3: String,
}
fn hash(s: &str) -> String {
    let h = |k: u8| { let mut h = std::collections::hash_map::DefaultHasher::new(); k.hash(&mut h); s.hash(&mut h); h.finish() };
    format!("{:016x}{:016x}", h(1), h(2))
}
fn step_json(t: &[Step]) -> Value { json!(t.iter().map(|s| json!([s.op, s.second, s.args, s.st])).collect::<Vec<_>>()) }
fn nums(v: &Value) -> Vec<u64> { v.as_array().map(|a| a.iter().filter_map(|x| x.as_u64()).collect()).unwrap_or_default() }

impl DB {
    pub fn read(root: &str, name: &str) -> Res<(String, String)> {
        let r = |x: &str| std::fs::read_to_string(format!("{root}/programs/{name}.{x}")).map_err(|e| format!("programs/{name}.{x}: {e}"));
        Ok((r("lp")?, r("spec")?))
    }
    pub fn open(root: &str, name: &str, fresh: bool) -> Res<DB> {
        let src = Self::read(root, name)?;
        let p = Program::parse(&src.0, &src.1)?;
        let z3 = format!("{root}/.venv/bin/z3");
        let e = Engine::new(&p, Goals::sums_of(&p, &[]), &z3)?;
        let s: Value = if fresh { json!({}) } else { std::fs::read_to_string(format!("{root}/.state/{name}.json")).ok().and_then(|s| serde_json::from_str(&s).ok()).unwrap_or(json!({})) };
        let mut db = DB { name: name.into(), root: root.into(), p, e, src, z3, known: vec![], last: vec![], prof: Prof::default(),
            accepted: s["accepted"].as_array().map(|a| a.iter().map(|x| (x[0].as_str().unwrap().into(), x[1].as_str().unwrap().into())).collect()).unwrap_or_default(),
            cache: s["cache"].as_object().cloned().unwrap_or_default(), feeds: s["feeds"].as_array().cloned().unwrap_or_default() };
        // an accepted invariant is only as good as the rules it was proved for: check them again, all together
        let old = std::mem::take(&mut db.accepted);
        let texts: Vec<String> = old.iter().map(|(n, t)| format!("{n}: {t}")).collect();
        db.feed(&texts, "load", false)?;
        Ok(db)
    }
    pub fn save(&self) {
        let v = json!({"accepted": self.accepted, "cache": self.cache, "feeds": self.feeds});
        let f = format!("{}/.state/{}.json", self.root, self.name);
        let _ = std::fs::write(format!("{f}.tmp"), v.to_string()).and_then(|_| std::fs::rename(format!("{f}.tmp"), &f));
    }
    fn invs(&self) -> Res<Vec<(String, Id)>> { self.accepted.iter().map(|(n, t)| Ok((n.clone(), self.p.spec_expr(t)?))).collect() }

    /// Cached answer to one question.
    fn question(&mut self, name: &str, goal: Goal, invs: &[(String, Id)]) -> Res<Node> {
        let c = goal.ctx;
        let pre: Vec<(String, Id)> = invs.iter().map(|(n, e)| Ok((n.clone(), self.e.g.pre(&self.p, *e)?))).collect::<Res<_>>()?;
        let mut key = format!("{ENGINE}|{RLIMIT}|{}|{}", self.p.bv, show(goal.e));
        for b in &self.e.g.ctx[c].base { key += &format!("|{}:{:?}", name_of(b.0), b.1) }
        for it in &self.e.g.ctx[c].items[..goal.upto] { key += &match it { It::Let(s, e) => format!("|{}={}", name_of(*s), show(*e)), It::Asm(_, e, _) => format!("|{}", show(*e)) } }
        let mut iv: Vec<String> = pre.iter().map(|x| format!("{}~{}", x.0, show(x.1))).collect();
        iv.sort();
        let key = hash(&(key + &iv.join("|")));
        let mut n = Node { name: name.into(), st: St::Undecided, goal: goal.clone(), uses: vec![], state: None, trace: None, why: "", kids: vec![], ms: 0. };
        if !self.cache.contains_key(&key) {
            self.prof.misses += 1;
            let t = Instant::now();
            let mut pf = std::mem::take(&mut self.prof);
            let a = self.e.ask(&self.p, c, goal.upto, &pre, goal.e, &mut pf);
            self.prof = pf;
            let v = match a { Ans2::Proved(u) => json!({"s": "P", "u": u}), Ans2::Open(s, g) => json!({"s": "U", "x": s, "g": g}) };
            let mut v = v;
            v["ms"] = json!((t.elapsed().as_secs_f64() * 1e4).round() / 10.);
            self.cache.insert(key.clone(), v);
        } else { self.prof.hits += 1 }
        let v = &self.cache[&key];
        n.ms = v["ms"].as_f64().unwrap_or(0.);
        if v["s"] == "P" { n.st = St::Proved; n.uses = v["u"].as_array().unwrap().iter().map(|x| x.as_str().unwrap().into()).collect() }
        else {
            n.state = v["x"].is_array().then(|| nums(&v["x"]));
            n.why = if n.state.is_some() { "a state is not ruled out" } else if v["g"] == true { "the solver gave up" } else { "not ruled out by the mulDiv facts, and no exact state was found" };
        }
        Ok(n)
    }

    pub fn nodes(&mut self) -> Res<Vec<Node>> {
        let invs = self.invs()?;
        let mut out = vec![];
        for goal in self.e.g.goals(&self.p)? {
            let mut n = self.question(&goal.name.clone(), goal.clone(), &invs)?;
            if n.st == St::Undecided {
                let hit = if goal.always.is_some() { self.e.reach.violates_state(&self.p, &self.e.g, &[goal.e])[0].map(|i| self.e.steps(i)) }
                    else if goal.name.contains(".nowrap.") {
                        self.e.reach.wraps.get(&(goal.ctx, goal.upto)).cloned().map(|(pa, sec, args)| { let mut t = self.e.steps(pa); let st = self.e.next_state(&self.p, goal.ctx, sec, pa, &args); t.push(Step { op: Some(goal.ctx), second: sec, args, st }); t })
                    } else { self.e.reach.violates_op(&self.p, &self.e.g, goal.ctx, &[goal.e])[0].map(|i| self.e.steps(i)) };
                if let Some(t) = hit { n.st = St::False; n.trace = Some(t) }
                else if let Some(k) = goal.always {
                    let (_, pn, e, _) = self.p.promises[k].clone();
                    let mut plus = invs.clone();
                    if !plus.iter().any(|x| x.1 == e) { plus.push((pn, e)) }
                    for c in (0..self.p.ops.len()).chain([self.e.g.init]) {
                        let g = Goal { name: format!("{}@{}", n.name, self.e.g.ctx[c].name), ctx: c, e: self.e.g.post(&self.p, c, e)?, upto: self.e.g.ctx[c].items.len(), invs: true, always: None };
                        let kid = self.question(&g.name.clone(), g, if c == self.e.g.init { &[] } else { &plus })?;
                        n.kids.push(kid.name.clone());
                        out.push(kid);
                    }
                }
            }
            out.push(n);
        }
        self.known = out.clone();
        Ok(out)
    }

    /// How much one has to look at: facts about the variables of the goal.
    pub fn size(&mut self, n: &Node) -> usize {
        let s = self.e.support(n.goal.ctx, n.goal.e);
        let items = self.e.g.ctx[n.goal.ctx].items[..n.goal.upto].to_vec();
        items.iter().filter(|i| matches!(i, It::Asm(_, e, _) if self.e.support(n.goal.ctx, *e).is_subset(&s))).count()
    }

    pub fn feed(&mut self, texts: &[String], source: &str, keep_all: bool) -> Res<Value> {
        let t0 = Instant::now();
        self.prof = Prof::default();
        let mut verdict: Vec<(String, Verdict)> = vec![];
        let mut cand: Vec<(String, String, Id)> = vec![];
        let acc = self.invs()?;
        let mut used: HashSet<String> = acc.iter().map(|x| x.0.clone()).collect();
        // always tried too: each `always` promise as its own invariant, and "a history flag is set when its condition holds"
        for (o, n, e, t) in &self.p.promises { if o == "always" && used.insert(n.clone()) { cand.push((n.clone(), t.clone(), *e)) } }
        for (h, k, t) in &self.p.history { if let Hist::Now(e) = k { let n = format!("{}_set", h.split('.').next_back().unwrap()); if used.insert(n.clone()) { cand.push((n, format!("({t}) ==> {h}"), mk(Op::Imp, &[*e, crate::ir::v(h)]))) } } }
        for (i, s) in texts.iter().enumerate() {
            let s = s.trim().strip_prefix("invariant ").unwrap_or(s.trim());
            let (mut n, src) = match s.split_once(':') { Some((n, e)) if n.trim().chars().all(|c| c.is_alphanumeric() || c == '_') => (n.trim().to_string(), e.trim().to_string()), _ => (format!("c{}", i + 1), s.to_string()) };
            let e = self.p.spec_expr(&src).and_then(|e| if has(e, Op::Old) { Err("old() is not allowed: an invariant speaks about one state".into()) } else if self.p.kind(e, &HashMap::new())? != Kind::Bool { Err("not a true/false statement".into()) } else { Ok(e) });
            if let Ok(e) = &e { if acc.iter().any(|x| x.1 == *e) || cand.iter().any(|x| x.2 == *e) { continue; } }
            while !used.insert(n.clone()) { n.push('_') }
            match e { Ok(e) => cand.push((n, src, e)), Err(x) => verdict.push((n, Verdict { text: src, v: "REJECTED", why: x, op: None, state: None, trace: None })) }
        }
        let sums = Goals::sums_of(&self.p, &cand.iter().map(|x| x.2).chain(acc.iter().map(|x| x.1)).collect::<Vec<_>>());
        if sums.iter().any(|s| !self.e.g.sums.contains(s)) { self.e = Engine::new(&self.p, sums, &self.z3)? }
        let t1 = Instant::now();
        let (p, eng) = (&self.p, &mut self.e);
        let nctx = p.ops.len();
        let mut alive: Vec<bool> = vec![true; cand.len()];
        let mut dead: Vec<Option<Verdict>> = vec![None; cand.len()];
        let mut kill = |alive: &mut Vec<bool>, i: usize, v: &'static str, why: String, op: Option<usize>, state: Option<Vec<u64>>, trace: Option<Vec<Step>>| { alive[i] = false; dead[i] = Some(Verdict { text: cand[i].1.clone(), v, why, op, state, trace }) };
        // 1. reachable states
        let pre: Vec<Id> = cand.iter().map(|x| eng.g.pre(p, x.2)).collect::<Res<_>>()?;
        for (i, h) in eng.reach.violates_state(p, &eng.g, &pre).into_iter().enumerate() {
            if let Some(s) = h { let t = eng.steps(s); kill(&mut alive, i, "FALSE", format!("false after {} transaction(s)", t.len() - 1), None, None, Some(t)) }
        }
        self.prof.states += eng.reach.len() as u64;
        let t_reach = t1.elapsed().as_secs_f64() * 1e3;
        // 2. stored transitions: row kills c if every live candidate and accepted invariant holds before and c fails after
        let t2 = Instant::now();
        let accpre: Vec<Id> = acc.iter().map(|x| eng.g.pre(p, x.1)).collect::<Res<_>>()?;
        let post: Vec<Vec<Id>> = (0..=nctx).map(|c| cand.iter().map(|x| eng.g.post(p, c, x.2)).collect::<Res<_>>()).collect::<Res<_>>()?;
        let live: Vec<usize> = (0..cand.len()).filter(|i| alive[*i]).collect();
        let jobs: Vec<(Exec, Vec<u32>)> = (0..nctx).map(|c| {
            let es: Vec<Id> = accpre.iter().copied().chain(live.iter().map(|i| pre[*i])).chain(live.iter().map(|i| post[c][*i])).collect();
            eng.exec[c].with(&es)
        }).collect();
        let tr = &eng.trans;
        let bits: Vec<(Vec<Vec<u64>>, Vec<u64>)> = par(jobs.iter().enumerate().collect(), |(c, (x, r))| tr[c].eval(x, r));
        for t in &eng.trans[..nctx] { self.prof.states += t.n as u64 }
        loop {
            let mut any = false;
            for (c, (b, ok)) in bits.iter().enumerate() {
                let (na, nl) = (acc.len(), live.len());
                for w in 0..ok.len() {
                    let mut m = b[..na].iter().fold(ok[w], |a, x| a & x[w]);
                    for (k, i) in live.iter().enumerate() { if alive[*i] { m &= b[na + k][w] } }
                    if m == 0 { continue; }
                    for (k, i) in live.iter().enumerate() { if alive[*i] {
                        let bad = m & !b[na + nl + k][w];
                        if bad != 0 { any = true; kill(&mut alive, *i, "UNDECIDED", String::new(), Some(c), Some(eng.trans[c].get(w * 64 + bad.trailing_zeros() as usize)), None) }
                    } }
                }
            }
            if !any { break; }
        }
        let t_trans = t2.elapsed().as_secs_f64() * 1e3;
        self.prof.eval += t_reach + t_trans;
        // 3. solver, one long-lived process per op, all survivors together (Houdini)
        let t3 = Instant::now();
        let live: Vec<usize> = (0..cand.len()).filter(|i| alive[*i]).collect();
        let mut hj = vec![];
        for c in 0..=nctx {
            let is_init = c == nctx;
            let mut only: BTreeSet<Sym> = Default::default();
            for i in &live { let s = eng.support(c, post[c][*i]); only.extend(s); if !is_init { let s = eng.support(c, pre[*i]); only.extend(s) } }
            for a in &accpre { let s = eng.support(c, *a); only.extend(s) }
            let n = eng.g.ctx[c].items.len();
            let base: Vec<Vec<String>> = [Some(&only), None].into_iter().map(|o| eng.facts(c, n, o, false).into_iter().map(|x| x.0).collect()).collect();
            let w = &mut eng.work[c];
            let mut fixed = vec![];
            if !is_init { for a in &accpre { fixed.push(w.enc.lit(&mut w.z, *a)) } }
            let pl: Vec<Option<String>> = live.iter().map(|i| (!is_init).then(|| w.enc.lit(&mut w.z, pre[*i]))).collect();
            let po: Vec<String> = live.iter().map(|i| w.enc.term(&mut w.z, post[c][*i])).collect();
            hj.push((base, fixed, pl, po));
        }
        let mut al: Vec<bool> = live.iter().map(|_| true).collect();
        let vars: Vec<Vec<String>> = eng.g.ctx.iter().map(|c| c.base.iter().map(|b| format!("v{}", b.0)).collect()).collect();
        let solve0: f64 = eng.work.iter().map(|w| w.z.ms).sum();
        let q0: usize = eng.work.iter().map(|w| w.z.n).sum();
        static UNIQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let mut quiet = vec![false; nctx + 1];
        while !quiet.iter().all(|x| *x) && al.iter().any(|x| *x) {
            let work: Vec<(usize, &mut Worker)> = eng.work.iter_mut().enumerate().take(nctx + 1).filter(|(c, _)| !quiet[*c]).collect();
            let res: Vec<(usize, Vec<(usize, Option<Vec<u64>>)>)> = par(work, |(c, w)| {
                let (base, fixed, pl, po) = &hj[c];
                let (mut a, mut out) = (al.clone(), vec![]);
                while a.iter().any(|x| *x) {
                    let on: Vec<usize> = (0..a.len()).filter(|i| a[*i]).collect();
                    let block = |w: &mut Worker, ids: &[usize]| {
                        let q = format!("q{}", UNIQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
                        w.z.say(&format!("(declare-const {q} Bool)(assert (=> {q} (or false {})))", ids.iter().map(|i| format!("(not {})", po[*i])).collect::<Vec<_>>().join(" ")));
                        let mut r = Ans::Unknown;
                        for b in base {
                            let ls: Vec<String> = b.iter().chain(fixed).cloned().chain(on.iter().filter_map(|i| pl[*i].clone())).chain([q.clone()]).collect();
                            r = w.z.check(&ls);
                            if r == Ans::Unsat { break; }
                        }
                        r
                    };
                    match block(w, &on) {
                        Ans::Unsat => break,
                        Ans::Sat => {
                            let m: Vec<u64> = w.z.values(&vars[c]).into_iter().map(|v| v.min(MAX as u128) as u64).collect();
                            let v = w.z.values(&on.iter().map(|i| po[*i].clone()).collect::<Vec<_>>());
                            let k: Vec<usize> = on.iter().zip(v).filter(|x| x.1 == 0).map(|x| *x.0).collect();
                            if k.is_empty() { for i in on { a[i] = false; out.push((i, None)) } }
                            for i in k { a[i] = false; out.push((i, Some(m.clone()))) }
                        }
                        Ans::Unknown => { // too hard as a block: one by one
                            let bad: Vec<usize> = on.iter().copied().filter(|i| block(w, &[*i]) != Ans::Unsat).collect();
                            if bad.is_empty() { break; }
                            for i in bad { a[i] = false; out.push((i, None)) }
                        }
                    }
                }
                (c, out)
            });
            let mut any = false;
            for (c, r) in res {
                quiet[c] = true;
                for (k, m) in r { if al[k] {
                    al[k] = false;
                    any = true;
                    if c == nctx { kill(&mut alive, live[k], "FALSE", "false in an initial state".into(), None, m, None) }
                    else { kill(&mut alive, live[k], "UNDECIDED", String::new(), Some(c), m, None) }
                } }
            }
            if any { for c in 0..nctx { quiet[c] = false } }
        }
        self.prof.solve += eng.work.iter().map(|w| w.z.ms).sum::<f64>() - solve0;
        self.prof.queries += eng.work.iter().map(|w| w.z.n).sum::<usize>() - q0;
        let t_houd = t3.elapsed().as_secs_f64() * 1e3;
        // keep what was asked for, or only what some promise needs
        let kept: Vec<usize> = (0..cand.len()).filter(|i| alive[*i]).collect();
        let before = self.accepted.clone();
        for i in &kept { self.accepted.push((cand[*i].0.clone(), cand[*i].1.clone())) }
        let t4 = Instant::now();
        let need = self.needed()?;
        self.accepted = before.into_iter().chain(kept.iter().filter(|i| keep_all || need.contains(&cand[**i].0)).map(|i| (cand[*i].0.clone(), cand[*i].1.clone()))).collect();
        let nodes = self.nodes()?;
        let t_nodes = t4.elapsed().as_secs_f64() * 1e3;
        for (i, c) in cand.iter().enumerate() {
            verdict.push((c.0.clone(), match dead[i].take() {
                None => Verdict { text: c.1.clone(), v: "INVARIANT", why: "true at the start and preserved by every op, together with the others kept".into(), op: None, state: None, trace: None },
                Some(mut v) => { if let Some(o) = v.op { v.why = format!("not shown to be preserved by {}", self.p.ops[o].0) } v }
            }));
        }
        let mut counts = Map::new();
        for v in &verdict { let c = counts.entry(v.1.v).or_insert(json!(0)); *c = json!(c.as_u64().unwrap() + 1) }
        let r1 = |x: f64| (x * 10.).round() / 10.;
        let total = t0.elapsed().as_secs_f64() * 1e3;
        let rec = json!({"source": source, "n": texts.len(), "candidates": if texts.len() <= 60 { json!(texts) } else { json!(null) }, "counts": counts,
            "ms": {"total": r1(total), "states": r1(t_reach), "transitions": r1(t_trans), "houdini": r1(t_houd), "nodes": r1(t_nodes), "in_solver": r1(self.prof.solve), "engine_setup": r1(self.e.setup_ms)},
            "solver_queries": self.prof.queries, "concrete_states": self.prof.states, "cache": [self.prof.hits, self.prof.misses],
            "kept": kept.iter().map(|i| cand[*i].0.clone()).collect::<Vec<_>>(), "needed": need,
            "verdicts": if verdict.len() <= 80 { json!(verdict.iter().map(|v| (v.0.clone(), json!(v.1.v))).collect::<Map<_, _>>()) } else { json!(null) },
            "open": nodes.iter().filter(|n| n.st == St::Undecided && !n.name.contains('@')).map(|n| n.name.clone()).collect::<Vec<_>>(),
            "false": nodes.iter().filter(|n| n.st == St::False).map(|n| n.name.clone()).collect::<Vec<_>>(),
            "at": std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs()});
        self.last = verdict;
        if source != "load" || self.feeds.is_empty() { self.feeds.push(rec.clone()) }
        self.save();
        Ok(rec)
    }

    /// Invariants reached from the promises through the facts each proof used.
    fn needed(&mut self) -> Res<Vec<String>> {
        let invs = self.invs()?;
        let uses = |n: &Node| n.uses.iter().filter_map(|u| u.strip_prefix("invariant ").map(String::from)).collect::<Vec<_>>();
        let mut todo = vec![];
        for g in self.e.g.goals(&self.p)? { let n = self.question(&g.name.clone(), g, &invs)?; todo.extend(uses(&n)) }
        let mut want: Vec<String> = vec![];
        while let Some(n) = todo.pop() {
            if want.contains(&n) { continue; }
            let e = invs.iter().find(|x| x.0 == n).unwrap().1;
            want.push(n);
            for c in 0..self.p.ops.len() {
                let g = Goal { name: String::new(), ctx: c, e: self.e.g.post(&self.p, c, e)?, upto: self.e.g.ctx[c].items.len(), invs: true, always: None };
                let q = self.question("", g, &invs)?;
                todo.extend(uses(&q));
            }
        }
        want.sort();
        Ok(want)
    }
    pub fn shrink_verdict(&mut self, v: &Verdict) -> Option<Vec<u64>> {
        let (c, s) = (v.op?, v.state.as_ref()?);
        let e = self.p.spec_expr(&v.text).ok()?;
        let mut inv = vec![(String::new(), self.e.g.pre(&self.p, e).ok()?)];
        for (n, x) in self.invs().ok()? { inv.push((n, self.e.g.pre(&self.p, x).ok()?)) }
        let post = self.e.g.post(&self.p, c, e).ok()?;
        self.e.shrunk(c, self.e.g.ctx[c].items.len(), &inv, post, s)
    }
}
pub fn name_of(s: Sym) -> String { name(s) }

/// At most THREADS at a time, results in order.
fn par<T: Send, R: Send>(jobs: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
    let mut out = vec![];
    let mut it = jobs.into_iter().peekable();
    while it.peek().is_some() {
        let ch: Vec<T> = it.by_ref().take(THREADS).collect();
        out.extend(std::thread::scope(|s| { let h: Vec<_> = ch.into_iter().map(|j| s.spawn(|| f(j))).collect(); h.into_iter().map(|x| x.join().unwrap()).collect::<Vec<_>>() }));
    }
    out
}
