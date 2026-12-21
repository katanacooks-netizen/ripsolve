//! Concrete states: reachable ones (random walks from the initial state, with the transactions that lead there)
//! and arbitrary successful transitions (local search), both evaluated 64 at a time.
use crate::ir::*;
use crate::parse::*;
use crate::vc::*;
use std::collections::HashMap;
use std::time::Instant;

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    pub fn below(&mut self, n: usize) -> usize { (self.next() >> 8) as usize % n.max(1) }
}

/// Compiled context: base variables, straight-line code, one register per check.
#[derive(Clone)]
pub struct Exec {
    pub regs: Regs, pub code: Vec<Ins>, pub base: Vec<(u32, Ty, String)>,
    pub checks: Vec<(u32, usize, bool)>, // register, item index, is a no-wrap obligation
    hints: Vec<Vec<(usize, u32, i128)>>, // per check: base index, register to copy, offset
    pub nums: Vec<u64>, pub bv: bool,
}
impl Exec {
    pub fn new(p: &Program, c: &Ctx, extra: &[Id]) -> Exec {
        let mut e = Exec { regs: Regs::default(), code: vec![], base: vec![], checks: vec![], hints: vec![], nums: vec![], bv: p.bv };
        for (s, t) in &c.base { let r = compile(var(*s), &mut e.regs, &mut e.code); e.base.push((r, *t, name(*s))); }
        let at: HashMap<Id, usize> = c.base.iter().enumerate().map(|(i, b)| (var(b.0), i)).collect();
        // a check like `arg == expr` suggests a value for arg
        fn hint(x: Id, at: &HashMap<Id, usize>, defs: &HashMap<Id, Id>, out: &mut Vec<(usize, Id, i128)>, dep: usize) {
            if dep > 12 { return; }
            let n = node(x);
            if let (Op::Var, Some(d)) = (n.op, defs.get(&x)) { return hint(*d, at, defs, out, dep + 1); }
            let look = |mut i: Id| { while let Some(d) = defs.get(&i) { i = *d } i };
            if matches!(n.op, Op::Eq | Op::Le | Op::Lt) {
                for (a, b, off) in [(n.a[0], n.a[1], -((n.op == Op::Lt) as i128)), (n.a[1], n.a[0], (n.op == Op::Lt) as i128)] {
                    if let Some(i) = at.get(&look(a)) { out.push((*i, b, off)) }
                }
            }
            if n.op == Op::Var { if let Some(i) = at.get(&x) { out.push((*i, boolean(true), 0)); out.push((*i, boolean(false), 0)) } }
            for k in kids(x) { hint(k, at, defs, out, dep + 1) }
        }
        let mut defs = HashMap::new();
        for (i, it) in c.items.iter().enumerate() {
            match it {
                It::Let(s, x) => { let r = compile(*x, &mut e.regs, &mut e.code); e.regs.reg.insert(var(*s), r); defs.insert(var(*s), *x); }
                It::Asm(_, x, ob) => {
                    let r = compile(*x, &mut e.regs, &mut e.code);
                    e.checks.push((r, i, *ob));
                    let mut h = vec![];
                    hint(*x, &at, &defs, &mut h, 0);
                    e.hints.push(h.into_iter().map(|(b, x, o)| (b, compile(x, &mut e.regs, &mut e.code), o)).collect());
                }
            }
        }
        for x in extra { let r = compile(*x, &mut e.regs, &mut e.code); e.checks.push((r, usize::MAX, false)); e.hints.push({ let mut h = vec![]; hint(*x, &at, &defs, &mut h, 0); h.into_iter().map(|(b, x, o)| (b, compile(x, &mut e.regs, &mut e.code), o)).collect() }) }
        let mut n: Vec<u64> = e.code.iter().filter(|i| i.op == Op::Num).flat_map(|i| [i.x, i.x.saturating_add(1), i.x.saturating_sub(1)]).chain([0, 1, 2, 1000]).collect();
        n.sort();
        n.dedup();
        e.nums = n;
        e
    }
    pub fn file(&self) -> Vec<Col> { vec![[0; LANES]; self.regs.n as usize] }
    pub fn with(&self, es: &[Id]) -> (Exec, Vec<u32>) {
        let mut x = self.clone();
        let r = es.iter().map(|e| compile(*e, &mut x.regs, &mut x.code)).collect();
        (x, r)
    }
    fn random(&self, r: &mut Rng, t: Ty, col: &[u64]) -> u64 {
        match t {
            Ty::Bool => (r.below(10) > 0) as u64,
            Ty::Key => if r.below(2) == 0 { r.below(4) as u64 } else { col[r.below(col.len())] % 64 },
            Ty::U8 => [0, 0, 1, 2, r.below(256) as u64][r.below(5)],
            Ty::Nat => [0, 0, 1, r.below(5000) as u64][r.below(4)],
            _ => match r.below(9) {
                8 => col[r.below(col.len())] ^ (1 << r.below(64)),
                0 | 1 => col[r.below(col.len())], 2 => col[r.below(col.len())].wrapping_add(1), 3 => col[r.below(col.len())].saturating_sub(1),
                4 => col[r.below(col.len())].saturating_add(col[r.below(col.len())]).saturating_add(r.below(3) as u64),
                5 => self.nums[r.below(self.nums.len())], 6 => r.below(5000) as u64, _ => r.next() >> r.below(64),
            }.min(t.max().unwrap_or(MAX)),
        }
    }
    /// Hill climbing on the number of satisfied checks, 64 independent searches at once. `free`: indices that may change.
    /// Calls `hit` for each lane state satisfying everything (once per change).
    pub fn climb(&self, r: &mut Rng, f: &mut [Col], free: &[usize], rounds: usize, hit: &mut dyn FnMut(usize, &[Col])) {
        if free.is_empty() { run(&self.code, f, self.bv); for j in 0..LANES { if self.checks.iter().all(|c| f[c.0 as usize][j] != 0) { hit(j, f) } } return; }
        let score = |f: &[Col], j: usize| { let mut bad = vec![]; for (k, c) in self.checks.iter().enumerate() { if f[c.0 as usize][j] == 0 { bad.push(k) } } bad };
        run(&self.code, f, self.bv);
        let mut bad: Vec<Vec<usize>> = (0..LANES).map(|j| score(f, j)).collect();
        for j in 0..LANES { if bad[j].is_empty() { hit(j, f) } }
        let isfree: Vec<bool> = (0..self.base.len()).map(|i| free.contains(&i)).collect();
        for _ in 0..rounds {
            let mut saved: Vec<[(usize, i128); 3]> = vec![[(usize::MAX, 0); 3]; LANES];
            for j in 0..LANES {
                let col: Vec<u64> = (0..6).map(|_| f[self.base[r.below(self.base.len())].0 as usize][j] as u64).collect();
                for s in 0..1 + r.below(3) {
                    let mut ch = None;
                    if s == 0 && !bad[j].is_empty() && r.below(6) > 0 {
                        let hs: Vec<_> = self.hints[bad[j][r.below(bad[j].len().min(3))]].iter().filter(|h| isfree[h.0]).collect();
                        if !hs.is_empty() { let h = hs[r.below(hs.len())]; ch = Some((h.0, f[h.1 as usize][j] + h.2)) }
                    }
                    let (i, v) = ch.unwrap_or_else(|| { let i = free[r.below(free.len())]; (i, self.random(r, self.base[i].1, &col) as i128) });
                    let (reg, t, _) = &self.base[i];
                    let hi = match t { Ty::Bool => 1, _ => t.max().unwrap_or(MAX) } as i128;
                    if v < 0 || v > hi { continue; }
                    saved[j][s] = (*reg as usize, f[*reg as usize][j]);
                    f[*reg as usize][j] = v;
                }
            }
            run(&self.code, f, self.bv);
            let mut undo = false;
            for j in 0..LANES {
                let b = score(f, j);
                if b.len() <= bad[j].len() { if b.is_empty() { hit(j, f) } bad[j] = b }
                else { undo = true; for s in saved[j].iter().rev() { if s.0 != usize::MAX { f[s.0][j] = s.1 } } }
            }
            if undo { run(&self.code, f, self.bv) }
        }
    }
}

#[derive(Clone, Debug)]
pub struct From { pub parent: u32, pub op: u8, pub second: bool, pub depth: u8, pub args: Vec<u64> }
/// Reachable states, columns per state variable.
pub struct Reach { pub vars: Vec<String>, pub st: Vec<Vec<u64>>, pub from: Vec<From>, pub wraps: HashMap<(usize, usize), (usize, bool, Vec<u64>)>, pub swap: Vec<usize>, pub ms: f64 }

impl Reach {
    pub fn len(&self) -> usize { self.from.len() }
    pub fn state(&self, i: usize) -> Vec<u64> { self.st.iter().map(|c| c[i]).collect() }

    pub fn new(p: &Program, g: &Goals, budget_ms: u64, max: usize, seed: u64) -> Reach {
        let t0 = Instant::now();
        let ic = &g.ctx[g.init];
        let nv = ic.base.iter().filter(|x| x.1 != Ty::Nat).count();
        let vars: Vec<String> = ic.base[..nv].iter().map(|x| name(x.0)).collect();
        let swap: Vec<usize> = vars.iter().map(|v| {
            let w = if p.is_many(v) { p.other(v) } else if let Some(x) = v.strip_prefix("other.") { format!("{}.{x}", p.many.as_ref().unwrap()) } else { v.clone() };
            vars.iter().position(|x| *x == w).unwrap()
        }).collect();
        let mut rn = Rng(seed | 1);
        let mut me = Reach { st: vec![vec![]; nv], from: vec![], wraps: HashMap::new(), swap, vars, ms: 0. };
        // initial states: satisfy init, and as many checks of some op as possible
        let init: Vec<Id> = ic.items.iter().filter_map(|x| if let It::Asm(_, e, _) = x { Some(*e) } else { None }).collect();
        let ie = Exec::new(p, ic, &[]);
        for c in 0..p.ops.len() {
            let oe = Exec::new(p, &g.ctx[c], &init);
            let mut f = oe.file();
            let all: Vec<usize> = (0..oe.base.len()).collect();
            oe.climb(&mut rn, &mut f, &all, 400, &mut |_, _| {});
            // repair init with the op's preferences as the starting point
            let mut h = ie.file();
            for (k, b) in ie.base.iter().enumerate() { h[b.0 as usize] = f[oe.base[k].0 as usize] }
            let mut n = 0;
            let free: Vec<usize> = (0..ie.base.len()).collect();
            let mut seen = [0usize; LANES];
            ie.climb(&mut rn, &mut h, &free, 40, &mut |j, h| if n < 512 && seen[j] < 6 {
                seen[j] += 1;
                n += 1;
                for k in 0..nv { me.st[k].push(h[ie.base[k].0 as usize][j] as u64) }
                me.from.push(From { parent: u32::MAX, op: 0, second: false, depth: 0, args: vec![] });
            });
        }
        if me.from.is_empty() { return me; }
        let ex: Vec<Exec> = (0..p.ops.len()).map(|c| Exec::new(p, &g.ctx[c], &[])).collect();
        let next: Vec<Vec<u32>> = (0..p.ops.len()).map(|c| (0..nv).map(|k| {
            let v = &me.vars[k];
            ex[c].regs.reg[&match g.ctx[c].post.get(v) { Some(e) => *e, None => crate::ir::v(v) }]
        }).collect()).collect();
        while me.len() < max && (t0.elapsed().as_millis() as u64) < budget_ms {
            let (c, second) = (rn.below(p.ops.len()), p.many.is_some() && rn.below(2) == 1);
            let e = &ex[c];
            let mut f = e.file();
            let n0 = me.len();
            let par: Vec<usize> = (0..LANES).map(|_| rn.below(n0)).collect();
            for k in 0..nv { let s = if second { me.swap[k] } else { k }; for j in 0..LANES { f[e.base[k].0 as usize][j] = me.st[s][par[j]] as i128 } }
            let free: Vec<usize> = (0..e.base.len()).filter(|i| *i >= nv + g.sums.len()).collect();
            for i in &free { for j in 0..LANES { let col: Vec<u64> = (0..6).map(|_| me.st[rn.below(nv)][par[j]]).collect(); f[e.base[*i].0 as usize][j] = e.random(&mut rn, e.base[*i].1, &col) as i128 } }
            let mut cnt = [0u8; LANES];
            let mut found: Vec<(usize, Vec<u64>, Vec<u64>)> = vec![];
            e.climb(&mut rn, &mut f, &free, 24, &mut |j, f| if cnt[j] < 2 {
                cnt[j] += 1;
                found.push((par[j], (0..nv).map(|k| f[next[c][k] as usize][j] as u64).collect(), free.iter().map(|i| f[e.base[*i].0 as usize][j] as u64).collect()));
            });
            // raw arithmetic that really wraps: first failing check is an obligation
            for j in 0..LANES { if let Some(ch) = e.checks.iter().find(|x| f[x.0 as usize][j] == 0) { if ch.2 {
                me.wraps.entry((c, ch.1)).or_insert_with(|| (par[j], second, free.iter().map(|i| f[e.base[*i].0 as usize][j] as u64).collect()));
            } } }
            for (pa, s, a) in found {
                let d = me.from[pa].depth;
                if d >= 12 { continue; }
                for k in 0..nv { me.st[k].push(s[if second { me.swap[k] } else { k }]) }
                me.from.push(From { parent: pa as u32, op: c as u8, second, depth: d + 1, args: a });
            }
        }
        me.ms = t0.elapsed().as_secs_f64() * 1e3;
        me
    }

    /// Evaluate a state predicate over all states (both views of a two-account state). -> first violating state, shallowest.
    /// Most candidates die on the first few states, so the rest of the pool only sees the survivors.
    pub fn violates_state(&self, p: &Program, g: &Goals, es: &[Id]) -> Vec<Option<usize>> {
        let cut = 1024.min(self.len());
        let mut r = self.violates_in(p, g, es, 0, cut);
        let left: Vec<usize> = (0..es.len()).filter(|i| r[*i].is_none()).collect();
        if cut < self.len() && !left.is_empty() {
            let v = self.violates_in(p, g, &left.iter().map(|i| es[*i]).collect::<Vec<_>>(), cut, self.len());
            for (i, x) in left.into_iter().zip(v) { r[i] = x }
        }
        r
    }
    fn violates_in(&self, p: &Program, g: &Goals, es: &[Id], lo: usize, hi: usize) -> Vec<Option<usize>> {
        let c = Exec::new(p, &g.ctx[g.stat], &[]);
        let (x, r) = c.with(es);
        let mut f = x.file();
        let mut best: Vec<Option<usize>> = vec![None; es.len()];
        for st in (lo..hi).step_by(LANES) {
            for second in [false, true] {
                if second && p.many.is_none() { continue; }
                for k in 0..self.vars.len() { let s = if second { self.swap[k] } else { k }; for j in 0..LANES { f[x.base[k].0 as usize][j] = self.st[s][(st + j).min(hi - 1)] as i128 } }
                run(&x.code, &mut f, x.bv);
                for (k, r) in r.iter().enumerate() { for j in 0..LANES { if f[*r as usize][j] == 0 {
                    let i = (st + j).min(hi - 1);
                    if best[k].is_none_or(|b| self.from[i].depth < self.from[b].depth) { best[k] = Some(i) }
                } } }
            }
        }
        best
    }
    /// Same for a statement about op `c`, over every reached state that was produced by `c`.
    pub fn violates_op(&self, p: &Program, g: &Goals, c: usize, es: &[Id]) -> Vec<Option<usize>> {
        let (x, r) = Exec::new(p, &g.ctx[c], &[]).with(es);
        let mut f = x.file();
        let mut best: Vec<Option<usize>> = vec![None; es.len()];
        let idx: Vec<usize> = (0..self.len()).filter(|i| self.from[*i].parent != u32::MAX && self.from[*i].op as usize == c).collect();
        for ch in idx.chunks(LANES) {
            for j in 0..LANES { let i = ch[j.min(ch.len() - 1)]; self.load(&x, g, &mut f, j, i) }
            run(&x.code, &mut f, x.bv);
            for (k, r) in r.iter().enumerate() { for j in 0..ch.len() { if f[*r as usize][j] == 0 && best[k].is_none_or(|b| self.from[ch[j]].depth < self.from[b].depth) { best[k] = Some(ch[j]) } } }
        }
        best
    }
    /// Put the transition that produced state `i` into lane `j`.
    pub fn load(&self, x: &Exec, g: &Goals, f: &mut [Col], j: usize, i: usize) {
        let fr = &self.from[i];
        for k in 0..self.vars.len() { f[x.base[k].0 as usize][j] = self.st[if fr.second { self.swap[k] } else { k }][fr.parent as usize] as i128 }
        for (k, a) in fr.args.iter().enumerate() { f[x.base[self.vars.len() + g.sums.len() + k].0 as usize][j] = *a as i128 }
    }
    pub fn trace(&self, mut i: usize) -> Vec<usize> {
        let mut t = vec![i];
        while self.from[i].parent != u32::MAX { i = self.from[i].parent as usize; t.push(i) }
        t.reverse();
        t
    }
}

/// Arbitrary successful transitions of one context (states need not be reachable). Columns per base variable.
pub struct Trans { pub cols: Vec<Vec<u64>>, pub n: usize }
impl Trans {
    pub fn new(p: &Program, g: &Goals, c: usize, reach: &Reach, want: usize, budget_ms: u64, seed: u64) -> Trans {
        let t0 = Instant::now();
        let x = Exec::new(p, &g.ctx[c], &[]);
        let mut r = Rng(seed | 1);
        let mut t = Trans { cols: vec![vec![]; x.base.len()], n: 0 };
        let idx: Vec<usize> = (0..reach.len()).filter(|i| reach.from[*i].parent != u32::MAX && reach.from[*i].op as usize == c).collect();
        let free: Vec<usize> = (0..x.base.len()).collect();
        while t.n < want && (t0.elapsed().as_millis() as u64) < budget_ms {
            let mut f = x.file();
            for j in 0..LANES {
                if !idx.is_empty() && r.below(4) > 0 { reach.load(&x, g, &mut f, j, idx[r.below(idx.len())]) }
                else { for b in &x.base { f[b.0 as usize][j] = x.random(&mut r, b.1, &[0, 1, 2, 5, 1000, 5000]) as i128 } }
            }
            x.climb(&mut r, &mut f, &free, 40, &mut |j, f| if t.n < want { for (k, b) in x.base.iter().enumerate() { t.cols[k].push(f[b.0 as usize][j] as u64) } t.n += 1 });
        }
        t
    }
    pub fn push(&mut self, s: &[u64]) { for (c, v) in self.cols.iter_mut().zip(s) { c.push(*v) } self.n += 1 }
    pub fn get(&self, i: usize) -> Vec<u64> { self.cols.iter().map(|c| c[i]).collect() }

    /// One bitset per expression; bits beyond n are 0. Second result: which rows satisfy every check of the context.
    pub fn eval(&self, x: &Exec, regs: &[u32]) -> (Vec<Vec<u64>>, Vec<u64>) {
        let words = self.n.div_ceil(64);
        let mut out = vec![vec![0u64; words]; regs.len()];
        let mut ok = vec![0u64; words];
        let mut f = x.file();
        for w in 0..words {
            let m = (self.n - w * 64).min(64);
            for (k, b) in x.base.iter().enumerate() { for j in 0..m { f[b.0 as usize][j] = self.cols[k][w * 64 + j] as i128 } }
            run(&x.code, &mut f, x.bv);
            let bits = |r: u32| (0..m).fold(0u64, |a, j| a | ((f[r as usize][j] != 0) as u64) << j);
            for (o, r) in out.iter_mut().zip(regs) { o[w] = bits(*r) }
            ok[w] = x.checks.iter().fold(if m == 64 { !0 } else { (1 << m) - 1 }, |a, c| a & bits(c.0));
        }
        (out, ok)
    }
}

/// Smaller numbers while `keep` registers stay true, `goal` stays false and all checks up to `upto` hold.
pub fn shrink(x: &Exec, upto: usize, keep: &[u32], goal: u32, s: &[u64]) -> Option<Vec<u64>> {
    let mut f = x.file();
    let ok = |f: &[Col], j: usize| f[goal as usize][j] == 0 && keep.iter().all(|r| f[*r as usize][j] != 0) && x.checks.iter().filter(|c| c.1 < upto).all(|c| f[c.0 as usize][j] != 0);
    let mut best = s.to_vec();
    for (k, b) in x.base.iter().enumerate() { f[b.0 as usize] = [best[k] as i128; LANES] }
    run(&x.code, &mut f, x.bv);
    if !ok(&f, 0) { return None; }
    for _ in 0..4 {
        let mut changed = false;
        for (k, b) in x.base.iter().enumerate() {
            if best[k] == 0 { continue; }
            let v = best[k];
            let mut c: Vec<u64> = [0, 1, 2, 3, 5, 9, 10, 17, 100, 1000, 1001, 2000, 5000].into_iter().chain((1..40).map(|s| v >> s).collect::<Vec<_>>().into_iter().rev()).chain([v & 0xffff_ffff, v - 1]).filter(|x| *x < v).collect();
            c.truncate(LANES);
            c.resize(LANES, v);
            for j in 0..LANES { f[b.0 as usize][j] = c[j] as i128 }
            run(&x.code, &mut f, x.bv);
            if let Some(j) = (0..LANES).find(|j| c[*j] < v && ok(&f, *j)) { best[k] = c[j]; changed = true }
            f[b.0 as usize] = [best[k] as i128; LANES];
        }
        if !changed { break; }
    }
    Some(best)
}
