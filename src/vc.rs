//! Questions about a program: one context per op (plus `init` and `static`), and the goals asked in it.
use crate::ir::{self, *};
use crate::parse::*;
use std::collections::{BTreeMap, HashMap};

#[derive(Clone)]
pub enum It { Let(Sym, Id), Asm(String, Id, bool) } // bool: a raw-arithmetic obligation

#[derive(Clone)]
pub struct Ctx {
    pub name: String,
    pub op: Option<usize>,
    pub base: Vec<(Sym, Ty)>,
    pub items: Vec<It>,
    pub post: HashMap<String, Id>, // field -> value after
    pub post_other: HashMap<String, Id>,
    pub locals: BTreeMap<String, Id>,
    pub kinds: HashMap<Sym, Kind>,
}
#[derive(Clone)]
pub struct Goal { pub name: String, pub ctx: usize, pub e: Id, pub upto: usize, pub invs: bool, pub always: Option<usize> }

pub struct Goals { pub sums: Vec<Id>, pub ctx: Vec<Ctx>, pub init: usize, pub stat: usize }

impl Goals {
    pub fn sums_of(p: &Program, extra: &[Id]) -> Vec<Id> {
        fn go(e: Id, out: &mut Vec<Id>) { if node(e).op == Op::Sum && !out.contains(&e) { out.push(e) } for k in kids(e) { go(k, out) } }
        let mut out = vec![];
        for e in p.promises.iter().map(|x| x.2).chain(extra.iter().copied()) { go(e, &mut out) }
        out
    }

    pub fn new(p: &Program, sums: Vec<Id>) -> Res<Goals> {
        let mut g = Goals { sums, ctx: vec![], init: p.ops.len(), stat: p.ops.len() + 1 };
        for s in &g.sums {
            for n in names(*s) {
                let f = name(n);
                let assigned = p.flats.iter().any(|x| x.cur.get(&f).is_some_and(|c| *c != ir::v(&f)));
                if !p.is_many(&f) && assigned { return Err(format!("the sum reads {f}, which an op changes: its delta rule would be unsound")); }
            }
        }
        let mut state: Vec<(Sym, Ty)> = p.fields.iter().map(|(f, t)| (sym(f), *t)).collect();
        state.extend(p.fields.iter().filter(|x| p.is_many(&x.0)).map(|(f, t)| (sym(&p.other(f)), *t)));
        state.extend((0..g.sums.len()).map(|k| (sym(&format!("rest{k}")), Ty::Nat)));
        let kinds: HashMap<Sym, Kind> = (0..g.sums.len()).flat_map(|k| [sym(&format!("sum{k}")), sym(&format!("sum{k}'"))]).map(|s| (s, Kind::Int)).collect();
        let idm = |o: bool| -> HashMap<String, Id> { p.fields.iter().map(|(f, _)| (f.clone(), ir::v(&if o && p.is_many(f) { p.other(f) } else { f.clone() }))).collect() };
        for (i, f) in p.flats.iter().enumerate() {
            let mut c = Ctx { name: f.name.clone(), op: Some(i), base: state.clone(), items: vec![], post: HashMap::new(), post_other: HashMap::new(), locals: f.cur.clone(), kinds: kinds.clone() };
            c.base.extend(f.args.iter().copied());
            c.kinds.extend(f.lets.iter().map(|(a, b)| (*a, *b)));
            for (n, _) in &p.fields { c.post.insert(n.clone(), f.cur[n]); c.post_other.insert(n.clone(), if p.is_many(n) { ir::v(&p.other(n)) } else { f.cur[n] }); }
            c.items = g.sum_lets(p, &idm(false), "")?;
            c.items.extend(f.items.iter().map(|x| match x {
                Item::Let(s, e) => It::Let(*s, *e),
                Item::Req(e, l, m) => It::Asm(format!("line {l}: require{}{m}", if m.is_empty() { "" } else { " " }), *e, false),
                Item::Ob(e, l, t) => It::Asm(format!("line {l}: {t} does not wrap"), *e, true),
            }));
            let post = c.post.clone();
            c.items.extend(g.sum_lets(p, &post, "'")?);
            g.ctx.push(c);
        }
        let none = HashMap::new();
        let mut c = Ctx { name: "init".into(), op: None, base: state.clone(), items: vec![], post: idm(false), post_other: idm(true), locals: BTreeMap::new(), kinds: kinds.clone() };
        for i in &p.init { for o in [false, true] { let m = idm(o); let e = subst(*i, &|s| m.get(s).copied(), &none)?; if !c.items.iter().any(|x| matches!(x, It::Asm(_, y, _) if *y == e)) { c.items.push(It::Asm("init".into(), e, false)) } } }
        let m = idm(false);
        for (h, e, _) in &p.history {
            let now = match e { Hist::After(_) => boolean(false), Hist::Now(e) => subst(*e, &|s| m.get(s).copied(), &none)? };
            c.items.push(It::Asm(format!("history {h} starts"), mk(Op::Eq, &[ir::v(h), now]), false));
        }
        for k in 0..g.sums.len() { c.items.push(It::Asm("nobody else holds a share yet".into(), mk(Op::Eq, &[ir::v(&format!("rest{k}")), num(0)]), false)); }
        c.items.extend(g.sum_lets(p, &m, "")?);
        g.ctx.push(c.clone());
        c.name = "static".into();
        c.items = g.sum_lets(p, &m, "")?;
        g.ctx.push(c.clone());
        // questions about whether a call goes through: any state, any arguments, no requirement assumed
        for (yes, op, n, ..) in &p.calls {
            let f = p.flats.iter().find(|f| f.name == *op).ok_or(format!("no op {op}"))?;
            let mut k = c.clone();
            k.name = format!("{} {op} {n}", if *yes { "succeeds" } else { "rejects" });
            k.base.extend(f.args.iter().copied());
            g.ctx.push(k);
        }
        Ok(g)
    }

    fn sum_lets(&self, p: &Program, m: &HashMap<String, Id>, q: &str) -> Res<Vec<It>> {
        self.sums.iter().enumerate().map(|(k, s)| {
            let body = kids(*s)[0];
            let a = subst(body, &|x| m.get(x).copied(), &HashMap::new())?;
            let b = subst(body, &|x| Some(ir::v(&if p.is_many(x) { p.other(x) } else { x.into() })), &HashMap::new())?;
            Ok(It::Let(sym(&format!("sum{k}{q}")), mk(Op::Add, &[mk(Op::Add, &[a, b]), ir::v(&format!("rest{k}"))])))
        }).collect()
    }
    fn sum_map(&self, q: &str) -> HashMap<Id, Id> { self.sums.iter().enumerate().map(|(k, s)| (*s, ir::v(&format!("sum{k}{q}")))).collect() }

    /// Does the statement read an account field outside of a sum? Then it must hold for every account.
    fn per_account(p: &Program, e: Id) -> bool {
        let n = node(e);
        match n.op { Op::Sum => false, Op::Var => p.is_many(&name(n.x as Sym)), _ => kids(e).into_iter().any(|k| Self::per_account(p, k)) }
    }
    pub fn pre(&self, p: &Program, e: Id) -> Res<Id> {
        let s = self.sum_map("");
        let a = subst(e, &|x| p.field(x).map(|_| ir::v(x)), &s)?;
        if !Self::per_account(p, e) { return Ok(a); }
        let b = subst(e, &|x| p.field(x).map(|_| ir::v(&if p.is_many(x) { p.other(x) } else { x.into() })), &s)?;
        Ok(mk(Op::And, &[a, b]))
    }
    pub fn post(&self, p: &Program, c: usize, e: Id) -> Res<Id> {
        let (c, s) = (&self.ctx[c], self.sum_map(if self.ctx[c].op.is_some() { "'" } else { "" }));
        let a = subst(e, &|x| c.post.get(x).copied(), &s)?;
        if !Self::per_account(p, e) { return Ok(a); }
        Ok(mk(Op::And, &[a, subst(e, &|x| c.post_other.get(x).copied(), &s)?]))
    }
    /// A promise about one op: x.f after, old(..) before, locals and arguments by name.
    pub fn about_op(&self, p: &Program, c: usize, e: Id) -> Res<Id> {
        let cx = &self.ctx[c];
        let args: HashMap<String, Id> = p.flats[c].args.iter().map(|(a, _)| (name(*a), var(*a))).collect();
        let (s0, s1) = (self.sum_map(""), self.sum_map("'"));
        let mut err = None;
        let r = rewrite(e, &mut HashMap::new(), &mut |i, n| match n.op {
            Op::Old => Some(subst(kids(i)[0], &|x| args.get(x).copied().or(p.field(x).map(|_| ir::v(x))), &s0).unwrap_or_else(|e| { err = Some(e); i })),
            Op::Sum => Some(s1[&i]),
            Op::Var => { let x = name(n.x as Sym); args.get(&x).copied().or(cx.locals.get(&x).copied()).or_else(|| { err = Some(format!("unknown or out-of-scope name {x}")); Some(i) }) }
            _ => None,
        });
        match err { Some(e) => Err(e), None => if p.kind(r, &cx.kinds_all(p))? == Kind::Bool { Ok(r) } else { Err("a statement must be true or false".into()) } }
    }

    pub fn goals(&self, p: &Program) -> Res<Vec<Goal>> {
        let mut out = vec![];
        for (k, (op, n, e, _)) in p.promises.iter().enumerate() {
            if op == "always" { out.push(Goal { name: format!("always.{n}"), ctx: self.stat, e: self.pre(p, *e)?, upto: self.ctx[self.stat].items.len(), invs: true, always: Some(k) }) }
            else {
                let c = p.ops.iter().position(|x| x.0 == *op).ok_or(format!("promise about unknown op {op}"))?;
                out.push(Goal { name: format!("{op}.{n}"), ctx: c, e: self.about_op(p, c, *e).map_err(|x| format!("promise {n}: {x}"))?, upto: self.ctx[c].items.len(), invs: true, always: None });
            }
        }
        for (k, (yes, op, _, e, _)) in p.calls.iter().enumerate() {
            let c = self.stat + 1 + k;
            let args: std::collections::HashSet<String> = p.flats.iter().find(|f| f.name == *op).unwrap().args.iter().map(|a| name(a.0)).collect();
            let when = subst(*e, &|x| (p.field(x).is_some() || args.contains(x)).then(|| ir::v(x)), &self.sum_map(""))?;
            let ok = conj(p.flats.iter().find(|f| f.name == *op).unwrap().inline().0);
            out.push(Goal { name: self.ctx[c].name.replace(' ', "."), ctx: c, e: mk(Op::Imp, &[when, if *yes { ok } else { mk(Op::Not, &[ok]) }]), upto: self.ctx[c].items.len(), invs: true, always: None });
        }
        for (c, cx) in self.ctx.iter().enumerate() {
            for (i, it) in cx.items.iter().enumerate() {
                if let It::Asm(l, e, true) = it { out.push(Goal { name: format!("{}.nowrap.{}", cx.name, l.split(' ').nth(1).unwrap().trim_end_matches(':').to_string() + &format!(".{i}")), ctx: c, e: *e, upto: i, invs: true, always: None }) }
            }
        }
        Ok(out)
    }
}
impl Ctx {
    pub fn kinds_all(&self, p: &Program) -> HashMap<Sym, Kind> {
        let mut k = self.kinds.clone();
        for (f, t) in p.fields.iter().filter(|x| p.is_many(&x.0)) { k.insert(sym(&p.other(f)), match t { Ty::Bool => Kind::Bool, Ty::Key => Kind::Key, _ => Kind::Int }); }
        for (s, t) in &self.base { k.insert(*s, match t { Ty::Bool => Kind::Bool, Ty::Key => Kind::Key, _ => Kind::Int }); }
        k
    }
}
