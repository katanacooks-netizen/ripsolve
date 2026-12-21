//! Rule files (.lp) and promise files (.spec): Python-like surface syntax, lowered to straight-line facts.
use crate::ir::{self, *};
use Op::*;
use std::collections::{BTreeMap, HashMap};

pub type Res<T> = Result<T, String>;
macro_rules! bail { ($($t:tt)*) => { return Err(format!($($t)*)) } }

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Ty { U8, U16, U32, U64, Bool, Key, Nat }
impl Ty {
    pub fn max(self) -> Option<u64> {
        match self { Ty::U8 => Some(255), Ty::U16 => Some(65535), Ty::U32 => Some(u32::MAX as u64), Ty::U64 => Some(MAX), _ => None }
    }
    fn parse(s: &str) -> Res<Ty> {
        Ok(match s { "u8" => Ty::U8, "u16" => Ty::U16, "u32" => Ty::U32, "u64" => Ty::U64, "bool" => Ty::Bool, "key" => Ty::Key, _ => bail!("unknown type {s}") })
    }
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind { Int, Bool, Key }

#[derive(Clone, Debug)]
pub enum Stmt {
    Req(String, String, usize),
    Assign(String, String, usize),
    Call(String, Vec<String>, usize),
    If(String, Vec<Stmt>, Vec<Stmt>, usize),
}
#[derive(Clone, Default, Debug)]
pub struct Routine { pub args: Vec<(String, Option<String>)>, pub body: Vec<Stmt> }

#[derive(Clone, Debug)]
pub enum Item { Let(Sym, Id), Req(Id, usize, String), Ob(Id, usize, String) }

/// An op as facts in order; `cur` maps fields and locals to their final value.
#[derive(Clone)]
pub struct Flat { pub name: String, pub args: Vec<(Sym, Ty)>, pub items: Vec<Item>, pub cur: BTreeMap<String, Id>, pub lets: HashMap<Sym, Kind> }

#[derive(Clone, Copy, PartialEq)]
pub enum Hist { Now(Id), After(usize) }

#[derive(Default, Clone)]
pub struct Program {
    pub bv: bool,
    pub consts: Vec<(String, u64)>,
    pub preds: Vec<(String, Id)>,
    pub fields: Vec<(String, Ty)>,
    pub views: Vec<(String, Id, Ty)>,
    pub layouts: Vec<(String, Vec<(String, u64, u64)>)>,
    pub many: Option<String>,
    pub init: Vec<Id>,
    pub contracts: HashMap<String, Routine>,
    pub ops: Vec<(String, Routine)>,
    pub env: Option<usize>,
    pub history: Vec<(String, Hist, String)>, // name, meaning, text of the condition
    pub promises: Vec<(String, String, Id, String)>, // op or "always", name, expr, text
    pub links: Vec<[String; 5]>, // op, dispatch, tag, module, term: proves the handler refines the dispatch
    pub leans: Vec<[String; 3]>, // op, name of a Lean `def Foo : Prop`, its module
    pub calls: Vec<(bool, String, String, Id, String)>, // succeeds (else rejects), op, name, condition before, text
    pub flats: Vec<Flat>,
    pub handlers: Vec<(String, String, String)>, // op, Lean handler, Lean module
}

fn strip(l: &str) -> &str { l.split('#').next().unwrap().trim_end() }
fn blocks(src: &str) -> Vec<(usize, Vec<&str>)> {
    let mut out: Vec<(usize, Vec<&str>)> = vec![];
    for (i, l) in src.lines().enumerate() {
        let l = strip(l);
        if !l.is_empty() && !l.starts_with(' ') { out.push((i + 1, vec![l])) }
        else if let Some(b) = out.last_mut() { b.1.push(l) }
    }
    out
}
fn after<'a>(s: &'a str, p: &str) -> &'a str { s.strip_prefix(p).unwrap_or(s).trim() }

/// Split at top-level commas.
fn commas(s: &str) -> Vec<String> {
    let (mut d, mut out, mut cur) = (0, vec![], String::new());
    for c in s.chars() {
        match c { '(' => d += 1, ')' => d -= 1, _ => {} }
        if c == ',' && d == 0 { out.push(std::mem::take(&mut cur)) } else { cur.push(c) }
    }
    if !cur.trim().is_empty() { out.push(cur) }
    out.iter().map(|x| x.trim().to_string()).collect()
}

fn stmts(ls: &[(usize, &str)], i: &mut usize, ind: usize) -> Res<Vec<Stmt>> {
    let mut out = vec![];
    while *i < ls.len() {
        let (n, l) = ls[*i];
        let d = l.len() - l.trim_start().len();
        if d < ind { break; }
        if d > ind { bail!("line {n}: unexpected indent") }
        let t = l.trim();
        *i += 1;
        if let Some(c) = t.strip_prefix("if ") {
            let c = c.strip_suffix(':').ok_or(format!("line {n}: missing :"))?;
            let inner = ls.get(*i).map(|x| x.1.len() - x.1.trim_start().len()).unwrap_or(0);
            let a = stmts(ls, i, inner)?;
            let mut b = vec![];
            if *i < ls.len() && ls[*i].1.trim() == "else:" && ls[*i].1.len() - ls[*i].1.trim_start().len() == ind {
                *i += 1;
                let inner = ls.get(*i).map(|x| x.1.len() - x.1.trim_start().len()).unwrap_or(0);
                b = stmts(ls, i, inner)?;
            }
            out.push(Stmt::If(c.into(), a, b, n));
        } else if t.starts_with("require(") {
            let a = commas(&t[8..t.len() - 1]);
            out.push(Stmt::Req(a[0].clone(), a.get(1).map(|s| s.trim_matches('\'').to_string()).unwrap_or_default(), n));
        } else if let Some((lhs, rhs)) = t.split_once(" = ") {
            out.push(Stmt::Assign(lhs.trim().into(), rhs.trim().into(), n));
        } else if let Some(p) = t.find('(') {
            out.push(Stmt::Call(t[..p].into(), commas(&t[p + 1..t.len() - 1]), n));
        } else { bail!("line {n}: only require, if, assignment and contract calls: {t}") }
    }
    Ok(out)
}

impl Program {
    pub fn parse(lp: &str, spec: &str) -> Res<Program> {
        let mut p = Program::default();
        for (ln, b) in blocks(lp) {
            let (l, body) = (b[0], &b[1..]);
            let w = l.split_whitespace().next().unwrap();
            let bodyl = || body.iter().map(|x| x.trim()).filter(|x| !x.is_empty());
            match w {
                "mode" => p.bv = l.ends_with("bv"),
                "const" => {
                    let (n, x) = after(l, "const").split_once('=').ok_or("const")?;
                    let x = x.trim();
                    let x = if let Some(h) = x.strip_prefix("0x") { u64::from_str_radix(h, 16) } else { x.parse() };
                    p.consts.push((n.trim().into(), x.map_err(|e| format!("line {ln}: {e}"))?));
                }
                "account" | "accounts" => {
                    let n = after(l, w).trim_end_matches(':').to_string();
                    for f in bodyl() {
                        let (a, t) = f.split_once(':').ok_or(format!("line {ln}: field"))?;
                        p.fields.push((format!("{n}.{}", a.trim()), Ty::parse(t.trim())?));
                    }
                    if w == "accounts" { p.many = Some(n) }
                }
                "layout" => {
                    let t: Vec<&str> = l.trim_end_matches(':').split_whitespace().collect();
                    let mut lay = vec![];
                    for o in (0..t[2].parse::<u64>().map_err(|e| e.to_string())?).step_by(8) { p.fields.push((format!("{}.w{o}", t[1]), Ty::U64)) }
                    for f in bodyl() {
                        let x: Vec<&str> = f.split_whitespace().collect();
                        let (n, off) = (x[0].trim_end_matches(':'), x[3].parse::<u64>().map_err(|e| e.to_string())?);
                        let w = match x[1] { "u8" => 8, "u16" => 16, "u32" => 32, "u64" => 64, "pubkey" => 256, _ => bail!("line {ln}: type") };
                        lay.push((n.to_string(), off, w));
                        let word = ir::v(&format!("{}.w{}", t[1], off / 8 * 8));
                        if w <= 64 { p.views.push((format!("{}.{n}", t[1]), if w == 64 { word } else { ext(word, off % 8 * 8, w) }, Ty::parse(x[1])?)) }
                    }
                    p.layouts.push((t[1].into(), lay));
                }
                "pred" => p.pred(l)?,
                "handler" => { let t: Vec<&str> = l.split_whitespace().collect(); p.handlers.push((t[1].into(), t[3].into(), t[5].into())) } // handler OP = NAME in MODULE
                "init" => { let e = p.expr(after(l, "init"))?; p.init.push(e) }
                "op" | "env" | "contract" => {
                    let h = after(l, w);
                    let o = h.find('(').ok_or(format!("line {ln}: ("))?;
                    let args = commas(&h[o + 1..h.rfind(')').ok_or("missing )")?]).iter().map(|a| match a.split_once(':') {
                        Some((x, t)) => (x.trim().to_string(), Some(t.trim().to_string())), None => (a.clone(), None) }).collect();
                    let ls: Vec<(usize, &str)> = body.iter().enumerate().map(|(k, x)| (ln + 1 + k, *x)).filter(|x| !x.1.trim().is_empty()).collect();
                    let r = Routine { args, body: stmts(&ls, &mut 0, 4)? };
                    if w == "contract" { p.contracts.insert(h[..o].into(), r); }
                    else {
                        if w == "env" { p.env = Some(p.ops.len()) }
                        p.ops.push((h[..o].into(), r));
                    }
                }
                _ => bail!("line {ln}: cannot parse {l}"),
            }
        }
        let specs: Vec<&str> = spec.lines().map(strip).filter(|l| !l.trim().is_empty()).collect();
        for l in &specs {
            if l.starts_with("pred ") { p.pred(l)? }
            if let Some(h) = l.strip_prefix("history ") {
                let (n, e, t) = if let Some((n, o)) = h.split_once(" after ") {
                    (n, Hist::After(p.ops.iter().position(|x| x.0 == o.trim()).ok_or(format!("no op {o}"))?), "")
                } else {
                    let (n, e) = h.split_once('=').ok_or("history")?;
                    (n, Hist::Now(p.expr(e)?), e)
                };
                p.fields.push((n.trim().into(), Ty::Bool));
                p.history.push((n.trim().into(), e, t.trim().into()));
            }
        }
        for l in &specs {
            if let Some(r) = l.strip_prefix("link ") {
                let w: Vec<&str> = r.splitn(7, ' ').collect();
                let [op, disp, tag, "from", m, "by", t] = w[..] else { return Err("link OP DISPATCH TAG from MODULE by TERM".into()) };
                p.links.push([op, disp, tag, m, t].map(String::from));
            } else if let Some(r) = l.strip_prefix("lean ") {
                let w: Vec<&str> = r.split_whitespace().collect();
                let [op, foo, "from", m] = w[..] else { return Err("lean OP PROP from MODULE".into()) };
                p.leans.push([op, foo, m].map(String::from));
            } else if let Some((yes, r)) = l.strip_prefix("succeeds ").map(|r| (true, r)).or(l.strip_prefix("rejects ").map(|r| (false, r))) {
                let (h, e) = r.split_once(':').ok_or("succeeds OP NAME: condition")?;
                let (op, n) = h.trim().split_once(' ').ok_or("succeeds OP NAME: condition")?;
                let id = p.spec_expr(e)?;
                p.calls.push((yes, op.into(), n.trim().into(), id, e.trim().into()));
            } else if let Some(r) = l.strip_prefix("promise ") {
                let (h, e) = r.split_once(':').ok_or("promise")?;
                let (op, n) = h.trim().split_once(' ').ok_or("promise OP NAME:")?;
                let id = p.spec_expr(e)?;
                p.promises.push((op.into(), n.trim().into(), id, e.trim().into()));
            } else if !l.starts_with("pred ") && !l.starts_with("history ") { bail!("cannot parse: {l}") }
        }
        for i in 0..p.ops.len() { let f = p.flatten(i)?; p.flats.push(f) }
        Ok(p)
    }

    fn pred(&mut self, l: &str) -> Res<()> {
        let (n, e) = after(l, "pred").split_once(" = ").ok_or("pred")?;
        let e = self.expr(e)?;
        self.preds.push((n.trim().into(), e));
        Ok(())
    }
    pub fn field(&self, f: &str) -> Option<Ty> { self.fields.iter().find(|x| x.0 == f).map(|x| x.1) }
    pub fn is_many(&self, f: &str) -> bool { self.many.as_ref().is_some_and(|m| f.starts_with(m.as_str()) && f[m.len()..].starts_with('.')) }
    pub fn other(&self, f: &str) -> String { format!("other.{}", f.split_once('.').unwrap().1) }

    pub fn expr(&self, s: &str) -> Res<Id> {
        let mut ps = P { p: self, t: lex(s)?, i: 0 };
        let e = ps.imp()?;
        if ps.i < ps.t.len() { bail!("syntax: unexpected {:?} in: {}", ps.t[ps.i], s.trim()) }
        Ok(e)
    }

    /// Statements: no checked arithmetic, no products, and in bv mode no wrapping + or -.
    pub fn spec_expr(&self, s: &str) -> Res<Id> {
        let e = self.expr(s)?;
        for o in [CAdd, CSub, CMul, Mul] { if has(e, o) { bail!("{o:?} is not allowed in a statement (use sat_add / mulDiv)") } }
        if self.bv && (has(e, Add) || has(e, Sub)) { bail!("+ and - wrap here: use sat_add in a statement") }
        Ok(rewrite_post(e, &mut |n, k| (n.op == SAdd).then(|| self.sat(k[0], k[1]))))
    }
    fn sat(&self, a: Id, b: Id) -> Id {
        let s = mk(Add, &[a, b]);
        mk(Ite, &[if self.bv { mk(AddOk, &[a, b]) } else { mk(Le, &[s, num(MAX)]) }, s, num(MAX)])
    }

    fn frame(&self, lay: &str, changed: &[String]) -> Res<Id> {
        let l = &self.layouts.iter().find(|x| x.0 == lay).ok_or(format!("no layout {lay}"))?.1;
        let mut out = boolean(true);
        for (f, _) in &self.fields {
            let Some(o) = f.strip_prefix(&format!("{lay}.w")) else { continue };
            let o: u64 = o.parse().unwrap();
            let mut mask = MAX;
            for c in changed {
                let &(_, off, w) = l.iter().find(|x| x.0 == *c).ok_or(format!("no field {lay}.{c}"))?;
                if off < o + 8 && o < off + w / 8 { mask &= !((if w >= 64 { MAX } else { (1 << w) - 1 }) << (off.saturating_sub(o) * 8)) }
            }
            if mask == 0 { continue; }
            let k = |x: Id| if mask == MAX { x } else { mk(BAnd, &[x, num(mask)]) };
            out = mk(And, &[out, mk(Eq, &[k(ir::v(f)), k(mk(Old, &[ir::v(f)]))])]);
        }
        Ok(out)
    }

    pub fn kind(&self, e: Id, lets: &HashMap<Sym, Kind>) -> Res<Kind> {
        let n = node(e);
        let ks: Vec<Kind> = kids(e).into_iter().map(|k| self.kind(k, lets)).collect::<Res<_>>()?;
        let want = |w: Kind| if ks.iter().all(|k| *k == w) { Ok(()) } else { Err(format!("type error in {}", show(e))) };
        let same = |a: usize, b: usize| ks[a] == ks[b] || ks[a] == Kind::Key && node(n.a[b]).op == Num || ks[b] == Kind::Key && node(n.a[a]).op == Num;
        Ok(match n.op {
            Num => Kind::Int, Bool => Kind::Bool,
            Var => {
                let s = name(n.x as Sym);
                match self.field(&s) { Some(Ty::Bool) => Kind::Bool, Some(Ty::Key) => Kind::Key, Some(_) => Kind::Int,
                    None => *lets.get(&(n.x as Sym)).ok_or(format!("unknown name {s}"))? }
            }
            Old => ks[0],
            Sum | Add | Sub | Mul | Mdf | Mdc | CAdd | CSub | CMul | SAdd | BAnd | BOr | BNot | Shl | Shr | Udiv | Ext => { want(Kind::Int)?; Kind::Int }
            Le | Lt | AddOk | MulOk | MdOk | McOk => { want(Kind::Int)?; Kind::Bool }
            And | Or | Imp | Not => { want(Kind::Bool)?; Kind::Bool }
            Eq => { if !same(0, 1) { bail!("type error in {}", show(e)) } Kind::Bool }
            Ite => { if ks[0] != Kind::Bool || !same(1, 2) { bail!("type error in {}", show(e)) } ks[1] }
        })
    }

    fn flatten(&self, oi: usize) -> Res<Flat> {
        let (n, r) = &self.ops[oi];
        let mut f = Flatten { p: self, items: vec![], count: HashMap::new(), lets: HashMap::new() };
        let mut env: BTreeMap<String, Id> = self.fields.iter().map(|x| (x.0.clone(), ir::v(&x.0))).collect();
        let mut args = vec![];
        for (a, t) in &r.args {
            let t = Ty::parse(t.as_deref().unwrap_or("u64"))?;
            args.push((sym(a), t));
            f.lets.insert(sym(a), match t { Ty::Bool => Kind::Bool, Ty::Key => Kind::Key, _ => Kind::Int });
            env.insert(a.clone(), ir::v(a));
        }
        let mut cur = f.block(&r.body, env, boolean(true)).map_err(|e| format!("{n}: {e}"))?;
        for (h, e, _) in &self.history {
            let now = match e { Hist::After(o) => boolean(*o == oi), Hist::Now(e) => subst(*e, &|s| cur.get(s).copied(), &HashMap::new())? };
            let x = f.bind(h, mk(Or, &[ir::v(h), now]), Kind::Bool);
            cur.insert(h.clone(), x);
        }
        Ok(Flat { name: n.clone(), args, items: f.items, cur, lets: f.lets })
    }
}

/// Bottom-up rewrite with access to the already rewritten children.
pub fn rewrite_post(e: Id, f: &mut dyn FnMut(&Node, &[Id]) -> Option<Id>) -> Id {
    let n = node(e);
    let k: Vec<Id> = kids(e).into_iter().map(|x| rewrite_post(x, f)).collect();
    if let Some(r) = f(&n, &k) { return r; }
    if n.n == 0 { e } else if n.op == Ext { ext(k[0], n.x >> 8, n.x & 255) } else { mk(n.op, &k) }
}

/// Replace names; `sums` maps a Sum node to its variable. old() must have been handled by the caller.
pub fn subst(e: Id, f: &dyn Fn(&str) -> Option<Id>, sums: &HashMap<Id, Id>) -> Res<Id> {
    let mut err = None;
    let r = rewrite(e, &mut HashMap::new(), &mut |i, n| match n.op {
        Var => { let s = name(n.x as Sym); f(&s).or_else(|| { err = Some(format!("unknown or out-of-scope name {s}")); Some(i) }) }
        Sum => Some(sums[&i]),
        Old => { err = Some("old() is only meaningful in a promise about an op".into()); Some(i) }
        _ => None,
    });
    err.map_or(Ok(r), Err)
}

struct Flatten<'a> { p: &'a Program, items: Vec<Item>, count: HashMap<String, usize>, lets: HashMap<Sym, Kind> }
impl Flat {
    /// Without lets: requirements and final values over the state before and the arguments.
    pub fn inline(&self) -> (Vec<Id>, HashMap<String, Id>) {
        let (mut m, mut req) = (HashMap::new(), vec![]);
        let sub = |e: Id, m: &HashMap<Id, Id>| rewrite(e, &mut m.clone(), &mut |_, _| None);
        for i in &self.items { match i { Item::Let(s, e) => { let v = sub(*e, &m); m.insert(var(*s), v); } Item::Req(e, _, _) | Item::Ob(e, _, _) => req.push(sub(*e, &m)) } }
        (req, self.cur.iter().map(|(k, e)| (k.clone(), sub(*e, &m))).collect())
    }
}
impl Flatten<'_> {
    fn bind(&mut self, n: &str, e: Id, k: Kind) -> Id {
        let c = self.count.entry(n.into()).or_insert(0);
        *c += 1;
        let s = sym(&if *c > 1 || n.contains('.') { format!("{n}#{c}") } else { n.to_string() });
        self.lets.insert(s, k);
        self.items.push(Item::Let(s, e));
        var(s)
    }
    fn req(&mut self, g: Id, c: Id, ln: usize, err: &str) { self.items.push(Item::Req(mk(Imp, &[g, c]), ln, err.into())) }

    fn low(&mut self, e: Id, env: &BTreeMap<String, Id>, g: Id, ln: usize) -> Res<Id> {
        let (n, bv) = (node(e), self.p.bv);
        if n.op == Ite {
            let c = self.low(n.a[0], env, g, ln)?;
            let a = self.low(n.a[1], env, mk(And, &[g, c]), ln)?;
            let b = self.low(n.a[2], env, mk(And, &[g, mk(Not, &[c])]), ln)?;
            return Ok(mk(Ite, &[c, a, b]));
        }
        if n.op == Var { let s = name(n.x as Sym); return env.get(&s).copied().ok_or(format!("line {ln}: unknown name {s}")); }
        let k: Vec<Id> = kids(e).into_iter().map(|x| self.low(x, env, g, ln)).collect::<Res<_>>()?;
        let src = |i: usize| show(n.a[i]);
        Ok(match n.op {
            Add if !bv => { let s = mk(Add, &k); self.items.push(Item::Ob(mk(Imp, &[g, mk(Le, &[s, num(MAX)])]), ln, format!("{} + {}", src(0), src(1)))); s }
            Sub if !bv => { self.items.push(Item::Ob(mk(Imp, &[g, mk(Le, &[k[1], k[0]])]), ln, format!("{} - {}", src(0), src(1)))); mk(Sub, &k) }
            CAdd => { let s = mk(Add, &k); let c = if bv { mk(AddOk, &k) } else { mk(Le, &[s, num(MAX)]) }; self.req(g, c, ln, "overflow"); s }
            CSub => { self.req(g, mk(Le, &[k[1], k[0]]), ln, "overflow"); mk(Sub, &k) }
            CMul if bv => { self.req(g, mk(MulOk, &k), ln, "overflow"); mk(Mul, &k) }
            Mdf | Mdc => {
                if bv { self.req(g, mk(if n.op == Mdf { MdOk } else { McOk }, &k), ln, "overflow") }
                else { self.req(g, mk(Lt, &[num(0), k[2]]), ln, "overflow"); let q = mk(n.op, &k); self.req(g, mk(Le, &[q, num(MAX)]), ln, "overflow") }
                mk(n.op, &k)
            }
            SAdd => self.p.sat(k[0], k[1]),
            Old | Sum | CMul => bail!("line {ln}: {:?} is not allowed here", n.op),
            Mul if !bv => bail!("line {ln}: use mulDiv"),
            Ext => ext(k[0], n.x >> 8, n.x & 255),
            _ if n.n == 0 => e,
            _ => mk(n.op, &k),
        })
    }

    fn block(&mut self, body: &[Stmt], mut env: BTreeMap<String, Id>, g: Id) -> Res<BTreeMap<String, Id>> {
        for s in body {
            match s {
                Stmt::Req(c, err, ln) => { let c = self.p.expr(c)?; let c = self.low(c, &env, g, *ln)?; self.req(g, c, *ln, err) }
                Stmt::Assign(n, e, ln) => {
                    let n = match self.p.views.iter().find(|x| x.0 == *n) { Some(x) if node(x.1).op == Var => name(node(x.1).x as Sym), _ => n.clone() };
                    if n.contains('.') && self.p.field(&n).is_none() { bail!("line {ln}: cannot assign {n}") }
                    let e = self.p.expr(e)?;
                    let e = self.low(e, &env, g, *ln)?;
                    let k = self.p.kind(e, &self.lets).map_err(|x| format!("line {ln}: {x}"))?;
                    let x = self.bind(&n, e, k);
                    env.insert(n, x);
                }
                Stmt::Call(f, a, ln) => {
                    let r = self.p.contracts.get(f).cloned().ok_or(format!("line {ln}: unknown statement {f}"))?;
                    let mut inner: BTreeMap<String, Id> = env.iter().filter(|x| x.0.contains('.')).map(|(a, b)| (a.clone(), *b)).collect();
                    for ((q, _), x) in r.args.iter().zip(a) { let x = self.p.expr(x)?; inner.insert(q.clone(), self.low(x, &env, g, *ln)?); }
                    for (k, x) in self.block(&r.body, inner, g)? { if k.contains('.') { env.insert(k, x); } }
                }
                Stmt::If(c, a, b, ln) => {
                    let c = self.p.expr(c)?;
                    let c = self.low(c, &env, g, *ln)?;
                    let e1 = self.block(a, env.clone(), mk(And, &[g, c]))?;
                    let e2 = self.block(b, env.clone(), mk(And, &[g, mk(Not, &[c])]))?;
                    let ks: std::collections::BTreeSet<&String> = e1.keys().chain(e2.keys()).collect();
                    for n in ks {
                        match (e1.get(n), e2.get(n)) {
                            (Some(x), Some(y)) if x == y => { env.insert(n.clone(), *x); }
                            (Some(x), Some(y)) => {
                                let e = mk(Ite, &[c, *x, *y]);
                                let k = self.p.kind(e, &self.lets)?;
                                let z = self.bind(n, e, k);
                                env.insert(n.clone(), z);
                            }
                            _ => { env.remove(n); } // defined in one branch only
                        }
                    }
                }
            }
        }
        Ok(env)
    }
}

// ------------------------------------------------------------------ expressions
fn lex(s: &str) -> Res<Vec<String>> {
    let c: Vec<char> = s.chars().collect();
    let (mut i, mut out) = (0, vec![]);
    while i < c.len() {
        if c[i].is_whitespace() { i += 1; continue; }
        let st = i;
        if c[i].is_alphanumeric() || c[i] == '_' {
            while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_' || c[i] == '.') { i += 1 }
        } else {
            let two: String = c[i..(i + 2).min(c.len())].iter().collect();
            let three: String = c[i..(i + 3).min(c.len())].iter().collect();
            i += if three == "==>" { 3 } else if ["==", "!=", "<=", ">=", "<<", ">>", "//"].contains(&two.as_str()) { 2 }
                 else if "()+-*<>&|~,".contains(c[i]) { 1 } else { bail!("unexpected character {}", c[i]) };
        }
        out.push(c[st..i].iter().collect());
    }
    Ok(out)
}
struct P<'a> { p: &'a Program, t: Vec<String>, i: usize }
impl P<'_> {
    fn eat(&mut self, s: &str) -> bool { let r = self.t.get(self.i).is_some_and(|x| x == s); self.i += r as usize; r }
    fn need(&mut self, s: &str) -> Res<()> { if self.eat(s) { Ok(()) } else { bail!("syntax: expected {s} at {:?}", self.t.get(self.i)) } }
    fn imp(&mut self) -> Res<Id> { let a = self.tern()?; if self.eat("==>") { let b = self.imp()?; Ok(mk(Imp, &[a, b])) } else { Ok(a) } }
    fn tern(&mut self) -> Res<Id> {
        let a = self.or()?;
        if self.eat("if") { let c = self.or()?; self.need("else")?; let b = self.tern()?; return Ok(mk(Ite, &[c, a, b])); }
        Ok(a)
    }
    fn or(&mut self) -> Res<Id> { let mut a = self.and()?; while self.eat("or") { let b = self.and()?; a = mk(Or, &[a, b]) } Ok(a) }
    fn and(&mut self) -> Res<Id> { let mut a = self.not()?; while self.eat("and") { let b = self.not()?; a = mk(And, &[a, b]) } Ok(a) }
    fn not(&mut self) -> Res<Id> { if self.eat("not") { let a = self.not()?; Ok(mk(Not, &[a])) } else { self.cmp() } }
    fn cmp(&mut self) -> Res<Id> {
        let mut l = self.bin(0)?;
        let mut out = None;
        while let Some(o) = self.t.get(self.i).filter(|x| ["==", "!=", "<=", ">=", "<", ">"].contains(&x.as_str())).cloned() {
            self.i += 1;
            let r = self.bin(0)?;
            let c = match o.as_str() { "==" => mk(Eq, &[l, r]), "!=" => mk(Not, &[mk(Eq, &[l, r])]), "<=" => mk(Le, &[l, r]), "<" => mk(Lt, &[l, r]), ">=" => mk(Le, &[r, l]), _ => mk(Lt, &[r, l]) };
            out = Some(out.map_or(c, |x| mk(And, &[x, c])));
            l = r;
        }
        Ok(out.unwrap_or(l))
    }
    fn bin(&mut self, lv: usize) -> Res<Id> {
        const L: [&[(&str, Op)]; 5] = [&[("|", BOr)], &[("&", BAnd)], &[("<<", Shl), (">>", Shr)], &[("+", Add), ("-", Sub)], &[("*", Mul), ("//", Udiv)]];
        if lv == 5 { return self.atom(); }
        let mut a = self.bin(lv + 1)?;
        while let Some(&(t, o)) = L[lv].iter().find(|x| self.t.get(self.i).is_some_and(|y| y == x.0)) {
            if !self.p.bv && !matches!(o, Add | Sub | Mul) { bail!("{t} needs mode bv") }
            self.i += 1;
            let b = self.bin(lv + 1)?;
            a = mk(o, &[a, b]);
        }
        Ok(a)
    }
    fn atom(&mut self) -> Res<Id> {
        let t = self.t.get(self.i).cloned().ok_or("syntax: unexpected end")?;
        self.i += 1;
        if t == "(" { let e = self.imp()?; self.need(")")?; return Ok(e); }
        if t == "~" { let a = self.atom()?; return Ok(mk(BNot, &[a])); }
        if t.starts_with(|c: char| c.is_ascii_digit()) {
            let r = match t.strip_prefix("0x") { Some(h) => u64::from_str_radix(h, 16), None => t.parse() };
            return r.map(num).map_err(|e| format!("{t}: {e}"));
        }
        if t == "True" || t == "False" { return Ok(boolean(t == "True")); }
        if self.eat("(") {
            if t == "frame" {
                let mut a = vec![];
                while !self.eat(")") { a.push(self.t.get(self.i).cloned().ok_or("frame")?); self.i += 1; self.eat(","); }
                return self.p.frame(&a[0], &a[1..]);
            }
            let mut a = vec![];
            while !self.eat(")") { a.push(self.imp()?); if !self.eat(",") { self.need(")")?; break; } }
            let (o, n) = match t.as_str() {
                "mulDivFits" => (MdOk, 3), "mulDivCeilFits" => (McOk, 3), "addFits" => (AddOk, 2), "mulFits" => (MulOk, 2),
                "mulDiv" => (Mdf, 3), "mulDivCeil" => (Mdc, 3), "old" => (Old, 1), "sum" => (Sum, 1), "checked_add" => (CAdd, 2),
                "sat_add" => (SAdd, 2), "checked_sub" => (CSub, 2), "checked_mul" => (CMul, 2), "min" => (Le, 2), "max" => (Lt, 2), _ => bail!("unknown function {t}") };
            if a.len() != n { bail!("{t} takes {n} argument(s)") }
            return Ok(match t.as_str() { "min" => mk(Ite, &[mk(Le, &a), a[0], a[1]]), "max" => mk(Ite, &[mk(Le, &a), a[1], a[0]]), _ => mk(o, &a) });
        }
        if let Some(c) = self.p.consts.iter().find(|x| x.0 == t) { return Ok(num(c.1)); }
        if let Some(c) = self.p.preds.iter().rev().find(|x| x.0 == t) { return Ok(c.1); }
        if let Some(c) = self.p.views.iter().find(|x| x.0 == t) { return Ok(c.1); }
        if t.contains('.') && self.p.field(&t).is_none() { bail!("unknown field {t}") }
        if ["if", "else", "and", "or", "not"].contains(&t.as_str()) || !t.starts_with(|c: char| c.is_alphabetic() || c == '_') { bail!("syntax: unexpected {t}") }
        Ok(ir::v(&t))
    }
}
