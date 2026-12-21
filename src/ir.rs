//! Hash-consed expressions (one arena, main thread only) and the flat evaluator they compile to.
//! Values are i128: exact integers for `mode int`, wrapping u64 for `mode bv`.
use std::cell::RefCell;
use std::collections::HashMap;

pub const MAX: u64 = u64::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Op {
    Num, Bool, Var, Add, Sub, Mul, Le, Lt, Eq, And, Or, Imp, Not, Ite, Mdf, Mdc,
    BAnd, BOr, BNot, Shl, Shr, Udiv, Ext, AddOk, MulOk, MdOk, McOk,
    // source only, removed by lowering
    Old, Sum, CAdd, CSub, CMul, SAdd,
}
use Op::*;

pub type Id = u32;
pub type Sym = u32;

/// `x`: the number, the symbol, or for Ext `lo << 8 | width`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Node { pub op: Op, pub a: [Id; 3], pub n: u8, pub x: u64 }

#[derive(Default)]
struct Arena { nodes: Vec<Node>, map: HashMap<Node, Id>, syms: Vec<String>, smap: HashMap<String, Sym> }
thread_local!(static A: RefCell<Arena> = RefCell::default());

fn intern(n: Node) -> Id {
    A.with(|a| {
        let a = &mut *a.borrow_mut();
        *a.map.entry(n).or_insert_with(|| { a.nodes.push(n); a.nodes.len() as u32 - 1 })
    })
}
pub fn node(i: Id) -> Node { A.with(|a| a.borrow().nodes[i as usize]) }
pub fn sym(s: &str) -> Sym {
    A.with(|a| {
        let a = &mut *a.borrow_mut();
        if let Some(&i) = a.smap.get(s) { return i; }
        a.syms.push(s.into());
        a.smap.insert(s.into(), a.syms.len() as u32 - 1);
        a.syms.len() as u32 - 1
    })
}
pub fn name(s: Sym) -> String { A.with(|a| a.borrow().syms[s as usize].clone()) }

pub fn num(v: u64) -> Id { intern(Node { op: Num, a: [0; 3], n: 0, x: v }) }
pub fn boolean(b: bool) -> Id { intern(Node { op: Bool, a: [0; 3], n: 0, x: b as u64 }) }
pub fn var(s: Sym) -> Id { intern(Node { op: Var, a: [0; 3], n: 0, x: s as u64 }) }
pub fn v(s: &str) -> Id { var(sym(s)) }
pub fn ext(e: Id, lo: u64, w: u64) -> Id { intern(Node { op: Ext, a: [e, 0, 0], n: 1, x: lo << 8 | w }) }
pub fn mk(op: Op, args: &[Id]) -> Id {
    let t = boolean(true);
    match op {
        And if args[0] == t => return args[1],
        And if args[1] == t => return args[0],
        Imp if args[0] == t => return args[1],
        _ => {}
    }
    let mut a = [0; 3];
    a[..args.len()].copy_from_slice(args);
    intern(Node { op, a, n: args.len() as u8, x: 0 })
}
pub fn conj(xs: impl IntoIterator<Item = Id>) -> Id { xs.into_iter().fold(boolean(true), |a, b| mk(And, &[a, b])) }
pub fn kids(i: Id) -> Vec<Id> { let n = node(i); n.a[..n.n as usize].to_vec() }

/// Rebuild bottom-up; `f` may replace a node before its children are visited.
pub fn rewrite(e: Id, memo: &mut HashMap<Id, Id>, f: &mut dyn FnMut(Id, &Node) -> Option<Id>) -> Id {
    if let Some(&r) = memo.get(&e) { return r; }
    let n = node(e);
    let r = match f(e, &n) {
        Some(r) => r,
        None if n.n == 0 => e,
        None => {
            let k: Vec<Id> = kids(e).into_iter().map(|x| rewrite(x, memo, f)).collect();
            if n.op == Ext { ext(k[0], n.x >> 8, n.x & 255) } else { mk(n.op, &k) }
        }
    };
    memo.insert(e, r);
    r
}
pub fn vars(e: Id, seen: &mut std::collections::HashSet<Id>, out: &mut std::collections::BTreeSet<Sym>) {
    if !seen.insert(e) { return; }
    let n = node(e);
    if n.op == Var { out.insert(n.x as Sym); }
    for k in kids(e) { vars(k, seen, out); }
}
pub fn names(e: Id) -> std::collections::BTreeSet<Sym> {
    let mut o = Default::default();
    vars(e, &mut Default::default(), &mut o);
    o
}
pub fn has(e: Id, op: Op) -> bool { node(e).op == op || kids(e).into_iter().any(|k| has(k, op)) }

pub fn show(e: Id) -> String {
    let n = node(e);
    let k: Vec<Id> = kids(e);
    let bin = |o: &str| format!("({} {} {})", show(k[0]), o, show(k[1]));
    let call = |f: &str| format!("{}({})", f, k.iter().map(|x| show(*x)).collect::<Vec<_>>().join(", "));
    match n.op {
        Num if n.x == MAX => "NOCAP".into(),
        Num => n.x.to_string(),
        Bool => if n.x == 1 { "True" } else { "False" }.into(),
        Var => name(n.x as Sym),
        Add => bin("+"), Sub => bin("-"), Mul => bin("*"), Le => bin("<="), Lt => bin("<"), Eq => bin("=="),
        And => bin("and"),
        Or => bin("or"), Imp => bin("==>"), Not => format!("not {}", show(k[0])),
        Ite => format!("({} if {} else {})", show(k[1]), show(k[0]), show(k[2])),
        BAnd => bin("&"), BOr => bin("|"), Shl => bin("<<"), Shr => bin(">>"), Udiv => bin("//"),
        BNot => format!("~{}", show(k[0])),
        Ext => format!("{}[bit {}..{}]", show(k[0]), n.x >> 8, (n.x >> 8) + (n.x & 255) - 1),
        Mdf => call("mulDiv"), Mdc => call("mulDivCeil"), AddOk => call("addFits"), MulOk => call("mulFits"),
        MdOk => call("mulDivFits"), McOk => call("mulDivCeilFits"), Old => call("old"), Sum => call("sum"),
        CAdd => call("checked_add"), CSub => call("checked_sub"), CMul => call("checked_mul"), SAdd => call("sat_add"),
    }
}

// ------------------------------------------------------------------ evaluator
pub const LANES: usize = 64;
pub type Col = [i128; LANES];

#[derive(Clone, Copy)]
pub struct Ins { pub op: Op, pub d: u32, pub a: [u32; 3], pub x: u64 }

/// Shared register file layout: every variable and every distinct subexpression has a register.
#[derive(Default, Clone)]
pub struct Regs { pub reg: HashMap<Id, u32>, pub n: u32 }

/// Append the instructions that compute `e`; returns its register.
pub fn compile(e: Id, r: &mut Regs, code: &mut Vec<Ins>) -> u32 {
    if let Some(&d) = r.reg.get(&e) { return d; }
    let k: Vec<u32> = kids(e).into_iter().map(|x| compile(x, r, code)).collect();
    let nd = node(e);
    let d = r.n;
    r.n += 1;
    r.reg.insert(e, d);
    if nd.op != Var {
        let mut a = [0; 3];
        a[..k.len()].copy_from_slice(&k);
        code.push(Ins { op: nd.op, d, a, x: nd.x });
    }
    d
}

pub fn muldiv(a: i128, b: i128, d: i128, ceil: bool) -> i128 {
    if d <= 0 || a < 0 || b < 0 { return 0; }
    let p = (a as u128).wrapping_mul(b as u128);
    (if ceil { p.div_ceil(d as u128) } else { p / d as u128 }) as i128
}

pub fn run(code: &[Ins], r: &mut [Col], bv: bool) {
    let m = |v: i128| if bv { v as u64 as i128 } else { v };
    for i in code {
        let (a, b, c) = (r[i.a[0] as usize], r[i.a[1] as usize], r[i.a[2] as usize]);
        let d = &mut r[i.d as usize];
        macro_rules! l { ($f:expr) => { for j in 0..LANES { d[j] = $f(a[j], b[j], c[j]) } } }
        let max = MAX as i128;
        match i.op {
            Num | Bool => *d = [i.x as i128; LANES],
            Add => l!(|x, y, _| m(x + y)), Sub => l!(|x, y, _| m(x - y)),
            Mul => l!(|x: i128, y: i128, _| (x as u64).wrapping_mul(y as u64) as i128),
            Le => l!(|x, y, _| (x <= y) as i128), Lt => l!(|x, y, _| (x < y) as i128), Eq => l!(|x, y, _| (x == y) as i128),
            And => l!(|x, y, _| x & y), Or => l!(|x, y, _| x | y), Imp => l!(|x, y, _| (x ^ 1) | y), Not => l!(|x, _, _| x ^ 1),
            Ite => l!(|x, y, z| if x != 0 { y } else { z }),
            Mdf => l!(|x, y, z| m(muldiv(x, y, z, false))), Mdc => l!(|x, y, z| m(muldiv(x, y, z, true))),
            MdOk => l!(|x, y, z| (z > 0 && muldiv(x, y, z, false) <= max) as i128),
            McOk => l!(|x, y, z| (z > 0 && muldiv(x, y, z, true) <= max) as i128),
            BAnd => l!(|x, y, _| x & y), BOr => l!(|x, y, _| x | y), BNot => l!(|x, _, _| x ^ max),
            Shl => l!(|x: i128, y: i128, _| ((x as u64) << (y as u64 % 64)) as i128),
            Shr => l!(|x: i128, y: i128, _| ((x as u64) >> (y as u64 % 64)) as i128),
            Udiv => l!(|x, y, _| if y > 0 { x / y } else { 0 }),
            Ext => { let (lo, w) = (i.x >> 8, i.x & 255); l!(|x: i128, _, _| (x >> lo) & ((1i128 << w) - 1)) }
            AddOk => l!(|x, y, _| (x + y <= max) as i128),
            MulOk => l!(|x: i128, y: i128, _| ((x as u128 * y as u128) <= max as u128) as i128),
            Var | Old | Sum | CAdd | CSub | CMul | SAdd => unreachable!(),
        }
    }
}
