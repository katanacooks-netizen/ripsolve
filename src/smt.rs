//! Solver behind a small trait; the implementation speaks SMT-LIB to a long-lived z3 process.
//! Everything is asserted once under a literal; a query only chooses which literals to assume.
use crate::ir::*;
use crate::parse::{Kind, Ty};
use std::collections::{HashMap, HashSet};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Ans { Unsat, Sat, Unknown }
pub trait Solver: Send {
    fn say(&mut self, s: &str);
    fn check(&mut self, lits: &[String]) -> Ans;
    fn core(&mut self) -> Vec<String>;
    fn values(&mut self, terms: &[String]) -> Vec<u128>;
}

pub struct Z3 { child: Child, i: ChildStdin, o: BufReader<ChildStdout>, buf: String, pub ms: f64, pub n: usize }
pub const RLIMIT: u64 = 6_000_000; // work bound independent of machine load
extern "C" { fn prctl(option: i32, signal: u64, ...) -> i32; }
impl Z3 {
    pub fn new(path: &str, wall_ms: u64) -> Z3 {
        let mut c = Command::new(path);
        c.args(["-in", "-smt2"]).stdin(Stdio::piped()).stdout(Stdio::piped());
        // z3 ends when the thread that started it ends, also when this program is killed: it would not notice a closed pipe while it works
        unsafe { std::os::unix::process::CommandExt::pre_exec(&mut c, || { if prctl(1, 9) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) } }); }
        let mut child = c.spawn().expect("z3");
        let (i, o) = (child.stdin.take().unwrap(), BufReader::new(child.stdout.take().unwrap()));
        let mut z = Z3 { child, i, o, buf: String::new(), ms: 0., n: 0 };
        z.say(&format!("(set-option :produce-models true)(set-option :produce-unsat-assumptions true)(set-option :timeout {wall_ms})(set-option :rlimit {RLIMIT})"));
        z
    }
    fn ask(&mut self, s: &str) -> String {
        self.buf.push_str(s);
        self.buf.push('\n');
        self.i.write_all(self.buf.as_bytes()).expect("z3 pipe");
        self.i.flush().unwrap();
        self.buf.clear();
        let (mut out, mut d) = (String::new(), 0i32);
        loop {
            let at = out.len();
            if self.o.read_line(&mut out).unwrap_or(0) == 0 { return out; }
            d += out[at..].matches('(').count() as i32 - out[at..].matches(')').count() as i32;
            if d <= 0 && !out.trim().is_empty() { return out; }
        }
    }
}
impl Drop for Z3 { fn drop(&mut self) { let _ = self.child.kill(); let _ = self.child.wait(); } }
impl Solver for Z3 {
    fn say(&mut self, s: &str) { self.buf.push_str(s); self.buf.push('\n') }
    fn check(&mut self, lits: &[String]) -> Ans {
        let t = std::time::Instant::now();
        let r = self.ask(&format!("(check-sat-assuming ({}))", lits.join(" ")));
        self.ms += t.elapsed().as_secs_f64() * 1e3;
        self.n += 1;
        match r.trim() { "unsat" => Ans::Unsat, "sat" => Ans::Sat, "unknown" => Ans::Unknown, x => panic!("z3: {x}") }
    }
    fn core(&mut self) -> Vec<String> { self.ask("(get-unsat-assumptions)").trim().trim_matches(|c| c == '(' || c == ')').split_whitespace().map(String::from).collect() }
    fn values(&mut self, terms: &[String]) -> Vec<u128> {
        if terms.is_empty() { return vec![]; }
        let r = self.ask(&format!("(get-value ({}))", terms.join(" ")));
        // ((t1 v1)\n (t2 v2)...): strip, then read each value after its term
        let mut rest = r.trim().strip_prefix('(').unwrap_or("");
        terms.iter().map(|t| {
            let p = rest.find(t.as_str()).unwrap_or(0);
            rest = &rest[p + t.len()..];
            let e = rest.find("\n").unwrap_or(rest.len());
            let s = rest[..e].trim().trim_end_matches(')').trim();
            let (v, neg) = match s.strip_prefix("(- ") { Some(x) => (x, true), None => (s, false) };
            rest = &rest[e..];
            if neg { return 0; }
            match v { "true" => 1, "false" => 0, _ => if let Some(h) = v.strip_prefix("#x") { u128::from_str_radix(h, 16).unwrap_or(0) } else { v.parse().unwrap_or(0) } }
        }).collect()
    }
}

/// Writes IR into one solver: every distinct subexpression becomes a named definition, once.
pub struct Enc { pub bv: bool, done: HashSet<Id>, sites: Vec<(Op, [Id; 3])>, kinds: HashMap<Sym, Kind>, lits: HashMap<Id, String>, pub exact: bool }
impl Enc {
    pub fn new(bv: bool, kinds: HashMap<Sym, Kind>, exact: bool, s: &mut dyn Solver) -> Enc {
        let t = if bv { "(_ BitVec 64)" } else { "Int" };
        for f in ["Mdf", "Mdc"] { s.say(&format!("(declare-fun {f} ({t} {t} {t}) {t})(declare-fun {f}Ok ({t} {t} {t}) Bool)")) }
        s.say(&format!("(declare-fun MulOk ({t} {t}) Bool)"));
        Enc { bv, done: HashSet::new(), sites: vec![], kinds, lits: HashMap::new(), exact }
    }
    fn n(&self, v: u64) -> String { if self.bv { format!("#x{v:016x}") } else { v.to_string() } }
    pub fn declare(&mut self, s: &mut dyn Solver, y: Sym) {
        if self.done.insert(var(y)) {
            let k = self.kinds.get(&y).copied().unwrap_or(Kind::Int);
            s.say(&format!("(declare-const v{y} {})", if k == Kind::Bool { "Bool" } else if self.bv { "(_ BitVec 64)" } else { "Int" }));
        }
    }
    /// Name of the term for `e`, defining whatever is missing.
    pub fn term(&mut self, s: &mut dyn Solver, e: Id) -> String {
        let n = node(e);
        match n.op {
            Op::Num => return self.n(n.x),
            Op::Bool => return if n.x == 1 { "true" } else { "false" }.into(),
            Op::Var => { self.declare(s, n.x as Sym); return format!("v{}", n.x); }
            _ => {}
        }
        if !self.done.insert(e) { return format!("n{e}"); }
        let k: Vec<String> = kids(e).into_iter().map(|x| self.term(s, x)).collect();
        let (bv, a) = (self.bv, k.join(" "));
        let w = |b: &str, i: &str| format!("({} {a})", if bv { b } else { i });
        let is_bool = matches!(n.op, Op::Le | Op::Lt | Op::Eq | Op::And | Op::Or | Op::Imp | Op::Not | Op::AddOk | Op::MulOk | Op::MdOk | Op::McOk)
            || n.op == Op::Ite && self.is_bool(n.a[1]);
        let d = match n.op {
            Op::Add => w("bvadd", "+"), Op::Sub => w("bvsub", "-"), Op::Mul => w("bvmul", "*"), Op::Le => w("bvule", "<="), Op::Lt => w("bvult", "<"),
            Op::Eq => format!("(= {a})"), Op::And => format!("(and {a})"), Op::Or => format!("(or {a})"), Op::Imp => format!("(=> {a})"),
            Op::Not => format!("(not {a})"), Op::Ite => format!("(ite {a})"),
            Op::Mdf => format!("(Mdf {a})"), Op::Mdc => format!("(Mdc {a})"), Op::MdOk => format!("(MdfOk {a})"), Op::McOk => format!("(MdcOk {a})"),
            Op::BAnd => format!("(bvand {a})"), Op::BOr => format!("(bvor {a})"), Op::BNot => format!("(bvnot {a})"),
            Op::Shl => format!("(bvshl {} (bvand {} #x000000000000003f))", k[0], k[1]), Op::Shr => format!("(bvlshr {} (bvand {} #x000000000000003f))", k[0], k[1]),
            Op::Udiv => format!("(ite (= {1} {0}) {0} (bvudiv {2} {1}))", self.n(0), k[1], k[0]),
            Op::Ext => { let (lo, wd) = (n.x >> 8, n.x & 255); format!("((_ zero_extend {}) ((_ extract {} {lo}) {a}))", 64 - wd, lo + wd - 1) }
            Op::AddOk => format!("(bvule {} (bvnot {}))", k[0], k[1]),
            Op::MulOk => match (node(n.a[0]), node(n.a[1])) {
                (_, c) if c.op == Op::Num && c.x > 0 => format!("(bvule {} {})", k[0], self.n(MAX / c.x)),
                (c, _) if c.op == Op::Num && c.x > 0 => format!("(bvule {} {})", k[1], self.n(MAX / c.x)),
                _ => format!("(MulOk {a})"),
            },
            _ => unreachable!(),
        };
        s.say(&format!("(define-fun n{e} () {} {d})", if is_bool { "Bool" } else if bv { "(_ BitVec 64)" } else { "Int" }));
        if matches!(n.op, Op::Mdf | Op::Mdc | Op::MdOk | Op::McOk) { self.site(s, if matches!(n.op, Op::Mdf | Op::MdOk) { Op::Mdf } else { Op::Mdc }, n.a) }
        format!("n{e}")
    }
    fn is_bool(&self, e: Id) -> bool {
        let n = node(e);
        match n.op { Op::Var => self.kinds.get(&(n.x as Sym)) == Some(&Kind::Bool), Op::Ite => self.is_bool(n.a[1]),
            Op::Bool | Op::Le | Op::Lt | Op::Eq | Op::And | Op::Or | Op::Imp | Op::Not | Op::AddOk | Op::MulOk | Op::MdOk | Op::McOk => true, _ => false }
    }
    /// The lemma facts: the whole theory of mulDiv the solver gets.
    fn site(&mut self, s: &mut dyn Solver, op: Op, a: [Id; 3]) {
        if self.sites.contains(&(op, a)) { return; }
        let f = |o: Op| if o == Op::Mdf { "Mdf" } else { "Mdc" };
        let t: Vec<String> = a.iter().map(|x| self.term(s, *x)).collect();
        let (x, y, d, z, le) = (&t[0], &t[1], &t[2], self.n(0), if self.bv { "bvule" } else { "<=" });
        let q = format!("({} {x} {y} {d})", f(op));
        let ok = if self.bv { format!("({}Ok {x} {y} {d})", f(op)) } else { format!("(and (<= 0 {x}) (<= 0 {y}) (< 0 {d}))") };
        let mut out = String::new();
        let mut fact = |p: String, c: String| out.push_str(&format!("(assert (=> {p} {c}))"));
        if self.bv {
            fact(ok.clone(), format!("(not (= {d} {z}))"));
            fact(format!("(and (not (= {d} {z})) (or ({le} {x} {d}) ({le} {y} {d})))"), ok.clone());
        } else {
            fact(ok.clone(), format!("(<= 0 {q})"));
            fact(format!("(= {d} 0)"), format!("(= {q} 0)"));
        }
        fact(format!("(and {ok} (or (= {x} {z}) (= {y} {z})))"), format!("(= {q} {z})"));
        for (u, w) in [(x, y), (y, x)] {
            fact(format!("(and {ok} ({le} {u} {d}))"), format!("({le} {q} {w})"));
            fact(format!("(and {ok} (= {u} {d}))"), format!("(= {q} {w})"));
            fact(format!("(and {ok} ({le} {d} {u}))"), format!("({le} {w} {q})"));
        }
        if !self.bv {
            for (o2, b) in &self.sites {
                let u: Vec<String> = b.iter().map(|x| if node(*x).op == Op::Num { self.n(node(*x).x) } else if node(*x).op == Op::Var { format!("v{}", node(*x).x) } else { format!("n{x}") }).collect();
                let q2 = format!("({} {} {} {})", f(*o2), u[0], u[1], u[2]);
                if *o2 == op {
                    for (a, b, qa, qb) in [(&t, &u, &q, &q2), (&u, &t, &q2, &q)] {
                        fact(format!("(and (= {} {}) (< 0 {}) (<= 0 {}) (<= 0 {}) (<= {} {}) (<= {} {}))", a[2], b[2], a[2], a[0], a[1], a[0], b[0], a[1], b[1]), format!("(<= {qa} {qb})"));
                    }
                } else {
                    let (fl, ce) = if op == Op::Mdf { (&q, &q2) } else { (&q2, &q) };
                    fact(format!("(and (= {} {}) (= {} {}) (= {} {}))", t[0], u[0], t[1], u[1], t[2], u[2]), format!("(and (<= {fl} {ce}) (<= {ce} (+ {fl} 1)))"));
                }
            }
        }
        if self.exact {
            if self.bv { out.push_str(&format!("(assert (or (= {x} {z}) (= {y} {z}) (= {x} {d}) (= {y} {d})))")) }
            else if op == Op::Mdf { out.push_str(&format!("(assert (=> {ok} (and (<= (* {q} {d}) (* {x} {y})) (< (* {x} {y}) (+ (* {q} {d}) {d})))))")) }
            else { out.push_str(&format!("(assert (=> {ok} (and (>= (* {q} {d}) (* {x} {y})) (> (* {x} {y}) (- (* {q} {d}) {d})))))")) }
        }
        s.say(&out);
        self.sites.push((op, a));
    }
    /// A literal that, when assumed, asserts `e`.
    pub fn lit(&mut self, s: &mut dyn Solver, e: Id) -> String {
        if let Some(l) = self.lits.get(&e) { return l.clone(); }
        let t = self.term(s, e);
        let l = format!("l{e}");
        s.say(&format!("(declare-const {l} Bool)(assert (=> {l} {t}))"));
        self.lits.insert(e, l.clone());
        l
    }
    pub fn bounds(&mut self, s: &mut dyn Solver, base: &[(Sym, Ty)]) {
        for (y, t) in base {
            self.declare(s, *y);
            if *t == Ty::Bool { continue; }
            if !self.bv { s.say(&format!("(assert (<= 0 v{y}))")) }
            if let Some(m) = t.max() { if !self.bv || m < MAX { s.say(&format!("(assert ({} v{y} {}))", if self.bv { "bvule" } else { "<=" }, self.n(m))) } }
        }
    }
}
