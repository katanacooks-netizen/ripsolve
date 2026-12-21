//! Candidate invariants from fixed shapes over the declared fields. Nothing here knows any program.
//! Same list as the Python file committed first (templates.py): a == c, a != c, a <= b, a == b, sum <= f, sum == f,
//! a > 0 ==> b >= c; each plain and under every guard G ==> shape (G: named predicate, history flag, bool field).
use crate::ir::*;
use crate::parse::*;

pub fn templates(p: &Program, limit: Option<usize>) -> Vec<String> {
    let lay = |f: &str| p.layouts.iter().any(|l| f.split('.').next() == Some(&l.0));
    let mut named: Vec<(String, Ty)> = p.fields.iter().filter(|f| !lay(&f.0)).cloned().collect();
    named.extend(p.views.iter().map(|v| (v.0.clone(), v.2)));
    let pick = |f: &dyn Fn(Ty) -> bool| named.iter().filter(|x| f(x.1)).map(|x| x.0.clone()).collect::<Vec<_>>();
    let ints = pick(&|t| t != Ty::Bool && t != Ty::Key);
    let keys = pick(&|t| t == Ty::Key);
    let mut guards = pick(&|t| t == Ty::Bool);
    guards.extend(p.preds.iter().filter(|(_, e)| !has(*e, Op::Old) && p.kind(*e, &Default::default()) == Ok(Kind::Bool)).map(|x| x.0.clone()));
    let consts: Vec<String> = p.consts.iter().filter(|c| c.1 != MAX).map(|c| c.0.clone()).collect();
    let mut sums: Vec<String> = p.preds.iter().filter(|x| node(x.1).op == Op::Sum).map(|x| x.0.clone()).collect();
    if sums.is_empty() { sums = ints.iter().filter(|f| p.is_many(f)).map(|f| format!("sum({f})")).collect() }
    let mut base = vec![];
    for o in ["==", "!="] { for a in &ints { for c in std::iter::once("0").chain(consts.iter().map(|x| x.as_str())) { base.push(format!("{a} {o} {c}")) } } }
    for a in &ints { for b in &ints { if a != b { base.push(format!("{a} <= {b}")) } } }
    for l in [&ints, &keys] { for i in 0..l.len() { for j in i + 1..l.len() { base.push(format!("{} == {}", l[i], l[j])) } } }
    let mut s = vec![];
    for o in ["<=", "=="] { for x in &sums { for f in ints.iter().filter(|f| !p.is_many(f)) { s.push(format!("{x} {o} {f}")) } } }
    let guarded: Vec<String> = guards.iter().flat_map(|g| base.iter().filter(move |b| !b.starts_with(&format!("{g} "))).map(move |b| format!("{g} ==> {b}"))).collect();
    let mut imp = vec![];
    for a in &ints { for b in &ints { if a != b { for c in consts.iter().chain(&ints) { if c != a && c != b { imp.push(format!("{a} > 0 ==> {b} >= {c}")) } } } } }
    let groups = [s, base, guarded, imp];
    let Some(n) = limit else { return groups.concat() };
    // a small batch still sees every shape: the same share of each group, evenly spaced
    let mut take: Vec<usize> = groups.iter().map(|g| g.len().min((n / 4).max(1))).collect();
    let all: usize = groups.iter().map(|g| g.len()).sum();
    while take.iter().sum::<usize>() < n.min(all) { for i in 0..4 { if take[i] < groups[i].len() && take.iter().sum::<usize>() < n { take[i] += 1 } } }
    groups.iter().zip(&take).flat_map(|(g, m)| (0..*m).map(move |k| g[k * g.len() / m].clone())).take(n).collect()
}
