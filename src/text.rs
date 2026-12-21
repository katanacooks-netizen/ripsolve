//! Short text answers: at most 40 lines / 4 KB unless --more. Never raw solver output.
use crate::db::*;
use crate::db::Node;
use crate::ir::*;
use crate::parse::*;
use crate::vc::*;
use std::collections::BTreeSet;

fn cap(l: Vec<String>, more: bool) -> String {
    if more { return l.join("\n"); }
    let (mut out, mut n) = (vec![], 0);
    for (i, x) in l.iter().enumerate() {
        let x: String = if x.chars().count() > 230 { x.chars().take(227).collect::<String>() + "..." } else { x.clone() };
        if i >= 39 || n + x.len() > 4000 { out.push(format!("... {} more lines (--more)", l.len() - i)); break; }
        n += x.len() + 1;
        out.push(x);
    }
    out.join("\n")
}
fn num(v: u64, t: Option<Ty>) -> String {
    match t { Some(Ty::Bool) => (v == 1).to_string(), _ if v == MAX => "MAX".into(), _ if v >= 1 << 40 => format!("{v} (~2^{})", 63 - v.leading_zeros()), _ => v.to_string() }
}
fn lay<'a>(p: &'a Program, f: &str) -> Option<&'a str> { p.layouts.iter().find(|l| f.split('.').next() == Some(&l.0)).map(|l| l.0.as_str()) }

/// Named non-zero values; words of a layout are shown through their named parts.
fn fields(p: &Program, vars: &[(String, u64)], only: Option<&BTreeSet<String>>) -> String {
    let mut out = vec![];
    for (f, v) in vars {
        if lay(p, f).is_some() || f.starts_with("rest") && *v == 0 || *v == 0 || only.is_some_and(|o| !o.contains(f)) { continue; }
        let g = f.strip_prefix("other.").map(|x| format!("{}.{x}", p.many.as_ref().unwrap()));
        out.push(format!("{f}={}", num(*v, p.field(g.as_deref().unwrap_or(f)))));
    }
    for (f, e, t) in &p.views {
        let n = node(*e);
        let (w, lo, wd) = if n.op == Op::Ext { (name(node(n.a[0]).x as Sym), n.x >> 8, n.x & 255) } else { (name(n.x as Sym), 0, 64) };
        if only.is_some_and(|o| !o.contains(&w)) { continue; }
        if let Some((_, v)) = vars.iter().find(|x| x.0 == w) { let v = if wd == 64 { *v } else { v >> lo & ((1 << wd) - 1) }; if v != 0 { out.push(format!("{f}={}", num(v, Some(*t)))) } }
    }
    if out.is_empty() { "everything 0".into() } else { out.join(", ") }
}
fn trace(db: &DB, t: &[Step]) -> Vec<String> {
    let (p, vars) = (&db.p, &db.e.reach.vars);
    let z = |s: &Step| vars.iter().cloned().zip(s.st.iter().copied()).collect::<Vec<_>>();
    t.iter().enumerate().map(|(i, s)| {
        let Some(o) = s.op else { return format!("  {i}. initial state: {}", fields(p, &z(s), None)) };
        let a: Vec<String> = p.flats[o].args.iter().zip(&s.args).filter(|x| *x.1 != 0).map(|((n, t), v)| format!("{}={}", name(*n), num(*v, Some(*t)))).collect();
        let ch: BTreeSet<String> = vars.iter().enumerate().filter(|(k, _)| s.st[*k] != t[i - 1].st[*k]).map(|x| x.1.clone()).collect();
        let zero: Vec<&String> = vars.iter().enumerate().filter(|(k, v)| s.st[*k] == 0 && ch.contains(*v) && lay(p, v).is_none()).map(|x| x.1).collect();
        format!("  {i}. {}({}){} -> {}{}", p.ops[o].0, a.join(", "), if s.second { " by the second account" } else { "" },
            if ch.is_empty() { "nothing changes".into() } else { fields(p, &z(s), Some(&ch)) }, if zero.is_empty() { String::new() } else { format!("; now 0: {}", zero.iter().map(|x| x.as_str()).collect::<Vec<_>>().join(", ")) })
    }).collect()
}
fn state(db: &DB, c: usize, s: &[u64], only: Option<&BTreeSet<String>>) -> String {
    fields(&db.p, &db.e.g.ctx[c].base.iter().map(|b| name(b.0)).zip(s.iter().copied()).collect::<Vec<_>>(), only)
}

pub fn open(db: &mut DB, more: bool) -> Res<String> {
    let nodes = db.nodes()?;
    let top: Vec<&Node> = nodes.iter().filter(|n| !n.name.contains('@')).collect();
    let cnt = |s| top.iter().filter(|n| n.st == s).count();
    let mut out = vec![format!("{}: {} proved, {} false, {} undecided; invariants accepted: {}", db.name, cnt(St::Proved), cnt(St::False), cnt(St::Undecided), db.accepted.len())];
    let mut und: Vec<(usize, &Node)> = top.iter().filter(|n| n.st == St::Undecided).map(|n| (db.size(n), *n)).collect();
    und.sort_by_key(|x| x.0);
    for (s, n) in und {
        out.push(format!("UNDECIDED {}  size {s}: {}", n.name, n.why));
        let mut k: Vec<(usize, &Node)> = nodes.iter().filter(|k| n.kids.contains(&k.name) && k.st == St::Undecided).map(|k| (db.size(k), k)).collect();
        k.sort_by_key(|x| x.0);
        for (s, k) in k { out.push(format!("    not yet shown to be preserved: {}  size {s}", k.name)) }
    }
    for n in &top { if n.st == St::False { out.push(format!("FALSE {}: broken by {} transaction(s); see why {}", n.name, n.trace.as_ref().unwrap().len() - 1, n.name)) } }
    if !db.accepted.is_empty() { out.push("invariants in use:".into()); for (n, t) in &db.accepted { out.push(format!("    {n}: {t}")) } }
    if more { for n in &top { if n.st == St::Proved { out.push(format!("PROVED {} ({} ms)", n.name, n.ms)) } } }
    Ok(cap(out, more))
}

pub fn why(db: &mut DB, q: &str, more: bool) -> Res<String> {
    let nodes = db.nodes()?;
    if let Some((n, v)) = db.last.iter().find(|x| x.0 == q).cloned() { if v.v != "INVARIANT" {
        let mut out = vec![format!("{} {n}: {}", v.v, v.text), format!("  {}", v.why)];
        if let Some(t) = &v.trace { out.extend(trace(db, t)) }
        if let Some(s) = &v.state { let c = v.op.unwrap_or(db.e.g.init); match db.shrink_verdict(&v) {
            Some(s) => out.push(format!("  from this state (it may be unreachable): {}", state(db, c, &s, None))),
            None => out.push(format!("  the solver could not rule out: {}", state(db, c, s, None))) } }
        return Ok(cap(out, more));
    } }
    let near: Vec<&Node> = nodes.iter().filter(|n| n.name == q).chain(nodes.iter().filter(|n| n.name.contains(q))).collect();
    let Some(n) = near.first() else { return Ok(format!("no node {q}")) };
    if n.name != q && near.iter().filter(|n| !n.name.contains('@')).count() > 1 { return Ok(format!("no node {q}; did you mean {}", near.iter().take(6).map(|n| n.name.as_str()).collect::<Vec<_>>().join(", "))); }
    let c = n.goal.ctx;
    let mut out = vec![format!("{} {}", match n.st { St::Proved => "PROVED", St::False => "FALSE", _ => "UNDECIDED" }, n.name)];
    if n.st == St::Proved { out.push(format!("  follows from: {}", if n.uses.is_empty() { "definitions only".into() } else { n.uses.join("; ") })); return Ok(cap(out, more)); }
    out.push(format!("  want: {}", show(n.goal.e)));
    if let Some(t) = &n.trace { out.push("  these transactions break it:".into()); out.extend(trace(db, t)); return Ok(cap(out, more)); }
    // lets that feed the goal, then checks touching the same names
    let items = db.e.g.ctx[c].items[..n.goal.upto].to_vec();
    let mut seen = names(n.goal.e);
    let first = seen.clone();
    let mut lets = vec![];
    for it in items.iter().rev() { if let It::Let(s, e) = it { if seen.contains(s) { seen.extend(names(*e)); lets.push(it.clone()) } } }
    let mut asm: Vec<&It> = items.iter().filter(|i| matches!(i, It::Asm(_, e, _) if !names(*e).is_disjoint(&seen))).collect();
    asm.sort_by_key(|i| if let It::Asm(_, e, _) = i { names(*e).is_disjoint(&first) } else { true });
    if let Some(s) = &n.state {
        out.push("  state not ruled out (it may be unreachable; an invariant that excludes it would help):".into());
        let on: BTreeSet<String> = seen.iter().map(|s| name(*s)).collect();
        out.push(format!("    before: {}", state(db, c, s, if more { None } else { Some(&on) })));
        let (x, _) = db.e.exec[c].with(&[]);
        let mut f = x.file();
        for (k, b) in x.base.iter().enumerate() { f[b.0 as usize] = [s[k] as i128; LANES] }
        run(&x.code, &mut f, x.bv);
        let v: Vec<String> = lets.iter().rev().take(14).filter_map(|i| if let It::Let(s, _) = i { Some(format!("{}={}", name(*s), f[x.regs.reg[&var(*s)] as usize][0])) } else { None }).collect();
        if !v.is_empty() { out.push(format!("    then: {}", v.join(", "))) }
    } else { out.push(format!("  {}", n.why)) }
    let k: Vec<String> = nodes.iter().filter(|k| n.kids.contains(&k.name) && k.st == St::Undecided).map(|k| k.name.split('@').nth(1).unwrap().to_string()).collect();
    if !k.is_empty() { out.push(format!("  as an invariant it is not shown to be preserved by: {}", k.join(", "))) }
    if !db.accepted.is_empty() { out.push(format!("  already assumed: {}", db.accepted.iter().map(|x| x.0.as_str()).collect::<Vec<_>>().join(", "))) }
    let mut facts: Vec<String> = lets.iter().map(|i| if let It::Let(s, e) = i { format!("    {} = {}", name(*s), show(*e)) } else { String::new() }).collect();
    facts.extend(asm.iter().map(|i| if let It::Asm(l, e, _) = i { format!("    [{l}] {}", show(*e)) } else { String::new() }));
    if !facts.is_empty() { out.push("  relevant facts:".into()) }
    let n = facts.len();
    out.extend(facts.into_iter().take(if more { usize::MAX } else { 14 }));
    if n > 14 && !more { out.push(format!("    ... {} more (--more)", n - 14)) }
    Ok(cap(out, more))
}

pub fn feed(db: &mut DB, r: &serde_json::Value, more: bool) -> String {
    let m = &r["ms"];
    let c: Vec<String> = r["counts"].as_object().unwrap().iter().map(|(k, v)| format!("{v} {k}")).collect();
    let mut out = vec![format!("{} candidate(s) (+ the promises themselves): {}", r["n"], c.join(", ")),
        format!("time {} ms: concrete states {}, solver phase {}, questions {}; {} solver queries took {} ms; {} concrete states", m["total"], m["states"].as_f64().unwrap() + m["transitions"].as_f64().unwrap(), m["houdini"], m["nodes"], r["solver_queries"], m["in_solver"], r["concrete_states"])];
    let last = db.last.clone();
    if last.len() <= 60 || more { for (n, v) in &last {
        let s = if last.len() <= 12 && v.op.is_some() { db.shrink_verdict(v).map(|s| format!("; e.g. from {}", state(db, v.op.unwrap(), &s, None))).unwrap_or_default() } else { String::new() };
        out.push(format!("  {} {n}: {}{}{s}", v.v, v.text, if v.v == "INVARIANT" { String::new() } else { format!(" -- {}", v.why) }));
    } }
    let need: Vec<String> = db.accepted.iter().filter(|a| r["needed"].as_array().unwrap().iter().any(|x| *x == a.0)).map(|a| format!("{}: {}", a.0, a.1)).collect();
    out.push(format!("needed by some promise: {}", if need.is_empty() { "none".into() } else { need.join(";  ") }));
    let l = |k: &str| r[k].as_array().unwrap().iter().map(|x| x.as_str().unwrap().to_string()).collect::<Vec<_>>().join(", ");
    out.push(format!("left undecided: {}{}", if l("open").is_empty() { "nothing".into() } else { l("open") }, if l("false").is_empty() { String::new() } else { format!("; false: {}", l("false")) }));
    cap(out, more)
}
