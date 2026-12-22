//! A project may have an older helper (Percolator/Verify/Ripsolve.lean) than this clone. The lemmas and tactics that a proof uses and the
//! project lacks are written into the generated file, in a namespace of their own, so that the file compiles there as it is and still
//! compiles after the project takes a newer helper.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone)]
struct Block { name: String, tactic: bool, term: bool, text: String }
const HEADS: [&str; 13] = ["theorem ", "def ", "partial def ", "inductive ", "macro ", "elab ", "simproc_decl ", "/--", "/-!", "namespace ", "end ", "open ", "variable "];
fn part(c: char) -> bool { c.is_alphanumeric() || c == '_' || c == '\'' }

/// The declarations of a helper, in order.
fn blocks(src: &str) -> Vec<Block> {
    let mut out: Vec<Block> = vec![];
    let mut cur = String::new();
    // inside a comment, or right after the one that belongs to the next declaration
    let (mut inside, mut after) = (false, false);
    let flush = |cur: &mut String, out: &mut Vec<Block>| {
        let t = std::mem::take(cur);
        let head = t.lines().find(|l| !doc_line(&t, l)).unwrap_or("");
        for (k, tactic, term) in [("theorem ", false, false), ("def ", false, false), ("partial def ", false, false), ("inductive ", false, false), ("macro ", true, false), ("elab ", true, false), ("simproc_decl ", false, true)] {
            if let Some(r) = head.strip_prefix(k) {
                let name: String = if tactic { r.trim_start_matches('"').split(|c: char| c == '"' || c == ' ').next().unwrap().into() } else { r.chars().take_while(|c| part(*c) || *c == '.').collect() };
                out.push(Block { name, tactic, term, text: t.trim_end().to_string() + "\n" });
                return;
            }
        }
    };
    for l in src.lines() {
        if HEADS.iter().any(|h| l.starts_with(h)) && !inside && !after { flush(&mut cur, &mut out) }
        let doc = l.starts_with("/--") || l.starts_with("/-!");
        if doc || inside { inside = !l.ends_with("-/"); after = !inside; } else { after = false }
        cur.push_str(l); cur.push('\n');
    }
    flush(&mut cur, &mut out);
    out
}
/// Whether `l` belongs to the comment in front of a declaration.
fn doc_line(t: &str, l: &str) -> bool { if !t.starts_with("/-") { return false; } let end = t.find("-/").map_or(0, |i| i + 2); (l.as_ptr() as usize - t.as_ptr() as usize) < end || l.is_empty() }

/// Replace `word` where it stands alone.
fn swap(text: &str, word: &str, new: &str) -> String {
    let (mut out, mut i) = (String::new(), 0);
    while let Some(k) = text[i..].find(word) {
        let (a, b) = (i + k, i + k + word.len());
        let free = !text[..a].ends_with(|c| part(c) || c == '.') && !text[b..].starts_with(part);
        out.push_str(&text[i..a]);
        out.push_str(if free { new } else { word });
        i = b;
    }
    out + &text[i..]
}
fn has(text: &str, word: &str) -> bool { swap(text, word, "") != text }

/// `o` for a project whose helper is `theirs`. `scripts` are the line ranges (from, to) that the tool wrote; they are moved along.
/// With `deep`, tactics that only use something changed are carried too. Err: a statement needs a definition that the project lacks.
pub fn carry(o: &str, scripts: &mut [(usize, usize)], ours: &str, theirs: &str, deep: bool) -> Result<String, String> {
    let (all, old) = (blocks(ours), blocks(theirs));
    let had: BTreeMap<&str, &str> = old.iter().map(|b| (b.name.as_str(), b.text.as_str())).collect();
    let lines: Vec<&str> = o.lines().collect();
    let wrote = |n: usize| scripts.iter().any(|s| n >= s.0 && n < s.1);
    let mine: String = lines.iter().enumerate().filter(|(n, _)| wrote(*n)).map(|(_, l)| format!("{l}\n")).collect();
    let rest: String = lines.iter().enumerate().filter(|(n, l)| !wrote(*n) && !l.trim_start().starts_with("--")).map(|(_, l)| format!("{l}\n")).collect();
    let full = |b: &Block| format!("Ripsolve.Flat.{}", b.name);
    let new: Vec<&Block> = all.iter().filter(|b| had.get(b.name.as_str()) != Some(&b.text.as_str())).collect();
    let mut need: BTreeSet<&str> = new.iter().filter(|b| if b.tactic { has(&mine, &b.name) } else { has(&mine, &full(b)) || has(&rest, &full(b)) || has(&rest, &b.name) && !had.contains_key(b.name.as_str()) }).map(|b| b.name.as_str()).collect();
    // what those use: always what is missing there, with `deep` also what is changed or uses something changed
    let mut changed: BTreeSet<&str> = new.iter().map(|b| b.name.as_str()).collect();
    if deep {
        loop {
            let more: Vec<&str> = all.iter().filter(|b| !changed.contains(b.name.as_str()) && changed.iter().any(|c| has(&b.text, c))).map(|b| b.name.as_str()).collect();
            if more.is_empty() { break; }
            changed.extend(more);
        }
        need.extend(all.iter().filter(|b| changed.contains(b.name.as_str()) && b.tactic && has(&mine, &b.name)).map(|b| b.name.as_str()));
    }
    loop {
        let more: Vec<&str> = all.iter().filter(|b| !need.contains(b.name.as_str()) && (deep && changed.contains(b.name.as_str()) || !had.contains_key(b.name.as_str())) && all.iter().any(|x| need.contains(x.name.as_str()) && (has(&x.text, &b.name) || b.name.starts_with(&format!("{}.", x.name))))).map(|b| b.name.as_str()).collect();
        if more.is_empty() { break; }
        need.extend(more);
    }
    if need.is_empty() { return Ok(o.into()); }
    let used: Vec<&Block> = all.iter().filter(|b| need.contains(b.name.as_str())).collect();
    if let Some(b) = used.iter().find(|b| b.term) { return Err(b.name.clone()); }
    let tokens: Vec<&str> = used.iter().filter(|b| b.tactic).map(|b| b.name.as_str()).collect();
    let rename = |t: &str| tokens.iter().fold(t.to_string(), |t, k| swap(&t, k, &format!("rs_{k}")));
    let space = lines.iter().position(|l| l.starts_with("namespace "));
    let helper = "Helper";
    let mut add = vec!["/-! What this proof uses from a newer ripsolve helper than the one in Percolator/Verify/Ripsolve.lean. -/".to_string(), format!("namespace {helper}")];
    if tokens.is_empty() { add.push("open Ripsolve.Flat".into()) } else { add.push("open Lean Meta Elab Tactic Ripsolve Ripsolve.Flat LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith".into()) }
    for b in &used {
        let t = if b.tactic { rename(&b.text) } else { b.text.clone() };
        for l in t.lines() {
            let mut l = l.to_string();
            for (k, n) in [("theorem ", "private theorem "), ("def ", "private def "), ("partial def ", "private partial def "), ("macro ", "scoped macro "), ("elab ", "scoped elab ")] { if l.starts_with(k) { l = l.replacen(k, n, 1); break; } }
            if !l.is_empty() { add.push(l) }
        }
    }
    add.push(format!("end {helper}"));
    if !tokens.is_empty() { add.push(format!("open scoped {helper}")) }
    let at = space.map_or_else(|| lines.iter().rposition(|l| l.starts_with("import ")).unwrap_or(0), |s| s) + 1;
    let mut out: Vec<String> = vec![];
    for (n, l) in lines.iter().enumerate() {
        if n == at { out.append(&mut add.clone()) }
        let mut l = l.to_string();
        for b in used.iter().filter(|b| !b.tactic) {
            l = swap(&l, &full(b), &format!("{helper}.{}", b.name));
            if !wrote(n) && !l.trim_start().starts_with("import ") { l = swap(&l, &b.name, &format!("{helper}.{}", b.name)) }
        }
        out.push(if wrote(n) { rename(&l) } else { l });
    }
    for s in scripts.iter_mut() { if s.0 >= at { *s = (s.0 + add.len(), s.1 + add.len()) } }
    Ok(out.join("\n") + "\n")
}
