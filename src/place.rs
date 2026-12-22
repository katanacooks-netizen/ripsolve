//! Where a Lean file asks for a proof: every `by ripsolve`, as a whole proof or on a subgoal inside one written by hand.

pub const MARK: &str = "by ripsolve";
/// A command of the file. `name` is set for theorems, with its namespace.
pub struct Decl { pub at: usize, pub end: usize, pub name: Option<String>, pub short: String,
    /// It only asks Lean something: nothing depends on it.
    pub query: bool }
pub struct Place {
    pub at: usize,
    pub decl: usize,
    /// The place is the theorem's whole proof.
    pub whole: bool,
    /// How answers call it: the theorem's name, and the line for a place inside a proof.
    pub who: String,
    /// Column of the block that a script stands in.
    pub col: usize,
    /// A tactic is expected here, not a term.
    pub tactic: bool,
}

/// `src` with comments and strings blanked, byte for byte.
pub fn mask(src: &str) -> String {
    let b = src.as_bytes();
    let mut o = b.to_vec();
    let mut i = 0;
    let blank = |o: &mut Vec<u8>, i: usize| if b[i] != b'\n' { o[i] = b' ' };
    while i < b.len() {
        if b[i..].starts_with(b"--") { while i < b.len() && b[i] != b'\n' { blank(&mut o, i); i += 1 } }
        else if b[i..].starts_with(b"/-") {
            let mut depth = 0;
            while i < b.len() {
                let d: i32 = if b[i..].starts_with(b"/-") { 1 } else if b[i..].starts_with(b"-/") { -1 } else { 0 };
                blank(&mut o, i);
                if d != 0 { blank(&mut o, i + 1); i += 1 }
                i += 1;
                depth += d;
                if depth == 0 { break; }
            }
        } else if b[i..].starts_with(b"'\"'") { i += 3 }
        else if b[i] == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' { if b[i] == b'\\' && i + 1 < b.len() { blank(&mut o, i); i += 1 } blank(&mut o, i); i += 1 }
            i += 1;
        } else { i += 1 }
    }
    String::from_utf8(o).expect("blanked whole characters")
}

const MODIFIERS: [&str; 7] = ["private", "protected", "noncomputable", "nonrec", "public", "local", "scoped"];
const INNER: [&str; 5] = ["theorem", "lemma", "def", "example", "instance"];
const OUTER: [&str; 24] = ["namespace", "section", "end", "open", "variable", "set_option", "abbrev", "structure", "inductive", "class", "macro", "syntax", "elab", "notation", "attribute", "mutual", "axiom", "import",
    "simproc_decl", "macro_rules", "elab_rules", "infixl", "infixr", "universe"];
/// The first word of a line after attributes and modifiers, and what follows it.
fn head(l: &str) -> (&str, &str) {
    let mut l = l.trim_start();
    loop {
        if l.starts_with("@[") { let Some(k) = l.find(']') else { return ("@[", "") }; l = l[k + 1..].trim_start(); if l.is_empty() { return ("@[", ""); } continue; }
        let k = l.find(|c: char| c.is_whitespace()).unwrap_or(l.len());
        if MODIFIERS.contains(&&l[..k]) { l = l[k..].trim_start(); continue; }
        return (&l[..k], l[k..].trim_start());
    }
}
pub fn read(src: &str) -> (Vec<Decl>, Vec<Place>) {
    let m = mask(src);
    let (mut decls, mut spaces, mut at): (Vec<Decl>, Vec<String>, usize) = (vec![], vec![], 0);
    for l in m.split_inclusive('\n') {
        let (w, rest) = head(l);
        let left = !l.starts_with(char::is_whitespace);
        if INNER.contains(&w) || left && (OUTER.contains(&w) || w.starts_with('#') || w == "@[") {
            if let Some(d) = decls.last_mut() { let d: &mut Decl = d; d.end = at }
            let word = rest.split(|c: char| c.is_whitespace() || "({[:".contains(c)).next().unwrap_or("").to_string();
            match w { "namespace" => spaces.push(word.clone()), "section" | "mutual" => spaces.push(String::new()), "end" => { spaces.pop(); } _ => {} }
            let name = ["theorem", "lemma"].contains(&w).then(|| word.strip_prefix("_root_.").map_or_else(|| spaces.iter().filter(|s| !s.is_empty()).map(|s| format!("{s}.")).collect::<String>() + &word, String::from));
            decls.push(Decl { at, end: m.len(), name, short: if w == "example" { "example".into() } else { word }, query: ["#eval", "#print", "#check", "#guard", "#guard_msgs", "#synth", "#reduce"].contains(&w) });
        }
        at += l.len();
    }
    let mut places = vec![];
    for (at, _) in m.match_indices(MARK) {
        if m[at + MARK.len()..].starts_with(|c: char| c.is_alphanumeric() || c == '_') || m[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == '.') { continue; }
        let Some(decl) = decls.iter().rposition(|d| d.at <= at) else { continue };
        let d = &decls[decl];
        let before = m[d.at..at].trim_end();
        let whole = before.ends_with(":=") && m[at + MARK.len()..d.end].trim().is_empty();
        let line = m[..at].matches('\n').count() + 1;
        let start = m[..at].rfind('\n').map_or(0, |k| k + 1);
        let own_line = m[start..at].trim().is_empty();
        let tactic = before.ends_with('·') || before.ends_with(';') || own_line && !before.ends_with(|c: char| "=>(,|:⟨[".contains(c)) && !before.ends_with("<|") && !before.ends_with("from");
        let col = if whole { 2 } else { m[start..at].chars().take_while(|c| c.is_whitespace() || *c == '·').count() + 2 };
        places.push(Place { at, decl, whole, who: if whole { d.short.clone() } else { format!("{}:{line}", d.short) }, col, tactic });
    }
    // several on one line: the column too
    let again: Vec<bool> = places.iter().map(|p: &Place| !p.whole && places.iter().filter(|q| q.who == p.who).count() > 1).collect();
    for (p, a) in places.iter_mut().zip(again) { if a { let s = src[..p.at].rfind('\n').map_or(0, |k| k + 1); p.who.push_str(&format!(":{}", src[s..p.at].chars().count() + 1)) } }
    (decls, places)
}
/// The computations that a text runs: the heads of `(f ...).eval`.
pub fn computations(text: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    for (k, _) in text.match_indices(".eval") {
        let (mut depth, mut open) = (0, None);
        for (i, c) in text[..k].char_indices().rev() { if c == ')' { depth += 1 } else if c == '(' { depth -= 1 } if depth <= 0 { open = Some(i); break; } }
        let w: String = open.map_or(String::new(), |i| text[i + 1..].chars().take_while(|c| c.is_alphanumeric() || "_.'".contains(*c)).collect());
        if !w.is_empty() && !out.contains(&w) { out.push(w) }
    }
    out
}
