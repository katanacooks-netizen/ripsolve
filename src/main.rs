//! ripsolve: a daemon with one loaded program, and a thin client.
mod arith;
mod place;
mod prove; mod carry; mod db; mod ir; mod lean; mod parse; mod search; mod smt; mod templates; mod text; mod vc;
use serde_json::{json, Value};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::net::{UnixListener, UnixStream};

const USAGE: &str = "ripsolve PROGRAM open | why NODE | feed 'name: expr' ... (or lines on stdin) | infer [N] | log | reset | stop
ripsolve PROGRAM import RULE.json OP MODULE   put a rule dumped from Lean in place of op OP
ripsolve PROGRAM diff RULE.json OP            is the dumped rule the same as op OP?
ripsolve PROGRAM lean RULE.json OP            Lean proofs of every proved promise, on stdout
ripsolve prove FILE.lean [OUT.lean]            prove every theorem that ends in `by ripsolve`; Lean checks it; one line each: ok, false (with inputs) or gap
  ripsolve needed FILE.lean                      which hypotheses of those theorems can be dropped
  --more  uncapped output      --json  the JSON record";

fn answer(d: &mut db::DB, q: &Value) -> parse::Res<(String, Value)> {
    let src = db::DB::read(&d.root, &d.name)?;
    if src != d.src { *d = db::DB::open(&d.root, &d.name, false)? }
    let args: Vec<String> = q["args"].as_array().unwrap().iter().map(|x| x.as_str().unwrap().into()).collect();
    let more = q["more"] == true;
    let mut rec = json!(null);
    let t = match q["cmd"].as_str().unwrap() {
        "open" => text::open(d, more)?,
        "why" => text::why(d, args.first().ok_or("why NODE")?, more)?,
        c @ ("feed" | "infer") => {
            let (l, src) = if c == "infer" { (templates::templates(&d.p, args.first().and_then(|x| x.parse().ok())), "templates") } else { (args, "feed") };
            rec = d.feed(&l, src, c == "feed")?;
            text::feed(d, &rec, more)
        }
        "log" => d.feeds.iter().enumerate().map(|(i, f)| format!("#{i} {}: {} candidates, {} ms, {}, needed {}, undecided left {}", f["source"].as_str().unwrap(), f["n"], f["ms"]["total"], f["counts"], f["needed"], f["open"].as_array().unwrap().len())).collect::<Vec<_>>().join("\n"),
        "reset" => { *d = db::DB::open(&d.root, &d.name, true)?; "forgot accepted invariants, cache and log".into() }
        c => return Err(format!("unknown command {c}\n{USAGE}")),
    };
    Ok((t, rec))
}

fn serve(root: &str, name: &str) -> parse::Res<()> {
    let sock = format!("{root}/.state/{name}.sock");
    let _ = std::fs::remove_file(&sock);
    let l = UnixListener::bind(&sock).map_err(|e| e.to_string())?;
    let mut d = db::DB::open(root, name, false);
    for c in l.incoming().flatten() {
        let mut line = String::new();
        let mut r = BufReader::new(&c);
        if r.read_line(&mut line).is_err() { continue; }
        let Ok(q) = serde_json::from_str::<Value>(&line) else { continue };
        if q["cmd"] == "stop" { let _ = std::fs::remove_file(&sock); let _ = (&c).write_all(b"{\"text\":\"stopped\"}\n"); return Ok(()); }
        let t = std::time::Instant::now();
        if d.is_err() { d = db::DB::open(root, name, false) }
        let a = match &mut d { Ok(d) => answer(d, &q), Err(e) => Err(e.clone()) };
        let (text, rec) = a.unwrap_or_else(|e| (format!("error: {e}"), json!(null)));
        let _ = (&c).write_all(format!("{}\n", json!({"text": text, "rec": rec, "ms": (t.elapsed().as_secs_f64() * 1e4).round() / 10.})).as_bytes());
    }
    Ok(())
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let (flags, pos): (Vec<String>, Vec<String>) = a.into_iter().partition(|x| x == "--more" || x == "--partial" || x == "--json" || x == "--serve");
    let has = |f: &str| flags.iter().any(|x| x == f);
    let root = std::env::var("RIPSOLVE_ROOT").unwrap_or_else(|_| {
        let e = std::env::current_exe().unwrap();
        e.ancestors().find(|d| d.join("programs").is_dir()).expect("no programs/ directory").to_str().unwrap().into()
    });
    let _ = std::fs::create_dir_all(format!("{root}/.state"));
    if has("--serve") { if let Err(e) = serve(&root, &pos[0]) { eprintln!("{e}") } return; }
    if pos.len() == 2 && pos[0] == "needed" { match arith::needed(&root, &pos[1]) { Ok(t) => println!("{t}"), Err(e) => { println!("error: {}", e.chars().take(600).collect::<String>()); std::process::exit(2) } } return; }
    if pos.len() >= 2 && pos[0] == "prove" {
        let out = pos.get(2).cloned().unwrap_or_else(|| pos[1].replacen("targets/", "gen/", 1).replace(".lean", if pos[1].contains("targets/") { ".lean" } else { ".proved.lean" }));
        match prove::prove(&root, &pos[1], &out, has("--partial")) { Ok((t, code)) => { println!("{t}"); std::process::exit(code) } Err(e) => { println!("error: {}", e.chars().take(600).collect::<String>()); std::process::exit(2) } }
    }
    if pos.len() >= 2 && ["import", "diff", "lean"].contains(&pos[1].as_str()) {
        match lean::command(&root, &pos) { Ok(t) => println!("{t}"), Err(e) => { eprintln!("error: {e}"); std::process::exit(1) } }
        return;
    }
    if pos.len() < 2 { eprintln!("{USAGE}"); std::process::exit(2) }
    let sock = format!("{root}/.state/{}.sock", pos[0]);
    let mut s = UnixStream::connect(&sock);
    if s.is_err() {
        if pos[1] == "stop" { println!("not running"); return; }
        let err = std::fs::File::create(format!("{root}/.state/{}.err", pos[0])).unwrap();
        use std::os::unix::process::CommandExt;
        std::process::Command::new("nice").arg(std::env::current_exe().unwrap()).args(["--serve", &pos[0]]).env("RIPSOLVE_ROOT", &root).process_group(0)
            .stdin(std::process::Stdio::null()).stdout(std::process::Stdio::null()).stderr(err).spawn().expect("daemon");
        for _ in 0..400 { std::thread::sleep(std::time::Duration::from_millis(10)); s = UnixStream::connect(&sock); if s.is_ok() { break; } }
    }
    let s = s.expect("daemon did not start; see .state/*.err");
    let mut args = pos[2..].to_vec();
    if pos[1] == "feed" && args.is_empty() {
        let mut t = String::new();
        std::io::stdin().read_to_string(&mut t).unwrap();
        args = t.lines().map(|l| l.split('#').next().unwrap().trim().to_string()).filter(|l| !l.is_empty()).collect();
    }
    (&s).write_all(format!("{}\n", json!({"cmd": pos[1], "args": args, "more": has("--more")})).as_bytes()).unwrap();
    let mut l = String::new();
    BufReader::new(&s).read_line(&mut l).unwrap();
    let Ok(r) = serde_json::from_str::<Value>(&l) else { eprintln!("daemon stopped; see {root}/.state/{}.err", pos[0]); std::process::exit(1) };
    if has("--json") { println!("{r}") } else { println!("{}", r["text"].as_str().unwrap()); if let Some(ms) = r["ms"].as_f64() { println!("({ms} ms)") } }
}
