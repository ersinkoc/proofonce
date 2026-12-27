//! `proofonce split file.ts`

use crate::{USAGE, cache_file, json};
use proofonce::smt::Smt;
use proofonce::split::{Part, split};
use serde_json::json as object;
use std::path::Path;
use std::process::ExitCode;

pub fn main(args: &[String]) -> ExitCode {
    let (mut files, mut json, mut cache) = (vec![], false, cache_file());
    for a in args {
        match a.as_str() {
            "--json" => json = true,
            "--no-cache" => cache = None,
            _ if !a.starts_with('-') => files.push(a),
            _ => files.clear(),
        }
        if a.starts_with('-') && a != "--json" && a != "--no-cache" {
            break;
        }
    }
    if files.is_empty() {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }
    let mut smt = Smt::new(cache);
    let (mut out, mut failed, mut all, mut whole) = (vec![], false, 0, false);
    for path in files {
        let found = std::fs::read_to_string(path)
            .map_err(|e| format!("cannot read the file: {e}"))
            .and_then(|src| split(&src, Path::new(path), &mut smt).map(|parts| (src, parts)));
        if !json {
            println!("{path}");
        }
        match found {
            Ok((src, parts)) => {
                all += parts.len();
                whole |= parts.iter().any(|p| p.whole);
                match json {
                    true => out.push(object!({ "path": path, "parts": parts.iter().map(|p| as_json(&src, p)).collect::<Vec<_>>() })),
                    false => parts.iter().for_each(|p| as_text(&src, p)),
                }
            }
            Err(why) => {
                failed = true;
                match json {
                    true => out.push(object!({ "path": path, "error": why })),
                    false => println!("  ! {why}"),
                }
            }
        }
    }
    if let Err(e) = smt.save() {
        eprintln!("warning: could not write the cache: {e}");
    }
    let code = if failed { 2 } else { 0 };
    if json {
        println!("{:#}", object!({ "schema": json::SCHEMA, "version": env!("CARGO_PKG_VERSION"), "exit_code": code, "files": out }));
        return ExitCode::from(code);
    }
    match all {
        0 => println!("\nnothing to suggest"),
        n => println!("\n{n} {}; nothing was changed", if n == 1 { "suggestion" } else { "suggestions" }),
    }
    if whole {
        println!("`number` was taken for whole numbers; leave out what can be a fraction");
    }
    ExitCode::from(code)
}

fn line(src: &str, at: u32) -> usize {
    src[..at as usize].matches('\n').count() + 1
}

fn code<'s>(src: &'s str, p: &Part) -> &'s str {
    &src[p.span.start as usize..p.span.end as usize]
}

fn as_text(src: &str, p: &Part) {
    println!("\n  {}{}", line(src, p.span.start), p.inside.as_ref().map_or(String::new(), |f| format!("  in `{f}`")));
    println!("      {}", code(src, p).split_whitespace().collect::<Vec<_>>().join(" "));
    println!("      could be  {}\n", p.call);
    p.function.lines().for_each(|l| println!("      {l}"));
}

fn as_json(src: &str, p: &Part) -> serde_json::Value {
    object!({
        "line": line(src, p.span.start),
        "in": p.inside,
        "code": code(src, p),
        "call": p.call,
        "function": p.function,
        "number_taken_for_whole": p.whole,
    })
}
