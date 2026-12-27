//! `proofonce same old.ts new.ts`

use crate::explain::{self, Shown, written};
use crate::{USAGE, cache_file, json};
use proofonce::ast::{Fail, Func, Program};
use proofonce::interp::Value;
use proofonce::same::{self, Compared, End, Function, Outcome, Version};
use proofonce::smt::Smt;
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
            _ => return usage(),
        }
    }
    let [old, new] = files.as_slice() else { return usage() };
    let fail = |path: &str, why: String| {
        match json {
            true => println!("{:#}", object!({ "schema": json::SCHEMA, "exit_code": 2, "error": { "path": path, "message": why } })),
            false => println!("{path}\n  ! {why}"),
        }
        ExitCode::from(2)
    };
    let read = |path: &str| std::fs::read_to_string(path).map_err(|e| format!("cannot read the file: {e}"));
    let before = match read(old) {
        Ok(text) => text,
        Err(why) => return fail(old, why),
    };
    let now = match read(new) {
        Ok(text) => text,
        Err(why) => return fail(new, why),
    };
    let mut smt = Smt::new(cache);
    let version = |path, text| Version::new(Path::new(path), text);
    let c = match same::same(version(old, &before), version(new, &now), &mut smt) {
        Ok(c) => c,
        Err((newer, diags)) => {
            let why = diags.first().map_or("it cannot be read".to_string(), |d| d.msg.clone());
            return fail(if newer { new } else { old }, why);
        }
    };
    if let Err(e) = smt.save() {
        eprintln!("warning: could not write the cache: {e}");
    }
    let compared = c.functions.iter().any(|f| !matches!(f.outcome, Outcome::Refused(_)));
    let code = match c.functions.iter().any(|f| matches!(f.outcome, Outcome::Different { .. } | Outcome::Open(_))) {
        true => 1,
        false if compared => 0,
        false => 2,
    };
    match json {
        true => as_json(&c, code),
        false => as_text(&c, old, new, compared),
    }
    ExitCode::from(code)
}

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}

fn of<'p>(p: &'p Program, name: &str) -> (usize, &'p Func) {
    let i = p.funcs[..p.own].iter().position(|f| f.name == name).expect("it was compared");
    (i, &p.funcs[i])
}

/// With the names of the newer version, and what only the older one looks at.
fn arguments(c: &Compared, f: &Function, args: &[Value]) -> Vec<(String, Shown)> {
    let mut all = explain::arguments(&c.new, of(&c.new, &f.name).0, args);
    // Under the names that they have now.
    let (mut old, i) = (c.old.clone(), of(&c.old, &f.name).0);
    let names = &of(&c.new, &f.name).1.shown;
    f.from.iter().zip(names).for_each(|(&n, name)| old.funcs[i].shown[n] = name.clone());
    explain::arguments(&old, i, &same::first(&f.from, args)).into_iter().for_each(|more| merge(&mut all, more));
    all
}

/// Fields that only one version reads belong to the same object, also in lists.
fn merge(all: &mut Vec<(String, Shown)>, more: (String, Shown)) {
    match (all.iter_mut().find(|a| a.0 == more.0), more.1) {
        (None, x) => all.push((more.0, x)),
        (Some((_, a)), b) => both(a, b),
    }
}

fn both(a: &mut Shown, b: Shown) {
    match (a, b) {
        (Shown::Object(a), Shown::Object(b)) => b.into_iter().for_each(|x| merge(a, x)),
        (Shown::List(a), Shown::List(b)) | (Shown::Keyed(_, a), Shown::Keyed(_, b)) => a.iter_mut().zip(b).for_each(|(a, b)| both(a, b)),
        _ => {}
    }
}

fn failure(fail: Fail) -> &'static str {
    match fail {
        Fail::DivByZero => "divides by zero",
        Fail::Place => "reads an item that is not there",
        Fail::Repeat => "repeats a text less than 0 times",
        Fail::Missing => "uses a value that is missing",
        _ => "leaves the range of exact whole numbers",
    }
}

fn call(args: Vec<(String, Shown)>) -> String {
    match args.is_empty() {
        true => "every call".into(),
        false => args.iter().map(|(name, x)| format!("{name} = {}", written(x))).collect::<Vec<_>>().join(", "),
    }
}

/// What was found out about one function, and below it what was left out.
pub fn function_text(c: &Compared, f: &Function) {
    let name = &f.name;
    let end = |p: &Program, e: &End| match e {
        End::Returns(v) => written(&explain::result(p, of(p, name).1, v)),
        End::Throws => "throws".into(),
        End::Fails(fail) => failure(*fail).into(),
    };
    match &f.outcome {
        Outcome::Unchanged => println!("  ✓ {name}: unchanged"),
        Outcome::Same => println!("  ✓ {name}: the same for every input{}", if f.left_out.is_some() || f.may_leave_out.is_some() { " that is not left out" } else { "" }),
        Outcome::Different { args, before, now } => {
            println!("  ✗ {name}: not the same");
            println!("      {}  ->  before: {}, now: {}", call(arguments(c, f, args)), end(&c.old, before), end(&c.new, now));
        }
        Outcome::Open(n) => println!("  ? {name}: no difference in {n} runs, but not proved"),
        Outcome::Refused(why) => println!("  - {name}: not compared; {why}"),
    }
    if let (Some((args, fail)), false) = (&f.left_out, matches!(f.outcome, Outcome::Refused(_))) {
        println!("      left out: inputs where the old version {}, such as {}", failure(*fail), call(arguments(c, f, args)));
    }
    if let (Some(fail), None) = (f.may_leave_out, &f.left_out) {
        println!("      left out: inputs where the old version {}, if there are any", failure(fail));
    }
}

/// What has to be said once, below everything.
#[derive(Default)]
pub struct Notes {
    whole: bool,
    throws: bool,
}

impl Notes {
    pub fn see(&mut self, f: &Function) {
        let shown = !matches!(f.outcome, Outcome::Refused(_));
        self.whole |= f.whole && shown;
        self.throws |= f.throws && shown;
    }

    pub fn print(&self, fractions: &str) {
        if self.whole {
            println!("\n`number` was taken for whole numbers; {fractions}");
        }
        if self.throws {
            println!("\nthat they throw is compared, but not what they throw");
        }
    }
}

fn as_text(c: &Compared, old: &str, new: &str, compared: bool) {
    println!("{old} -> {new}");
    let mut notes = Notes::default();
    for f in &c.functions {
        function_text(c, f);
        notes.see(f);
    }
    for (names, which) in [(&c.gone, "only in the old file"), (&c.added, "only in the new file")] {
        if !names.is_empty() {
            println!("  - {which}: {}", names.join(", "));
        }
    }
    notes.print("nothing is known about fractions");
    if !compared {
        println!("\nnothing was compared");
    }
}

pub fn function_json(c: &Compared, f: &Function) -> serde_json::Value {
    let end = |p: &Program, e: &End| match e {
        End::Returns(v) => object!({ "returns": json::value(explain::result(p, of(p, &f.name).1, v)) }),
        End::Throws => object!({ "throws": true }),
        End::Fails(fail) => object!({ "fails": failure(*fail) }),
    };
    let mut out = object!({ "name": f.name, "number_taken_for_whole": f.whole, "throws_were_seen": f.throws });
    out["status"] = match &f.outcome {
        Outcome::Unchanged => "unchanged",
        Outcome::Same => "same",
        Outcome::Different { .. } => "different",
        Outcome::Open(_) => "not_proved",
        Outcome::Refused(_) => "not_compared",
    }
    .into();
    match &f.outcome {
        Outcome::Different { args, before, now } => {
            out["arguments"] = json::values(arguments(c, f, args));
            (out["before"], out["now"]) = (end(&c.old, before), end(&c.new, now));
        }
        Outcome::Open(n) => out["runs_without_a_difference"] = (*n).into(),
        Outcome::Refused(why) => out["reason"] = why.as_str().into(),
        Outcome::Same | Outcome::Unchanged => {}
    }
    if let Some((args, fail)) = &f.left_out {
        out["left_out"] = object!({ "inputs_where_the_old_version": failure(*fail), "for_example": json::values(arguments(c, f, args)) });
    }
    if let (Some(fail), None) = (f.may_leave_out, &f.left_out) {
        out["left_out"] = object!({ "inputs_where_the_old_version": failure(fail) });
    }
    out
}

fn as_json(c: &Compared, code: u8) {
    let functions: Vec<_> = c.functions.iter().map(|f| function_json(c, f)).collect();
    let all = object!({
        "schema": json::SCHEMA,
        "version": env!("CARGO_PKG_VERSION"),
        "exit_code": code,
        "functions": functions,
        "only_in_old": c.gone,
        "only_in_new": c.added,
    });
    println!("{all:#}");
}
