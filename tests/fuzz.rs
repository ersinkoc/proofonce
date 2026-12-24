//! Random programs. "Proved" must survive execution, and execution must agree
//! with a real JavaScript engine.

use proofonce::ast::{Fail, Program, Stmt, Ty};
use proofonce::interp::{self, Stop};
use proofonce::smt::Smt;
use proofonce::suggest::{apply, suggest};
use proofonce::verify::{Verdict, verify};
use proofonce::add::{Options, add};
use proofonce::front;
use std::fmt::Write;
use std::process::Command;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
    fn pick<'a>(&mut self, v: &[&'a str]) -> &'a str {
        v[self.below(v.len())]
    }
}

fn int(r: &mut Rng, vars: &[&str], depth: usize) -> String {
    if depth == 0 || r.below(4) == 0 {
        return match r.below(3) {
            0 => r.pick(&["0", "1", "2", "-1", "-3", "7", "10", "100"]).to_string(),
            _ => r.pick(vars).to_string(),
        };
    }
    let a = int(r, vars, depth - 1);
    let b = int(r, vars, depth - 1);
    match r.below(13) {
        0..3 => format!("({a} + {b})"),
        3..5 => format!("({a} - {b})"),
        5 => format!("({a} * {b})"),
        6 => format!("idiv({a}, {b})"),
        7 => format!("({a} % {b})"),
        8 => format!("Math.floor({a} / {b})"),
        9 => format!("Math.ceil({a} / {b})"),
        10 => format!("Math.{}({a}, {b})", r.pick(&["min", "max"])),
        11 => format!("Math.abs({a})"),
        _ => format!("({} ? {a} : {b})", cond(r, vars, depth - 1)),
    }
}

fn cond(r: &mut Rng, vars: &[&str], depth: usize) -> String {
    if depth > 0 && r.below(3) == 0 {
        let (a, b) = (cond(r, vars, depth - 1), cond(r, vars, depth - 1));
        return match r.below(3) {
            0 => format!("({a} && {b})"),
            1 => format!("({a} || {b})"),
            _ => format!("!({a})"),
        };
    }
    let op = r.pick(&["<", "<=", ">", ">=", "===", "!=="]);
    format!("{} {op} {}", int(r, vars, depth.min(1)), int(r, vars, 0))
}

/// Mostly small inputs, so that a useful share of the functions is provable.
fn function(r: &mut Rng, name: &str) -> String {
    let ab = ["a", "b"];
    let abx = ["a", "b", "x"];
    let bound = r.pick(&["10", "1000", "1000000", "9007199254740991"]);
    let extra = r.pick(&["b > 0", "a <= b", "b !== 0", "a >= 0", "true"]);
    let ens = match r.below(6) {
        0 => "r >= 0".to_string(),
        1 => "r >= a || r >= b".to_string(),
        2 => "r <= a * a + b * b + 200".to_string(),
        3 => "r !== a || r >= b || true".to_string(),
        4 => format!("r * r >= {}", int(r, &ab, 1).replace('%', "+").replace('/', "-").replace("idiv", "Math.max").replace("Math.floor", "Math.abs").replace("Math.ceil", "Math.abs")),
        _ => "-10000000 <= r && r <= 10000000".to_string(),
    };
    let mut s = format!(
        "export function {name}(a: int, b: int): int {{\n  requires(Math.abs(a) <= {bound} && Math.abs(b) <= {bound});\n  requires({extra});\n  ensures(r => {ens});\n"
    );
    writeln!(s, "  let x = {};", int(r, &ab, 2)).unwrap();
    writeln!(s, "  if ({}) {{ x {} {}; }} else {{ {} }}",
        cond(r, &abx, 1), r.pick(&["=", "+=", "-=", "*="]), int(r, &abx, 1),
        ["x++;", "x--;", "const y = x; x = y;", "return a;", ""][r.below(5)]).unwrap();
    writeln!(s, "  if ({}) return {};", cond(r, &abx, 1), int(r, &abx, 1)).unwrap();
    writeln!(s, "  return {};\n}}", int(r, &abx, 2)).unwrap();
    s
}

/// A counting loop with an invariant that is sometimes right.
fn looping(r: &mut Rng, name: &str) -> String {
    let vars = ["a", "b", "x", "i"];
    let update = match r.below(8) {
        0 => "x += 1;".to_string(),
        1 => "x += i;".to_string(),
        2 => "x = Math.max(x, i);".to_string(),
        3 => format!("if ({}) x++;", cond(r, &vars, 1)),
        4 => "x -= 1;".to_string(),
        5 => format!("if ({}) return {};", cond(r, &vars, 1), int(r, &vars, 1)),
        6 => "if (x > 50) { x = 0; } else { x += 2; }".to_string(),
        _ => format!("x = {};", int(r, &vars, 1)),
    };
    let start = r.pick(&["0", "a", "Math.abs(a)", "b"]);
    let count = r.pick(&["i >= 0 && i <= b", "i >= 0 && i <= b", "i >= 0 && i <= b", "i <= b", "i >= 0"]);
    let inv = r.pick(&["x >= 0", "x >= a", "x === a + i", "x === i", "x <= 2000", "x >= i", "x <= 100 + i * i", "x >= -2000 && x <= 2000"]);
    let measure = r.pick(&["b - i", "b - i", "b - i", "b", "100 - i", "x"]);
    let ens = r.pick(&["r >= 0", "r >= a", "r === a + b", "r === b", "r <= 5000", "true", "r >= b"]);
    format!(
        "export function {name}(a: int, b: int): int {{
  requires(Math.abs(a) <= 100 && b >= 0 && b <= 60);
  ensures(r => {ens});
  let x = {start};
  let i = 0;
  while (i < b) {{
    invariant(() => {count});
    invariant(() => {inv});
    decreases(() => {measure});
    {update}
    i += {};
  }}
  return {};
}}\n",
        r.pick(&["1", "1", "1", "2"]),
        r.pick(&["x", "x", "i", "Math.abs(x)"]),
    )
}

/// A plain counter without `decreases`, in either direction.
fn counting(r: &mut Rng, name: &str) -> String {
    let vars = ["a", "b", "x", "i"];
    let (from, to) = (r.pick(&["0", "1", "a", "b", "-3"]), r.pick(&["b", "b", "b - a", "Math.max(a, b)", "9"]));
    let header = match r.below(5) {
        0 => format!("let i = {from}; i < {to}; i++"),
        1 => format!("let i = {from}; i <= {to}; i++"),
        2 => format!("let i = {from}; {to} > i; i += 1"),
        3 => format!("let i = {to}; i > {from}; i--"),
        _ => format!("let i = {to}; i >= {from}; i--"),
    };
    let update = match r.below(6) {
        0 => "x += 1;".to_string(),
        1 => "x = Math.max(x, i);".to_string(),
        2 => format!("if ({}) x++;", cond(r, &vars, 1)),
        3 => format!("if ({}) return {};", cond(r, &vars, 1), int(r, &vars, 1)),
        4 => "x = i;".to_string(),
        _ => format!("x = {};", int(r, &vars, 1)),
    };
    let inv = r.pick(&["true", "x >= 0", "x >= a", "x <= 2000", "x >= -200 && x <= 200", "x === i", "i >= 0", "i <= b"]);
    let ens = r.pick(&["r >= 0", "r >= a", "r <= b", "r <= 5000", "true", "r >= -200 && r <= 200"]);
    format!(
        "export function {name}(a: int, b: int): int {{
  requires(Math.abs(a) <= 100 && b >= 0 && b <= 60);
  ensures(r => {ens});
  let x = {};
  for ({header}) {{
    invariant(() => {inv});
    {update}
  }}
  return x;
}}\n",
        r.pick(&["0", "a", "Math.abs(a)", "b"]),
    )
}

/// Drops the invariants, so that wrong ones do not hide what the loop computes.
fn strip(stmts: &mut [Stmt]) {
    for s in stmts {
        match s {
            Stmt::While(w) => {
                w.invariants.clear();
                strip(&mut w.body);
            }
            Stmt::Block(b) => strip(b),
            Stmt::If(_, t, e, _) => {
                strip(t);
                strip(e.as_deref_mut().unwrap_or_default());
            }
            _ => {}
        }
    }
}

fn head(path: &str) -> String {
    format!("import {{ type int, requires, ensures, invariant, decreases, idiv }} from \"{path}\";\n")
}

fn soundness(seed: u64, count: usize, make: fn(&mut Rng, &str) -> String) {
    let mut r = Rng(seed);
    let mut smt = Smt::new(None);
    let (mut proved, mut refuted, mut other) = (0, 0, 0);
    for n in 0..count {
        let src = head("./proofonce.ts") + &make(&mut r, "f");
        let p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
        // `verify` itself panics if a counterexample does not replay.
        let report = verify(&p, 0, &mut smt);
        // Inferred annotations must always hold. Hand-written measures go wrong here.
        if !src.contains("decreases(") {
            let inferred = [Fail::DecreasesNegative, Fail::DecreasesStep];
            assert!(!report.problems.iter().any(|p| inferred.contains(&p.fail)), "{src}\n{report:?}");
        }
        let failing = interp::samples(&p, 0, 2000)
            .into_iter()
            .find(|a| matches!(interp::run(&p, 0, a, 1000), Err(Stop::Fail(..))));
        if report.ok() {
            proved += 1;
            assert_eq!(failing, None, "#{n}: proved, but it fails\n{src}");
        } else if report.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))) {
            refuted += 1;
        } else {
            other += 1;
        }
    }
    println!("seed {seed}: {proved} proved, {refuted} refuted, {other} undecided");
    assert!(proved >= count / 50 && refuted >= count / 50, "the generator lost its bite");
}

// Separate tests, so that the harness runs them in parallel.
#[test]
fn proofs_survive_execution_1() {
    soundness(1, 60, function);
}
#[test]
fn proofs_survive_execution_2() {
    soundness(22, 60, function);
}
#[test]
fn proofs_survive_execution_3() {
    soundness(333, 60, function);
}
#[test]
fn proofs_survive_execution_4() {
    soundness(4444, 60, function);
}

#[test]
fn loop_proofs_survive_execution_1() {
    soundness(5, 150, looping);
}
#[test]
fn loop_proofs_survive_execution_2() {
    soundness(66, 150, looping);
}

#[test]
fn counter_proofs_survive_execution_1() {
    soundness(7, 150, counting);
}
#[test]
fn counter_proofs_survive_execution_2() {
    soundness(88, 150, counting);
}

#[test]
fn suggested_invariants_survive_execution() {
    let mut r = Rng(4321);
    let mut smt = Smt::new(None);
    let (mut asked, mut found) = (0, 0);
    for _ in 0..80 {
        let src = head("./proofonce.ts") + &counting(&mut r, "f");
        let p = front::parse(&src).unwrap();
        let report = verify(&p, 0, &mut smt);
        if report.ok() || report.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))) {
            continue;
        }
        asked += 1;
        let edits = suggest(&src, &p, 0, &mut smt);
        if edits.is_empty() {
            continue;
        }
        found += 1;
        let new = apply(&src, &edits);
        let p = front::parse(&new).unwrap();
        assert!(verify(&p, 0, &mut smt).ok(), "{new}");
        for a in interp::samples(&p, 0, 500) {
            assert!(!matches!(interp::run(&p, 0, &a, 1000), Err(Stop::Fail(..))), "{a:?}\n{new}");
        }
    }
    println!("suggestions completed {found} of {asked} proofs");
    assert!(found > 0);
}

fn additions(seed: u64, count: usize, make: fn(&mut Rng, &str) -> String) {
    let mut r = Rng(seed);
    let mut smt = Smt::new(None);
    let mut done = 0;
    for _ in 0..count {
        let bare: String = make(&mut r, "f")
            .lines()
            .filter(|l| !["requires(", "ensures(", "invariant("].iter().any(|c| l.trim().starts_with(c)))
            .map(|l| format!("{l}\n"))
            .collect();
        let src = format!("import {{ type int, decreases, idiv }} from \"./proofonce.ts\";\n{bare}");
        // Loops with their own `decreases` already count as contracted.
        if src.contains("decreases(()") {
            continue;
        }
        let added = add(&src, Options { int: false, library: "proofonce" }, &mut smt).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
        if added.done.is_empty() {
            assert_eq!(added.source, src);
            continue;
        }
        done += 1;
        // Writing `number` first and passing `--int` has to give the same.
        let number = src.replace(": int", ": number");
        let options = Options { int: true, library: "proofonce" };
        let converted = add(&number, options, &mut smt).unwrap();
        let guard = "  requires(isInt(a, b));";
        assert!(converted.source.contains(guard), "{}", converted.source);
        assert_eq!(converted.done[0].1[1..], added.done[0].1);

        let p = front::parse(&added.source).unwrap();
        assert!(verify(&p, 0, &mut smt).ok(), "{}", added.source);
        let rest: String = added.source.lines().skip(1).map(|l| format!("{l}\n")).collect();
        let lines = &added.done[0].1;
        let kept: Vec<&str> =
            rest.lines().filter(|l| !l.is_empty() && !lines.contains(&l.trim().to_string())).collect();
        assert_eq!(kept, bare.lines().filter(|l| !l.is_empty()).collect::<Vec<_>>());

        // The same function without conditions, to see what worked before.
        let mut before = p.clone();
        before.funcs[0].requires.clear();
        for a in interp::samples(&before, 0, 500) {
            if interp::run(&before, 0, &a, 300).is_ok() {
                let after = interp::run(&p, 0, &a, 300);
                assert!(after.is_ok(), "{a:?} worked before: {after:?}\n{}", added.source);
            }
        }
    }
    println!("seed {seed}: contracts for {done} of {count}");
    assert!(done > count / 10);
}

#[test]
fn added_contracts_hold_and_forbid_nothing_that_works_1() {
    additions(17, 14, function);
}
#[test]
fn added_contracts_hold_and_forbid_nothing_that_works_3() {
    additions(171, 14, function);
}
#[test]
fn added_contracts_hold_and_forbid_nothing_that_works_2() {
    additions(18, 40, counting);
}

/// The function's result with its postcondition ignored.
fn value(p: &Program, i: usize, args: &[i128]) -> Option<i128> {
    interp::run(p, i, args, 1000).ok()
}

#[test]
fn interpreter_agrees_with_node() {
    let mut r = Rng(99);
    let mut src = head("./proofonce.ts");
    for i in 0..300 {
        src += &function(&mut r, &format!("f{i}"));
    }
    for i in 300..450 {
        src += &looping(&mut r, &format!("f{i}"));
        src += &counting(&mut r, &format!("f{}", i + 150));
    }
    let mut p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}"));
    for f in &mut p.funcs {
        assert_eq!(f.ret, Ty::Int);
        f.ensures.clear();
        strip(&mut f.body);
    }
    let (mut calls, mut want) = (String::new(), vec![]);
    for i in 0..p.funcs.len() {
        for args in interp::samples(&p, i, 200) {
            // Overflow and division by zero are failures, not values to compare.
            if let Some(v) = value(&p, i, &args) {
                writeln!(calls, "[{i},{},{}],", args[0], args[1]).unwrap();
                want.push((i, args, v));
            }
        }
    }
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    let file = dir.join("node-diff.mts");
    let fns: Vec<_> = p.funcs.iter().map(|f| f.name.clone()).collect();
    let driver = format!(
        "{src}\nconst fs = [{}];\nconsole.log([{calls}].map(([i, a, b]) => String(fs[i](a, b))).join(\"\\n\"));\n",
        fns.join(",")
    );
    std::fs::write(&file, driver).unwrap();
    std::fs::write(dir.join("proofonce.ts"), front::RUNTIME).unwrap();
    let out = Command::new("node").arg(&file).output().expect("this test needs Node 23.6 or newer");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    let got: Vec<_> = text.lines().collect();
    assert_eq!(got.len(), want.len());
    let loops = want.iter().filter(|w| w.0 >= 300).count();
    assert!(want.len() - loops > 10_000 && loops > 5_000, "only {} comparisons, {loops} with loops", want.len());
    for ((i, args, v), g) in want.iter().zip(got) {
        assert_eq!(&v.to_string(), g, "{}{args:?}", fns[*i]);
    }
    println!("{} calls agree, {loops} with loops", want.len());
}
