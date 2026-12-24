//! Contracts written for functions that have none.

use proofonce::add::{Added, add};
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::verify;

fn run(src: &str) -> Added {
    let mut smt = Smt::new(None);
    let a = add(src, &mut smt).unwrap_or_else(|d| panic!("{d:?}"));
    let p = front::parse(&a.source).unwrap_or_else(|d| panic!("{d:?}\n{}", a.source));
    for i in 0..p.funcs.len() {
        assert!(verify(&p, i, &mut smt).ok(), "{}", a.source);
    }
    assert!(!a.source.contains("/*proofonce*/"), "{}", a.source);
    a
}

/// The lines written into the last function.
fn lines(code: &str) -> Vec<String> {
    let mut a = run(&format!("import {{ type int, idiv }} from \"proofonce\";\n{code}"));
    assert!(a.skipped.is_empty(), "{:?}", a.skipped);
    a.done.pop().unwrap().1
}

fn why(code: &str) -> String {
    let mut a = run(&format!("import {{ type int, idiv }} from \"proofonce\";\n{code}"));
    a.skipped.pop().expect("something is left alone").1
}

#[test]
fn division_needs_a_divisor() {
    assert_eq!(lines("function f(a: int, b: int): int { return a % b; }")[0], "requires(b !== 0);");
}

#[test]
fn locals_are_written_in_terms_of_parameters() {
    let got = lines("function f(t: int, a: int, b: int): int { let n = a; n += b; const m = n; return idiv(t, m); }");
    assert_eq!(got, ["requires(isInt(a + b));", "requires(a + b !== 0);"]);
}

#[test]
fn does_not_forbid_calls_that_work() {
    let got = lines("function f(total: int, used: int): int { if (used >= total) return 0; return total - used; }");
    assert_eq!(got, ["requires(used >= total || isInt(total - used));", "draft(r => r >= 0);"]);
}

#[test]
fn a_throw_becomes_a_condition() {
    let got = lines("function f(x: int, lo: int, hi: int): int { if (lo > hi || x === 3) throw 1; return Math.max(lo, Math.min(hi, x)); }");
    assert_eq!(got, ["requires(lo <= hi && x !== 3);", "draft(r => r >= lo);", "draft(r => r <= hi);"]);
}

#[test]
fn conditions_of_callees_are_passed_on() {
    let got = lines("function g(a: int): int { if (a < 1) throw 1; return a; }
        function f(n: int, on: boolean): int { return on ? g(n) : 0; }");
    assert_eq!(got, ["requires(!on || n >= 1);"]);
}

#[test]
fn the_order_of_functions_does_not_matter() {
    let a = run("import { type int } from \"proofonce\";
        function f(n: int): int { return g(n); }
        function g(a: int): int { if (a < 1) throw 1; return a; }");
    assert_eq!(a.done.len(), 2);
}

#[test]
fn says_the_strongest_simple_facts_once() {
    assert_eq!(lines("function f(a: int): int { return a; }"), ["draft(r => r === a);"]);
    assert_eq!(lines("function f(a: int): int { return Math.max(a, 5); }"), ["draft(r => r >= a);", "draft(r => r >= 5);"]);
    assert_eq!(lines("function f(r: int): int { return Math.abs(r); }")[0], "draft(result => result >= r);");
}

#[test]
fn loops_get_their_invariants() {
    let got = lines("function f(n: int): int { let c = 0; for (let i = 0; i < n; i++) { if (i % 3 === 0) c++; } return c; }");
    assert_eq!(got, ["draft(r => r >= 0);", "invariant(() => c >= 0);", "invariant(() => c <= i);"]);
}

#[test]
fn existing_contracts_and_code_are_left_as_they_are() {
    let src = "import { type int, requires, ensures } from \"proofonce\";
export function g(a: int): int { requires(a > 0); ensures(r => r > 0); return a; }
// keep
function f(a: int): int { return g(a); }
";
    let a = run(src);
    assert_eq!(a.done[0].1, ["requires(a > 0);", "draft(r => r > 0);"]);
    let without: String = a.source.replace("\n  requires(a > 0);\n  draft(r => r > 0);\n", "").replace(" draft,", "");
    assert_eq!(without, src);
}

#[test]
fn adds_an_import_next_to_a_type_import() {
    let a = run("import type { int } from \"proofonce\";\nfunction f(a: int): int { return a % a; }\n");
    assert!(a.source.starts_with("import type { int } from \"proofonce\";\nimport { requires, draft } from \"proofonce\";\n"), "{}", a.source);
}

#[test]
fn does_not_guess_when_no_call_was_seen_working() {
    // Every call runs longer than the sampling allows.
    let got = lines("function f(a: int, b: int): int {
        for (let i = 0; i < 1000; i++) {}
        if (a > b) return a - b;
        return 0; }");
    assert_eq!(got[0], "requires(a <= b || isInt(a - b));");
}

#[test]
fn writes_nothing_when_the_runtime_is_an_older_one() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("add-stale");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("code.ts");
    let src = "import { type int } from \"./proofonce.ts\";\nfunction f(a: int): int { return a % a; }\n";
    let run = |runtime: &str| {
        std::fs::write(&file, src).unwrap();
        std::fs::write(dir.join("proofonce.ts"), runtime).unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_proofonce"))
            .args(["add", "--no-cache"])
            .arg(&file)
            .output()
            .unwrap();
        (out.status.code(), std::fs::read_to_string(&file).unwrap())
    };
    let old = front::RUNTIME.replace("export function draft", "function draft");
    assert_eq!(run(&old), (Some(2), src.to_string()));
    let (code, text) = run(front::RUNTIME);
    assert_eq!(code, Some(0));
    assert!(text.contains("requires(a !== 0);"));
}

#[test]
fn says_why_a_function_is_left_alone() {
    assert!(why("function f(a: number): int { return 1; }").contains("fractional"));
    assert!(why("function f(a: int): int { return f(a); }").contains("recursion"));
    assert!(why("function f(a: int): int { throw 1; }").contains("no condition"));
    assert!(why("function g(a: number): int { return 1; } function f(a: int): int { return g(a); }").contains("no contract"));
    let untouched = "import { type int } from \"proofonce\";\nfunction f(a: number): int { return 1; }";
    assert_eq!(run(untouched).source, untouched);
}

#[test]
fn a_file_without_the_library_is_not_changed() {
    let src = "function f(a: number): number { return a; }";
    let a = run(src);
    assert_eq!(a.source, src);
    assert!(a.skipped[0].1.contains("import `int`"));
}
