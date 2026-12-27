//! Fractions that are rounded in the end, such as `Math.round((a / b) * 100)`.

use proofonce::ast::Fail;
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

fn report(code: &str) -> Report {
    let head = "import { type int, requires, ensures } from \"./proofonce.ts\";\n";
    let p = front::parse(&format!("{head}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

/// `requires`, a claim that holds, one that does not, and what is returned.
const CASES: [(&str, &str, &str, &str); 19] = [
    ("a >= 0 && b > 0 && a <= b && b < 100000", "r >= 0 && r <= 100", "r < 100", "Math.round((a / b) * 100)"),
    ("a >= 0 && a <= 100", "r === a", "r < 100", "Math.round((a / 100) * 100)"),
    ("a >= 0 && a <= 100", "r === a || r === a - 1", "r === a", "Math.floor((a / 100) * 100)"),
    ("a >= 0 && a <= 100", "r === a || r === a + 1", "r === a", "Math.ceil((a / 100) * 100)"),
    ("a >= 0 && a <= 100", "r === a || r === a - 1", "r === a", "Math.trunc((a / 100) * 100)"),
    ("a > -100 && a <= 0", "r === a || r === a + 1", "r === a", "Math.trunc((a / 100) * 100)"),
    ("a >= 0 && a < 100000000", "r >= a && r <= 2 * a", "r > a", "Math.round(a * 1.2)"),
    ("a >= 0 && a < 100000000", "5 * r >= 6 * a - 3 && 5 * r <= 6 * a + 3", "5 * r === 6 * a", "Math.round(a * 1.2)"),
    ("a >= 0 && a < 10000000 && b >= 0 && b <= 100", "r >= a && r <= 2 * a", "r > a", "Math.round(a * (1 + b / 100))"),
    ("a >= 0 && a < 10000000 && b >= 0 && b <= 100", "r >= 0 && r <= a", "r < a", "Math.round(a * (1 - b / 100))"),
    ("a >= 0 && a < 10000000 && b >= 0 && b <= 100", "r >= 0 && r <= a", "r > 0", "a - Math.round(a * b / 100 * 1.0)"),
    ("a > -1000 && a < 1000", "2 * r >= a - 1 && 2 * r <= a + 2", "2 * r === a", "Math.round(a * 0.5)"),
    ("a >= 0 && a < 1000000", "r >= 0", "r === Math.floor(a * 29 / 100)", "Math.floor(a * 0.29)"),
    ("a >= 0 && a < 1000", "r === a * 3", "r === a", "Math.round(a * 3)"),
    ("a === 0 && b > 0", "r === 0", "r === 1", "Math.floor(a / b * 100)"),
    ("a >= 0 && a < 1000 && b < 0 && b > -50", "r <= 0", "r === 0", "Math.round(a / b * 100)"),
    ("a > 0 && a < 1000", "r >= 0", "r > 1000", "Math.ceil(100 * (1 / a) - 0.01)"),
    ("a >= 0 && a < 1000 && b > 0 && b < 1000", "r === Math.round((a / b) * 100)", "r === Math.round((b / a) * 100) || a < 1", "Math.round((a / b) * 100)"),
    ("a >= 0 && a < 100000", "r === Math.round(a * 6 / 5)", "r === Math.floor(a * 6 / 5)", "Math.round(a * 1.2)"),
];

fn code(given: &str, claim: &str, value: &str) -> String {
    format!("export function f(a: int, b: int): int {{ requires({given}); ensures(r => {claim}); return {value}; }}")
}

#[test]
fn rounded_fractions_are_known() {
    for (given, right, _, value) in CASES {
        let code = code(given, right, value);
        let r = report(&code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

/// `(29 / 100) * 100` is 28.999999999999996.
#[test]
fn what_goes_wrong_is_found() {
    for (given, _, wrong, value) in CASES {
        let code = code(given, wrong, value);
        let r = report(&code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
    let r = report(&code("a >= 0 && a <= 100", "r === a", "Math.floor((a / 100) * 100)"));
    assert!(matches!(&r.problems[0].verdict, Verdict::Refuted(args) if args[0] == 29), "{r:?}");
}

#[test]
fn large_numbers_and_zero_are_problems() {
    for (given, value, fail) in [
        ("a >= 0", "Math.round(a * 0.1)", Fail::Round),
        ("a >= 0 && a < 9", "Math.round((a / b) * 100)", Fail::DivByZero),
        ("a >= 0 && a < 9 && b >= 0 && b < 9", "Math.round(a / (b * 2) * 100)", Fail::DivByZero),
        ("a >= 0 && a < 9 && b >= 0 && b < 9", "Math.round(a / (b / 2))", Fail::DivByZero),
    ] {
        let r = report(&code(given, "true", value));
        assert!(r.problems.iter().any(|p| p.fail == fail), "{r:?}\n{value}");
    }
}

#[test]
fn other_fractions_are_refused() {
    for value in ["a * 0.5", "a / b", "Math.round(a / (1 + b / 100))", "Math.round(a * 1e-3)", "Math.round(a * 0.1234567890123)", "Math.round(Math.sqrt(a) * 1.5)", "Math.abs(a * 0.5)"] {
        let code = format!("import {{ type int, requires, ensures }} from \"./proofonce.ts\";\n{}", code("a > 0 && b > 0", "true", value));
        assert!(front::parse(&code).is_err(), "{code}");
    }
}

/// `const VAT = 0.2`
#[test]
fn constants_can_be_fractions() {
    let head = "import { type int, requires, ensures } from \"./proofonce.ts\"; const VAT = 0.2; const LIMIT = 100; const OFF = -0.2; ";
    let parse = |code: &str| front::parse(&format!("{head}{code}"));
    for (claim, value, ok) in [
        ("r >= a && 5 * r <= 6 * a + 3", "Math.round(a * (1 + VAT))", true),
        ("r === Math.round(a * 0.2)", "Math.round(a * VAT)", true),
        ("r <= a", "Math.round(a * (1 + VAT))", false),
        ("r === 0", "Math.round(VAT)", true),
        ("r >= 0 && r <= a && 5 * r >= 4 * a - 3", "Math.round(a * (1 + OFF))", true),
        ("r >= a", "Math.round(a * (1 + OFF))", false),
        ("r === Math.round(a * -0.2)", "Math.round(a * OFF)", true),
    ] {
        let p = parse(&format!("export function f(a: int): int {{ requires(a >= 0 && a <= LIMIT); ensures(r => {claim}); return {value}; }}")).unwrap_or_else(|d| panic!("{d:?}"));
        assert_eq!(verify(&p, 0, &mut Smt::new(None)).ok(), ok, "{value}");
    }
    // Another variable with this name, and uses that are not rounded.
    for code in [
        "export function f(a: int): int { requires(a > 0 && a < 9); return a * VAT; }",
        "export function f(VAT: number): int { requires(VAT > 0); return Math.round(VAT * 0.5); }",
        "let RATE = 0.2; export function f(a: int): int { requires(a > 0 && a < 9); return Math.round(a * RATE); }",
    ] {
        assert!(parse(code).is_err(), "{code}");
    }
    let p = parse("export function f(VAT: int): int { requires(VAT > 0 && VAT < 9); ensures(r => r === VAT); return Math.round(VAT * 1.0); }").unwrap_or_else(|d| panic!("{d:?}"));
    assert!(verify(&p, 0, &mut Smt::new(None)).ok());
}

/// Only the result has to be small, not what is divided by.
#[test]
fn small_results_are_computed() {
    let r = report("export function f(x: int): int { requires(x >= 1000000000000); ensures(r => r === 1); return Math.floor(1 / x / x / x / x); }");
    assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}");
}
