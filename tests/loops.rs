//! Loops. Most cases here must *not* be proved: each one is a way in which a
//! wrong encoding of loops would claim too much.

use proofonce::ast::Fail;
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, assert, invariant, decreases, idiv } from \"./proofonce.ts\";\n";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, p.funcs.len() - 1, &mut Smt::new(None))
}

/// A function of `n` in 0..=1000 with this body.
fn body(ensures: &str, body: &str) -> Report {
    report(&format!(
        "function f(n: int): int {{ requires(n >= 0 && n <= 1000); ensures(r => {ensures}); {body} }}"
    ))
}

fn fails(r: &Report) -> Vec<Fail> {
    r.problems.iter().map(|p| p.fail).collect()
}

fn refused(code: &str) -> String {
    front::parse(&format!("{HEAD}{code}")).expect_err("must be refused")[0].msg.clone()
}

const COUNT: &str = "invariant(() => i >= 0 && i <= n); decreases(() => n - i);";

#[test]
fn examples_are_proved() {
    let src = include_str!("../examples/loops.ts");
    let p = front::parse(src).unwrap();
    for i in 0..p.funcs.len() {
        let r = verify(&p, i, &mut Smt::new(None));
        assert!(r.ok(), "{}: {r:?}", p.funcs[i].name);
    }
}

#[test]
fn facts_about_untouched_variables_survive() {
    let r = body("r === n + 7", &format!(
        "const k = n + 7; let i = 0; while (i < n) {{ {COUNT} i++; }} return k;"
    ));
    assert!(r.ok(), "{r:?}");
}

#[test]
fn facts_about_changed_variables_do_not() {
    let r = body("r === 0", &format!(
        "let x = 0; let i = 0; while (i < n) {{ {COUNT} x = 1; i++; }} return x;"
    ));
    assert_eq!(fails(&r), [Fail::Ensures(0)]);
    assert!(matches!(r.problems[0].verdict, Verdict::Refuted(_)), "{r:?}");
}

#[test]
fn changes_in_nested_code_are_noticed() {
    for change in [
        "if (i === 500) { x = 1; }",
        "if (i !== 500) {} else { if (n > 7) { { x = 1; } } }",
        "let j = 0; while (j < 1) { invariant(() => j >= 0 && j <= 1); decreases(() => 1 - j); if (i === 500) x = 1; j++; }",
    ] {
        let r = body("r === 0", &format!(
            "let x = 0; let i = 0; while (i < n) {{ {COUNT} {change} i++; }} return x;"
        ));
        assert_eq!(fails(&r), [Fail::Ensures(0)], "{change}");
    }
}

#[test]
fn an_invariant_must_hold_at_the_start() {
    let r = body("r >= 1", &format!(
        "let x = 0; let i = 0; while (i < n) {{ invariant(() => x >= 1); {COUNT} x = 1; i++; }} return x;"
    ));
    assert_eq!(fails(&r), [Fail::InvariantInit]);
}

#[test]
fn an_invariant_must_survive_an_iteration() {
    let r = body("r <= 5", &format!(
        "let x = 0; let i = 0; while (i < n) {{ invariant(() => x >= 0 && x <= 5); {COUNT} x++; i++; }} return x;"
    ));
    assert_eq!(fails(&r), [Fail::InvariantStep]);
    assert!(matches!(r.problems[0].verdict, Verdict::Refuted(_)), "{r:?}");
}

#[test]
fn a_loop_must_end() {
    // The counter never moves.
    let r = body("r === 5", "let i = 0; while (i < n) { decreases(() => n - i); i = i + 0; } return i;");
    assert!(fails(&r).contains(&Fail::DecreasesStep));
    // Always smaller, but without a floor.
    let r = body("r === 5", "let i = 1; while (i !== 0) { invariant(() => i > 0 && i < 9); decreases(() => -i); if (i < 8) i++; } return i;");
    assert!(fails(&r).contains(&Fail::DecreasesNegative));
    let r = body("false", "while (true) { decreases(() => 0); } return 0;");
    assert_eq!(fails(&r), [Fail::DecreasesStep]);
}

#[test]
fn leaving_the_loop_teaches_only_the_negated_condition() {
    let r = body("r === n", "let i = 0; while (i < n) { invariant(() => i >= 0); decreases(() => n - i); i += 2; } return i;");
    assert_eq!(fails(&r), [Fail::Ensures(0)]);
}

#[test]
fn a_return_inside_must_meet_the_contract() {
    let r = body("r >= 0", &format!(
        "let i = 0; while (i < n) {{ {COUNT} if (i === 77) return -1; i++; }} return i;"
    ));
    assert_eq!(fails(&r), [Fail::Ensures(0)]);
    let r = body("r >= 0 && r <= n", &format!(
        "let i = 0; while (true) {{ {COUNT} if (i >= n) return i; i++; }}"
    ));
    assert!(r.ok(), "{r:?}");
}

#[test]
fn every_iteration_is_checked_for_overflow_and_division() {
    let r = body("true", &format!("let x = 1; let i = 0; while (i < n) {{ {COUNT} x *= 2; i++; }} return x;"));
    assert_eq!(fails(&r), [Fail::Overflow]);
    let r = body("true", &format!("let x = 1; let i = 0; while (i < n) {{ {COUNT} x = idiv(9, 500 - i); i++; }} return x;"));
    assert_eq!(fails(&r), [Fail::DivByZero]);
    let r = body("true", "let i = 5; while (idiv(9, i) !== 0) { decreases(() => i); i--; } return i;");
    assert!(fails(&r).contains(&Fail::DivByZero), "{r:?}");
}

#[test]
fn a_missing_invariant_is_not_called_a_bug() {
    let r = body("r <= n", &format!(
        "let x = 0; let i = 0; while (i < n) {{ {COUNT} x = i; i++; }} return x;"
    ));
    let Verdict::Suspect { survived, state, .. } = &r.problems[0].verdict else { panic!("{r:?}") };
    assert!(*survived && state.len() == 2);
}

#[test]
fn the_reported_state_is_that_of_the_failing_branch() {
    let r = body("r <= 500", "let x = 0;
        if (n > 500) {
          while (x < 3) { invariant(() => x >= 0 && x <= 3); decreases(() => 3 - x); x++; }
        } else {
          while (x < n) { invariant(() => x >= 0); decreases(() => n - x); x++; }
        }
        return x;");
    let Verdict::Suspect { args, state, .. } = &r.problems[0].verdict else { panic!("{r:?}") };
    assert!(args[0] <= 500 && state[0].1 > 500, "{r:?}");
}

#[test]
fn an_undefined_ensures_does_not_crash() {
    let r = report("function f(a: int): int { ensures(r => idiv(10, r) >= 0); return 5; }");
    assert_eq!(fails(&r), [Fail::DivByZero]);
    assert!(matches!(r.problems[0].verdict, Verdict::Suspect { .. }));
}

#[test]
fn nested_loops() {
    let r = body("r === n * 3", &format!(
        "let x = 0; let i = 0;
        while (i < n) {{ {COUNT} invariant(() => x === i * 3);
          let j = 0;
          while (j < 3) {{ invariant(() => j >= 0 && j <= 3); invariant(() => x === i * 3 + j); decreases(() => 3 - j); x++; j++; }}
          i++;
        }} return x;"
    ));
    assert!(r.ok(), "{r:?}");
}

#[test]
fn refuses_malformed_loops() {
    let f = |body: &str| format!("function f(n: int): int {{ requires(n > 0); {body} return n; }}");
    for (code, part) in [
        ("while (n > 1) {}", "needs `decreases"),
        ("while (n > 1) { decreases(() => n); decreases(() => n); }", "one `decreases`"),
        ("while (n > 1) { invariant(n > 0); decreases(() => n); }", "() => expression"),
        ("while (n > 1) { decreases(() => n > 1); }", "expected `int`"),
        ("let i = 0; while (i < 1) { decreases(() => 1 - i); i++; invariant(() => i > 0); }", "must come first"),
        ("invariant(() => n > 0);", "must come first"),
        ("while (n > 1) break;", "needs braces"),
        ("while (n > 1) { decreases(() => n); break; }", "outside the verified subset"),
        ("while (n > 1) { decreases(() => n); continue; }", "outside the verified subset"),
        ("let i = 5; while (n > 1) { decreases(() => i); let i = 3; }", "before its declaration"),
        ("for (let i = 0; i < n; i++) {}", "only `while`"),
        ("do {} while (n > 1);", "only `while`"),
    ] {
        let msg = refused(&f(code));
        assert!(msg.contains(part), "{code}\n{msg}");
    }
}
