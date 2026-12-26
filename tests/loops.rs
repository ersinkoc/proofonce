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
fn counters_need_no_annotations() {
    for (header, sum) in [
        ("let i = 0; i < n; i++", "n"),
        ("let i = 1; i <= n; i++", "n"),
        ("let i = 0; n > i; i += 1", "n"),
        ("let i = 0; i < n; i = 1 + i", "n"),
        ("let i = n; i > 0; i--", "n"),
        ("let i = n - 1; i >= 0; i -= 1", "n"),
        ("let i = 0, k = 2 * n; i < k; i++", "2 * n"),
        ("let i = 0; i < Math.min(n, 9); i++", "Math.min(n, 9)"),
    ] {
        let down = header.contains('-') && !header.contains("++");
        let done = if down { "(i_from - i)" } else { "(i - i_from)" };
        let from = header.split("let i = ").nth(1).unwrap().split([';', ',']).next().unwrap();
        let r = body(&format!("r === {sum}"), &format!(
            "let x = 0; const i_from = {from}; for ({header}) {{ invariant(() => x === {done}); x++; }} return x;"
        ));
        assert!(r.ok(), "{header}\n{r:?}");
    }
}

#[test]
fn a_counter_that_starts_beyond_its_bound_never_moves() {
    let after = |ensures: &str| body(ensures, "let i = 5; for (; i < n; i++) {} return i;");
    assert!(after("r === Math.max(n, 5)").ok());
    let r = after("r === n");
    assert_eq!(fails(&r), [Fail::Ensures(0)]);
    assert!(matches!(r.problems[0].verdict, Verdict::Refuted(_)), "{r:?}");
}

#[test]
fn the_start_is_remembered_even_if_its_source_changes() {
    let r = body("r === n", "let a = 0; let x = 0; for (let i = a; i < n; i++) { invariant(() => x === i); x++; a = 100; } return x;");
    assert!(r.ok(), "{r:?}");
}

#[test]
fn a_counter_can_still_overflow() {
    let r = report("function f(n: int): int { requires(n >= 0); ensures(r => true); let x = 0; for (let i = 0; i <= n; i++) { x = 1; } return x; }");
    assert_eq!(fails(&r), [Fail::Overflow]);
}

#[test]
fn a_for_loop_that_is_no_plain_counter_works_with_decreases() {
    let r = body("r >= n", "let i = 0; for (; i < n; i += 2) { decreases(() => n - i); } return i;");
    assert!(r.ok(), "{r:?}");
    let r = body("true", "for (let i = 0; i < n; i++) { decreases(() => n - i); i--; } return 0;");
    assert!(fails(&r).contains(&Fail::DecreasesStep), "{r:?}");
}

#[test]
fn wrong_invariants_in_for_loops_are_caught() {
    let r = body("r === n", "let x = 0; for (let i = 0; i < n; i++) { invariant(() => x === i); if (i !== 40) x++; } return x;");
    assert_eq!(fails(&r), [Fail::InvariantStep]);
}

#[test]
fn repairs_a_wrong_loop_bound() {
    let src = format!("{HEAD}function f(n: int): int {{ requires(n >= 0 && n <= 1000); ensures(r => 2 * r === n * (n - 1));
        let x = 0; for (let i = 0; i <= n; i++) {{ invariant(() => 2 * x === i * (i - 1)); x += i; }} return x; }}");
    let p = front::parse(&src).unwrap();
    let mut smt = Smt::new(None);
    let r = verify(&p, 0, &mut smt);
    let fixes = proofonce::repair::repair(&src, &p, 0, &r, &mut smt);
    assert!(fixes.body.iter().any(|f| f.edit.text == "<"), "{fixes:?}");
}

#[test]
fn nested_counters() {
    let r = body("r === n * 3", "let x = 0;
        for (let i = 0; i < n; i++) { invariant(() => x === i * 3);
          for (let j = 0; j < 3; j++) { invariant(() => x === i * 3 + j); x++; }
        } return x;");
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
        ("let i = 5; while (n > 1) { decreases(() => i); let i = 3; }", "before its declaration"),
        ("for (const x of []) {}", "only a list"),
        ("for (let i = 0; i < n; i++) n + 1;", "not supported as a statement"),
        ("let i = 0; for (i = 1; i < n; i++) {}", "with `let`"),
        ("for (let i = 0; i < n; i++) {} const x = i;", "not a parameter or local"),
        ("for (let i = i; i < n; i++) {}", "before its declaration"),
        // Not plain counters: `decreases` stays the author's job.
        ("for (let i = 0; i < n; i += 2) {}", "does not count with"),
        ("for (let i = 0; i < n; ) {}", "does not count with"),
        ("for (let i = 0; i !== n; i++) {}", "does not count towards"),
        ("for (let i = 0; i < n; i--) {}", "does not count towards"),
        ("for (let i = n; i > 0; i++) {}", "does not count towards"),
        ("for (let i = 0; ; i++) {}", "does not compare `i`"),
        ("for (let i = 0; i < n && i < 5; i++) {}", "does not compare `i`"),
        ("for (let i = 0; i < n; i++) { i = 0; }", "body changes `i`"),
        ("for (let i = 0; i < n; i++) { if (n > 5) { i--; } }", "body changes `i`"),
        ("let m = n; for (let i = 0; i < m; i++) { m++; }", "depends on `m`"),
        ("for (let i = 1; i < 2 * i; i++) {}", "depends on `i`"),
        ("do {} while (n > 1);", "the loop needs `decreases"),
    ] {
        let msg = refused(&f(code));
        assert!(msg.contains(part), "{code}\n{msg}");
    }
}

#[test]
fn loops_can_be_left_early() {
    for code in [
        // After `break` the values are those of that place.
        "function f(n: int): int { requires(n >= 0 && n <= 100); ensures(r => r <= 6); let x = 0;
           for (let i = 0; i < n; i++) { invariant(() => x <= 5); if (i > 5) { x = 6; break; } x = i; } return x; }",
        // The condition of the loop need not be false then, but often one of the two is known.
        "function f(n: int): int { requires(n >= 0); ensures(r => r === n || r === 7); let i = 0;
           while (i < n) { invariant(() => i <= n); decreases(() => n - i); if (i === 7) break; i++; } return i; }",
        // `continue` still counts.
        "function f(n: int): int { requires(n >= 0 && n <= 100); ensures(r => r >= 0 && r <= n); let c = 0;
           for (let i = 0; i < n; i++) { invariant(() => c >= 0 && c <= i); if (i % 2 === 0) continue; c++; } return c; }",
        "function f(n: int): int { requires(n >= 0 && n <= 100); ensures(r => r === 3); let i = 0;
           while (true) { invariant(() => i <= 3); decreases(() => 3 - i); if (i === 3) break; i++; } return i; }",
        // Only the inner loop ends.
        "function f(n: int): int { requires(n >= 0 && n <= 9); ensures(r => r === n); let c = 0;
           for (let i = 0; i < n; i++) { invariant(() => c === i); for (let j = 0; j < 5; j++) { if (j === 2) break; } c++; } return c; }",
        // `continue` inside `switch` is for the loop.
        "function f(n: int): int { requires(n >= 0 && n <= 9); ensures(r => r <= n); let c = 0;
           for (let i = 0; i < n; i++) { invariant(() => c <= i); switch (i) { case 1: continue; case 2: break; default: c++; } } return c; }",
    ] {
        let r = report(code);
        assert!(r.ok(), "{code}\n{r:?}");
    }
    for (code, fail) in [
        // Nothing says that the loop went to its end.
        ("function f(n: int): int { requires(n >= 0 && n <= 100); ensures(r => r === n); let i = 0;
           while (i < n) { invariant(() => i <= n); decreases(() => n - i); if (i === 7) break; i++; } return i; }", Fail::Ensures(0)),
        ("function f(n: int): int { requires(n >= 0); ensures(r => true); let i = 0;
           while (i < n) { decreases(() => n - i); if (i === 7) continue; i++; } return i; }", Fail::DecreasesStep),
        ("function f(n: int): int { requires(n >= 0 && n <= 100); ensures(r => true); let c = 0;
           for (let i = 0; i < n; i++) { invariant(() => c <= 3); if (i === 7) { c = 4; continue; } } return c; }", Fail::InvariantStep),
        // What the update changes is unknown in the next iteration.
        ("function f(n: int): int { requires(n >= 0 && n <= 100); ensures(r => r === 0); let c = 0;
           for (let i = 0; i < n; i += 2) { decreases(() => n - i + 1); if (i > 3) { c = i; break; } } return c; }", Fail::Ensures(0)),
        ("function f(n: int): int { requires(n === 1); ensures(r => true); for (;;) { decreases(() => 1); if (n > 0) break; } }", Fail::MissingReturn),
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| p.fail == fail), "{code}\n{r:?}");
    }
}
