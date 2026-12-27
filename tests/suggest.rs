//! Suggested invariants: found where simple ones do, proved, and never more
//! than needed.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::suggest::{apply, suggest};
use proofonce::verify::verify;

/// The added lines, after checking that they complete the proof.
fn suggested(imports: &str, code: &str) -> Vec<String> {
    let src = format!("import {{ {imports} }} from \"proofonce\";\n{code}");
    let p = front::parse(&src).unwrap_or_else(|d| panic!("{d:?}"));
    let mut smt = Smt::new(None);
    assert!(!verify(&p, 0, &mut smt).ok(), "nothing to suggest");
    let edits = suggest(&src, &p, 0, &mut smt);
    if !edits.is_empty() {
        let new = apply(&src, &edits);
        let p = front::parse(&new).unwrap_or_else(|d| panic!("{d:?}\n{new}"));
        assert!(verify(&p, 0, &mut smt).ok(), "{new}");
    }
    edits.iter().map(|e| e.text.trim().to_string()).collect()
}

fn f(ensures: &str, body: &str) -> Vec<String> {
    suggested(
        "type int, requires, ensures, invariant, decreases",
        &format!("function f(n: int): int {{ requires(n >= 1 && n <= 1000); ensures(r => {ensures}); {body} }}"),
    )
}

#[test]
fn finds_the_range_of_a_count() {
    let body = "let count = 0; for (let i = 0; i < n; i++) { if (i % 3 === 0) count++; } return count;";
    assert_eq!(f("r >= 0 && r <= n", body), ["invariant(() => count >= 0);", "invariant(() => count <= i);"]);
    assert_eq!(f("r <= n", body), ["invariant(() => count <= i);"], "nothing beyond what is needed");
}

#[test]
fn finds_equalities() {
    let body = "let x = 0; for (let i = 0; i < n; i++) { x++; } return x;";
    assert_eq!(f("r === n", body), ["invariant(() => x === i);"]);
}

#[test]
fn completes_hand_written_while_loops() {
    let body = "let x = n; let steps = 0; while (x > 0) { decreases(() => x); x--; } return x;";
    assert_eq!(f("r === 0", body), ["invariant(() => x >= 0);"]);
}

#[test]
fn covers_nested_loops() {
    let got = f("r >= 0", "let x = 0;
        for (let i = 0; i < n; i++) { for (let j = 0; j < 3; j++) { if (x < 900) x++; } }
        return x;");
    assert_eq!(got, ["invariant(() => x >= 0);", "invariant(() => x >= 0);"]);
}

#[test]
fn adds_the_import_when_it_is_missing() {
    let got = suggested(
        "type int, requires, ensures",
        "function f(n: int): int { requires(n >= 1 && n <= 9); ensures(r => r === n);
        let x = 0; for (let i = 0; i < n; i++) { x++; } return x; }",
    );
    assert_eq!(got, ["invariant,", "invariant(() => x === i);"]);
}

#[test]
fn does_not_add_a_function_to_a_type_import() {
    let src = "import type { int } from \"proofonce\";
        import { requires, ensures } from \"proofonce\";
        function f(n: int): int { requires(n >= 1 && n <= 9); ensures(r => r === n);
        let x = 0; for (let i = 0; i < n; i++) { x++; } return x; }";
    let p = front::parse(src).unwrap();
    let new = apply(src, &suggest(src, &p, 0, &mut Smt::new(None)));
    assert!(new.contains("import { invariant, requires"), "{new}");
}

#[test]
fn is_not_confused_by_reused_names() {
    let got = f("r <= n", "let x = 0;
        for (let i = 0; i < n; i++) { if (i > 3) { let x = 7; for (let k = 0; k < 2; k++) { x = k; } } x = i; }
        return x;");
    assert_eq!(got, ["invariant(() => x <= i);"]);
}

#[test]
fn stays_silent_when_simple_ones_do_not_do() {
    let body = "let t = 0; for (let i = 1; i <= n; i++) { t += i; } return t;";
    assert!(f("2 * r === n * (n + 1)", body).is_empty());
}

/// What is promised about the result may already hold in every round.
#[test]
fn finds_what_the_contract_says() {
    let states = |claim: &str, body: &str| {
        suggested(
            "type int, requires, ensures, invariant",
            &format!("type State = \"off\" | \"on\" | \"broken\"; function run(start: State, events: (\"press\" | \"hit\")[]): State {{ ensures(r => {claim}); let s = start; for (const e of events) {{ {body} }} return s; }}"),
        )
    };
    let step = "if (s !== \"broken\") { s = e === \"hit\" ? \"broken\" : s === \"on\" ? \"off\" : \"on\"; }";
    assert_eq!(states("start !== \"broken\" || r === \"broken\"", step), ["invariant(() => start !== \"broken\" || s === \"broken\");"]);
    // Without braces, these are written as well.
    let bare = suggested(
        "type int, requires, ensures, invariant",
        "function f(n: int): int { requires(n >= 1 && n <= 9); ensures(r => r <= n); let x = 0; for (let i = 0; i < n; i++) x++; return x; }",
    );
    assert_eq!(bare, ["{ invariant(() => x === i);", "}"]);
    let nested = suggested(
        "type int, requires, ensures, invariant",
        "function f(n: int): int { requires(n >= 1 && n <= 9); ensures(r => r >= 0); let x = 0; for (let i = 0; i < n; i++) for (let k = 0; k < i; k++) if (x < 5) x++; return x; }",
    );
    assert_eq!(nested, ["{ invariant(() => x >= 0);", "{ invariant(() => x >= 0);", "}", "}"]);
    // This is wrong for a loop that repairs.
    assert!(states("start !== \"broken\" || r === \"broken\"", "s = e === \"hit\" ? \"broken\" : \"on\";").is_empty());
}
