//! What is proved, what is refuted, and what is refused.

use proofonce::ast::Fail;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};
use proofonce::{front, repair};

const HEAD: &str =
    "import { type int, requires, ensures, draft, assert, invariant, decreases, isInt, idiv } from \"./proofonce.ts\";\n";

fn reports(code: &str) -> Vec<Report> {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}"));
    let mut smt = Smt::new(None);
    (0..p.funcs.len()).map(|i| verify(&p, i, &mut smt)).collect()
}

fn fails(code: &str) -> Vec<Fail> {
    reports(code).pop().unwrap().problems.iter().map(|p| p.fail).collect()
}

fn refused(code: &str) -> String {
    front::parse(&format!("{HEAD}{code}")).expect_err("must be refused")[0].msg.clone()
}

#[test]
fn rounding_follows_javascript() {
    let ok = |expr: &str, a: i64, b: i64, want: i64| {
        let code = format!(
            "function f(a: int, b: int): int {{ requires(a === {a} && b === {b}); ensures(r => r === {want}); return {expr}; }}"
        );
        assert!(reports(&code)[0].ok(), "{expr} with {a}, {b}");
    };
    for (a, b) in [(5i64, 3i64), (-5, 3), (4, 3), (1, 2), (-1, 2), (7, 2), (-7, 2), (7, -2), (-7, -2), (6, 3), (-6, 3), (0, -5)] {
        let q = a as f64 / b as f64;
        ok("idiv(a, b)", a, b, q.trunc() as i64);
        ok("Math.trunc(a / b)", a, b, q.trunc() as i64);
        ok("Math.floor(a / b)", a, b, q.floor() as i64);
        ok("Math.ceil(a / b)", a, b, q.ceil() as i64);
        ok("Math.round(a / b)", a, b, (q + 0.5).floor() as i64);
        ok("a % b", a, b, a % b);
    }
}

#[test]
fn finds_each_kind_of_failure() {
    assert_eq!(fails("function f(a: int): int { ensures(r => true); return idiv(1, a); }"), [Fail::DivByZero]);
    assert_eq!(fails("function f(a: int): int { ensures(r => r > a); return a + 1; }"), [Fail::Overflow]);
    assert_eq!(fails("function f(a: int): int { ensures(r => r > a); return a; }"), [Fail::Ensures(0)]);
    assert_eq!(fails("function f(a: int): int { requires(a > 0); assert(a > 1); return a; }"), [Fail::Assert]);
    assert_eq!(fails("function f(a: int): int { requires(a > 0); if (a === 5) throw 1; return a; }"), [Fail::Throw]);
    assert_eq!(fails("function f(a: int): int { requires(a > 0); if (a === 5) return 1; }"), [Fail::MissingReturn]);
    assert_eq!(
        fails("function g(a: int): int { requires(a > 0); return a; } function f(a: int): int { ensures(r => true); return g(a); }"),
        [Fail::CallRequires(0, 0)]
    );
    // Contracts themselves must be well defined.
    assert_eq!(fails("function f(a: int): int { ensures(r => r % a === 0); return 0; }"), [Fail::DivByZero, Fail::Ensures(0)]);
}

#[test]
fn rounding_is_exact_up_to_a_limit() {
    let half = "requires(b !== 0); ensures(r => true); return Math.round(a / b);";
    let r = reports(&format!("function f(a: int, b: int): int {{ requires(Math.abs(a) <= 4503599627370495); {half} }}"));
    assert!(r[0].ok(), "{r:?}");
    assert_eq!(fails(&format!("function f(a: int, b: int): int {{ requires(Math.abs(a) <= 4503599627370496); {half} }}")), [Fail::Round]);
    // `requires` runs too, and rounds like the code does.
    assert_eq!(fails("function f(a: int): int { requires(Math.round(a / 7) < 5); ensures(r => true); return 1; }"), [Fail::Round]);
    let only_wrong = reports("function f(a: int, b: int): int { requires(b === 180791 && Math.round(a / b) === -42829783270); ensures(r => r === 1); return a === -7743239347256966 ? 0 : 1; }");
    assert!(!only_wrong[0].ok());
    let near = "function percent(p: int, d: int): int { requires(p >= 0 && p <= 1_000_000 && d >= 0 && d <= 100);
        ensures(r => r >= 0 && r <= p); ensures(r => 200 * r <= 2 * p * d + 100 && 200 * r > 2 * p * d - 100); return Math.round((p * d) / 100); }";
    assert!(reports(near)[0].ok());
}

#[test]
fn left_out_arguments_have_their_default() {
    let r = reports("const STEP = 5; type T = \"a\" | \"b\";
        function g(a: int, by: int = STEP, t: T = \"b\", up: boolean = true): int { requires(by > 0 && by < 9 && a > -9 && a < 9); ensures(r => r === (up && t === \"b\" ? a + by : a)); return up && t === \"b\" ? a + by : a; }
        function f(a: int): int { requires(a === 1); ensures(r => r === 6 + 3 + 1 + 1); return g(a) + g(a, 2) + g(a, 2, \"a\") + g(a, 2, \"b\", false); }");
    assert!(r.iter().all(|r| r.ok()), "{r:?}");
    assert_eq!(fails("function g(a: int, b: int = 0): int { requires(b !== 0); return a; } function f(a: int): int { ensures(r => true); return g(a); }"), [Fail::CallRequires(0, 0)]);
}

#[test]
fn intermediate_overflow_is_not_hidden_by_a_small_result() {
    let code = "function f(a: int, b: int): int { requires(b === 100); ensures(r => r === a); return idiv(a * b, b); }";
    assert_eq!(fails(code), [Fail::Overflow]);
}

#[test]
fn a_draft_is_proved_but_not_relied_on() {
    assert_eq!(fails("function f(a: int): int { requires(a > 0); draft(r => r > 1); return a; }"), [Fail::Ensures(0)]);
    let code = |kind: &str| format!(
        "function g(a: int): int {{ {kind}(r => r >= 0); return Math.abs(a); }}
        function f(a: int): int {{ ensures(r => r >= 0); return g(a); }}"
    );
    assert!(reports(&code("ensures")).iter().all(|r| r.ok()));
    let r = reports(&code("draft"));
    assert!(r[0].ok() && !r[1].ok());
}

#[test]
fn is_int_looks_at_what_is_computed() {
    let code = "function f(a: int): int { requires(a > 0); ensures(r => isInt(r * 2)); return a; }";
    assert_eq!(fails(code), [Fail::Ensures(0)]);
    let code = "function f(a: int, b: int): int { requires(isInt(a, a + b)); ensures(r => r === a + b); return a + b; }";
    assert!(reports(code)[0].ok());
}

#[test]
fn conditions_guard_what_they_protect() {
    for body in [
        "return b !== 0 && a % b === 0;",
        "return b === 0 || a % b === 0;",
        "return b === 0 ? false : a % b === 0;",
        "if (b === 0) return false; return a % b === 0;",
    ] {
        let code = format!("function f(a: int, b: int): boolean {{ ensures(r => b !== 0 || r === r); {body} }}");
        assert!(reports(&code)[0].ok(), "{body}");
    }
    assert_eq!(
        fails("function f(a: int, b: int): boolean { ensures(r => true); return a % b === 0 && b !== 0; }"),
        [Fail::DivByZero]
    );
}

#[test]
fn assignments_merge_after_branches() {
    let code = "function f(a: int): int { requires(a > -100 && a < 100); ensures(r => r >= 0 && r <= 101);
        let x = a; let hit = false;
        if (a < 0) { x = -a; hit = true; } else { const x = 5; }
        if (hit) x += 1; else { x++; }
        return x; }";
    assert!(reports(code)[0].ok());
}

#[test]
fn contradictory_requires_prove_nothing() {
    let r = &reports("function f(a: int): int { requires(a > 0); requires(a < 0); ensures(r => false); return a; }")[0];
    assert_eq!(r.feasible, Some(false));
    assert!(!r.ok());
}

#[test]
fn caller_relies_on_the_contract_only() {
    let code = "function g(a: int): int { ensures(r => r >= 0); return Math.abs(a); }
        function f(a: int): int { ensures(r => r === 5); return g(5); }";
    let r = reports(code).pop().unwrap();
    assert!(matches!(r.problems[0].verdict, Verdict::Suspect { survived: true, .. }), "{r:?}");
}

#[test]
fn hints_at_weak_contracts_and_dead_branches() {
    let r = &reports("function f(a: int): int { requires(a > 0); ensures(r => r >= 0); if (a < 0) return 7; return a; }")[0];
    assert!(r.ok());
    assert_eq!(r.dead.len(), 1);
    assert_eq!(r.trivial.len(), 1, "only `return 0`; `return a` is what it already does");
}

#[test]
fn refuses_what_it_cannot_model() {
    for (code, part) in [
        ("function f(a: int): int { requires(a > 0); while (true) {} }", "decreases"),
        ("function f(a: int): int { ensures(r => false); return f(a); }", "recursion"),
        ("function f(a: number): int { requires(true); return 1; }", "`number`"),
        ("function f(a: int): int { requires(true); return a / 2; }", "`/`"),
        ("function f(a: int): int { requires(true); return 0.5; }", "whole numbers"),
        ("function f(a: int): int { requires(true); const b = a; b = 1; return a; }", "cannot be reassigned"),
        ("function f(a: int): int { requires(true); return Math.round(Math.sqrt(a)); }", "Math.sqrt"),
        ("function f(a: int): int { requires(true); return Math.sqrt(a); }", "Math.sqrt"),
        ("function f(a: int): int { const b = a; requires(b > 0); return b; }", "must come first"),
        ("async function f(a: int): int { requires(true); return a; }", "async"),
        ("function f(a?: int[]): int { requires(true); return 1; }", "that can be `undefined` is not supported"),
        ("function f(a: int, b: int = a): int { requires(true); return b; }", "default value"),
        ("const N = 5; function f(N: int, b: int = N): int { requires(true); return b; }", "default value"),
        ("const N = 5; function f(b: int = N, N: int = 1): int { requires(true); return b; }", "default value"),
        ("function f(a: int = 1.5): int { requires(true); return a; }", "default value"),
        ("function f(a: int = true): int { requires(true); return a; }", "default value"),
        ("function f(o: { a: int } = { a: 1 }): int { requires(true); return o.a; }", "default value"),
        ("function g(a: int, b: int = 1): int { requires(true); return a; } function f(a: int): int { requires(true); return g(); }", "takes 1 to 2 arguments"),
        ("function g(a: int = 1, b: int): int { requires(true); return a; } function f(a: int): int { requires(true); return g(a); }", "takes 2 arguments"),
        ("function f(a: int): boolean { requires(true); return a == 1; }", "`===`"),
        ("function f(a: int): int { requires(true); return x; }", "`x`"),
        ("function g(a: int): int { return a; } function f(a: int): int { requires(true); return g(a); }", "no contract"),
        ("class C { m(a: int): int { requires(a > 0); return a; } }", "top-level"),
        ("function o() { function f(a: int): int { requires(a > 0); return a; } }", "not supported"),
        ("const Math = { abs: (x: any) => 1 }; function f(a: int): int { requires(true); return Math.abs(a); }", "reserved"),
        ("function f(a: int): int { requires(true); return 1; } f = null as any;", "cannot be reassigned"),
        ("function f(a: int): int { requires(true); const idiv = 1; return idiv; }", "reserved"),
        ("{ var Math: any = {}; } function f(a: int): int { requires(true); return Math.abs(a); }", "reserved"),
        ("({ Math } = {} as any); function f(a: int): int { requires(true); return Math.abs(a); }", "cannot be reassigned"),
        ("Math.abs = (x: number) => 1; function f(a: int): int { requires(true); return Math.abs(a); }", "`Math`"),
        ("(Math as any).abs = 1; function f(a: int): int { requires(true); return Math.abs(a); }", "`Math`"),
        ("(Math.abs as any) = 1; function f(a: int): int { requires(true); return Math.abs(a); }", "`Math`"),
        ("delete (Math as any).abs; function f(a: int): int { requires(true); return Math.abs(a); }", "`Math`"),
        ("function f(a: int): int { requires(true); return a; } (f as any) = 1;", "cannot be reassigned"),
        ("function f(a: int): int { requires(true); return a; } [(f as any)] = [1];", "cannot be reassigned"),
        ("(Math.valueOf() as any).abs = 1; function f(a: int): int { requires(true); return Math.abs(a); }", "`Math`"),
        ("const m = Math; function f(a: int): int { requires(true); return Math.abs(a); }", "`Math`"),
        ("function f(a: int): int { requires(true); return a; } { var f = 1; }", "another name"),
        ("function f(a: int): int { requires(true); const x = 1; { const y = x; const x = 2; return y; } }", "before its declaration"),
        ("function f(a: int): int { requires(true); let a = 5; return a; }", "already declared"),
    ] {
        let msg = refused(code);
        // The nested case may be refused for the outer function's missing types.
        assert!(msg.contains(part) || (part == "not supported" && msg.contains("return type")), "{code}\n{msg}");
    }
}

#[test]
fn constants_of_the_file_have_their_value() {
    let ok = "const HOUR = 60 * 60, DAY = 24 * HOUR;
        export const LOWEST = -(DAY as int);
        const OPEN: boolean = true;
        function f(a: int): int { requires(a >= LOWEST && a <= DAY); ensures(r => r >= 0 && r <= 86400); return a < 0 && OPEN ? -a : Math.abs(a); }";
    assert!(reports(ok)[0].ok());
    // The nearest declaration counts.
    let hidden = "const N = 5; const r = 1;
        function f(N: int): int { ensures(r => r === N); return N; }
        function g(a: int): int { requires(a === N); ensures(r => r === 7); const M = a; { const N = 7; if (M === 5) return N; } return N; }";
    assert!(reports(hidden).iter().all(|r| r.ok()));
    assert_eq!(fails("const N = 0; function f(a: int): int { ensures(r => true); return a % N; }"), [Fail::DivByZero]);
    for (constant, part) in [
        ("let N = 5;", "`const`"),
        ("var N = 5;", "`const`"),
        ("declare const N: int;", "`const`"),
        ("const N = 1.5;", "`const`"),
        ("const N = 10 / 2;", "`const`"),
        ("const N = Date.now();", "`const`"),
        ("const N = \"5\";", "expected `int`"),
        ("const { N } = { N: 5 };", "`const`"),
        ("const N = 9007199254740993;", "`const`"),
        ("const N = 9007199254740991 + 2 - 2;", "`const`"),
        // This throws when the file is loaded.
        ("const N = M; const M = 5;", "`const`"),
        ("import { N } from \"./n.ts\";", "other files cannot be looked up"),
        ("const N = true;", "expected `int`"),
        ("{ const N = 5; }", "constant of this file"),
    ] {
        let msg = refused(&format!("{constant} function f(a: int): int {{ requires(a > 0); return N; }}"));
        assert!(msg.contains(part), "{constant}\n{msg}");
    }
    // Contracts see what the body declares, although it has no value yet.
    for code in [
        "requires(a <= N); const N = 1000; return a;",
        "ensures(r => r <= N || r > 5); const N = 1000; return a;",
        "draft(r => r <= N || r > 5); let { N } = o; return a;",
        "requires(a > 0); for (let i = 0; i < N; i++) {} const N = 3; return a;",
        "requires(a > 0); while (a < 0) { invariant(() => a <= N); decreases(() => a); const N = 1; } return a;",
    ] {
        let msg = refused(&format!("const N = 5; function f(a: int, o: {{ N: int }}): int {{ {code} }}"));
        assert!(msg.contains("before its declaration"), "{code}\n{msg}");
    }
    let assigned = refused("const N = 5; function f(a: int): int { requires(a > 0); N = 6; return a; }");
    assert!(assigned.contains("not a local variable"), "{assigned}");
}

const TIER: &str = "type Tier = \"gold\" | \"silver\"; type Any = Tier | \"none\"; ";

#[test]
fn texts_are_compared() {
    for code in [
        // The type says which texts there are.
        "function f(t: Tier): int { ensures(r => r > 0); if (t === \"gold\") return 2; if (t === \"silver\") return 1; return 0; }",
        "function f(t: string): int { ensures(r => (r === 1) === (t === \"gold\")); return t === \"gold\" ? 1 : 0; }",
        "function f(a: string, b: string): boolean { ensures(r => r === (b === a)); return a === b; }",
        "function f(a: int): Tier { ensures(r => (r === \"gold\") === (a > 5)); const t = a > 5 ? \"gold\" : \"silver\"; return t; }",
        "function g(t: Any): int { requires(t !== \"none\"); ensures(r => r >= 1); return t === \"gold\" ? 2 : 1; }
         function f(t: Tier): int { ensures(r => r >= 1); return g(t); }",
        // The caller knows which texts can come back.
        "function g(a: int): Tier { requires(a > 0); return a > 5 ? \"gold\" : \"silver\"; }
         function f(a: int): int { requires(a > 0); ensures(r => r > 0); const t = g(a); return t === \"gold\" ? 2 : t === \"silver\" ? 1 : 0; }",
        "const GOLD = \"gold\"; function f(t: Tier): Tier { ensures(r => r === GOLD); if (t !== GOLD) return GOLD; return t; }",
        "function f(o: { tier: Tier; name: string }): boolean { ensures(r => r === (o.tier === \"gold\" && o.name !== \"\")); return o.name !== \"\" && o.tier === \"gold\"; }",
        "function f(n: int): int { requires(n >= 0 && n < 9); ensures(r => r <= 1);
           let t: Tier = \"gold\"; for (let i = 0; i < n; i++) { t = i % 2 === 0 ? \"silver\" : \"gold\"; } return t === \"gold\" || t === \"silver\" ? 1 : 2; }",
        "function f(a: int): int { ensures(r => r === 1); return \"\\u0041\" === \"A\" && \"é\" !== \"e\\u0301\" ? 1 : 0; }",
    ] {
        let r = reports(&format!("{TIER}{code}"));
        assert!(r.iter().all(|r| r.ok()), "{code}\n{r:?}");
    }
    let fails = |code: &str| fails(&format!("{TIER}{code}"));
    assert_eq!(fails("function f(t: Any): int { ensures(r => r > 0); return t === \"gold\" ? 2 : t === \"silver\" ? 1 : 0; }"), [Fail::Ensures(0)]);
    assert_eq!(fails("function f(a: string, b: string): int { ensures(r => r > 0); return a === \"x\" || a === b ? 1 : 0; }"), [Fail::Ensures(0)]);
    // Any other string may come out of a loop that starts with a literal.
    assert_eq!(fails("function f(n: int, s: string): int { requires(n >= 0 && n < 9); ensures(r => r === 1); let t = \"gold\"; for (let i = 0; i < n; i++) { t = s; } return t === \"gold\" ? 1 : 0; }"), [Fail::Ensures(0)]);
    let trivial = reports(&format!("{TIER}function f(t: Tier): Tier {{ ensures(r => r === t || r === \"gold\"); return t; }}"));
    assert_eq!(trivial[0].trivial.len(), 1);
    for (code, part) in [
        ("function f(t: Any): Tier { requires(true); return t; }", "a text that is not allowed"),
        ("function f(t: string): Tier { requires(true); return t; }", "a text that is not allowed"),
        ("function f(a: int): Tier { requires(true); return \"bronze\"; }", "a text that is not allowed"),
        ("function g(t: Tier): int { requires(true); return 1; } function f(t: Any): int { requires(true); return g(t); }", "a text that is not allowed"),
        ("function g(o: { t: Tier }): int { requires(true); return 1; } function f(o: { t: Any }): int { requires(true); return g(o); }", "another type"),
        ("function f(t: Tier): int { requires(true); let x: Tier = \"gold\"; x = \"none\"; return 1; }", "a text that is not allowed"),
        ("function f(t: Tier): boolean { requires(true); return t < \"gold\"; }", "expected `int`"),
        ("function f(t: Tier): int { requires(true); return t + 1; }", "expected `int`"),
        ("function f(t: string): int { requires(true); return t.size; }", "only `length` is supported"),
        ("function f(t: Tier): int { requires(isInt(t)); return 1; }", "expected `int`"),
        ("function f(t: Tier, a: int): boolean { requires(true); return t === a; }", "expected a text"),
        ("function f(t: Tier, a: int): int { requires(true); const x = a > 0 ? t : a; return 1; }", "expected a text"),
        ("function f(t: \"a\" | 1): int { requires(true); return 1; }", "supported types"),
        ("function f(t: Tier | undefined | null): int { requires(true); return 1; }", "`null` and also `undefined`"),
        ("function f(a: int): boolean { requires(true); return \"\\ud800\" === \"\\ud801\"; }", "half of a character"),
    ] {
        let msg = refused(&format!("{TIER}{code}"));
        assert!(msg.contains(part), "{code}\n{msg}");
    }
    let many: Vec<String> = (0..129).map(|i| format!("t === \"{i}\"")).collect();
    assert!(refused(&format!("function f(t: string): boolean {{ requires(true); return {}; }}", many.join(" || "))).contains("127 different texts"));
    let fits = reports(&format!("function f(t: string): boolean {{ requires(true); return {}; }}", many[..127].join(" || ")));
    assert!(fits[0].ok());
}

#[test]
fn cases_are_tried_in_order() {
    for code in [
        "function f(m: int): int { requires(m >= 1 && m <= 12); ensures(r => r >= 28 && r <= 31 && (r === 28) === (m === 2));
           switch (m) { case 2: return 28; case 4: case 6: case 9: case 11: return 30; default: return 31; } }",
        // Nothing is left after the last case.
        "function f(t: Tier): int { ensures(r => r >= 5); switch (t) { case \"gold\": return 9; case \"silver\": return 5; } }",
        "function f(a: int): int { ensures(r => r === (a === 1 ? 10 : a === 2 ? 20 : 0)); let x = 0; switch (a) { case 1: x = 10; break; case 2: { const y = 2; x = y * 10; break; } default: } return x; }",
        "function f(a: int): int { ensures(r => r === (a > 9 ? 2 : a > 5 ? 1 : 0)); switch (true) { case a > 9: return 2; case a > 5: return 1; default: return 0; } }",
        // The value is computed once, before the cases.
        "function f(a: int): int { requires(a > 0 && a < 9); ensures(r => r === 1); let x = a; switch (x) { case 100: x = 5; break; default: x = 1; break; } return x; }",
        "function f(a: int): int { ensures(r => r === (a === 0 ? 1 : 2)); switch (a) { case 0: if (a === 0) { return 1; } else { return 3; } default: } return 2; }",
        "function f(a: int): int { ensures(r => r === a); switch (a) {} return a; }",
        "function f(a: int): int { requires(a !== 0); ensures(r => true); switch (a) { case 0: return 1; case idiv(7, a): return 2; } return 3; }",
    ] {
        let r = reports(&format!("{TIER}{code}"));
        assert!(r.iter().all(|r| r.ok()), "{code}\n{r:?}");
    }
    let fails = |code: &str| fails(&format!("{TIER}{code}"));
    assert_eq!(fails("function f(t: Any): int { ensures(r => true); switch (t) { case \"gold\": return 9; case \"silver\": return 5; } }"), [Fail::MissingReturn]);
    assert_eq!(fails("function f(a: int): int { ensures(r => true); switch (a) { case 1: return idiv(1, a - 1); default: return 1; } }"), [Fail::DivByZero]);
    // Tests of cases run as well, also those that lead to `default`.
    assert_eq!(fails("function f(a: int): int { ensures(r => true); switch (a) { case 5: return 1; case idiv(7, a): default: return 2; } }"), [Fail::DivByZero]);
    assert_eq!(fails("function f(a: int): int { ensures(r => true); switch (a) { case 0: return 1; case idiv(7, a): return 2; } return 3; }"), []);
    for (code, part) in [
        ("switch (a) { case 1: a > 0; case 2: return 1; } return 0;", "must end with"),
        ("let x = 0; switch (a) { case 1: x = 1; case 2: return 1; } return 0;", "must end with"),
        ("switch (a) { case 1: if (a > 0) return 1; case 2: return 1; } return 0;", "must end with"),
        ("switch (a) { default: return 1; case 2: return 2; }", "come last"),
        ("switch (a) { case 1: const x = 1; return x; default: return 2; }", "braces"),
        ("switch (a) { case 1: if (a > 0) break; return 1; } return 0;", "at the end of a `case`"),
        ("for (let i = 0; i < 3; i++) { switch (a) { case 1: if (a > 0) { break; } return 1; } } return 0;", "at the end of a `case`"),
        ("switch (a) { case \"x\": return 1; } return 0;", "expected `int`"),
        ("x: switch (a) { case 1: break x; } return 0;", "outside the verified subset"),
    ] {
        let msg = refused(&format!("function f(a: int): int {{ requires(true); {code} }}"));
        assert!(msg.contains(part), "{code}\n{msg}");
    }
}

#[test]
fn repairs_keep_the_names_of_constants() {
    let r = repaired("const MAX = 100; function f(a: int): int { requires(a >= 0); ensures(r => r <= MAX); if (a > MAX + 1) return MAX; return a; }");
    assert!(!r.body.is_empty());
    assert!(r.body.iter().all(|f| !["99", "101"].contains(&f.edit.text.as_str())), "{:?}", r.body);
    let r = repaired("const MAX = 100; function f(a: int): int { requires(a <= 0); ensures(r => r > -MAX); if (a <= -MAX) return -MAX; return a; }");
    assert!(!r.body.is_empty());
    assert!(r.body.iter().all(|f| !["-99", "-101"].contains(&f.edit.text.as_str())), "{:?}", r.body);
}

#[test]
fn syntax_errors_are_reported() {
    assert!(front::parse("function f( {").is_err());
}

fn repaired(code: &str) -> repair::Repairs {
    let src = format!("{HEAD}{code}");
    let p = front::parse(&src).unwrap();
    let mut smt = Smt::new(None);
    let report = verify(&p, 0, &mut smt);
    assert!(!report.ok());
    let fixes = repair::repair(&src, &p, 0, &report, &mut smt);
    for f in &fixes.body {
        let new = f.edit.apply(&src);
        let p = front::parse(&new).unwrap();
        assert!(verify(&p, 0, &mut smt).ok(), "offered a fix that does not verify:\n{new}");
        assert!(f.edit.span.start >= p.funcs[0].contract_end, "touched the contract");
    }
    fixes
}

#[test]
fn repairs_an_off_by_one() {
    let r = repaired(
        "function f(items: int, size: int): int {
        requires(items >= 0 && items <= 1_000_000); requires(size >= 1 && size <= 1000);
        ensures(r => r * size >= items); ensures(r => (r - 1) * size < items);
        return idiv(items + size, size); }",
    );
    assert_eq!(r.body[0].edit.text, "items + size - 1");
    assert!(!r.ambiguous);
}

#[test]
fn does_not_edit_code_that_was_not_seen_failing() {
    // Only the invariant is too weak; `return 0` would be provable but wrong.
    let r = repaired(
        "function f(n: int): int { requires(n >= 1 && n <= 1000); ensures(r => r < n);
        let x = 0; let i = 0;
        while (i < n) { invariant(() => i >= 0 && i <= n); decreases(() => n - i); x = i; i++; }
        return x; }",
    );
    assert!(r.body.is_empty() && r.requires.is_none(), "{r:?}");
}

#[test]
fn repairs_a_result_that_is_one_off() {
    let r = repaired(
        "function f(index: int, size: int): int {
        requires(index >= 0 && index <= 1_000_000); requires(size >= 1 && size <= 100);
        ensures(r => (r - 1) * size <= index); ensures(r => index < r * size);
        return idiv(index, size); }",
    );
    assert_eq!(r.body[0].edit.text, "idiv(index, size) + 1");
}

#[test]
fn does_not_choose_between_different_fixes() {
    let r = repaired(
        "function f(x: int, lo: int, hi: int): int { requires(lo <= hi);
        ensures(r => r >= lo && r <= hi); ensures(r => !(x >= lo && x <= hi) || r === x);
        if (x < lo) return lo; if (x > hi) return lo - 1; return x; }",
    );
    assert!(r.ambiguous);
}

#[test]
fn fixes_whose_results_were_not_seen_are_not_taken_for_equal() {
    // Every input runs longer than the sampling allows.
    let r = repaired(
        "function f(n: int): int { requires(n >= 1 && n <= 2); ensures(r => r >= 0);
        let x = -1; let i = 0;
        while (i < 1000) { invariant(() => i >= 0 && i <= 1000); decreases(() => 1000 - i); i++; }
        return x; }",
    );
    assert!(r.ambiguous, "{r:?}");
}

#[test]
fn suggested_requires_names_the_callers_it_breaks() {
    let r = repaired(
        "function f(a: int, b: int): int { ensures(r => true); return idiv(a, b); }
        function g(a: int): int { ensures(r => true); return f(a, a); }",
    );
    let (_, cond, callers) = r.requires.unwrap();
    assert_eq!((cond.as_str(), callers), ("b !== 0", vec!["g".to_string()]));
}

#[test]
fn cache_reuses_proofs_but_not_across_contract_changes() {
    let file = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache-test");
    let _ = std::fs::remove_file(&file);
    let run = |g_ensures: &str, g_body: &str| {
        let code = format!(
            "{HEAD}function g(a: int): int {{ ensures(r => {g_ensures}); return {g_body}; }}
            function f(a: int): int {{ ensures(r => r >= 0); return g(a); }}"
        );
        let p = front::parse(&code).unwrap();
        let mut smt = Smt::new(Some(file.clone()));
        let ok = verify(&p, 1, &mut smt).ok();
        smt.save().unwrap();
        (ok, smt.calls)
    };
    assert!(run("r >= 0", "Math.abs(a)").1 > 0);
    assert_eq!(run("r >= 0", "Math.max(a, 0)"), (true, 0), "callee body is irrelevant");
    let (ok, calls) = run("r >= -1", "Math.abs(a)");
    assert!(!ok && calls > 0, "callee contract is not");
}

#[test]
fn the_imported_runtime_must_be_the_real_one() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("runtime-test");
    std::fs::create_dir_all(&dir).unwrap();
    let p = front::parse(&format!("{HEAD}function f(a: int): int {{ requires(true); return a; }}")).unwrap();
    let check = |text: &str| {
        std::fs::write(dir.join("proofonce.ts"), text).unwrap();
        front::check_runtime(&p, &dir.join("code.ts")).is_empty()
    };
    assert!(check(front::RUNTIME));
    assert!(check(&front::RUNTIME.replace('\n', "\r\n")));
    assert!(!check(&front::RUNTIME.replace("(a - (a % b)) / b", "0")));
}

#[test]
fn the_installed_package_must_be_the_real_one() {
    let root = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("package-test");
    let _ = std::fs::remove_dir_all(&root);
    let package = root.join("node_modules/proofonce");
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("runtime");
    let p = front::parse("import { type int, requires } from \"proofonce\";
        export function f(a: int): int { requires(true); return a; }").unwrap();
    let check = || front::check_runtime(&p, &root.join("src/deep/code.ts")).pop().map(|d| d.msg);
    std::fs::create_dir_all(root.join("src/deep/node_modules")).unwrap();
    std::fs::write(root.join("src/deep/code.ts"), "").unwrap();
    assert!(check().unwrap().contains("npm install proofonce@"));

    std::fs::create_dir_all(&package).unwrap();
    let files = ["package.json", "proofonce.js", "proofonce.d.ts"];
    let text = |f: &str| std::fs::read_to_string(source.join(f)).unwrap();
    for f in files {
        std::fs::write(package.join(f), text(f)).unwrap();
    }
    assert_eq!(check(), None);
    for (f, from, to) in [
        ("proofonce.js", "/ b", "* b"),
        ("proofonce.d.ts", "int = number", "int = any"),
        ("package.json", "./proofonce.js", "./other.js"),
        ("package.json", "\"license\"", "\"browser\": \"./other.js\", \"license\""),
    ] {
        assert!(text(f).contains(from));
        std::fs::write(package.join(f), text(f).replace(from, to)).unwrap();
        assert!(check().unwrap().contains("differs"), "{f}");
        std::fs::write(package.join(f), text(f)).unwrap();
    }
    // The version before `throws` is fine for whoever does not use that.
    let old = |f: &str| {
        let t = text(f).replace("\"0.2.1\"", "\"0.2.0\"");
        match t.find("/** The function throws if") {
            Some(i) => format!("{}{}", &t[..i], &t[i + 1 + t[i + 1..].find("/** ").unwrap()..]),
            None => t,
        }
    };
    files.iter().for_each(|f| std::fs::write(package.join(f), old(f)).unwrap());
    assert_eq!(check(), None);
    let p = front::parse("import { type int, throws } from \"proofonce\";
        export function f(a: int): int { throws(a < 0); if (a < 0) throw new Error(\"no\"); return a; }").unwrap();
    let new = || front::check_runtime(&p, &root.join("src/deep/code.ts")).pop().map(|d| d.msg);
    assert!(new().unwrap().contains("has no `throws` yet; run `npm install proofonce@"));
    files.iter().for_each(|f| std::fs::write(package.join(f), text(f)).unwrap());
    assert_eq!((check(), new()), (None, None));
    // A project with the same name imports itself, not the installed package.
    std::fs::write(root.join("package.json"), r#"{ "name": "proofonce", "exports": "./x.js" }"#).unwrap();
    assert!(check().is_some());
    std::fs::write(root.join("package.json"), r#"{ "name": "proofonce", "exports": "./x.js", "n": 1e999 }"#).unwrap();
    assert!(check().unwrap().contains("cannot parse"));
    std::fs::write(root.join("package.json"), r#"{ "name": "app", "exports": "./x.js" }"#).unwrap();
    assert_eq!(check(), None);
    let shadow = root.join("src/deep/node_modules/proofonce.js");
    std::fs::write(&shadow, "").unwrap();
    assert!(check().unwrap().contains("cannot read"));
    std::fs::remove_file(&shadow).unwrap();
    // The nearest copy is the one Node loads.
    std::fs::create_dir_all(root.join("src/node_modules/proofonce")).unwrap();
    assert!(check().unwrap().contains("cannot read"));
}

#[test]
fn names_from_other_modules_are_not_trusted() {
    let code = "import { type int, requires, idiv } from \"evil/proofonce\";
        function f(a: int): int { requires(true); return a; }";
    assert!(front::parse(code).unwrap_err()[0].msg.contains("reserved"));
    for from in ["./proofonce.ts", "../proofonce.ts", "../../lib/my-dir/proofonce.ts"] {
        assert!(front::parse(&format!("import {{ requires }} from \"{from}\";")).is_ok(), "{from}");
    }
    for from in ["./proofonce", "./proofonce.js", "./a%2f../proofonce.ts", "./x?/proofonce.ts", "./a/../proofonce.ts", "./a//proofonce.ts"] {
        let code = format!("import {{ requires }} from \"{from}\";");
        assert!(front::parse(&code).unwrap_err()[0].msg.contains("plain path"), "{from}");
    }
}

#[test]
fn repair_leaves_assertions_alone() {
    let r = repaired("function f(a: int): int { requires(a > 0 && a < 9); assert(a > 1); return a; }");
    assert!(r.body.iter().all(|f| !f.edit.text.contains(">=")), "{r:?}");
}

/// One line somewhere else in the file is no reason to refuse all of it.
#[test]
fn other_code_does_not_get_in_the_way() {
    let half = "function half(n: int): int { requires(n >= 0); ensures(r => 2 * r <= n); return idiv(n, 2); }\n";
    for other in [
        "const angle = (deg: number) => (deg * Math.PI) / 180 + Math.SQRT2 + Math.atan(Math.E) + Math.tanh(1);",
        "function other(n: number) { const half = n / 2; return half; }",
        "function other(half: number) { half = half + 1; return half; }",
        "function other() { let half = 0; for (let i = 0; i < 3; i++) { half += i; } return half; }",
        "const other = (xs: number[]) => xs.map(half => half * 2);",
        "function other() { try { return 1; } catch (half) { return 0; } }",
        "function other() { { let half = 1; half++; } }",
        "function other() { for (let half = 0; half < 3; half++) {} }",
        "function other() { for (const half of [1]) { console.log(half); } }",
        "function other() { half = 3; var half = 1; return half; }",
        "class Other { m(half: number) { half = 2; return half; } }",
        "const other = { half: 1, m() { return this.half; } }; other.half = 2;",
    ] {
        assert!(reports(&format!("{half}{other}"))[0].ok(), "{other}");
    }
    let used = format!("{half}function f(n: int): int {{ requires(n >= 0); ensures(r => 2 * r <= n); const m = half(n); return m; }}\n");
    assert!(reports(&used).iter().all(|r| r.ok()));
    // These do mean the function itself.
    for (other, why) in [
        ("function other() { half = null as any; }", "cannot be reassigned"),
        ("function other() { { let half = 1; } half = null as any; }", "cannot be reassigned"),
        ("function other(a = (half = null as any)) { var half; }", "cannot be reassigned"),
        ("function other(a = (half = null as any)) { let half; }", "cannot be reassigned"),
        ("function other() { (() => { let half = 1; })(); [half] = [null as any]; }", "cannot be reassigned"),
        ("function other() { for (let half = 0; half < 1; half++) {} half = null as any; }", "cannot be reassigned"),
        ("function other() { if (true) { half = null as any; } }", "cannot be reassigned"),
        ("({ half } = { half: null as any });", "cannot be reassigned"),
        ("for (half of [null as any]) {}", "cannot be reassigned"),
        // These names are gone when the code runs.
        ("function other() { interface half {} (half as any) = 1; }", "cannot be reassigned"),
        ("function other() { type half = 1; (half as any) = 1; }", "cannot be reassigned"),
        ("function other<half>() { (half as any) = 1; }", "cannot be reassigned"),
        ("function other() { enum half { A } (half as any) = 1; }", "cannot be reassigned"),
        ("class Other<half> { m() { (half as any) = 1; } }", "cannot be reassigned"),
        ("const other = (f: (half: number) => void) => { (half as any) = 1; };", "cannot be reassigned"),
        ("function other() { switch ((half as any) = 1) { case 1: let half = 2; } }", "cannot be reassigned"),
        ("function other() { switch (1) { case ((half as any) = 1): break; } }", "cannot be reassigned"),
        ("try {} catch ({ a = ((half as any) = 1) }: any) { let half = 2; }", "cannot be reassigned"),
        ("delete Math?.floor;", "`Math` can only be used"),
        ("delete (Math?.floor as any);", "`Math` can only be used"),
        ("delete Math?.floor!;", "`Math` can only be used"),
        ("delete (Math as any)?.floor;", "`Math` can only be used"),
        ("var half: any;", "use another name here"),
        ("if (true) { var half: any = null; }", "use another name here"),
        ("function f(half: int): int { ensures(r => true); return half(1); }", "is not a function"),
        ("Math.floor = null as any;", "`Math` can only be used"),
        ("const { PI } = Math;", "`Math` can only be used"),
        ("const m = Math;", "`Math` can only be used"),
        ("[(Math.floor as any)] = [null];", "`Math` can only be used"),
        ("[Math.floor] = [null as any];", "`Math` can only be used"),
        ("({ f: Math.floor } = { f: null as any });", "`Math` can only be used"),
        ("({ f: Math.floor = null as any } = {});", "`Math` can only be used"),
        ("for (Math.floor of [null as any]) {}", "`Math` can only be used"),
        ("for (Math.floor in {}) {}", "`Math` can only be used"),
        ("(Math.floor as any)++;", "`Math` can only be used"),
        ("Math.floor! += 1 as any;", "`Math` can only be used"),
        ("delete (Math.floor as any);", "`Math` can only be used"),
        ("delete Math.PI;", "`Math` can only be used"),
        ("Math[\"floor\"] = null as any;", "`Math` can only be used"),
        ("Object.assign(Math, {});", "`Math` can only be used"),
        ("Math.PI.toFixed = null as any; Math.constructor;", "`Math` can only be used"),
    ] {
        assert!(refused(&format!("{half}{other}")).contains(why), "{other}: {}", refused(&format!("{half}{other}")));
    }
}
