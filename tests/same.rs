//! `proofonce same`: two versions of a function without a contract.

use proofonce::ast::Fail;
use proofonce::same::{Compared, End, Outcome, Version, same};
use proofonce::smt::Smt;
use std::path::Path;

fn compared(old: &str, new: &str) -> Compared {
    let version = |text| Version { path: Path::new("a.ts"), text };
    same(version(old), version(new), &mut Smt::new(None)).unwrap_or_else(|e| panic!("{e:?}\n{old}\n{new}"))
}

/// The outcome for `f`, given its two versions after the name.
fn outcome(old: &str, new: &str) -> Outcome {
    let mut c = compared(&format!("export function f{old}"), &format!("export function f{new}"));
    c.functions.remove(0).outcome
}

fn is_same(old: &str, new: &str) {
    assert!(matches!(outcome(old, new), Outcome::Same | Outcome::Unchanged), "{old}\n{new}");
}

fn is_different(old: &str, new: &str) -> (End, End) {
    match outcome(old, new) {
        Outcome::Different { before, now, .. } => (before, now),
        _ => panic!("not different: {old}\n{new}"),
    }
}

#[test]
fn rewritten_functions_are_the_same() {
    is_same(
        "(t: number, e: boolean): number { if (t >= 5000) { return e ? 500 : 0; } else { if (e) { return 1200; } else { return 700; } } }",
        "(amount: number, fast: boolean): number { const free = amount >= 5000; if (fast) return free ? 500 : 1200; return free ? 0 : 700; }",
    );
    is_same("(n: number): string { return \"a-\" + n; }", "(n: number): string { return `a-${n}`; }");
    is_same(
        "(n: number): number { if (n < 0) throw new Error(\"a\"); return n; }",
        "(n: number): number { if (n >= 0) return n; throw new Error(\"b\"); }",
    );
    is_same("(o: { a: number; b?: number }): number { return o.b === undefined ? o.a : o.b; }", "(p: { a: number; b?: number }): number { return p.b ?? p.a; }");
    is_same("(a: number, b: number): { x: number; y: number } { return { x: a, y: b + 1 }; }", "(a: number, b: number): { x: number; y: number } { const y = 1 + b; return { x: a, y }; }");
    is_same("(xs: number[]): number[] { return xs.map(x => x * 2); }", "(xs: number[]): number[] { return xs.map(x => x + x); }");
    // Another order of the fields in a type.
    is_same("(o: { a: number; b: number }): number { return o.a - o.b; }", "(o: { b: number; a: number }): number { return -o.b + o.a; }");
}

#[test]
fn differences_are_executed() {
    let int = |n| End::Returns(vec![n]);
    assert_eq!(is_different("(n: number): number { return n > 10 ? 1 : 0; }", "(n: number): number { return n >= 10 ? 1 : 0; }"), (int(0), int(1)));
    assert_eq!(is_different("(n: number): number { return n; }", "(n: number): number { if (n === 77) throw new Error(); return n; }"), (int(77), End::Throws));
    assert_eq!(is_different("(n: number): number { return 1; }", "(n: number): number { return Math.floor(n / n); }"), (int(1), End::Fails(Fail::DivByZero)));
    is_different("(o: { a: number; b: number }): number { return o.a - o.b; }", "(o: { b: number; a: number }): number { return o.b - o.a; }");
    is_different("(b?: number): number | undefined { return b; }", "(b?: number): number | undefined { return b ?? 0; }");
    is_different("(xs: number[]): number[] { return xs; }", "(xs: number[]): number[] { return xs.filter(x => x !== 41); }");
    is_different("(a: number): { x: number; y: number } { return { x: a, y: 1 }; }", "(a: number): { x: number; y: number } { return { x: 1, y: a }; }");
    // `requires` throws when the code runs.
    let head = "import { type int, requires, ensures } from \"./proofonce.ts\"; ";
    let c = compared(&format!("{head}function f(n: int): int {{ return n; }}"), &format!("{head}function f(n: int): int {{ requires(n > 0); return n; }}"));
    assert!(matches!(&c.functions[0].outcome, Outcome::Different { now: End::Throws, .. }));
}

#[test]
fn inputs_that_are_left_out_are_said() {
    let c = compared("function f(a: number, b: number): number { return Math.floor(a / b); }", "function f(a: number, b: number): number { const c = b; return Math.floor(a / c); }");
    assert!(matches!(c.functions[0].outcome, Outcome::Same));
    assert_eq!(c.functions[0].left_out.as_ref().unwrap().1, Fail::DivByZero);
    assert!(c.functions[0].whole);
    // There is nothing to compare if the old one never works.
    assert!(!matches!(outcome("(a: number): number { return Math.floor(a / 0); }", "(a: number): number { return 5; }"), Outcome::Same));
}

/// `some` stops at the first item, so a later one can be anything.
#[test]
fn items_that_are_never_looked_at_leave_nothing_out() {
    for of in ["some(x => Math.floor(4 / x) === 4)", "every(x => Math.floor(4 / x) !== 4)", "some(x => x * x === 4)"] {
        let odd = "xs.length === 9 && xs[8] === 0 && xs[7] === 1234567 && xs[6] === -7654321";
        let new = format!("(xs: number[]): boolean {{ if ({odd}) return !xs.{of}; return xs.{of}; }}");
        assert!(!matches!(outcome(&format!("(xs: number[]): boolean {{ return xs.{of}; }}"), &new), Outcome::Same), "{of}");
    }
}

#[test]
fn loops_can_become_calls() {
    is_same("(xs: number[]): number { let s = 0; for (const x of xs) { s += x; } return s; }", "(xs: number[]): number { return xs.reduce((a, b) => a + b, 0); }");
    is_same("(xs: number[]): number { let s = 0; for (let i = 0; i < xs.length; i++) { s += xs[i]!; } return s; }", "(xs: number[]): number { let s = 0; for (const x of xs) { s += x; } return s; }");
    is_same("(xs: number[]): boolean { for (const x of xs) { if (x < 0) return true; } return false; }", "(xs: number[]): boolean { return xs.some(x => x < 0); }");
    is_different("(xs: number[]): number { let s = 0; for (const x of xs) { s += x; } return s; }", "(xs: number[]): number { let s = 0; for (const x of xs) { if (s > 90) break; s += x; } return s; }");
}

/// The inner question may be about another item of the same list than the outer one.
#[test]
fn questions_in_questions_are_about_any_two_items() {
    let odd = "(xs: number[]): boolean { return xs.every((x, i) => xs.every((y, j) => (y % (i - j - 777) >= 0 || y % (i - j - 777) < 0))); }";
    assert!(!matches!(outcome("(xs: number[]): boolean { return true; }", odd), Outcome::Same));
    let count = "(xs: number[]): number { return xs.filter((x, i) => xs.every((y, j) => (y % (i - j - 777) >= 0 || y % (i - j - 777) < 0))).length; }";
    assert!(!matches!(outcome("(xs: number[]): number { return xs.length; }", count), Outcome::Same));
}

/// JavaScript takes what there is, so nothing may be left out.
#[test]
fn slices_beyond_the_end_are_no_failure() {
    let sum = "xs.slice(0, 3).reduce((s, x) => s + x, 0)";
    let new = format!("(xs: number[]): number {{ return xs.length < 3 ? -1 : {sum}; }}");
    assert!(!matches!(outcome(&format!("(xs: number[]): number {{ return {sum}; }}"), &new), Outcome::Same));
    let every = "xs.slice(0, 3).every(x => x > 0)";
    let old = format!("(xs: number[]): boolean {{ return xs.length <= 3 ? xs.every(x => x > 0) : {every}; }}");
    assert!(!matches!(outcome(&old, &format!("(xs: number[]): boolean {{ return {every}; }}")), Outcome::Different { .. }));
}

#[test]
fn functions_without_braces_are_compared() {
    let c = compared("const f = (n: number): number => n + 1;\nexport const g = (n: number): { a: number } => ({ a: n });", "const f = (n: number): number => n + 2;\nexport const g = (m: number): { a: number } => ({ a: 0 + m });");
    assert!(matches!(c.functions[0].outcome, Outcome::Different { .. }));
    assert!(matches!(c.functions[1].outcome, Outcome::Same));
    let c = compared("const f = async (n: number) => n;", "const f = async (n: number) => n;");
    assert!(matches!(c.functions[0].outcome, Outcome::Refused(_)));
}

/// `requires` runs with the numbers of JavaScript: beyond the safe ones this throws.
#[test]
fn requires_is_code_with_limits() {
    let old = "(a: number, b: number): number { requires(a + b - b === a); return 1; }";
    let new = "(a: number, b: number): number { return 1; }";
    let one = |a: &str, b: &str| compared(&format!("function f{a}"), &format!("function f{b}")).functions.remove(0);
    let f = one(old, new);
    assert!(matches!(f.outcome, Outcome::Same) && matches!(f.left_out, Some((_, Fail::Overflow))));
    // The newer one throws where the older did not.
    assert!(matches!(one(new, old).outcome, Outcome::Different { now: End::Fails(Fail::Overflow), .. }));
}

/// "Every input" is only said if that is proved as well.
#[test]
fn inputs_that_are_left_out_are_never_silent() {
    let with = |c: &str, r: &str| format!("function f(a: number, b: number): number {{ if ({c}) {{ return {r}; }} return 1; }}");
    let (c, d) = ("a % 7919 === 5 && b % 6007 === 11 && a > 123456", "a > 123456 && b % 6007 === 11 && a % 7919 === 5");
    let f = compared(&with(c, "a * a * a * a * a"), &with(d, "a * a * a * a * a")).functions.remove(0);
    assert!(matches!(f.outcome, Outcome::Same) && (f.left_out.is_some() || f.may_leave_out == Some(Fail::Overflow)));
    let f = compared(&with(c, "a % 7"), &with(d, "a % 7")).functions.remove(0);
    assert!(matches!(f.outcome, Outcome::Same) && f.left_out.is_none() && f.may_leave_out.is_none());
}

#[test]
fn functions_called_with_fractions_are_refused() {
    for (old, new) in [
        ("function f(n: number): number { return n + n; }", "function f(n: number): number { return 2 * n; }"),
        ("const f = (n: number): number => n + n;", "const f = (n: number): number => 2 * n;"),
        ("const f = (n: number): number => { return n + n; };", "const f = (n: number): number => { return 2 * n; };"),
    ] {
        let c = compared(&format!("{old}\nconst half = f(0.5);"), &format!("{new}\nconst half = f(0.5);"));
        assert!(matches!(&c.functions[0].outcome, Outcome::Refused(why) if why.contains("0.5")), "{old}");
        assert!(matches!(compared(old, new).functions[0].outcome, Outcome::Same), "{old}");
    }
}

#[test]
fn numbers_as_types_in_lists_are_refused() {
    let old = "(xs: (1 | 2 | 3)[]): boolean { return true; }";
    assert!(matches!(outcome(old, "(xs: (1 | 2 | 3)[]): boolean { return xs.every(x => x <= 3); }"), Outcome::Refused(_)));
}

fn all(old: &str, new: &str) -> Vec<(String, Outcome)> {
    compared(old, new).functions.into_iter().map(|f| (f.name, f.outcome)).collect()
}

/// Code that is taken out into a function of its own does the same.
#[test]
fn calls_are_followed() {
    let old = "export function timer(n: number, every: number): number { return n > 0 && n % every === 0 ? 15 : 5; }
        export function total(xs: number[]): number { let s = 0; for (const x of xs) { if (x > 0) s += x; } return s; }
        export function has(xs: number[], n: number): boolean { return xs.some(x => x === n); }
        export function text(on: boolean, t: string): string { return on ? t + '!' : t; }
        export function big(xs: number[]): number[] { return xs.filter(x => x > 9); }";
    let new = "function isLong(n: number, every: number): boolean { return n > 0 && n % every === 0; }
        function positive(x: number): number { if (x > 0) { return x; } return 0; }
        function find(xs: number[], n: number): number { for (let i = 0; i < xs.length; i++) { if (xs[i] === n) return i; } return -1; }
        function add(t: string, on: boolean): string { if (on) { return t + '!'; } return t; }
        function isBig(x: number): boolean { return !(x <= 9); }
        export function timer(n: number, every: number): number { return isLong(n, every) ? 15 : 5; }
        export function total(xs: number[]): number { return xs.reduce((s, x) => s + positive(x), 0); }
        export function has(xs: number[], n: number): boolean { return find(xs, n) >= 0; }
        export function text(on: boolean, t: string): string { return add(t, on); }
        export function big(xs: number[]): number[] { return xs.filter(isBig); }";
    for (name, outcome) in all(old, new) {
        assert!(matches!(outcome, Outcome::Same), "{name}");
    }
}

/// A call runs where it is written, and only if the code gets there.
#[test]
fn calls_run_when_they_are_reached() {
    let boom = "function boom(n: number): boolean { if (n > 3) { throw new Error('no'); } return true; }\n";
    let one = |a: &str, b: &str| {
        let whole = |body: &str| format!("{boom}export function f(on: boolean, n: number): boolean {{ {body} }}");
        all(&whole(a), &whole(b)).pop().unwrap().1
    };
    for (a, b) in [
        ("return on && boom(n);", "return on ? boom(n) : false;"),
        ("return on || boom(n);", "if (on) { return true; } return boom(n);"),
        ("return on && n > 5 || boom(n);", "return (on && n > 5) ? true : boom(n);"),
    ] {
        assert!(matches!(one(a, b), Outcome::Same), "{a} {b}");
    }
    for (a, b) in [
        ("return on && boom(n);", "const t = boom(n); return on && t;"),
        ("return on;", "const t = boom(n); return on;"),
        ("return on || boom(n);", "return boom(n) || on;"),
        ("return on ? boom(n) : true;", "return boom(on ? n : 9);"),
    ] {
        assert!(matches!(one(a, b), Outcome::Different { .. }), "{a} {b}");
    }
}

#[test]
fn some_calls_are_refused() {
    let f = "export function f(xs: number[], n: number): number";
    for (helper, body, why) in [
        ("function g(xs: number[]): number[] { return xs.map(x => x + 1); }", "const ys = g(xs); return ys.length;", "returns a list"),
        ("function g(x: number): boolean { const y = x + 1; return y > 2; }", "return xs.filter(x => g(x)).length;", "for each item"),
    ] {
        let old = format!("{helper}\n{f} {{ {body} }}");
        let new = old.replace(body, &format!("const z = 0; {body}"));
        let outcome = all(&old, &new).pop().unwrap().1;
        assert!(matches!(&outcome, Outcome::Refused(w) if w.contains(why)), "{helper}");
    }
}

/// What a function says about itself is not used, and may even be wrong. The places of
/// the functions in the files are others, too.
#[test]
fn contracts_of_called_functions_are_not_used() {
    let old = "function v(x: int): boolean { ensures(r => r === (x > 5)); return x > 5; }
        export function f(xs: int[]): boolean { for (const x of xs) { if (v(x)) { return true; } } return false; }";
    let new = "function w(x: int): boolean { ensures(r => r === (x > 5 && !(x > 20000 && x % 10007 === 5003))); return x > 5 && !(x > 20000 && x % 10007 === 5003); }
        export function f(xs: int[]): boolean { for (const x of xs) { if (w(x)) { return true; } } return false; }";
    let import = |code: &str| format!("import {{ type int, ensures }} from 'proofonce';\n{code}");
    assert!(!matches!(all(&import(old), &import(new)).pop().unwrap().1, Outcome::Same));
    let f = |body: &str| format!("export function f(xs: number[]): number {{ let s = 0; for (const x of xs) {{ if ({body}) {{ s += 1; }} }} return s; }}");
    let big = "function other(x: number): number { return x; }\nfunction big(x: number): boolean { return x > 5; }\n";
    assert!(matches!(all(&f("x > 5"), &format!("{big}{}", f("big(x)"))).pop().unwrap().1, Outcome::Same));
}

#[test]
fn default_values_take_the_place_of_missing_ones() {
    let f = |k: i32| format!("function h(n: number, k: number = {k}): number {{ return n + k; }}\nexport function f(n: number, o: {{ k?: number }}): number {{ return h(n, o.k); }}");
    assert!(matches!(all(&f(3), &f(9)).pop().unwrap().1, Outcome::Different { .. }));
    assert!(matches!(all(&f(3), &f(3)).pop().unwrap().1, Outcome::Unchanged));
    let plain = "export function f(n: number, o: { k?: number }): number { return n + (o.k ?? 3); }";
    assert!(matches!(all(&f(3), plain).pop().unwrap().1, Outcome::Same));
}

/// Lists after a condition that may have returned, and long chains of calls.
#[test]
fn called_functions_can_be_large() {
    let h = |v: &str| format!("function h(xs: number[], n: number): number {{ let k = n; if (n > 0) {{ if (n < 9) {{ k = 1; }} else {{ return 1; }} }} const ys = xs.map(x => {v}); return ys.length + k; }}
        export function f(xs: number[], n: number): number {{ return h(xs, n); }}");
    assert!(matches!(all(&h("x + 1"), &h("1 + x")).pop().unwrap().1, Outcome::Same));
    let chain = |k: i32| {
        let mut out = format!("function g0(x: number): number {{ return x > 3 ? 1 : {k}; }}\n");
        (1..26).for_each(|i| out += &format!("function g{i}(x: number): number {{ return g{0}(x) > 0 ? g{0}(x) : 2; }}\n", i - 1));
        out + "export function f(x: number): number { return g25(x); }"
    };
    assert!(matches!(all(&chain(0), &chain(0)).pop().unwrap().1, Outcome::Unchanged));
    assert!(matches!(all(&chain(0), &chain(5)).pop().unwrap().1, Outcome::Refused(_)));
}

/// Lists that are made in other words, but with the same items.
#[test]
fn new_lists_are_compared_item_by_item() {
    let f = |body: &str| format!("(xs: number[], is: {{ p: number; q: number; on: boolean }}[], n: number): number[] {{ return {body}; }}");
    for (a, b) in [
        ("xs.filter(x => x > n)", "xs.filter(x => !(x <= n))"),
        ("is.filter(i => i.on && i.q > 0).map(i => i.p)", "is.filter(i => i.q > 0 && i.on).map(i => i.p)"),
        ("is.toSorted((a, b) => a.p - b.p).map(i => i.q)", "is.toSorted((x, y) => x.p - y.p).map(j => j.q)"),
    ] {
        assert!(matches!(outcome(&f(a), &f(b)), Outcome::Same | Outcome::Unchanged), "{a} {b}");
    }
    for (a, b) in [
        ("xs.filter(x => x > n)", "xs.filter(x => x >= n)"),
        ("is.filter(i => i.on).map(i => i.p)", "is.filter(i => i.on).map(i => i.q)"),
        ("is.filter(i => i.on && i.q > 0).map(i => i.p)", "is.filter(i => i.on || i.q > 0).map(i => i.p)"),
        ("xs.toSorted((a, b) => a - b)", "xs.toSorted((a, b) => b - a)"),
        ("xs.filter(x => x > 0)", "xs.filter(x => x > 0).toReversed()"),
    ] {
        assert!(matches!(outcome(&f(a), &f(b)), Outcome::Different { .. }), "{a} {b}");
    }
}

/// It throws when the code runs, so it is a part of what a function does.
#[test]
fn requires_is_compared() {
    let head = "import { type int, requires, ensures } from \"./proofonce.ts\"; ";
    let f = |rest: &str| format!("{head}function f(a: int, b: int){rest}");
    let is = |old: &str, new: &str| compared(&f(old), &f(new)).functions.remove(0).outcome;
    let with = "requires(b > 0); return a + b;";
    for new in ["return a + b;", "requires(b > -5); return a + b;", "requires(b > 7); return a + b;"] {
        for (x, y) in [(with, new), (new, with)] {
            assert!(matches!(is(&format!(": int {{ {x} }}"), &format!(": int {{ {y} }}")), Outcome::Different { .. }), "{x} {y}");
        }
    }
    for new in ["requires(0 < b); return b + a;", "if (b <= 0) throw new Error(); return a + b;", "requires(a === a); requires(b >= 1); return a + b;"] {
        assert!(matches!(is(&format!(": int {{ {with} }}"), &format!(": int {{ {new} }}")), Outcome::Same), "{new}");
    }
    // The same code with another meaning of the result.
    let swapped = is(": { x: int; y: int } { requires(a > 0); return { x: a, y: b }; }", ": { y: int; x: int } { requires(a > 0); return { y: a, x: b }; }");
    assert!(matches!(swapped, Outcome::Refused(_)));
    let missing = is(": int | undefined { requires(a > 0); return undefined; }", ": int | null { requires(a > 0); return null; }");
    assert!(matches!(missing, Outcome::Refused(_)));
    let narrow = compared("function f(a: 1 | 2): number { return a; }", "function f(a: 1 | 2 | 3): number { return a; }");
    assert!(matches!(narrow.functions[0].outcome, Outcome::Refused(_)));
}

/// What somebody wrote about the old version is not taken for granted.
#[test]
fn claims_are_not_believed() {
    let head = "import { type int, requires, ensures, invariant, decreases, assert } from \"./proofonce.ts\"; ";
    for (old, new) in [
        ("ensures(r => r === 5); return n;", "return 5;"),
        ("assert(n === 5); return n;", "return 5;"),
        ("let i = 0; while (i < 3) { invariant(() => n === 5); decreases(() => 3 - i); i++; } return n;", "return 5;"),
    ] {
        let f = |body| format!("{head}function f(n: int): int {{ {body} }}");
        let c = compared(&f(old), &f(new));
        assert!(!matches!(c.functions[0].outcome, Outcome::Same), "{old}");
    }
}

#[test]
fn unchanged_functions_need_no_proof() {
    let f = |other: &str, text: &str| format!("const K = {other};\nfunction g(n: number): number {{ return n + K; }}\nexport function f(xs: number[]): number {{ let s = 0; for (const x of xs) {{ s += x; }}{text} return s; }}\n");
    let c = compared(&f("1", ""), &f("1", " /* new */"));
    assert!(c.functions.iter().all(|f| matches!(f.outcome, Outcome::Unchanged)));
    let c = compared(&f("1", ""), &f("2", ""));
    assert!(matches!(c.functions[0].outcome, Outcome::Different { .. }));
    assert!(matches!(c.functions[1].outcome, Outcome::Unchanged));
}

#[test]
fn what_cannot_be_compared_is_refused() {
    for (old, new, why) in [
        ("(n: number): number { return n; }", "(n: number, m: number): number { return n; }", "the parameters"),
        ("(n: number): number { return n; }", "(n: boolean): number { return 1; }", "the parameters"),
        ("(n: number): number { return n; }", "(n: number): boolean { return true; }", "the result"),
        ("(n: number, m: number = 1): number { return n + m; }", "(n: number, m: number = 2): number { return n + m; }", "default values"),
        ("(n: number): number | undefined { return n; }", "(n: number): number | null { return n; }", "the result"),
        ("(n: number): number { return n * 0.5; }", "(n: number): number { return n / 2; }", ""),
    ] {
        match outcome(old, new) {
            Outcome::Refused(got) => assert!(got.contains(why), "{got}\n{old}"),
            _ => panic!("compared: {old}\n{new}"),
        }
    }
    let c = compared("function a(): number { return 1; }", "function b(): number { return 1; }");
    assert!(c.functions.is_empty() && c.gone == ["a"] && c.added == ["b"]);
}

/// Parameters that are a `Map` or `Set` belong together with those of the other version.
#[test]
fn maps_and_sets_are_compared() {
    is_same("(m: Set<number>): number { return m.size; }", "(m: Set<number>): number { return m.size > 0 ? m.size : 0; }");
    is_same("(m: Map<string, number>, k: number): number { return k; }", "(m: Map<string, number>, k: number): number { return k + 0; }");
    is_same("(m: Map<string, number>, k: string): number { return m.get(k) ?? 0; }", "(n: Map<string, number>, k: string): number { const x = n.get(k); return x === undefined ? 0 : x; }");
    is_different("(s: Set<number>, k: boolean): number { return s.size > 1 ? 1 : 0; }", "(s: Set<number>, k: boolean): number { return 0; }");
    is_different("(m: Map<string, number>, k: string): number { return m.get(k)!; }", "(m: Map<string, number>, k: string): number { return (m.get(k) ?? 0) + 1; }");
    outcome("(m: Map<string, number>, k: string): number { return m.get(k)!; }", "(m: Map<string, number>, k: string): number { return m.get(k) ?? 0; }");
    for (old, new) in [
        ("(s: Set<number>): number { return s.size; }", "(s: Set<string>): number { return s.size + 0; }"),
        ("(s: Map<string, number>): number { return s.size; }", "(s: Map<string, string>): number { return s.size + 0; }"),
        ("(s: Set<number>): number { return 1; }", "(s: number[]): number { return 1 + 0; }"),
        ("(s: Set<string>): number { return s.size; }", "(s: Map<string, string>): number { return s.size + 0; }"),
    ] {
        assert!(matches!(outcome(old, new), Outcome::Refused(_)), "{new}");
    }
}

/// What stands in for a missing text is not one of the texts of the program.
#[test]
fn missing_objects_without_any_text_are_compared() {
    is_same("(m: Map<number, { p: number; b: string }>, k: number): number { return m.get(k)?.p ?? 0; }", "(m: Map<number, { p: number; b: string }>, k: number): number { const v = m.get(k); return v === undefined ? 0 : v.p; }");
    is_same("(xs: { p: number; b: string }[], k: number): number { return xs.find(x => x.p === k)?.p ?? 0; }", "(xs: { p: number; b: string }[], k: number): number { const v = xs.find(x => x.p === k); return v === undefined ? 0 : v.p; }");
    is_different("(xs: { p: number; b: string }[]): number { return xs.at(0)?.p ?? 0; }", "(xs: { p: number; b: string }[]): number { const v = xs.at(0); return v === undefined ? 1 : v.p; }");
}
