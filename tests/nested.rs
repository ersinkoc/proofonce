//! Questions about one list for each item of another, and the largest item.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, idiv } from \"./proofonce.ts\"; interface P { id: int; on: boolean; price: int }\n";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn right_answers_are_proved() {
    for code in [
        r#"function f(xs: int[], ys: int[]): boolean { ensures(r => r === ys.every(y => xs.includes(y))); return ys.every(y => xs.includes(y)); }"#,
        r#"function f(xs: int[], ys: int[]): boolean { requires(ys.length > 0 && ys.every(y => xs.includes(y))); ensures(r => r); return xs.includes(ys[0]); }"#,
        r#"function f(xs: int[], ys: int[]): boolean { requires(xs.every(x => ys.includes(x)) && ys.every(y => xs.includes(y))); ensures(r => r === (xs.length > 0)); return ys.length > 0; }"#,
        r#"function f(xs: int[]): boolean { ensures(r => r); return xs.every(x => xs.includes(x)); }"#,
        r#"function f(xs: P[], ids: int[]): int { ensures(r => r <= xs.length && r >= 0); return xs.filter(x => ids.includes(x.id)).length; }"#,
        r#"function f(xs: int[], ys: int[]): boolean { ensures(r => !r || xs.length === 0 || ys.length === 0 || xs[0] < ys[0]); return xs.every(x => ys.every(y => x < y)); }"#,
        r#"function f(xs: int[]): int { requires(xs.length > 0); ensures(r => r >= xs[0]); ensures(r => xs.every(x => x <= r)); ensures(r => xs.includes(r)); return xs.reduce((m, x) => Math.max(m, x), xs[0]); }"#,
        r#"function f(xs: P[]): int { requires(xs.every(x => x.price >= 0 && x.price < 99)); ensures(r => r >= 0 && r < 99); ensures(r => xs.every(x => x.price <= r)); return xs.reduce((m, x) => Math.max(x.price, m), 0); }"#,
        r#"function f(xs: int[], ys: int[]): int { ensures(r => r >= -1 && r < xs.length); ensures(r => r === -1 || !ys.includes(xs[r])); return xs.findIndex(x => !ys.includes(x)); }"#,
        r#"function f(xs: int[]): int { ensures(r => r <= 5); ensures(r => xs.every(x => x >= r)); return xs.reduce((m, x) => Math.min(m, x), 5); }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

/// Each asks something that differs in one thing only: the list, `some` or `every`,
/// the item, or which of the two places is meant.
#[test]
fn similar_questions_are_told_apart() {
    for code in [
        r#"function f(xs: int[], ys: int[]): boolean { ensures(r => r === xs.every(x => ys.includes(x))); return ys.every(y => xs.includes(y)); }"#,
        r#"function f(xs: int[], ys: int[], zs: int[]): boolean { ensures(r => r === zs.every(y => xs.includes(y))); return zs.every(y => ys.includes(y)); }"#,
        r#"function f(xs: int[], ys: int[]): boolean { ensures(r => r === xs.every(x => ys.some(y => x === y))); return xs.every(x => ys.every(y => x === y)); }"#,
        r#"function f(xs: int[], ys: int[]): boolean { ensures(r => r === xs.every(x => ys.some(y => x === y + 1))); return xs.every(x => ys.some(y => x + 1 === y)); }"#,
        r#"function f(xs: int[], ys: int[]): boolean { ensures(r => r === xs.every((x, i) => ys.some((y, j) => i < j))); return xs.every((x, i) => ys.some((y, j) => j < i)); }"#,
        r#"function f(xs: int[]): int { ensures(r => xs.includes(r)); return xs.reduce((m, x) => Math.max(m, x), 0); }"#,
        r#"function f(xs: int[]): int { ensures(r => xs.every(x => x < r)); return xs.reduce((m, x) => Math.max(m, x), 0); }"#,
        r#"function f(xs: int[]): boolean { ensures(r => r); return xs.every(x => xs.some(y => y > x)); }"#,
        r#"function f(xs: int[]): int { ensures(r => r >= 0); return xs.reduce((m, x) => Math.max(m, x + 1), 0); }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn deeper_questions_are_refused() {
    for code in [
        r#"function f(xs: int[]): int { ensures(r => true); return Math.max(...xs); }"#,
        r#"function f(xs: int[]): boolean { ensures(r => true); return xs.every(x => xs.every(y => xs.includes(x + y))); }"#,
        r#"function f(xs: int[], ys: int[]): int[] { ensures(r => true); const o = xs.filter(x => ys.every(y => xs.includes(x + y))); return o; }"#,
        r#"function f(xs: int[], ys: int[]): boolean { ensures(r => true); return xs.every(x => ys.filter(y => y > x).length > 1); }"#,
        r#"function f(xs: int[], ys: int[]): int { ensures(r => true); return xs.reduce((s, x) => s + (ys.includes(x) ? 1 : 0), 0); }"#,
        r#"function f(xs: int[], ys: int[]): int[] { ensures(r => true); const o: int[] = []; for (const x of xs) { if (ys.some(y => xs.includes(x + y))) o.push(x); } return o; }"#,
        r#"function f(xs: int[], ys: int[]): boolean[] { ensures(r => true); return xs.map(x => ys.includes(x)); }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}")).is_err(), "accepted: {code}");
    }
}

/// Which items a new list has can depend on another list.
#[test]
fn items_are_taken_by_what_another_list_has() {
    for (claim, holds, body) in [
        ("r.every(x => xs.includes(x) && ys.includes(x))", true, "return xs.filter(x => ys.includes(x));"),
        ("r.every(x => xs.includes(x) && ys.includes(x))", true, "const o: int[] = []; for (const x of xs) { if (ys.includes(x)) o.push(x); } return o;"),
        ("r.every(x => !ys.includes(x))", true, "const o: int[] = []; for (const x of xs) { if (ys.includes(x)) continue; o.push(x); } return o;"),
        ("r.every(x => ys.every(y => y < x))", true, "return xs.filter(x => ys.every(y => y < x));"),
        ("r.length <= xs.length", true, "return xs.filter(x => ys.some(y => y > x)).filter(x => !ys.includes(x));"),
        ("r.every(x => !ys.includes(x))", false, "return xs.filter(x => ys.includes(x));"),
        ("r.length === xs.length", false, "const o: int[] = []; for (const x of xs) { if (ys.includes(x)) o.push(x); } return o;"),
        ("r.length < xs.length || xs.length === 0", false, "return xs.filter(x => !ys.includes(x));"),
    ] {
        let code = format!("function f(xs: int[], ys: int[]): int[] {{ ensures(r => {claim}); {body} }}");
        let r = report(&code);
        assert_eq!(r.ok(), holds, "{r:?}\n{code}");
        assert!(holds || r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}
