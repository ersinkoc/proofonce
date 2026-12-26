//! `0`, an empty text and what is missing count as `false`, as in JavaScript.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, idiv } from \"./proofonce.ts\"; interface P { off?: int; name?: string; on?: boolean; q: int }\n";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn values_count_as_in_javascript() {
    for code in [
        r#"function f(n: int): int { ensures(r => n === 0 ? r === 7 : r === n); if (!n) return 7; return n; }"#,
        r#"function f(n?: int): int { ensures(r => r === (n === undefined || n === 0 ? 5 : n)); return n || 5; }"#,
        r#"function f(s: string): boolean { ensures(r => r === (s === "")); return !s; }"#,
        r#"function f(p: P): string { ensures(r => r !== ""); return p.name || "none"; }"#,
        r#"function f(a: int, b: int): int { ensures(r => b === 0 ? r === 0 : r === idiv(a, b)); return b && idiv(a, b); }"#,
        r#"function f(p: P): int { ensures(r => r > 0 || r === -1 || (p.off !== undefined && p.off < 0)); if (p.off && p.q) return p.off; return -1; }"#,
        r#"function f(a: int): int { requires(a >= 0 && a < 9); ensures(r => r === 0); let n = a; while (n) { invariant(() => n >= 0); decreases(() => n); n--; } return n; }"#,
        r#"function f(xs: int[]): int { ensures(r => r === (xs.length === 0 ? 1 : 2)); return xs.length ? 2 : 1; }"#,
        r#"function f(p: P): boolean { ensures(r => r === (p.on === true || p.q !== 0)); return !!(p.on || p.q); }"#,
        r#"function f(xs: int[]): int { ensures(r => r === xs.filter(x => x !== 0).length); return xs.filter(x => x).length; }"#,
        r#"function f(xs: int[]): int { ensures(r => r === (xs.some(x => x > 1) ? 1 : 0)); if (xs.find(x => x > 1)) return 1; return 0; }"#,
        r#"function f(xs: string[]): string[] { ensures((r: string[]) => r.every(x => x !== "")); return xs.filter(x => x); }"#,
        r#"function f(xs: int[]): boolean { ensures(r => r === xs.every(x => x !== 0)); return xs.every(x => x); }"#,
        r#"function f(xs: int[]): boolean { ensures(r => r === true); return xs.every(x => x >= 0) || xs.some(x => x); }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

/// The usual mistake: `||` where `??` was meant.
#[test]
fn zero_and_empty_texts_are_noticed() {
    for code in [
        r#"function f(n?: int): int { ensures(r => r === (n ?? 5)); return n || 5; }"#,
        r#"function f(n: int): int { ensures(r => r === n); return n || 1; }"#,
        r#"function f(p: P): string { ensures(r => p.name === undefined || r === p.name); return p.name || "none"; }"#,
        r#"function f(p: P): int { ensures(r => r === (p.off === undefined ? 0 : 1)); return p.off ? 1 : 0; }"#,
        r#"function f(xs: int[]): int { ensures(r => r === (xs.some(x => x < 1) ? 1 : 0)); if (xs.find(x => x < 1)) return 1; return 0; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn results_of_two_types_are_refused() {
    for code in [
        r#"function f(p: P): int | undefined { ensures(r => true); return p.off && 3; }"#,
        r#"function f(n: int): int | boolean { ensures(r => true); return n || true; }"#,
        r#"function f(n: int, m: int): boolean { ensures(r => true); return n && m > 0; }"#,
        r#"function f(u: { length: int } | null): int { ensures(r => true); return u ? 1 : 0; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}")).is_err(), "accepted: {code}");
    }
}
