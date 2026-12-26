//! `do ... while`, `const [a, b] = xs` and `Math.max(...[a, b])`.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, idiv } from \"./proofonce.ts\"; interface P { id: int; o?: int }\n";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn everyday_forms() {
    for code in [
        r#"function f(n: int): int { requires(n > 0 && n < 99); ensures(r => r === 0); let i = n; do { invariant(() => i >= 0); decreases(() => i); i--; } while (i > 0); return i; }"#,
        r#"function f(n: int): int { requires(n >= 0); ensures(r => r >= 1); let d = 0; let m = n; do { invariant(() => m >= 0 && d >= 1 && d <= n + 1 - m); decreases(() => m); m = idiv(m, 10); if (d < 50) d++; } while (m > 0); return d; }"#,
        r#"function f(n: int): int { ensures(r => r === 1); let k = 0; do { invariant(() => k === 1); decreases(() => 0); k++; } while (k < 1); return k; }"#,
        r#"function f(xs: int[]): int { requires(xs.length === 2 && xs.every(x => x > 0 && x < 9)); ensures(r => r === xs[0] - xs[1]); const [a, b] = xs; return a - b; }"#,
        r#"function f(xs: P[]): int { requires(xs.length > 1); ensures(r => r === xs[1].id); const [, b] = xs; return b.id; }"#,
        r#"function f(a: int, b: int, c: int): int { ensures(r => r >= a && r >= b && r >= c); return Math.max(...[a, b], c); }"#,
        r#"function f(n: int): int { requires(n > 0 && n < 9); ensures(r => r === 5); let i = n; do { invariant(() => i >= 0 && i <= n); decreases(() => i); if (i > 100) return 7; i--; if (i === 0) return 5; } while (i > 0); return 5; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
    for code in [
        r#"function f(n: int): int { requires(n >= 0 && n < 99); ensures(r => r === 0); let i = n; do { invariant(() => i >= -1); decreases(() => i); i--; } while (i > 0); return i; }"#,
        r#"function f(xs: int[]): int { ensures(r => true); const [a] = xs; return a; }"#,
        r#"function f(n: int): int { ensures(r => r === 0); let k = 0; do { decreases(() => 5 - k); invariant(() => k <= 5 && k >= 0); k++; } while (k < 5); return k; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
    for code in [
        r#"function f(n: int): int { ensures(r => true); let k = 0; do { decreases(() => 5 - k); k++; if (k > 3) break; } while (k < 5); return k; }"#,
        r#"function f(n: int): int { ensures(r => true); let k = 0; do { decreases(() => 5 - k); k++; if (k > 3) { continue; } } while (k < 5); return k; }"#,
        r#"function f(n: int): int { ensures(r => true); const out: int[] = []; let k = 0; do { decreases(() => 5 - k); k++; out.push(k); } while (k < 5); return k; }"#,
        r#"function f(xs: int[]): int { ensures(r => true); const [a, ...b] = xs; return a; }"#,
        r#"function f(xs: int[]): int { ensures(r => true); const [a = 1] = xs; return a; }"#,
        r#"function f(xs: int[]): int { ensures(r => true); return Math.max(...xs); }"#,
        r#"function f(n: int): int { ensures(r => true); let k = 0; do { const z = k; k++; } while (z < 5); return k; }"#,
        r#"function f(n: int): int { ensures(r => r === 5); let k = 0; do k++; while (k < 5); return k; }"#,
        r#"function f(xs: int[]): int { requires(xs.length > 0); ensures(r => true); const [a] = xs; a = 3; return a; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}")).is_err(), "accepted: {code}");
    }
}

/// The body is there twice, and code is only dead if both copies are.
#[test]
fn dead_code_in_do_while() {
    let f = |c: &str| format!("function f(n: int): int {{ requires(n > 2 && n < 99); ensures(r => r <= 99); let i = 0; do {{ invariant(() => i > 0 && i <= n); decreases(() => n - i); if ({c}) i = i; i++; }} while (i < n); return i; }}");
    for (c, dead) in [("i > 0", 0), ("i === 0", 0), ("i < 0", 1)] {
        let r = report(&f(c));
        assert!(r.ok() && r.dead.len() == dead, "{c}: {r:?}");
    }
}
