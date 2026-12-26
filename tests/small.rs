//! Small forms: items of constant lists, `String(n)`, `as const` and the like.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, verify};

const HEAD: &str = r#"import { type int, requires, ensures, invariant, decreases, idiv, assert } from "./proofonce.ts";
interface Item { id: int; price: int; qty: int }
const DAYS = [31, 28, 31, 30];
const PLANS = Object.freeze([Object.freeze({ id: "a", p: 3 }), Object.freeze({ id: "b", p: 9 })]);
"#;
const MORE: &str = r#"
function inc(x: int): int { requires(x < 5); ensures(r => r === x); return x; }
"#;

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}{MORE}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn small_forms_are_proved() {
    for code in [
        r#"export function main(m: int): int { requires(m >= 1 && m <= 4); ensures(r => r >= 28 && r <= 31); return DAYS[m - 1]; }"#,
        r#"export function main(m: int): int { requires(m >= 0 && m <= 2); ensures(r => m !== 1 || r === 7); return [5, 7, 9][m]; }"#,
        r#"export function main(s: string): boolean { ensures(r => r === (s === "a" || s === "b")); return ["a", "b"].includes(s); }"#,
        r#"export function main(n: int): string { ensures(r => r === `${n}` && r.length >= 1); return String(n); }"#,
        r#"export function main(n: int): string { ensures(r => r === `${n}`); return n.toString(); }"#,
        r#"export function main(b: boolean): int { ensures(r => r === (b ? 1 : 0)); return Number(b); }"#,
        r#"export function main(x: int, [lo, hi]: [int, int]): boolean { ensures(r => r === (x >= lo && x <= hi)); return lo <= x && x <= hi; }"#,
        r#"export function main(n: int): int { ensures(r => r === 5 || r === n); const K = { MAX: 5 } as const; return n > K.MAX ? K.MAX : n; }"#,
        r#"export function main(n: int): int { ensures(r => r === n); const o = { n } satisfies { n: int }; return o.n; }"#,
        r#"export function main(s: "todo" | "doing" | "done"): "todo" | "doing" | "done" { ensures(r => s !== "done" || r === "done"); const next = { todo: "doing", doing: "done", done: "done" } as const; return next[s]; }"#,
        r#"export function main(i: int): int { requires(i === 0 || i === 1); ensures(r => r === (i === 0 ? 3 : 9)); return PLANS[i].p; }"#,
        r#"export function main(i: int): int { ensures(r => r >= 0); if (i < 0 || i >= DAYS.length) return 0; return DAYS[i]; }"#,
        r#"export function main([a, { price }]: [int, Item]): int { requires(a < 9 && a > -9 && price < 9 && price > -9); ensures(r => r === a + price); return a + price; } const Z = 1; function isSmall2(): int { ensures(r => r === 1); return Z; }"#,
        r#"export function main(s: string): string { ensures(r => r === s); return String(s) + "".toString(); }"#,
        r#"export function main(n: int): int { ensures(r => r === n); return Number(n); }"#,
        r#"export function main(xs: Item[]): Item[] { ensures(r => r.length === xs.length); return xs.map(x => ({ ...x, qty: 0 }) satisfies Item); }"#,
        r#"export function main(n: int): string { ensures(r => r === "a"); const String = (x: int): string => "a"; return String(n); }"#,
        r#"export function main(b: boolean): string { ensures(r => r === (b ? "true" : "false") && `${b}!`.length > 4); return String(b); }"#,
        r#"export function main(n: int): int { ensures(r => r === n); return n satisfies int; }"#,
        r#"export function main(b: boolean): "a" | "b" { ensures(r => r === (b ? "a" : "b")); const s = b ? ("a" as const) : ("b" as const); return s; }"#,
        r#"export function main(i: int): string { requires(i >= 0 && i < 4); ensures(r => r.length === 2); const T = [31, 28, 31, 30]; return T[i].toString(); }"#,
        r#"export function main(k: "a" | "b"): string { ensures(r => r !== ""); let v = String(k); if (k === "a") v = "c"; return v; }"#,
        r#"export function main(n: int): string { ensures(r => r === String(n)); return `${n satisfies int}`; }"#,
        r#"export function main(i: int, j: int): int { requires(i >= 0 && j >= 0 && i < 100 && j < 100); ensures(r => r >= 0 && r < 4); const T = [1, 2, 3, 0]; return T[(T[(T[(T[i % 4] + j) % 4] + i) % 4] + j) % 4]; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(m: int): int { requires(m >= 0 && m <= 4); ensures(r => r >= 28); return DAYS[m]; }"#,
        r#"export function main(m: int): int { ensures(r => true); return [5, 7, 9][m]; }"#,
        r#"export function main(m: int): int { requires(m >= 0 && m < 3); ensures(r => r !== 9); return [5, 7, 9][m]; }"#,
        r#"export function main(b: boolean): int { ensures(r => r === 1); return Number(b); }"#,
        r#"export function main(p: [int, int]): int { ensures(r => r === p[1]); const f = ([a, b]: [int, int]): int => a; return f(p); }"#,
        r#"export function main(n: int): string { ensures(r => r !== "12"); return String(n); }"#,
        r#"export function main(m: int): int { requires(m >= 0 && m < 9); ensures(r => true); return [1, 2][inc(m) > 1 ? 0 : 1]; }"#,
        r#"export function main(b: boolean): string { ensures(r => r.length === 4); return `${b}`; }"#,
        r#"export function main(i: int): int { requires(i >= 0 && i < 4); ensures(r => r >= 0); const T = [1, 2, 3, 4]; return T[T[i]]; }"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for code in [
        r#"export function main(n: int): int { ensures(r => true); return (n as int); }"#,
        r#"export function main(n: int): string { ensures(r => true); return n.toString(16); }"#,
        r#"export function main(s: string): int { ensures(r => true); return Number(s); }"#,
        r#"export function main(a: int, m: int): int { ensures(r => true); return [a, 2][m]; }"#,
        r#"export function main(m: int): int { ensures(r => true); const DAYS = [1, 2]; DAYS[0] = 3; return DAYS[m]; }"#,
        r#"export function main([a, b]: int[]): int { ensures(r => true); return a + b; }"#,
        r#"export function main(n: int): string { ensures(r => r === "7"); return String(n); } class String {}"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
