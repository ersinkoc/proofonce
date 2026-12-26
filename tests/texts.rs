//! How long texts are.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = r#"import { type int, requires, ensures, invariant, decreases, idiv, assert } from "./proofonce.ts";
interface User { name: string; nick?: string; age: int }
const UNIT = "euro";
"#;
const MORE: &str = r#"
function pick(a: string, b: string): string { ensures(r => r === a || r === b); return a.length > b.length ? a : b; }
"#;

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}{MORE}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn lengths_are_proved() {
    for code in [
        r#"export function main(s: string): boolean { ensures(r => r === (s !== "")); return s.length > 0; }"#,
        r#"export function main(s: string): int { ensures(r => r >= 0); return s.length; }"#,
        r#"export function main(s: "a" | "bcd"): int { ensures(r => r === 1 || r === 3); return s.length; }"#,
        r#"export function main(): int { ensures(r => r === 5); return "hello".length; }"#,
        r#"export function main(u: User): boolean { requires(u.name.length > 0); ensures(r => r); return u.name !== ""; }"#,
        r#"export function main(u: User): int { ensures(r => r >= 0); return u.nick === undefined ? 0 : u.nick.length; }"#,
        r#"export function main(u: User): int { ensures(r => r >= 0); return u.nick?.length ?? 0; }"#,
        r#"export function main(xs: string[]): boolean { requires(xs.every(x => x.length > 2)); ensures(r => r); return xs.every(x => x !== "ab"); }"#,
        r#"export function main(xs: string[]): int { requires(xs.length > 0, xs.length < 9); ensures(r => r >= 0); return xs[0].length + xs.length; }"#,
        r#"export function main(a: string, b: string): int { ensures(r => r === a.length || r === b.length); return pick(a, b).length; }"#,
        r#"export function main(a: string | null): int { ensures(r => r >= 0); return (a ?? "none").length; }"#,
        r#"export function main(): int { ensures(r => r === 4); return UNIT.length; }"#,
        r#"export function main(s: string, t: string): boolean { requires(s === t); ensures(r => r); return s.length === t.length; }"#,
        r#"export function main(s: string): int { ensures(r => r <= 20); if (s.length > 20) return 20; return s.length; }"#,
        r#"export function main(s: string, n: int): boolean { requires(n >= 0); ensures(r => r === (s.length <= n)); const left = n - s.length; return left >= 0; }"#,
        r#"export function main(s: string): boolean { ensures(r => r === (s.length > 0)); return !!s; }"#,
        r#"export function main(us: User[]): int { ensures(r => r >= 0); return us.filter(u => u.name.length > 3).length; }"#,
        r#"export function main(us: User[]): User[] { ensures((r: User[]) => r.every((u, i) => i === 0 || r[i - 1].name.length <= u.name.length)); return us.toSorted((a, b) => a.name.length - b.name.length); }"#,
        r#"export function main(): int { ensures(r => r === 3); return "é😀".length; }"#,
        r#"export function main(): boolean { ensures(r => r); return "\ud83d\ude00".length === 2 && "\u{1F600}".length === 2 && "a\u0301".length === 2; }"#,
        r#"export function main(us: User[]): int { requires(us.length <= 100 && us.every(u => u.name.length <= 1000)); ensures(r => r <= 100000); return us.reduce((a, u) => a + u.name.length, 0); }"#,
        r#"export function main(xs: string[]): int { requires(xs.length <= 9 && xs.every(x => x.length < 5)); ensures(r => r <= 36); let n = 0; for (const x of xs) n += x.length; return n; }"#,
        r#"export function main(u: User): int { requires(u.nick !== undefined); ensures(r => r >= 0); return u.nick!.length; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(s: string): boolean { ensures(r => r === (s !== "a")); return s.length > 0; }"#,
        r#"export function main(s: string): int { ensures(r => r > 0); return s.length; }"#,
        r#"export function main(s: string): int { ensures(r => r < 10); return s.length; }"#,
        r#"export function main(s: string, t: string): boolean { requires(s.length === t.length); ensures(r => r); return s === t; }"#,
        r#"export function main(s: string): boolean { requires(s.length === 1); ensures(r => r); return s === "a"; }"#,
        r#"export function main(u: User): int { ensures(r => true); return u.nick.length; }"#,
        r#"export function main(s: string): boolean { ensures(r => false); return s.length === 12; }"#,
        r#"export function main(): int { ensures(r => r === 2); return "é😀".length; }"#,
        r#"export function main(xs: string[]): int { ensures(r => true); return xs[0].length; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn other_fields_are_refused() {
    for code in [
        r#"export function main(s: string): string { ensures(r => true); return s.foo; }"#,
        r#"export function main(s: int): int { ensures(r => true); return s.length; }"#,
        r#"export function main(s: string): int { ensures(r => true); return s.size; }"#,
        r#"export function main(): int { ensures(r => r === 1); return "\ud83d".length; }"#,
        r#"export function main(): boolean { ensures(r => r); return "\ud83d" === "\ufffdd83d"; }"#,
        r#"export function main(s: string): int { ensures(r => r >= 0); return s!.length; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
