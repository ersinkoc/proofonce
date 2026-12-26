//! Texts that are put together.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, verify};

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
fn joined_texts_are_proved() {
    for code in [
        r#"export function main(n: int): string { ensures(r => r === `item-${n}`); return `item-${n}`; }"#,
        r#"export function main(a: string, b: string): string { ensures(r => r.length === a.length + b.length); return a + b; }"#,
        r#"export function main(a: string, b: string): string { ensures(r => r.length === a.length + b.length + 1); return `${a} ${b}`; }"#,
        r#"export function main(): string { ensures(r => r === "abc"); return "a" + "b" + "c"; }"#,
        r#"export function main(n: int): boolean { ensures(r => r === (n === 5)); return `${n}` === "5"; }"#,
        r#"export function main(n: int): string { ensures(r => r !== "" && r !== "05" && r !== "x"); return `${n}`; }"#,
        r#"export function main(s: string): string { ensures(r => r === s); return s + ""; }"#,
        r#"export function main(a: int, b: int): boolean { ensures(r => r === (a === b)); return `k${a}` === `k${b}`; }"#,
        r#"export function main(s: string): boolean { ensures(r => r === (s === "cd")); return "ab" + s === "abcd"; }"#,
        r#"export function main(s: string): string { ensures(r => r !== "xyz"); return "ab" + s; }"#,
        r#"export function main(on: boolean): string { ensures(r => r === "is on" || r === "is off"); return on ? "is " + "on" : `is ${"off"}`; }"#,
        r#"export function main(u: User): string { ensures(r => r.length > u.name.length); return u.name + ", " + u.age; }"#,
        r#"export function main(n: int): string { requires(n > 0); ensures(r => r === (n === 1 ? "1 item" : `${n} items`)); return n === 1 ? "1 item" : `${n} items`; }"#,
        r#"export function main(xs: string[]): string { ensures(r => r.length >= 2); let out = "ab"; for (const x of xs) { invariant(() => out.length >= 2); out += x; } return out; }"#,
        r#"export function main(xs: string[]): string[] { ensures(r => r.length === xs.length); ensures((r: string[]) => r.every(x => x !== "")); return xs.map(x => "- " + x); }"#,
        r#"export function main(a: int): string { requires(a < 100); ensures(r => r === "" + (a + 1)); return a + 1 + ""; }"#,
        r#"export function main(s: "a" | "b"): string { ensures(r => r.length === 2); return s + "!"; }"#,
        r#"export function main(): string { ensures(r => r === "a`$\n{}"); return `a\`$\n{}`; }"#,
        r#"export function main(on: boolean): string { ensures(r => r === "true" || r === "false"); return `${on}`; }"#,
        r#"export function main(h: int, m: int): string { requires(h >= 0 && h < 24 && m >= 0 && m < 60); ensures(r => r.length >= 3); return `${h}:${m < 10 ? "0" + m : m}`; }"#,
        r#"export function main(m: int): string { ensures(r => r === (m < 0 ? "none!" : `${m}!`)); return (m < 0 ? "none" : m) + "!"; }"#,
        r#"export function main(): string { ensures(r => r === "user-7" && r.length === 6); return KEY + 7; } const PRE = `us${"er"}`; const KEY = PRE + "-""#,
        r#"export function main(k: "a" | "b"): int { ensures(r => r === (k === "a" ? 5 : 3)); return NAMES[k].length; } const NAMES = { a: "first", b: "two" }"#,
        r#"export function main(): int { ensures(r => r === 5); return NAMES.a.length; } const NAMES = { a: "first", b: `t${2}o` }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(s: string): string { ensures(r => r !== s); return s + ""; }"#,
        r#"export function main(a: string, b: string): string { ensures(r => r !== a); return a + b; }"#,
        r#"export function main(a: string, b: string): string { ensures(r => r === b + a); return a + b; }"#,
        r#"export function main(s: string): boolean { ensures(r => !r); return "a" + s === "ab"; }"#,
        r#"export function main(a: string, b: string): boolean { ensures(r => !r); return a + b === "ab"; }"#,
        r#"export function main(n: int): string { ensures(r => r.length < 3); return `${n}`; }"#,
        r#"export function main(n: int): string { ensures(r => r !== "7"); return `${n}`; }"#,
        r#"export function main(a: string, b: string): boolean { ensures(r => false); return a + b === b + a; }"#,
        r#"export function main(n: int): string { ensures(r => true); return `${n + 1}`; }"#,
        r#"export function main(u: User): string { ensures(r => true); return `${u.nick}`; }"#,
        r#"export function main(a: int, b: int): boolean { ensures(r => r === (a === b)); return `${a}${b}` === `${b}${a}`; }"#,
        r#"export function main(a: int, b: int): string { ensures(r => r === `${a + b}`); return `${a}${b}`; }"#,
        r#"export function main(m: int): string { ensures(r => r.length === 2); return `${m < 10 ? "0" + m : m}`; }"#,
        r#"export function main(a: string, b: string, c: string): boolean { ensures(r => r); return (a + b) + c === a + (b + c); }"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_parts_are_refused() {
    for code in [
        r#"export function main(xs: int[]): string { ensures(r => true); return `${xs}`; }"#,
        r#"export function main(u: User): string { ensures(r => true); return `${u}`; }"#,
        r#"export function main(a: int): string { ensures(r => true); return a - "1"; }"#,
        r#"export function main(a: int): int { ensures(r => true); return a + "1"; }"#,
        r#"export function main(): string { ensures(r => true); return `\ud83d`; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
