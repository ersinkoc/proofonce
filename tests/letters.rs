//! Letters of texts, `trim` and other changes.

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
fn letters_of_texts_are_read() {
    for code in [
        r#"export function main(s: string): boolean { ensures(r => !r || s.length >= 0); return s.trim() === ""; }"#,
        r#"export function main(s: string): string { ensures(r => r.length <= s.length); return s.trim(); }"#,
        r#"export function main(s: string): string { ensures(r => r.trim() === r); return s.trim(); }"#,
        r#"export function main(s: string): string { requires(s.length > 0); ensures(r => r.length === 1); return s[0]; }"#,
        r#"export function main(s: string): string { ensures(r => r.length <= 1); if (s.length === 0) return ""; return s[s.length - 1]; }"#,
        r#"export function main(s: string): string { ensures(r => r.length <= 1); return s.charAt(0); }"#,
        r#"export function main(s: string): boolean { requires(s.length > 0); ensures(r => r === s.startsWith("/")); return s[0] === "/"; }"#,
        r#"export function main(s: string): string { ensures(r => r.length >= s.length && (r === "") === (s === "")); return s.toUpperCase(); }"#,
        r#"export function main(s: string): boolean { requires(s === "Yes"); ensures(r => r); return s.toLowerCase() === "yes" && "ab".toUpperCase() === "AB"; }"#,
        r#"export function main(a: string, b: string): boolean { ensures(r => r === (b.toLowerCase() === a.toLowerCase())); return a.toLowerCase() === b.toLowerCase(); }"#,
        r#"export function main(n: int): string { requires(n >= 0 && n < 16); ensures(r => r.length === 1); return "0123456789abcdef"[n]; }"#,
        r#"export function main(n: int): string { requires(n >= 0 && n < 3); ensures(r => r === "x" || r === "y" || r === "z"); return "xyz"[n]; }"#,
        r#"export function main(s: string): boolean { ensures(r => !r || s !== ""); return s.trim() !== ""; }"#,
        r#"export function main(s: string): int { ensures(r => r >= 0 && r <= s.length); let n = 0; for (let i = 0; i < s.length; i++) { invariant(() => n >= 0 && n <= i); if (s[i] === "a") n = n + 1; } return n; }"#,
        r#"export function main(s: string): string { requires(s.length > 0); ensures(r => s.includes(r)); return s[0]!; }"#,
        r#"export function main(s: string): string { ensures(r => !r.startsWith("-") || s.trim().startsWith("-")); return s.trim(); }"#,
        r#"export function main(o: { name: string }): string { requires(o.name !== ""); ensures(r => r.length >= 2); return o.name[0].toUpperCase() + "."; }"#,
        r#"export function main(xs: string[]): string[] { ensures(r => r.length === xs.length); return xs.map(x => x.trim().toLowerCase()); }"#,
        r#"export function main(k: "ab" | "cd"): string { ensures(r => r === "a" || r === "c"); return k[0]; }"#,
        r#"export function main(s: string): string { ensures(r => r.length <= 1); return s.charAt(0).charAt(0).charAt(0).charAt(0).charAt(0).charAt(0).charAt(0).charAt(0).charAt(0).charAt(0).charAt(0).charAt(0); }"#,
        r#"export function main(s: string, i: int): string { ensures(r => (r === "") === (i < 0 || i >= s.length)); return s.charAt(i); }"#,
        r#"export function main(n: int): string { requires(n >= 0 && n < 100); ensures(r => r.length === 2); return String(n).padStart(2, "0"); }"#,
        r#"export function main(h: int, m: int): string { requires(h >= 0 && h < 24 && m >= 0 && m < 60); ensures(r => r.length === 5 && r.includes(":")); return `${h}`.padStart(2, "0") + ":" + `${m}`.padStart(2, "0"); }"#,
        r#"export function main(s: string, n: int): string { requires(n < 1000); ensures(r => r.length >= s.length && r.startsWith(s) && (n <= s.length || r.length === n)); return s.padEnd(n); }"#,
        r#"export function main(k: "a" | "bc"): string { ensures(r => r === "--a" || r === "-bc"); return k.padStart(3, "-"); }"#,
        r#"export function main(n: int): boolean { requires(n > 999 && n < 10000); ensures(r => r); return `${n}`.length === 4; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(s: string): string { ensures(r => true); return s[0]; }"#,
        r#"export function main(s: string, i: int): string { requires(i < s.length); ensures(r => true); return s[i]; }"#,
        r#"export function main(s: string): string { ensures(r => r.length === s.length); return s.trim(); }"#,
        r#"export function main(s: string): string { ensures(r => r === s); return s.toUpperCase(); }"#,
        r#"export function main(s: string): string { ensures(r => r.length === s.length); return s.toUpperCase(); }"#,
        r#"export function main(s: string): string { ensures(r => r !== ""); return s.charAt(0); }"#,
        r#"export function main(a: string, b: string): string { ensures(r => r === a.trim() + b.trim()); return (a + b).trim(); }"#,
        r#"export function main(s: string): boolean { requires(s.length > 1); ensures(r => !r); return s[0] === s[1]; }"#,
        r#"export function main(xs: string[], i: int): string { requires(i < 0); ensures(r => r === ""); return xs[0].charAt(i); }"#,
        r#"export function main(s: string, n: int): boolean { ensures(r => r); return "ab".charAt(-1) === "" && s.charAt(idiv(4, n)) === s.charAt(idiv(4, n)); }"#,
        r#"export function main(n: int): string { requires(n >= 0 && n <= 100); ensures(r => r.length === 2); return String(n).padStart(2, "0"); }"#,
        r#"export function main(s: string): string { ensures(r => r !== s); return s.padStart(3, "ab"); }"#,
        r#"export function main(n: int): string { requires(n > -10 && n < 10); ensures(r => r.length === 1); return `${n}`; }"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for code in [
        r#"export function main(s: string): string { ensures(r => true); return s.trim(1 as any); }"#,
        r#"export function main(s: string): string { ensures(r => true); return s.trim(); } String.prototype.trim = () => "";"#,
        r#"export function main(s: string, t: string): string { ensures(r => true); return s.padStart(3, t); }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
