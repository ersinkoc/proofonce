//! What is in a text: `startsWith`, `endsWith` and `includes`.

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
fn parts_of_texts_are_found() {
    for code in [
        r#"export function main(s: string): boolean { ensures(r => !r || s.length >= 4); return s.startsWith("http"); }"#,
        r#"export function main(s: string): boolean { ensures(r => !r || s !== ""); return s.includes("@"); }"#,
        r#"export function main(host: string): string { ensures(r => r.startsWith("http")); return "https://" + host; }"#,
        r#"export function main(s: string): string { ensures(r => r.startsWith("/")); if (s.startsWith("/")) return s; return "/" + s; }"#,
        r#"export function main(s: string): string { ensures(r => r.endsWith("/")); return s.endsWith("/") ? s : s + "/"; }"#,
        r#"export function main(s: string): boolean { requires(s.startsWith("https://")); ensures(r => r); return s.startsWith("http") && s.includes("s:"); }"#,
        r#"export function main(s: string): boolean { requires(s.startsWith("ftp:")); ensures(r => !r); return s.startsWith("http"); }"#,
        r#"export function main(a: string, b: string): boolean { ensures(r => r); return (a + b).startsWith(a) && (a + b).endsWith(b) && (a + b).includes(b); }"#,
        r#"export function main(a: string, b: string): boolean { requires(!a.includes("@") && !b.includes("@")); ensures(r => !r); return (a + b).includes("@"); }"#,
        r#"export function main(k: "gold" | "silver"): boolean { ensures(r => r === (k === "gold")); return k.startsWith("go"); }"#,
        r#"export function main(s: string): boolean { ensures(r => r); return s.startsWith("") && s.includes(s); }"#,
        r#"export function main(a: string, b: string): boolean { requires(a.startsWith(b) && b.startsWith(a)); ensures(r => r); return a === b || a.length !== b.length; }"#,
        r#"export function main(c: string): boolean { ensures(r => !r || c.length <= 5); return "aeiou".includes(c); }"#,
        r#"export function main(s: string): int { ensures(r => (r === 1) === s.endsWith(".ts")); if (s.endsWith(".ts")) return 1; return 0; }"#,
        r#"export function main(xs: string[]): string[] { ensures(r => r.every(x => x.startsWith("a"))); return xs.filter(x => x.startsWith("a")); }"#,
        r#"export function main(n: int): boolean { ensures(r => r); return `id-${n}`.startsWith("id") && "abc".includes("b"); }"#,
        r#"export function main(s: string): boolean { requires(s === "hello"); ensures(r => r); return s.startsWith("he") && s.endsWith("lo") && !s.includes("x"); }"#,
        r#"export function main(name: string): int { ensures(r => r === (name.endsWith(".ts") ? 1 : 2)); return name.endsWith(".ts") ? 1 : 2; }"#,
        r#"export function main(xs: string[]): boolean { ensures(r => !r || xs.length > 0); return xs.some(x => x.includes("a")); }"#,
        r#"export function main(a: string): boolean { ensures(r => r); const id = "id-" + a + "-x"; return id.startsWith("id") && id.endsWith("-x") && id.includes(a) && !id.startsWith("x"); }"#,
        r#"export function main(o: { name: string }): boolean { requires(o.name.includes("@")); ensures(r => r); return o.name !== "" && o.name.length > 0 && o.name !== "abc"; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn other_claims_are_not_proved() {
    for code in [
        r#"export function main(s: string): boolean { ensures(r => !r || s.length > 4); return s.startsWith("http"); }"#,
        r#"export function main(s: string): boolean { ensures(r => r === s.startsWith("a")); return s.includes("a"); }"#,
        r#"export function main(a: string, b: string): boolean { requires(!a.includes("ab") && !b.includes("ab")); ensures(r => !r); return (a + b).includes("ab"); }"#,
        r#"export function main(s: string): string { ensures(r => !r.startsWith("//")); return "/" + s; }"#,
        r#"export function main(s: string): boolean { ensures(r => !r); return s.startsWith("ab") && s.endsWith("ba"); }"#,
        r#"export function main(c: string): boolean { ensures(r => !r || c.length === 1); return "aeiou".includes(c); }"#,
        r#"export function main(a: string, b: string): boolean { ensures(r => !r); return ("x" + a).startsWith("x" + b); }"#,
        r#"export function main(a: string): int { ensures(r => r < 5); if (a.length < 1000) { const b = a + a; const c = b + b; const d = c + c; return (d + "!").startsWith(d) ? 1 : 2; } return a.length === 268435456 && !a.includes("!") ? 5 : 4; }"#,
    ] {
        let r = report(code);
        assert!(!r.problems.is_empty() && r.feasible == Some(true), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for code in [
        r#"export function main(s: string): boolean { ensures(r => true); return s.startsWith("a", 1); }"#,
        r#"export function main(s: string): boolean { ensures(r => true); return s.includes(5 as any); }"#,
        r#"export function main(s: string): boolean { ensures(r => true); return s.startsWith("a"); } String.prototype.startsWith = () => true;"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
