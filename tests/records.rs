//! `Record`, `Partial` and the like, and what a key finds.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = r#"import { type int, requires, ensures } from "./proofonce.ts"; interface Item { id: int; price: int; qty: int }
interface Opt { a?: int; b: int; c: string }
type T = int | undefined;
type Plan = "free" | "pro";
const PLANS = Object.freeze({ free: Object.freeze({ price: 0, name: "f", max: Object.freeze({ seats: 1 }) }), pro: Object.freeze({ price: 9, name: "p", max: Object.freeze({ seats: 5 }), extra: 1 }) });
const USED = { free: { price: 0 }, pro: { price: 9 } }; export const show = () => console.log(USED);
"#;

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn what_a_key_finds_is_known() {
    for code in [
        r#"export function main(m: Record<"a" | "b", int>, k: "a" | "b"): int { requires(m.a >= 0 && m.b >= 0); ensures(r => r >= 0); return m[k]; }"#,
        r#"export function main(m: Record<Plan, int>): int { ensures(r => r === m.free); return m["free"]; }"#,
        r#"export function main(m: Record<Plan, { price: int }>, k: Plan): int { requires(m.free.price === 0 && m.pro.price > 0); ensures(r => (r > 0) === (k === "pro")); return m[k].price; }"#,
        r#"export function main(a: int): Record<Plan, int> { ensures(r => r.pro === a && r.free === 0); return { free: 0, pro: a }; }"#,
        r#"export function main(o: Partial<Item>): int { ensures(r => r === (o.price ?? 0)); return o.price ?? 0; }"#,
        r#"export function main(o: Required<Opt>): int { ensures(r => r === o.a); return o.a; }"#,
        r#"export function main(o: Pick<Item, "id" | "qty">): int { ensures(r => r === o.qty); return o.qty; }"#,
        r#"export function main(o: Omit<Item, "id">): int { ensures(r => r === o.price); return o.price; }"#,
        r#"export function main(o: Item, u: Partial<Item>): Item { ensures(r => r.id === (u.id ?? o.id)); return { id: u.id ?? o.id, price: u.price ?? o.price, qty: u.qty ?? o.qty }; }"#,
        r#"export function main(m: Readonly<Record<Plan, boolean>>): boolean { ensures(r => r === (m.free && m.pro)); return m.free && m.pro; }"#,
        r#"export function main(m: Partial<Record<Plan, int>>): int { ensures(r => r === (m.pro ?? 5)); return m.pro ?? 5; }"#,
        r#"export function main(xs: Pick<Item, "price">[]): int { ensures(r => r <= xs.length); return xs.filter(x => x.price > 3).length; }"#,
        r#"export function main(m: Partial<Record<Plan, int>>, k: Plan): int { ensures(r => r === (k === "free" ? (m.free ?? 1) : (m.pro ?? 1))); return m[k] ?? 1; }"#,
        r#"export function main(k: Plan): int { ensures(r => r === (k === "pro" ? 14 : 1)); const p = PLANS[k]; return p.price + p.max.seats; }"#,
        r#"export function main(k: Plan): int { ensures(r => (r === 9) === (k === "pro")); const { price } = PLANS[k]; return price; }"#,
        r#"export function main(m: Record<Plan, Item>, k: Plan): Item { ensures(r => r.id === m.free.id || r.id === m.pro.id); return m[k]; }"#,
        r#"export function main(m: Record<Plan, Opt>, k: Plan): int { ensures(r => r === (k === "free" ? (m.free.a ?? 0) : (m.pro.a ?? 0))); return m[k].a ?? 0; }"#,
        r#"export function main(m: Partial<Record<Plan, Item>>, k: Plan): int { ensures(r => r === 0 || m[k] !== undefined); const i = m[k]; if (!i) return 0; return i.price; }"#,
        r#"export function main(xs: { plan: Plan }[]): int { requires(xs.length < 9); ensures(r => r >= 0); return xs.reduce((s, x) => s + PLANS[x.plan].price, 0); }"#,
        r#"export function main(o: Required<{ a: int | undefined; b?: int }>): int { ensures(r => r === (o.a ?? 0) + 0 * o.b); requires(o.b === 1); return o.a ?? 0; }"#,
        r#"export function main(m: Partial<Record<Plan, int>>): int { ensures(r => r === (m.free ?? 1)); return m["free"] ?? 1; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn keys_are_told_apart() {
    for code in [
        r#"export function main(m: Record<Plan, int>, k: Plan): int { ensures(r => r === m.free); return m[k]; }"#,
        r#"export function main(o: Partial<Item>): int { ensures(r => r > 0); return o.price ?? 0; }"#,
        r#"export function main(o: Partial<Item>): int { ensures(r => true); return o.price!; }"#,
        r#"export function main(k: Plan): int { ensures(r => r === 9); const p = PLANS[k]; return p.price; }"#,
        r#"export function main(m: Record<Plan, Item>, k: Plan): int { ensures(r => r === m.free.price); const { price } = m[k]; return price; }"#,
        r#"export function main(m: Partial<Record<Plan, int>>, k: Plan): int { ensures(r => true); return m[k]!; }"#,
        r#"export function main(m: Record<Plan, Opt>, k: Plan): int { ensures(r => r === (m.free.a ?? 0)); return m[k].a ?? 0; }"#,
        r#"export function main(o: Required<{ a: int | undefined }>): int { ensures(r => true); return o.a!; }"#,
        r#"export function main(o: Required<{ a: int | undefined }>): int { ensures(r => true); return o.a + 1 > 0 && o.a === undefined ? o.a : 1; }"#,
        r#"export function main(m: Partial<Record<Plan, [int, int]>>): int { ensures(r => r === 2); return m.pro!.length; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn other_uses_are_refused() {
    for code in [
        r#"export function main(m: Record<string, int>, k: string): int { ensures(r => true); return m[k] ?? 0; }"#,
        r#"export function main(o: Omit<Item, "id">): int { ensures(r => true); return o.id; }"#,
        r#"export function main(o: Pick<Item, "id">): int { ensures(r => true); return o.qty; }"#,
        r#"export function main(m: Record<Plan, number>): int { ensures(r => true); return m.free; }"#,
        r#"export function main(m: Record<"toString" | "b", int>): int { ensures(r => true); return m.toString; }"#,
        r#"export function main(m: Record<"a-b" | "b", int>): int { ensures(r => true); return m["a-b"]; }"#,
        r#"export function main(a: int): Record<Plan, int> { ensures(r => true); return { free: a }; }"#,
        r#"export function main(o: Partial<{ xs: int[] }>): int { ensures(r => true); return o.xs!.length; }"#,
        r#"export function main(k: Plan): int { ensures(r => true); const p = PLANS[k]; return p.extra; }"#,
        r#"export function main(k: string): int { ensures(r => true); const p = PLANS[k]; return p.price; }"#,
        r#"export function main(k: Plan): int { ensures(r => true); const p = USED[k]; return p.price; }"#,
        r#"export function main(k: "free" | "none"): int { ensures(r => true); const p = PLANS[k]; return p.price; }"#,
        r#"export function main(o: Required<{ a?: int | undefined }>): int { ensures(r => true); return o.a; }"#,
        r#"export function main(o: Required<Partial<Item>>): int { ensures(r => true); return o.id; }"#,
        r#"export function main(o: Required<{ a0?: T; a1?: T; a2?: T; a3?: T; a4?: T; a5?: T; a6?: T; a7?: T; a8?: T; a9?: T; a10?: T; a11?: T; a12?: T; a13?: T; a14?: T; a15?: T; a16?: T; a17?: T; a18?: T; a19?: T; a20?: T; a21?: T; a22?: T; a23?: T; a24?: T; a25?: T; a26?: T; a27?: T; a28?: T; a29?: T; a30?: T; a31?: T; a32?: T; a33?: T; a34?: T; a35?: T; a36?: T; a37?: T; a38?: T; a39?: T; a40?: T; a41?: T; a42?: T; a43?: T; a44?: T; a45?: T; a46?: T; a47?: T; a48?: T; a49?: T; a50?: T; a51?: T; a52?: T; a53?: T; a54?: T; a55?: T; a56?: T; a57?: T; a58?: T; a59?: T }>): int { ensures(r => true); return o.a59; }"#,
        r#"export function main(m: Record<"0" | "1", int>): int { ensures(r => true); return m["1"]; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}")).is_err(), "accepted: {code}");
    }
}
