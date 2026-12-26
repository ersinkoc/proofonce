//! Unions of object types that a field such as `kind` tells apart.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = r#"import { type int, requires, ensures, invariant, decreases, idiv, assert } from "./proofonce.ts";
interface Item { id: int; price: int; qty: int }
type Shape = { kind: "circle"; r: int } | { kind: "box"; w: int; h: int } | { kind: "dot" };
type Res = { ok: true; value: int } | { ok: false; error: string };
interface Add { type: "add"; item: Item; at: int }
interface Del { type: "del"; id: int; at: int }
type Act = Add | Del;
type Two = { kind: "a"; x: int } | { kind: "b" }
"#;
const MORE: &str = r#"
function mkr(a: int): Res { ensures(r => r.ok === (a > 0) && (!r.ok || r.value === a)); if (a > 0) return { ok: true, value: a }; return { ok: false, error: "n" }; }
function optx(o: { x?: int }): int { ensures(r => r === (o.x ?? 0)); return o.x ?? 0; }
function optxs(os: { x?: int }[]): int { ensures(r => r <= os.length); return os.filter(o => o.x !== undefined).length; }
function circ(c: { kind: "circle"; r: int }): int { ensures(r => r === c.r); return c.r; }
function kindof(o: { kind: "a" | "b"; x?: int }): int { ensures(r => r > 0); return o.kind === "a" ? 1 : 2; }
function val(r: Res): int { ensures(x => x >= 0); return r.ok && r.value > 0 ? r.value : 0; }
function fst(p: [int, int]): int { ensures(r => r === p[0]); return p[0]; }
function inc(x: int): int { requires(x < 5); ensures(r => true); return x; }
"#;

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}{MORE}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn unions_are_proved() {
    for code in [
        r#"export function main(s: { kind: "a"; x: int } | { kind: "b"; y: int }): int { ensures(r => s.kind === "a" ? r === s.x : r === s.y); return s.kind === "a" ? s.x : s.y; }"#,
        r#"export function main(s: Shape): int { requires(s.kind !== "circle" || (s.r >= 0 && s.r < 99)); requires(s.kind !== "box" || (s.w >= 0 && s.w < 99 && s.h >= 0 && s.h < 99)); ensures(r => r >= 0); switch (s.kind) { case "circle": return s.r * s.r * 3; case "box": return s.w * s.h; case "dot": return 0; } }"#,
        r#"export function main(r: Res): int { ensures(x => x === (r.ok ? r.value : 0)); if (!r.ok) return 0; return r.value; }"#,
        r#"export function main(a: int): Res { ensures(r => r.ok === (a > 0)); ensures(r => !r.ok || r.value === a); if (a > 0) return { ok: true, value: a }; return { ok: false, error: "neg" }; }"#,
        r#"export function main(x: Act): int { ensures(r => r === (x.type === "add" ? x.item.id : x.id)); if (x.type === "add") { return x.item.id; } return x.id; }"#,
        r#"export function main(x: Act): int { ensures(r => r === x.at); return x.at; }"#,
        r#"export function main(xs: Shape[]): int { ensures(r => r <= xs.length); return xs.filter(s => s.kind === "circle" && s.r > 3).length; }"#,
        r#"export function main(xs: Res[]): int { requires(xs.length < 9 && xs.every(x => !x.ok || (x.value >= 0 && x.value < 99))); ensures(r => r >= 0); let t = 0; for (const x of xs) { if (x.ok) t += x.value; } return t; }"#,
        r#"export function main(a: int): int { ensures(r => r === (a > 0 ? a : -1)); const r = mkr(a); return r.ok ? r.value : -1; }"#,
        r#"export function main(s: Shape | undefined): int { ensures(r => true); if (!s) return 0; if (s.kind === "box") return s.w; return 1; }"#,
        r#"export function main(xs: int[]): Res[] { ensures(r => r.length === xs.length); return xs.map((x): Res => x > 0 ? { ok: true, value: x } : { ok: false, error: "no" }); }"#,
        r#"export function main(a: int): int { ensures(r => r === a); let s: Shape = { kind: "dot" }; s = { kind: "circle", r: a }; if (s.kind === "circle") return s.r; return a; }"#,
        r#"export function main(r: Res): Res { ensures(x => x.ok === r.ok); return r; }"#,
        r#"export function main(x: Act): int { ensures(r => true); const y = x; if (y.type === "del") return y.id; const { price } = y.item; return price; }"#,
        r#"export function main(s: Shape): int { ensures(r => r >= 0); const area = (s: Shape): int => { if (s.kind === "circle") return s.r > 0 ? s.r : 0; return 1; }; return area(s); }"#,
        r#"export function main(r: Res): int { ensures(x => x >= 0); return val(r); }"#,
        r#"export function main(xs: Shape[]): Shape[] { ensures(r => r.length <= xs.length); return xs.filter(s => s.kind !== "dot"); }"#,
        r#"export function main(xs: int[]): Res[] { ensures(r => r.length === xs.length); const out: Res[] = []; for (const x of xs) { if (x > 0) { out.push({ ok: true, value: x }); } else { out.push({ ok: false, error: "no" }); } } return out; }"#,
        r#"export function main(xs: Res[]): int[] { ensures(r => r.length <= xs.length); return xs.filter(x => x.ok).map(x => x.ok ? x.value : 0); }"#,
        r#"export function main(xs: int[]): Res[] { ensures(r => r.length === xs.length); ensures((r: Res[]) => r.length === 0 || !r[0].ok || r[0].value === xs[0]); const rs: Res[] = xs.map(x => { if (x > 0) return { ok: true, value: x }; return { ok: false, error: "no" }; }); return rs; }"#,
        r#"export function main(xs: Shape[], s: Shape): Shape[] { ensures(r => r.length === xs.length + 1); return [...xs, s]; }"#,
        r#"export function main(m: Record<"a" | "b", Res>, k: "a" | "b"): int { ensures(r => true); const x = m[k]; return x.ok ? x.value : 0; }"#,
        r#"export function main(p: [Res, int]): int { ensures(r => true); return p[0].ok ? p[0].value : p[1]; }"#,
        r#"export function main(xs: Res[]): int { ensures(r => true); const f = xs.find(x => x.ok); if (f && f.ok) return f.value; return 0; }"#,
        r#"export function main(x: Act): int { ensures(r => true); if (x.type === "del") return 0; const i = x.item; return i.qty; }"#,
        r#"export function main(s: Shape): { size: int } { ensures(r => true); if (s.kind === "circle") return { size: s.r }; return { size: 0 }; }"#,
        r#"export function main(s: Shape): int { ensures(r => r >= 0); if (s.kind === "circle" && s.r) return s.r > 0 ? s.r : 0; return 0; }"#,
        r#"export function main(v: Two | { kind: "c" }): int { ensures(r => true); return v.kind === "a" ? v.x : 0; }"#,
        r#"export function main(c: boolean, s: Two): int { ensures(r => true); const t = c ? s : s; return t.kind === "a" ? t.x : 0; }"#,
        r#"export function main(s: Two): int { ensures(r => true); return kindof(s); }"#,
        r#"export function main(s: Shape): int { ensures(r => true); if (s.kind === "circle") return circ(s); return 0; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

/// A field that another type of the union has is not there.
#[test]
fn fields_of_the_others_are_missing() {
    for code in [
        r#"export function main(s: Shape): int { ensures(r => true); return s.kind === "box" ? s.r : 0; }"#,
        r#"export function main(s: Shape): int { ensures(r => true); return s.kind !== "dot" ? s.r : 0; }"#,
        r#"export function main(r: Res): int { ensures(x => x === r.value); if (!r.ok) return 0; return r.value; }"#,
        r#"export function main(s: Shape): int { ensures(r => r > 0); return s.kind === "circle" ? s.r : 1; }"#,
        r#"export function main(x: Act): int { ensures(r => r === x.at); return x.type === "add" ? x.item.id : x.id; }"#,
        r#"export function main(xs: Shape[]): int { ensures(r => true); return xs.filter(s => s.r > 3).length; }"#,
        r#"export function main(a: int): Res { ensures(r => r.ok); if (a > 0) return { ok: true, value: a }; return { ok: false, error: "neg" }; }"#,
        r#"export function main(xs: Res[]): int { ensures(r => r === xs.length); return xs.filter(x => x.ok).length; }"#,
        r#"export function main(xs: int[]): Res[] { ensures((r: Res[]) => r.every(x => x.ok)); return xs.map((x): Res => x > 0 ? { ok: true, value: x } : { ok: false, error: "no" }); }"#,
        r#"export function main(x: Act): int { ensures(r => true); const i = x.item; if (x.type === "del") return 0; return i.qty; }"#,
        r#"export function main(s: Shape): int { ensures(r => true); const r = s.r; return s.kind === "circle" ? r : 0; }"#,
        r#"export function main(v: Two | { kind: "c" }): int { ensures(r => true); return v.kind === "b" ? v.x : 0; }"#,
        r#"export function main(v: Two | { kind: "c"; x: int }): int { ensures(r => true); return v.kind !== "a" ? v.x : 0; }"#,
        r#"export function main(s: Shape): int { ensures(r => true); return circ(s); }"#,
        r#"export function main(s: Shape): int { ensures(r => true); if (s.kind === "box") return circ(s); return 0; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn other_unions_are_refused() {
    for code in [
        r#"export function main(s: { a: int } | { b: int }): int { ensures(r => true); return 1; }"#,
        r#"export function main(a: int): Res { ensures(r => true); return { ok: true, error: "x" }; }"#,
        r#"export function main(a: int): Res { ensures(r => true); return { ok: a > 0, value: a }; }"#,
        r#"export function main(s: { kind: "a"; x: int } | { kind: "b"; x: string }): int { ensures(r => true); return s.kind === "a" ? s.x : 0; }"#,
        r#"export function main(s: { kind: "a"; x: int } | { kind: "a"; y: int }): int { ensures(r => true); return 1; }"#,
        r#"export function main(s: { kind: "a"; xs: int[] } | { kind: "b" }): int { ensures(r => true); return s.kind === "a" ? s.xs.length : 0; }"#,
        r#"export function main(s: { kind: "a"; x?: int } | { kind: "b" }): int { ensures(r => true); return s.kind === "a" ? (s.x ?? 0) : 0; }"#,
        r#"export function main(s: Partial<Res>): int { ensures(r => true); return 1; }"#,
        r#"export function main(s: Shape): int { ensures(r => true); return s.z; }"#,
        r#"export function main(s: { kind: string; x: int } | { kind: "b" }): int { ensures(r => true); return 1; }"#,
        r#"export function main(s: Two): int { ensures(r => s.kind === "a" || r === 0); const o: { kind: "a" | "b"; x?: int } = s; return o.x ?? 0; }"#,
        r#"export function main(s: Two): int { ensures(r => s.kind === "a" || r === 0); return optx(s); }"#,
        r#"export function main(s: Two): int { ensures(r => s.kind === "a" || r === 0); const y = s; return optx(y); }"#,
        r#"export function main(s: Two): int { ensures(r => s.kind === "a" || r === 0); const g = (o: { x?: int }) => o.x ?? 0; return g(s); }"#,
        r#"export function main(xs: Two[]): int { ensures(r => r === 0); return optxs(xs); }"#,
        r#"export function main(s: Two): int { ensures(r => true); return s.x ?? 0; }"#,
        r#"export function main(s: Two): { x?: int } { ensures(r => true); return { ...s }; }"#,
        r#"export function main(c: boolean, s: Two): int { ensures(r => true); const t: { kind: "a" | "b"; x?: int } = c ? s : { kind: "b" }; return t.x ?? 0; }"#,
        r#"export function main(s: Act): int { ensures(r => s.type === "add" || r === 0); return s.item?.id ?? 0; }"#,
        r#"export function main(xs: Act[]): int { ensures(r => r === 0); const ys: { type: "add" | "del"; item?: Item }[] = xs; for (const y of ys) { if (y.item?.id === 7) return 1; } return 0; }"#,
        r#"export function main(s: Act): Act { ensures(r => r.type === "add" || r.item?.id === undefined); return s; }"#,
        r#"export function main(s: Act): int { ensures(r => true); const f = (t: Act): { type: "add" | "del"; item?: Item } => t; return f(s).item?.id ?? 0; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}{MORE}")).is_err(), "accepted: {code}");
    }
}
