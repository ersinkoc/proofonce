//! Lists that get items with `push`.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, idiv } from \"./proofonce.ts\"; interface Item { id: int; price: int; on: boolean } interface Row { id: int; cost: int }\n";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn lists_are_filled() {
    for code in [
        r#"function f(xs: int[]): int[] { ensures(r => r.length <= xs.length && r.every(x => x > 0)); const out: int[] = []; for (const x of xs) { if (x > 0) out.push(x); } return out; }"#,
        r#"function f(items: Item[]): Row[] { requires(items.every(i => i.price >= 0 && i.price < 100)); ensures(r => r.every(x => x.cost > 0)); const rows: Row[] = []; for (const { id, price, on } of items) { if (!on) continue; const cost = price + 1; rows.push({ id, cost }); } return rows; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => r.length === xs.length); const out: int[] = []; xs.forEach((x, i) => { out.push(i); }); return out; }"#,
        r#"function f(a: int, b: int): int[] { ensures(r => r.length === 3 && r[0] === a && r[2] === 7); const out = [a]; out.push(b); out.push(7); return out; }"#,
        r#"function f(xs: int[], ys: int[]): int[] { ensures(r => r.length === xs.length + ys.length + 1); const out: int[] = []; for (const x of xs) out.push(x); out.push(0); for (const y of ys) { out.push(y); } return out; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => r.length === xs.length && r.every(x => x === 1 || x === 2)); const out: int[] = []; for (const x of xs) { if (x > 0) { out.push(1); } else { out.push(2); } } return out; }"#,
        r#"function f(xs: int[]): int { ensures(r => r === xs.filter(x => x > 3).length); const out: int[] = []; xs.forEach(x => { if (x <= 3) return; out.push(x); }); return out.length; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
    for code in [
        r#"function f(xs: int[]): int[] { ensures(r => r.length === xs.length); const out: int[] = []; for (const x of xs) { if (x > 0) out.push(x); } return out; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); const out: int[] = []; for (const x of xs) { const y = idiv(1, x); if (x > 5) out.push(x); } return out; }"#,
        r#"function f(xs: int[]): int { ensures(r => r === 1); const out: int[] = []; const n = out.length; out.push(1); return n; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

/// Another name for the list, or a caller, would see the new items as well.
#[test]
fn only_own_lists_are_filled() {
    for code in [
        r#"function f(xs: int[]): int { ensures(r => true); xs.push(1); return 1; }"#,
        r#"function f(a: int): int { ensures(r => r === 0); const out: int[] = []; const b = out; out.push(1); return b.length; }"#,
        r#"function f(a: int): int { ensures(r => r === 0); const out: int[] = []; if (a > 1) { out.push(1); } return out.length; }"#,
        r#"function id(xs: int[]): int[] { ensures(r => r.length === xs.length); return xs; } function f(xs: int[]): int { ensures(r => r === xs.length); const out = id(xs); out.push(1); return xs.length; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); const out: int[] = []; for (const x of xs) { out.push(out.length); } return out; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); const out: int[] = []; for (const x of xs) { if (x > 9) break; out.push(x); } return out; }"#,
        r#"function f(xs: int[]): int { ensures(r => r === 0); const out: int[] = []; const o = { rows: out }; out.push(1); return o.rows.length; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); let s = 0; const out: int[] = []; for (const x of xs) { s += 1; out.push(s); } return out; }"#,
        r#"function f(xs: int[]): int { ensures(r => true); const n = [1].push(2); return n; }"#,
        r#"function f(a: int): int { ensures(r => r === 2); const out = [a]; for (const x of out) { out.push(x); } return out.length; }"#,
        r#"function f(a: int): int { ensures(r => r === 1); let n = 0; for (let i = 0, out: int[] = []; i < 3; out.push(1)) { invariant(() => i === 0 || i === 1); decreases(() => 5 - n - i); n = out.length; i++; } return 1; }"#,
        r#"function f(a: int): int { ensures(r => r === 0); const out: int[] = []; if (a > 1) out.push(1); return out.length; }"#,
        r#"function f(a: int): int { ensures(r => r === 1); const out: int[] = []; if (a > 1) out.push(1); return out.length; }"#,
        r#"function f(a: int): int { ensures(r => r === 1); const out: int[] = []; switch (a) { case 1: out.push(1); break; default: break; } return out.length; }"#,
        r#"function f(a: int): int { requires(a > 0 && a < 5); ensures(r => r === 1); const out: int[] = []; let n = a; while (n > 0) { decreases(() => n); n -= 1; out.push(1); } return out.length; }"#,
        r#"function f(a: int): int { requires(a > 0 && a < 5); ensures(r => r === 1); const out: int[] = []; for (let i = 0; i < a; i++) out.push(1); return out.length; }"#,
        r#"function f(a: int): int { ensures(r => r === 2); const out = [a]; out.forEach(x => { out.push(x); }); return out.length; }"#,
        r#"function f(a: int): int { ensures(r => true); switch (a) { case 1: const out: int[] = []; break; case 2: out.push(1); break; default: break; } return 1; }"#,
        r#"function f(a: int): int { ensures(r => r === 1); const out: int[] = []; if (a > 1) { return 1; } else out.push(1); return out.length; }"#,
        r#"function f(xs: int[]): int { ensures(r => r === xs.length); const out: int[] = []; if (xs.length > 1) for (const x of xs) out.push(x); return out.length; }"#,
        r#"function f(a: int): int { ensures(r => r === 1); const out: int[] = []; out.push(out.push(3)); return out.length; }"#,
        r#"function f(xs: int[]): int { requires(xs.length === 1); ensures(r => r <= 1); let n = 0; for (let i = 0, out: int[] = []; i < 3; xs.forEach(x => { out.push(x); })) { invariant(() => i >= 0 && i <= 3 && n >= 0 && n <= 1); decreases(() => 3 - i); n = out.length; i++; } return n; }"#,
        r#"function f(xs: int[]): int { requires(xs.length === 1); ensures(r => r <= 1); let n = 0; for (let i = 0, out: int[] = []; i < 3; i++) { invariant(() => i >= 0 && i <= 3 && n >= 0 && n <= 1); decreases(() => 3 - i); n = out.length; xs.forEach(x => { out.push(x); }); } return n; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); const out: int[] = []; for (const out of xs) { out.push(1); } return out; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); const out: int[] = []; for (const x of xs) { const out = x; out.push(1); } return out; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); const out: int[] = []; for (const x of xs) { for (const y of xs) { out.push(y); } } return out; }"#,
        r#"function f(o: { xs: int[] }): int { ensures(r => true); const { xs } = o; xs.push(1); return 1; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); const out: int[] = []; out.push(...xs); return out; }"#,
        r#"(Array.prototype as any).push = () => 1; function f(xs: int[]): int[] { ensures(r => true); const out: int[] = []; out.push(1); return out; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}")).is_err(), "accepted: {code}");
    }
}
