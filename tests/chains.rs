//! `filter(...)` before other methods, `forEach`, `at`, and loops without braces.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant } from \"./proofonce.ts\"; interface Item { id: int; price: int; on: boolean }\n";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn everyday_forms_are_proved() {
    for code in [
        r#"function f(items: Item[]): int { requires(items.length <= 100 && items.every(i => i.price >= 0 && i.price < 100000)); ensures(r => r >= 0); return items.filter(i => i.on).reduce((s, i) => s + i.price, 0); }"#,
        r#"function f(items: Item[]): int { requires(items.length <= 100 && items.every(i => i.price >= 0 && i.price < 100000)); ensures(r => r === items.filter(i => i.on).reduce((s, i) => s + i.price, 0)); let s = 0; for (const i of items) if (i.on) s += i.price; return s; }"#,
        r#"function f(items: Item[]): boolean { ensures(r => r === items.every(i => !i.on || i.price > 0)); return items.filter(i => i.on).every(i => i.price > 0); }"#,
        r#"function f(items: Item[]): boolean { ensures(r => r === items.some(i => i.on && i.price > 0)); return items.filter(({ on }) => on).some(i => i.price > 0); }"#,
        r#"function f(items: Item[]): int { ensures(r => r === items.filter(i => i.on && i.price > 0).length); return items.filter(i => i.on).filter(i => i.price > 0).length; }"#,
        r#"function f(items: Item[]): Item | undefined { ensures(r => r === undefined || r.on && r.price > 5); return items.filter(i => i.on).find(i => i.price > 5); }"#,
        r#"function f(items: Item[]): int { requires(items.length < 5 && items.every(i => i.price > -9 && i.price < 9)); ensures(r => r > -999); return items.filter(i => i.on).reduce((s, i) => s + i.price, 5); }"#,
        r#"function f(items: Item[]): int { requires(items.length < 5 && items.every(i => i.price >= 0 && i.price < 9)); ensures(r => r >= 5 && r < 50); return items.filter(i => i.on).reduce((s, i) => s + i.price, 5); }"#,
        r#"function f(items: Item[]): int { ensures(r => r === items.filter(i => i.on).length); let n = 0; items.forEach(i => { if (i.on) n++; }); return n; }"#,
        r#"function f(items: Item[]): int { ensures(r => r === items.filter(i => i.on).length); let n = 0; items.forEach(i => { if (!i.on) return; n += 1; }); return n; }"#,
        r#"function f(xs: int[]): int { ensures(r => r === 0 || r < xs.length); let at = 0; xs.forEach((x, i) => { if (x > 3) at = i; }); return at; }"#,
        r#"function f(items: Item[]): int { requires(items.length <= 100 && items.every(i => i.price >= 0 && i.price < 100000)); ensures(r => r === items.reduce((s, i) => s + i.price, 0)); let n = 0; items.forEach(({ price }) => n += price); return n; }"#,
        r#"function f(items: Item[]): int { ensures(r => true); let n = 0; items.forEach(i => { switch (i.id) { case 1: n = 1; break; default: n = 2; } }); return n; }"#,
        r#"function f(xs: int[]): int { ensures(r => r === -1 || r >= 0 && r < xs.length && xs[r] > 3); let at = -1; for (let i = 0; i < xs.length; i++) { if (xs[i] > 3) at = i; } return at; }"#,
        r#"function f(xs: int[]): int | undefined { ensures(r => r === (xs.length === 0 ? undefined : xs[xs.length - 1])); return xs.at(-1); }"#,
        r#"function f(xs: int[]): int { requires(xs.length > 0); ensures(r => r === xs[0]); return xs.at(0)!; }"#,
        r#"function f(xs: int[], i: int): int | undefined { ensures(r => (r === undefined) === (i >= xs.length || i < -xs.length)); return xs.at(i); }"#,
        r#"function f(items: Item[]): int { ensures(r => true); const last = items.at(-1); if (!last) return 0; return last.id; }"#,
        r#"function f(items: Item[]): int { ensures(r => true); return items.at(-1)?.id ?? 0; }"#,
        r#"function f(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.some(x => x === r)); let last = xs[0]; for (const x of xs) last = x; return last; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn mistakes_in_them_are_found() {
    for code in [
        r#"function f(items: Item[]): int { requires(items.length <= 100 && items.every(i => i.price >= 0 && i.price < 100000)); ensures(r => r === items.reduce((s, i) => s + i.price, 0)); return items.filter(i => i.on).reduce((s, i) => s + i.price, 0); }"#,
        r#"function f(xs: int[]): int { requires(xs.length < 9); ensures(r => true); return xs.filter(x => x >= 0).reduce((s, x) => s + Math.floor(100 / x), 0); }"#,
        r#"function f(items: Item[]): int { ensures(r => r === 0); let n = 0; items.forEach(i => { if (i.on) n = 1; }); return n; }"#,
        r#"function f(xs: int[]): int { ensures(r => true); return xs.at(-1)!; }"#,
        r#"function f(xs: int[]): int { ensures(r => r >= 0 && xs[r] > 3); let at = 0; for (let i = 0; i < xs.length; i++) { if (xs[i] > 3) at = i; } return at; }"#,
        // `return` only goes on with the next item.
        r#"function f(items: Item[]): int { requires(items.length > 0); ensures(r => r === 1); let n = 0; items.forEach(i => { if (i.on) return; n = 1; }); return n; }"#,
        r#"function f(xs: int[]): int | undefined { ensures(r => r !== undefined); return xs.at(0); }"#,
        r#"function f(xs: int[]): int { requires(xs.length > 1); ensures(r => r === xs[0]); return xs.at(-1)!; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for (code, why) in [
        (r#"function f(items: Item[]): int { ensures(r => true); return items.filter(i => i.on).findIndex(i => i.price > 5); }"#, "after `filter(...)`"),
        (r#"function f(items: Item[]): int { ensures(r => true); let n = 0; items.forEach(i => { return 5; }); return n; }"#, "only `return;`"),
        (r#"function f(items: Item[]): int { ensures(r => true); items.forEach(i => { for (const j of items) { return; } }); return 1; }"#, "only `return;`"),
        (r#"function f(items: Item[]): int { ensures(r => true); for (const j of items) { items.forEach(i => { break; }); } return 1; }"#, "`forEach` cannot be left"),
        (r#"function f(xs: int[]): int { ensures(r => true); xs.forEach(async x => { }); return 1; }"#, "only the form"),
        (r#"function f(xs: int[]): int { ensures(r => true); for (const y of xs) { xs.forEach(x => { continue; }); } return 1; }"#, "`forEach` cannot be left"),
        (r#"function f(xs: int[]): int { ensures(r => true); return xs.slice(0, 1).at(0) ?? 1; }"#, "slice"),
        (r#"function f(xs: int[]): int { ensures(r => true); return xs.filter(x => x > 1).at(0) ?? 1; }"#, "after `filter(...)`"),
        (r#"function f(xs: int[]): int { ensures(r => true); return xs.filter(x => x).length; }"#, "expected `boolean`"),
    ] {
        match front::parse(&format!("{HEAD}{code}")) {
            Ok(_) => panic!("accepted: {code}"),
            Err(d) => assert!(d[0].msg.contains(why), "{d:?}\n{code}"),
        }
    }
}
