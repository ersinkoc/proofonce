//! Lists that are written down or put together, functions with a body as arguments,
//! parameters that change, and objects that depend on a condition.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, idiv } from \"./proofonce.ts\"; interface Item { id: int; price: int; qty: int }\n";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

#[test]
fn everyday_forms_are_proved() {
    for code in [
        // Not the constant of the file.
        r#"function f(N: int): int { ensures(r => r === N); const l = [1, N]; return l[1]; } const N = 5;"#,
        r#"function f(a: int, b: int): int[] { ensures(r => r.length === 2); return [a, b]; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => r.length <= xs.length); if (xs.length > 5) return []; return xs; }"#,
        r#"function f(xs: int[], x: int): int[] { ensures(r => r.length === xs.length + 1); return [...xs, x]; }"#,
        r#"function f(xs: int[], ys: int[]): int[] { ensures(r => r.length === xs.length + ys.length); return xs.concat(ys); }"#,
        r#"function f(xs: int[], n: int): int[] { requires(n >= 0 && n <= xs.length); ensures(r => r.length === n); return xs.slice(0, n); }"#,
        r#"function f(xs: int[]): int[] { requires(xs.length > 0); ensures(r => r.length === xs.length - 1); return xs.slice(1); }"#,
        r#"function f(n: int): int { requires(n < 100); ensures(r => r >= 0); if (n < 0) n = 0; return n; }"#,
        r#"function f(xs: Item[], id: int, q: int): Item[] { ensures(r => r.length === xs.length); return xs.map(x => x.id === id ? { ...x, qty: q } : x); }"#,
        r#"function f(xs: Item[]): int[] { ensures(r => r.length === xs.length); return xs.map(x => { return x.id; }); }"#,
        r#"function f(xs: Item[]): int { ensures(r => true); return xs.filter(x => { return x.qty > 0; }).length; }"#,
        r#"function f(xs: int[]): boolean { ensures(r => true); return xs.some((x, i) => x === i); }"#,
        r#"function f(xs: Item[]): int { ensures(r => r >= 0); return xs.reduce((n, x) => (x.qty > 0 ? n + 1 : n), 0); }"#,
        r#"function f(a: int, b: int | undefined): int { ensures(r => true); let x = b; x ??= 3; return x; }"#,
        r#"function f(n: int): int { ensures(r => r >= -1 && r <= 1); return Math.sign(n); }"#,
        r#"function f(xs: int[], x: int): int[] { ensures(r => r.length === xs.length + 1); ensures(r => r[0] === x && r.at(-1) === (xs.at(-1) ?? x)); return [x, ...xs]; }"#,
        r#"function f(xs: int[], ys: int[]): int[] { requires(xs.every(x => x > 0) && ys.every(y => y > 0)); ensures(r => r.every(x => x > 0)); return [...xs, 1, ...ys]; }"#,
        r#"function f(xs: int[], i: int): int[] { requires(i >= 0 && i < xs.length); ensures(r => r.length === xs.length - 1); return [...xs.slice(0, i), ...xs.slice(i + 1)]; }"#,
        r#"function f(xs: int[], n: int): int[] { ensures(r => r.length <= xs.length); return xs.slice(n); }"#,
        r#"function f(xs: int[]): int[] { ensures(r => r.length === Math.min(2, xs.length)); return xs.slice(-2); }"#,
        r#"function f(a: Item, c: boolean): Item { ensures(r => r.qty === (c ? 1 : a.qty) && r.id === a.id); const b = c ? { ...a, qty: 1 } : a; return b; }"#,
        r#"function f(c: boolean): int { ensures(r => r === (c ? 3 : 0)); const o: { a: int; d?: int } = c ? { a: 1, d: 3 } : { a: 1 }; return o.d ?? 0; }"#,
        r#"function f(n: int): int { requires(n >= 0 && n < 99); ensures(r => r === n + 1); n += 1; return n; }"#,
        r#"function f(xs: int[]): int { ensures(r => true); let s = 0; for (const x of xs) { const ys = xs.map(y => 1); if (ys.length > 0) s = ys[0]; } return s; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn mistakes_in_them_are_found() {
    for code in [
        r#"function f(a: int, b: int): int[] { ensures(r => r.length === 3); return [a, b]; }"#,
        r#"function f(xs: int[], x: int): int[] { ensures(r => r.length > 0 && r[0] === x); return [...xs, x]; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => r.length === xs.length - 1); return xs.slice(1); }"#,
        r#"function f(xs: int[], ys: int[]): int[] { requires(xs.every(x => x > 0)); ensures(r => r.every(x => x > 0)); return xs.concat(ys); }"#,
        r#"function f(xs: int[]): int[] { requires(xs.length > 0); ensures(r => r[0] === xs[0]); return xs.slice(-1); }"#,
        r#"function f(a: Item, c: boolean): Item { ensures(r => r.qty === 1); return c ? { ...a, qty: 1 } : a; }"#,
        r#"function f(n: int): int { requires(n >= 0 && n < 99); ensures(r => r === n); n += 1; return n; }"#,
        r#"function f(c: boolean): int { ensures(r => r === 3); const o: { a: int; d?: int } = c ? { a: 1, d: 3 } : { a: 1 }; return o.d ?? 0; }"#,
        r#"function f(x: int, c: boolean): int { ensures(r => true); const o = c ? { a: idiv(1, x) } : { a: 1 }; return 1; }"#,
        r#"function f(xs: int[]): boolean { ensures(r => r); return xs.every((x, i) => x === i); }"#,
        r#"function f(xs: int[], x: int): int[] { ensures(r => true); return [idiv(1, x), ...xs]; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for (code, why) in [
        (r#"function f(xs: int[]): int { ensures(r => true); const ys = []; return 1; }"#, "write the type of the list"),
        (r#"function f(xs: int[]): int { ensures(r => true); return xs.filter(x => x > 0).some((x, i) => i > 1) ? 1 : 0; }"#, "the place is only known"),
        (r#"function f(xs: int[]): int { ensures(r => true); return xs.some(x => { let y = x; return y > 0; }) ? 1 : 0; }"#, "can only have `const`"),
        (r#"function f(xs: int[]): int { ensures(r => [1, r].length === 2); return 1; }"#, ""),
        (r#"function f(xs: int[]): int[] { ensures(r => true); return [1, , 2]; }"#, "a value is missing"),
        (r#"function f(xs: int[]): int[] { ensures(r => true); return [xs]; }"#, "lists in lists"),
        (r#"function f(xs: int[]): int { ensures(r => true); xs = []; return 1; }"#, "is or has a list"),
    ] {
        match front::parse(&format!("{HEAD}{code}")) {
            Ok(_) => panic!("accepted: {code}"),
            Err(d) => assert!(d[0].msg.contains(why), "{d:?}\n{code}"),
        }
    }
}
