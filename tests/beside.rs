//! Lists: what an independent review found, and questions that look at the items
//! beside an item.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, decreases, idiv } from \"./proofonce.ts\";\n";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, p.funcs.len() - 1, &mut Smt::new(None))
}

/// `xs[i - 1]` in a question about all items led from one place to the next, without end.
#[test]
fn items_beside_an_item() {
    for code in [
        r#"function f(xs: int[]): int[] { ensures(r => r.length <= xs.length); return xs.filter((x, i) => i === 0 || x !== xs[i - 1]); }"#,
        r#"function f(xs: int[]): int { ensures(r => r >= -1); return xs.findIndex((x, i) => i > 0 && x < xs[i - 1]); }"#,
        r#"function f(xs: int[]): boolean { ensures(r => true); return xs.every((x, i) => i === 0 || xs[i - 1] <= x); }"#,
        r#"function f(xs: int[]): int { requires(xs.every((x, i) => i + 1 >= xs.length || x <= xs[i + 1])); ensures(r => r === 0); return 0; }"#,
        r#"function f(xs: int[]): int[] { ensures(r => true); return xs.map((x, i) => xs[xs.length - 1 - i]); }"#,
        r#"function f(xs: int[]): int { requires(xs.length < 100 && xs.every(x => x > 0 && x < 100)); ensures(r => r >= 0); return xs.reduce((s, x, i) => s + (i > 0 ? xs[i - 1] : 0), 0); }"#,
        r#"function f(xs: int[]): int { ensures(r => r === 0); for (const x of xs) { const z = [x]; if (z[0] > 4) break; } return 0; }"#,
        r#"function g(x: int): int[] { ensures(r => r.length === 1); return [x]; } function f(xs: int[]): int { ensures(r => r === 0); for (const x of xs) { const z = g(x); if (z[0] > 4) break; } return 0; }"#,
        r#"function f(xs: int[]): boolean { ensures(r => !r || xs.length < 2 || xs[0] <= xs[1]); return xs.every((x, i) => i === 0 || xs[i - 1] <= x); }"#,
        r#"function f(xs: int[]): int { requires(xs.length > 2 && xs.every((x, i) => i === 0 || xs[i - 1] < x)); ensures(r => r > 0); requires(xs[2] < 100 && xs[0] > -100); return xs[2] - xs[0]; }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
    for code in [
        r#"function f(xs: int[]): boolean { ensures(r => r || xs.length < 2 || xs[0] > xs[1]); return xs.every((x, i) => i === 0 || xs[i - 1] <= x); }"#,
        r#"function f(xs: int[]): boolean { ensures(r => r); return xs.every((x, i) => i === 0 || xs[i - 1] <= x); }"#,
        r#"function f(xs: int[]): boolean { ensures(r => true); return xs.every((x, i) => xs[i + 1] <= x); }"#,
        r#"function f(xs: int[]): int { ensures(r => r <= 1); let t = 0; for (let i = 0; i < 3; i++) { const z = xs.map(x => 1); if (z.length > 5) break; t++; } return t; }"#,
    ] {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

/// How long a list can be says nothing if the code does not get there.
#[test]
fn lengths_are_only_known_where_the_list_is_made() {
    for code in [
        r#"function f(xs: int[], c: boolean): int { ensures(r => r === 1 || xs.length <= 2147483647); if (c) { const a = xs.concat(xs); const b = a.map(x => x); return 1; } return 0; }"#,
        r#"function f(xs: int[], c: boolean): int { ensures(r => r === 1 || xs.length <= 2147483647); if (c) { const a = xs.concat(xs); const b = a.filter(x => true); return 1; } return 0; }"#,
        r#"function f(xs: int[], n: int): int { requires(n >= 0); ensures(r => r === 0); let t = 0; for (let i = 0; i < 3; i++) { invariant(() => t >= 0); const z = xs.slice(i); t = z.length; if (t > n) break; } return idiv(0, t + 1) + t * 0 + (t > n ? 0 : 1); }"#,
        r#"function f(xs: int[]): int { ensures(r => r <= 10); let t = 0; for (let i = 0; i < 3; i++) { const z = xs.map(x => 1); if (z.length > 5) break; t++; } return t; }"#,
        r#"function dbl(xs: int[]): int[] { ensures(r => r.length === 2 * xs.length); return xs.concat(xs); } function f(xs: int[], c: boolean): int { ensures(r => r === 1 || xs.length <= 2147483647); if (c) { const a = dbl(xs); return 1; } return 0; }"#,
        r#"function dbl(xs: int[]): int[] { ensures(r => r.length === 2 * xs.length); return xs.concat(xs); } function f(xs: int[], c: boolean): int { ensures(r => r === 1 || xs.length <= 2147483647); if (c && dbl(xs).length > 3) { return 1; } return 0; }"#,
        r#"function f(xs: int[], c: boolean): int { ensures(r => r === 1 || xs.length <= 2147483647); for (let i = 0; i < 1; i++) { if (c) { const a = xs.concat(xs); return 1; } } return 0; }"#,
    ] {
        assert!(!report(code).ok(), "proved: {code}");
    }
}

/// The loop does not add to the list outside, but to something with the same name.
#[test]
fn another_thing_with_the_name_of_the_list() {
    for code in [
        r#"interface S { push(x: int): void } function f(xs: { out: S; a: int }[]): int[] { ensures(r => r.length === xs.length); const out: int[] = []; for (const { out, a } of xs) out.push(a); return out; }"#,
        r#"interface S { push(x: int): void } function f(xs: { out: S; a: int }[]): int[] { ensures(r => r.length === xs.length); const out: int[] = []; xs.forEach(({ out, a }) => { out.push(a); }); return out; }"#,
        r#"interface S { push(x: int): void } function f(xs: { o: S; a: int }[]): int[] { ensures(r => r.length === xs.length); const out: int[] = []; for (const x of xs) { const out = x.o; out.push(x.a); } return out; }"#,
        r#"class Stack { items: int[] = []; push(x: int): void { this.items.push(x); } } function f(xs: { out: Stack; a: int }[]): int[] { ensures(r => r.length === xs.length); const out: int[] = []; for (const { out, a } of xs) out.push(a); return out; }"#,
        r#"interface S { push(x: int): void } interface T { push(x: int): int } function f(xs: { out: S | T; a: int }[]): int[] { ensures(r => r.length === xs.length); const out: int[] = []; xs.forEach(({ out, a }) => { out.push(a); }); return out; }"#,
    ] {
        assert!(front::parse(&format!("{HEAD}{code}")).is_err(), "accepted: {code}");
    }
}

/// Two neighbours led to ever more places, until there was no memory left.
#[test]
fn both_neighbours_of_an_item() {
    for code in [
        r#"function peaks(xs: int[]): int { ensures(r => r <= xs.length); const all = xs.filter((x, i) => i > 0 && i + 1 < xs.length && xs[i - 1] < x && x > xs[i + 1]); return all.length; }"#,
        r#"function f(xs: int[]): boolean { requires(xs.every((x, i) => i === 0 || i + 1 >= xs.length || (xs[i - 1] < x && x < xs[i + 1]) || x === 0)); requires(xs.every((x, i) => i === 0 || i + 1 >= xs.length || (xs[i - 1] < x && x < xs[i + 1]) || x === 1)); requires(xs.every((x, i) => i === 0 || i + 1 >= xs.length || (xs[i - 1] < x && x < xs[i + 1]) || x === 2)); ensures(r => r); return true; }"#,
        r#"function f(xs: int[]): boolean { requires(xs.every((x, i) => i === 0 || xs[i - 1] <= x)); requires(xs.every((x, i) => i < 2 || xs[i - 2] <= x)); ensures(r => r === xs.every((x, i) => i + 1 >= xs.length || xs[i + 1] >= x)); return xs.every((x, i) => i + 2 >= xs.length || xs[i + 2] >= xs[i + 1]); }"#,
        // Two questions that led back to each other.
        r#"function f(xs: int[]): boolean { ensures(r => r || xs.length < 1 || xs[0] === xs[0]); return xs.some((x, i) => xs.some(y => i === 0 || xs[i - 1] > x)); }"#,
        r#"function f(xs: int[]): boolean { ensures(r => !r || xs.length < 2 || xs[0] < xs[1] || xs[1] !== 3); return xs.every((x, i) => xs.every(y => i === 0 || xs[i - 1] < x)); }"#,
    ] {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}
