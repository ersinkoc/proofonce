//! `proofonce split`: rules in large functions that could be functions of their own.

use proofonce::smt::Smt;
use proofonce::split::{Part, split};
use std::path::Path;

fn parts(src: &str) -> Vec<Part> {
    split(src, Path::new("a.tsx"), &mut Smt::new(None)).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

/// What is suggested for an expression in a function that cannot be verified.
fn calls(value: &str) -> Vec<String> {
    parts(&format!("async function load(o: any, n: number, k: number, on: boolean, role: string) {{ await go(); const out = {value}; return out; }}")).into_iter().map(|p| p.call).collect()
}

#[test]
fn rules_are_found_and_get_a_contract() {
    let src = "const DAY = 24 * 60;
export class Timer {
  every = 4;
  async finish(count: number, o: { used: number; limit: number }, minutes: number) {
    await save();
    if (count > 0 && count % this.every === 0) { rest(); }
    const left = Math.max(0, o.limit - o.used);
    const day = Math.floor(minutes / DAY) % 7;
    return <b title={count > 0 && count % this.every === 0 ? 'a' : 'b'}>{left}{day}</b>;
  }
}";
    let all = parts(src);
    let calls: Vec<_> = all.iter().map(|p| p.call.as_str()).collect();
    assert_eq!(calls, ["checkFinish(count, this.every)", "computeLeft(o.limit, o.used)", "computeDay(minutes)"]);
    assert!(all.iter().all(|p| p.whole && p.inside.as_deref() == Some("finish")));
    assert!(all[0].function.contains("requires(count <= 0 || every !== 0);"), "{}", all[0].function);
    assert!(all[1].function.contains("draft(r => r >= 0);"));
    // The constant is in the same file, and never 0.
    assert!(all[2].function.contains("Math.floor(minutes / DAY) % 7") && !all[2].function.contains("DAY !== 0"));
    assert_eq!(&src[all[1].span.start as usize..all[1].span.end as usize], "Math.max(0, o.limit - o.used)");
}

#[test]
fn what_is_not_worth_it_is_left_alone() {
    for value in [
        "n + 1",
        "n > 0 && on",
        "n * 0.2 % 3",
        "(n / k) % 2",
        // `o.b.c` would be read before it is known that there is an `o.b`.
        "o.b ? o.b.c % n : 0",
        "o?.a % n === 0",
        // What these are is not known.
        "o.a === o.b && o.c === o.d && o.e === o.f",
        "n && n % 3 === 1",
        "go(n) % 3 === k",
        "Math.random() * n % 3",
        "Math.max(0, o.width - 5)",
    ] {
        assert_eq!(calls(value), [""; 0], "{value}");
    }
    // Only the part that runs after the test, and it stays there.
    assert_eq!(calls("o && o.a > 3 && o.a % 2 === 0"), ["checkLoad(o.a)"]);
    // It can be verified as it is.
    assert!(parts("export function f(n: number, k: number): boolean { return k > 0 && n % k === 0; }").is_empty());
}

#[test]
fn names_are_new_and_types_are_known() {
    assert_eq!(calls("o.items.length > o.max.items && role === 'a' && on"), ["checkOut(o.items.length, o.max.items, role, on)"]);
    let p = &parts("async function f(a: any, b: any) { const x = Math.min(a.size + 1, b.size); const computeY = 1; const y = (a.n - b.n) % 5; return [x, y]; }");
    assert!(p[0].function.starts_with("function computeX(size: int, bSize: int): int {"), "{}", p[0].function);
    assert!(p[1].call.starts_with("computeY2("));
    assert!(split("const a = ;", Path::new("a.ts"), &mut Smt::new(None)).is_err());
}
