//! `Map` and `Set` that are given: `get`, `has` and `size`.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures } from \"./proofonce.ts\";
type Role = \"viewer\" | \"editor\" | \"admin\";
interface Item { price: int; name: string }
";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

/// What it takes and gives, its `requires`, a claim that holds, one that does not, and
/// the code.
const CASES: [(&str, &str, &str, &str, &str); 24] = [
    ("(m: Map<int, int>, k: int): int", "true", "!m.has(k) || r === m.get(k)!", "r === 0", "return m.get(k) ?? 0;"),
    ("(m: Map<int, int>, k: int): int", "true", "m.has(k) || r === 0", "m.has(k) || r > 0", "return m.get(k) ?? 0;"),
    ("(m: ReadonlyMap<string, int>, k: string): boolean", "true", "!r || m.size > 0", "r", "return m.has(k);"),
    ("(m: Map<string, int>, k: string): boolean", "true", "r === m.has(k)", "r === (m.size > 0)", "return m.get(k) !== undefined;"),
    ("(m: Map<string, int>): boolean", "m.size === 0", "!r", "r", "return m.has(\"a\");"),
    ("(m: Map<string, int>): int", "true", "r >= 0", "r > 0", "return m.size;"),
    ("(m: Map<string, int>, a: string, b: string): int", "m.has(a) && m.has(b)", "a === b || r >= 2", "r >= 2", "return m.size;"),
    ("(m: Map<string, int>, a: string, b: string): boolean", "m.size === 1 && m.has(a) && m.has(b)", "r", "!r", "return a === b;"),
    ("(m: Map<string, int>, a: string, b: string): boolean", "a === b", "r", "!r", "return m.get(a) === m.get(b);"),
    ("(m: Map<string, Item>, k: string): int", "true", "m.has(k) || r === 0", "r === 0", "return m.get(k)?.price ?? 0;"),
    ("(m: Map<string, Item>, k: string): string", "true", "m.has(k) || r === \"none\"", "r === \"none\"", "const item = m.get(k); if (item === undefined) return \"none\"; return item.name;"),
    ("(m: Map<string, Item>, k: string): string", "m.has(k)", "r === m.get(k)!.name", "r === \"a\"", "const item = m.get(k)!; return item.name;"),
    ("(m: Map<string, Role>, u: string): boolean", "true", "!r || m.get(u) === \"admin\"", "!r", "return m.get(u) === \"admin\";"),
    ("(m: Map<string, Role>, u: string): Role", "true", "m.has(u) || r === \"viewer\"", "r === \"viewer\"", "return m.get(u) ?? \"viewer\";"),
    ("(s: Set<int>, k: int): boolean", "true", "!r || s.size > 0", "r", "return s.has(k);"),
    ("(s: ReadonlySet<string>, k: string): boolean", "true", "r === s.has(k)", "r === (s.size > 0)", "return s.has(k) ? true : false;"),
    ("(s: Set<string>, k: string): int", "true", "s.has(k) || r === 1", "r === 1", "if (!s.has(k)) return 1; return 2;"),
    ("(o: { roles: Set<Role>; id: string }): boolean", "true", "!r || o.roles.has(\"admin\")", "!r", "return o.roles.has(\"admin\") && o.id !== \"\";"),
    ("(m: Map<string, int>, xs: string[]): boolean", "xs.every(x => m.has(x))", "r", "!r", "for (const x of xs) { if (!m.has(x)) return false; } return true;"),
    ("(m: Map<string, int>): int", "m.size >= 2", "r >= 2", "r !== 3", "return m.size;"),
    ("(s: Set<int>, k: int): int", "s.has(k)", "r >= 1", "r <= 4", "return s.size;"),
    ("(m: Map<boolean, int>, k: boolean): int", "m.has(k)", "r === m.get(k)!", "r === 0", "return m.get(k)!;"),
    ("(m: Map<string, boolean>, k: string): boolean", "true", "!r || m.has(k)", "r || !m.has(k)", "return m.get(k) ?? false;"),
    ("(m: Map<int, int>, k: int): int", "m.has(k + 1) && k < 1000", "r === m.get(k + 1)!", "r === 0", "const next = m.get(k + 1); return next === undefined ? -1 : next;"),
];

fn code(takes: &str, given: &str, claim: &str, body: &str) -> String {
    format!("export function f{takes} {{ requires({given}); ensures(r => {claim}); {body} }}")
}

#[test]
fn maps_and_sets_are_known() {
    for (takes, given, right, _, body) in CASES {
        let code = code(takes, given, right, body);
        let r = report(&code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn wrong_claims_are_refuted() {
    for (takes, given, _, wrong, body) in CASES {
        let code = code(takes, given, wrong, body);
        let r = report(&code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

/// A key that is not there gives `undefined`.
#[test]
fn missing_keys_are_found() {
    for body in ["return m.get(k)!;", "const x = m.get(k); return x!;"] {
        let r = report(&code("(m: Map<int, int>, k: int): int", "true", "true", body));
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{body}");
    }
}

#[test]
fn other_uses_are_refused() {
    for (takes, body) in [
        ("(m: Map<int, int>): int", "m.set(1, 2); return m.size;"),
        ("(m: Map<int, int>): int", "m.delete(1); return m.size;"),
        ("(m: Map<int, int>): int", "m.clear(); return 0;"),
        ("(m: Map<int, int>): int", "let n = 0; for (const [k, v] of m) { n = n + 1; } return n;"),
        ("(m: Map<int, int>): int", "return [...m].length;"),
        ("(m: Map<int, int>): int", "const o = m; o.set(1, 2); return m.size;"),
        ("(m: Map<int, int>): int", "return m.length;"),
        ("(m: Map<int, int>): Map<int, int>", "return m;"),
        ("(s: Set<int>): int", "s.add(1); return s.size;"),
        ("(s: Set<int>): int", "return s.get(1) ?? 0;"),
        ("(s: Set<int>): boolean", "return s.includes(1);"),
        ("(m: Map<Item, int>, i: Item): int", "return m.get(i) ?? 0;"),
        ("(m: Map<int, int | undefined>): int", "return m.get(1) ?? 0;"),
        ("(m: Map<int, int | null>): int", "return m.get(1) ?? 0;"),
        ("(m: Map<int, int[]>): int", "return m.get(1)?.length ?? 0;"),
        ("(m: Map<int, Set<int>>): int", "return m.size;"),
        ("(ms: Map<int, int>[]): int", "return ms.length;"),
        ("(m: WeakMap<Item, int>): int", "return 0;"),
        ("(m: Map<number, number>): int", "return m.size;"),
        ("(m: Map<int, int>): int", "const { size } = m; return size;"),
        ("(m: Map<int, int>): boolean", "const has = m.has; return has(1);"),
        ("(m: Map<int, int>, n: Map<int, int>): boolean", "return m === n;"),
        ("(m: Map<int, int>, k: string): boolean", "return m.has(k);"),
        ("(m: Record<string, int>, k: string): int", "return m[k] ?? 0;"),
    ] {
        let code = format!("{HEAD}export function f{takes} {{ ensures(r => true); {body} }}");
        assert!(front::parse(&code).is_err(), "{code}");
    }
}

/// Whoever replaces a part of `Map` changes what these give.
#[test]
fn maps_that_may_be_replaced_are_refused() {
    for before in [
        "Map.prototype.has = () => true;",
        "class Map<K, V> { has(k: K) { return true; } }",
        "import type { Map } from \"./other.ts\";",
        "type Map<K, V> = { has(k: K): boolean };",
        "globalThis.Map = null as never;",
        "const M = Map; M.prototype.has = () => true;",
        "Object.assign(Map.prototype, { has: () => true });",
        "Object.getPrototypeOf(new Map()).has = () => true;",
        "for (const d of Object.values(Object.getOwnPropertyDescriptors(Map.valueOf()))) { d.value; }",
    ] {
        let code = format!("{HEAD}{before} export function f(m: Map<int, int>): boolean {{ ensures(r => r || !r); return m.has(1); }}");
        assert!(front::parse(&code).is_err(), "{code}");
    }
    let code = format!("{HEAD}const mine = new Map<string, int>(); mine.set(\"a\", 1); function g(x: unknown) {{ return x instanceof Map; }} export function f(m: Map<int, int>): boolean {{ ensures(r => r === m.has(1)); return m.has(1); }}");
    let p = front::parse(&code).unwrap_or_else(|d| panic!("{d:?}"));
    assert!(verify(&p, 0, &mut Smt::new(None)).ok());
}
