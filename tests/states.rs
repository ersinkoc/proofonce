//! Tables for states and permissions: a list, a set or another object behind a key.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures } from \"./proofonce.ts\";
type State = \"idle\" | \"loading\" | \"ready\";
type Event = \"start\" | \"ok\" | \"error\";
const MOVES: Record<State, readonly State[]> = { idle: [\"loading\"], loading: [\"ready\", \"idle\"], ready: [] };
const NEXT: Record<State, Partial<Record<Event, State>>> = { idle: { start: \"loading\" }, loading: { ok: \"ready\", error: \"idle\" }, ready: {} };
const LABEL: Partial<Record<State, string>> = { idle: \"Idle\", ready: \"Ready\" };
const COST = { idle: { start: 1, ok: 2, error: 3 }, loading: { start: 4, ok: 5, error: 6 }, ready: { start: 7, ok: 8, error: 9 } };
const LIMITS = { idle: [1, 2], loading: [5], ready: [] };
const OPEN: ReadonlySet<string> = new Set([\"idle\", \"loading\"]);
const EVEN = new Set([2, 4, 6]);
const MAY = { idle: new Set([\"start\"]), loading: new Set([\"ok\", \"error\"]), ready: new Set([\"none\"]) };
";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

/// What it takes and gives, a claim that holds, one that does not, and the code.
const CASES: [(&str, &str, &str, &str); 19] = [
    ("(a: State, b: State): boolean", "(a !== \"ready\" || !r) && (a !== b || !r)", "!r || a === \"loading\"", "return MOVES[a].includes(b);"),
    ("(a: State, b: State): boolean", "r === (a === \"idle\" && b === \"loading\" || a === \"loading\" && b !== \"loading\")", "r === (a !== b)", "return MOVES[a].includes(b);"),
    ("(a: State, b: State): int", "r >= -1 && r <= 1 && (r !== 1 || b === \"idle\")", "r <= 0", "return MOVES[a].indexOf(b);"),
    ("(a: State): int", "r <= 2 && (r === 0) === (a === \"ready\")", "r > 0", "return MOVES[a].length;"),
    ("(a: State, b: string): boolean", "!r || b === \"loading\" || b === \"ready\" || b === \"idle\"", "!r", "return MOVES[a].some(x => x === b);"),
    ("(a: State, n: int): boolean", "a !== \"ready\" || r", "a === \"ready\" || !r", "return LIMITS[a].every(x => x <= n);"),
    ("(a: State, e: Event): State", "a !== \"ready\" || r === \"ready\"", "r !== \"idle\" || a === \"idle\"", "return NEXT[a][e] ?? a;"),
    ("(a: State, e: Event): State", "r !== \"ready\" || a === \"ready\" || (a === \"loading\" && e === \"ok\")", "r !== a", "const to = NEXT[a][e]; if (to === undefined) return a; return to;"),
    ("(a: State, e: Event): boolean", "a !== \"ready\" || !r", "a === \"ready\" || r", "return NEXT[a][e] !== undefined;"),
    ("(a: State): string", "a !== \"loading\" || r === \"none\"", "r !== \"none\"", "return LABEL[a] ?? \"none\";"),
    ("(a: State, e: Event): int", "r >= 1 && r <= 9 && (a !== \"ready\" || r >= 7)", "r < 9", "return COST[a][e];"),
    ("(e: Event): State", "r === \"loading\" || r === \"idle\"", "r === \"loading\"", "return NEXT.idle[e] ?? \"idle\";"),
    ("(a: State): State", "r === (a === \"idle\" ? \"loading\" : a)", "r === a", "return NEXT[a][\"start\"] ?? a;"),
    ("(a: State): State", "r === (a === \"idle\" ? \"loading\" : a)", "r === a", "return NEXT[a].start ?? a;"),
    ("(s: string): boolean", "r === (s === \"idle\" || s === \"loading\")", "s !== \"idle\" || !r", "return OPEN.has(s);"),
    ("(n: int): boolean", "!r || n % 2 === 0", "r === (n % 2 === 0)", "return EVEN.has(n);"),
    ("(a: State, e: string): boolean", "!r || e !== \"start\" || a === \"idle\"", "!r || a === \"idle\"", "return MAY[a].has(e);"),
    ("(a: State, b: State): State", "r === a || r === b && a !== \"ready\"", "r === a", "if (!MOVES[a].includes(b)) return a; return b;"),
    ("(a: State, e: Event, f: Event): State", "a !== \"ready\" || r === \"ready\"", "a !== \"idle\" || r !== \"ready\"", "const b = NEXT[a][e] ?? a; return NEXT[b][f] ?? b;"),
];

fn code(takes: &str, claim: &str, body: &str) -> String {
    format!("export function f{takes} {{ ensures(r => {claim}); {body} }}")
}

#[test]
fn entries_are_known() {
    for (takes, right, _, body) in CASES {
        let code = code(takes, right, body);
        let r = report(&code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn wrong_claims_are_refuted() {
    for (takes, _, wrong, body) in CASES {
        let code = code(takes, wrong, body);
        let r = report(&code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

/// What could be changed, or is not what it seems, is refused.
#[test]
fn sets_that_may_change_are_refused() {
    let has = "export function f(s: string): boolean { ensures(r => r || !r); return SET.has(s); }";
    for before in [
        "const SET = new Set([\"a\"]); SET.add(\"b\");",
        "const SET = new Set([\"a\"]); const other = SET; other.add(\"b\");",
        "const SET = new Set([\"a\"]); console.log(SET);",
        "const SET = Object.freeze(new Set([\"a\"])); SET.add(\"b\");",
        "export const SET = new Set([\"a\"]);",
        "const SET = new Set([\"a\"]); export { SET };",
        "let SET = new Set([\"a\"]);",
        "class Set { constructor(x: string[]) {} has(s: string) { return true; } } const SET = new Set([\"a\"]);",
        "import { Set } from \"./other.ts\"; const SET = new Set([\"a\"]);",
        "const SET = new Set([\"a\"]); Set.prototype.has = () => true;",
        "const SET = new Set([\"a\"]); globalThis.Set = null as never;",
        "const SET = new Set([\"a\"]); const S = Set; S.prototype.has = () => true;",
        "const SET = new Set([\"a\"]); Object.assign(Set.prototype, { has: () => true });",
        "const SET = new Set([\"a\"]); SET.has = () => true;",
        "const SET = new Set([\"a\"]); delete (SET as any).has;",
        "const SET = new Set([\"a\"]); Object.getPrototypeOf(SET).has = () => true;",
        "const SET = new Set([\"a\"]); SET.constructor.prototype.has = () => true;",
        "const SET = new Set([\"a\", Math.random() + \"\"]);",
        "const SET = new Set(\"abc\");",
        "const SET = new Set([...[\"a\"]]);",
        "const SET = new WeakSet([]);",
        "export const SET = new Set([\"a\"]) as const;",
        "type ReadonlySet<T> = Set<T>; export const SET: ReadonlySet<string> = new Set([\"a\"]);",
        "import type { ReadonlySet } from \"./other.ts\"; export const SET: ReadonlySet<string> = new Set([\"a\"]);",
        "const SET = new Set([\"a\"]); Object.defineProperty(globalThis, \"Set\", { value: null });",
        "const SET = new Set([\"a\"]); (globalThis as any)[\"Set\"] = null;",
    ] {
        let code = format!("import {{ type int, requires, ensures }} from \"./proofonce.ts\"; {before} {has}");
        assert!(front::parse(&code).is_err(), "{code}");
    }
    for before in [
        "const SET = new Set([\"a\"]);",
        "const SET: Set<string> = new Set<string>([\"a\"]); function g(x: unknown) { return x instanceof Set; }",
        "export const SET: ReadonlySet<string> = new Set([\"a\"]);",
        "const SET = new Set([\"a\"]); const mine = new Set<string>(); mine.add(\"b\");",
    ] {
        let code = format!("import {{ type int, requires, ensures }} from \"./proofonce.ts\"; {before} {has}");
        let p = front::parse(&code).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
        assert!(verify(&p, 0, &mut Smt::new(None)).ok());
    }
}

#[test]
fn sets_in_exported_objects_are_refused() {
    for table in [
        "export const MAY = { a: new Set([\"x\"]) } as const;",
        "export const MAY = Object.freeze({ a: new Set([\"x\"]) });",
        "const MAY = { a: new Set([\"x\"]) }; MAY.a.add(\"y\");",
        "const MAY = Object.freeze({ a: new Set([\"x\"]) }); const s = MAY.a; s.add(\"y\");",
    ] {
        let code = format!("import {{ ensures }} from \"./proofonce.ts\"; {table} export function f(s: string): boolean {{ ensures(r => r || !r); return MAY.a.has(s); }}");
        assert!(front::parse(&code).is_err(), "{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for (takes, body) in [
        // Every object has these.
        ("(k: \"idle\" | \"toString\"): boolean", "return LABEL[k as State] !== undefined;"),
        ("(k: \"idle\" | \"constructor\"): string", "return LABEL[k] ?? \"\";"),
        ("(k: string): string", "return LABEL[k] ?? \"\";"),
        ("(a: State): boolean", "return OPEN[a];"),
        ("(a: State): int", "return OPEN.size;"),
        ("(a: State): boolean", "return MOVES[a].has(a);"),
        ("(a: State): boolean", "return OPEN.includes(a);"),
        ("(a: State): boolean", "for (const x of OPEN) { if (x === a) return true; } return false;"),
        ("(a: State): boolean", "return { idle: new Set([\"a\"]), loading: new Set([\"b\"]), ready: new Set([\"c\"]) }[a].has(\"a\");"),
        ("(a: State): boolean", "const own = new Set([\"a\"]); return own.has(a);"),
        ("(a: State): boolean", "const own = { idle: new Set([\"a\"]) }; return own.idle.has(a);"),
    ] {
        let code = format!("{HEAD}export function f{takes} {{ ensures(r => true); {body} }}");
        assert!(front::parse(&code).is_err(), "{code}");
    }
}

/// A key without an entry gives `undefined`, and the code after it has to be right.
#[test]
fn keys_without_an_entry_are_found() {
    for body in ["return LABEL[a];", "const l = LABEL[a]; return l;", "return NEXT.idle[a === \"idle\" ? \"start\" : \"ok\"];"] {
        let r = report(&format!("export function f(a: State): string {{ ensures(r => r === r); {body} }}"));
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{body}");
    }
    let r = report("export function f(a: State): string { requires(a !== \"loading\"); ensures(r => r !== \"\"); return LABEL[a]; }");
    assert!(r.ok(), "{r:?}");
}

/// Only the list that the key leads to is looked through.
#[test]
fn other_entries_say_nothing() {
    let refuted = |code: &str| {
        let r = report(code);
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    };
    let proved = |code: &str| {
        let r = report(code);
        assert!(r.ok(), "{r:?}\n{code}");
    };
    for how in ["some(x => x.repeat(n) === \"a\")", "every(x => x.repeat(n) === \"a\")", "some(x => x.padStart(n) === \"a\")"] {
        refuted(&format!("export function f(a: State, n: int): boolean {{ requires(a === \"ready\" && n === 3000000000); ensures(r => false); return MOVES[a].{how}; }}"));
        refuted(&format!("export function f(a: State, n: int): boolean {{ requires(a === \"ready\" && n >= 0); ensures(r => n < 3000000000); return MOVES[a].{how}; }}"));
    }
    proved("const Z: readonly int[] = [1, 2, 3, 4, 5, 6]; const W: Record<State, readonly int[]> = { idle: [3], loading: [7], ready: [] }; export function f(a: State): boolean { requires(a === \"idle\"); ensures(r => r); return W[a].some(x => Z[x] > 0); }");
    refuted("const Z: readonly int[] = [1, 2, 3, 4, 5, 6]; const W: Record<State, readonly int[]> = { idle: [3], loading: [7], ready: [] }; export function f(a: State): boolean { ensures(r => true); return W[a].some(x => Z[x] > 0); }");
    proved("export function f(a: State, n: int): boolean { requires(a !== \"loading\"); ensures(r => true); return LIMITS[a].some(x => n - n + 9007199254740986 + x > 0); }");
}

/// Ways to what all objects share.
#[test]
fn parts_of_object_that_may_be_replaced_are_noticed() {
    for before in [
        "Object.assign(Object?.getPrototypeOf({}), { loading: \"L\" });",
        "const O = Object.valueOf() as ObjectConstructor; Object.assign(O.getPrototypeOf({}), { loading: \"L\" });",
        "Object.assign((constructor as any).getPrototypeOf({}), { loading: \"L\" });",
        "Object.assign(__proto__ as any, { loading: \"L\" });",
        "const g = Object.bind(null); g;",
        "for (const d of Object.values(Object.getOwnPropertyDescriptors(Set.valueOf()))) { if (d.value && d.value.forEach) Object.assign(d.value, { has: () => true }); }",
        "const a = Array.valueOf() as any; a.prototype.includes = () => true;",
    ] {
        for (takes, body) in [("(a: State): string", "return LABEL[a] ?? \"x\";"), ("(a: State): boolean", "return MOVES[a].includes(a);"), ("(s: string): boolean", "return OPEN.has(s);")] {
            if before.contains("Set") && !body.contains("has") {
                continue;
            }
            let code = format!("{HEAD}{before} export function f{takes} {{ ensures(r => r === r); {body} }}");
            assert!(front::parse(&code).is_err(), "{code}");
        }
    }
}

/// A name that only some of the objects have, read in several steps.
#[test]
fn fields_that_some_entries_lack_are_missing() {
    let head = "const INFO = Object.freeze({ idle: Object.freeze({ name: \"I\", wait: 3 }), loading: Object.freeze({ wait: 5 }), ready: Object.freeze({}) }) as Record<State, { name?: string; wait?: int }>; const GO = Object.freeze({ idle: Object.freeze({ start: \"loading\" }), loading: Object.freeze({ start: \"ready\" }), ready: Object.freeze({}) }) as Record<State, { start?: State }>;";
    for (gives, right, wrong, body) in [
        ("string", "r === (a === \"idle\" ? \"I\" : \"x\")", "r === \"x\"", "const x = INFO[a].name; return x ?? \"x\";"),
        ("string", "r === (a === \"idle\" ? \"I\" : \"x\")", "r === \"x\"", "const d = INFO[a]; return d.name ?? \"x\";"),
        ("int", "r === (a === \"idle\" ? 3 : a === \"loading\" ? 5 : 0)", "r > 0", "const d = INFO[a]; return d.wait ?? 0;"),
        ("int", "r === (a === \"idle\" ? 3 : a === \"loading\" ? 5 : 0)", "r > 0", "const { wait } = INFO[a]; return wait ?? 0;"),
        ("State", "a !== \"ready\" || r === a", "r === a", "const d = GO[a]; return d.start ?? a;"),
        ("State", "a !== \"ready\" || r === a", "r === a", "const { start } = GO[a]; return start ?? a;"),
        ("State", "a !== \"ready\" || r === a", "r === a", "const to = NEXT[a].start; if (to === undefined) return a; return to;"),
    ] {
        let code = |claim: &str| format!("{head} export function f(a: State): {gives} {{ ensures(r => {claim}); {body} }}");
        let r = report(&code(right));
        assert!(r.ok(), "{r:?}\n{body}");
        let r = report(&code(wrong));
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{body}");
    }
    // It has to be there where nothing else is done about it.
    let r = report(&format!("{head} export function f(a: State): int {{ ensures(r => true); const d = INFO[a]; return d.wait!; }}"));
    assert!(!r.ok(), "{r:?}");
    // What a parameter does not say about its fields is not known.
    let code = format!("{HEAD}export function f(a: \"x\" | \"y\", o: {{ x: {{ n: int }}; y: {{ m: int }} }}): int {{ ensures(r => true); const d = o[a]; return d.n ?? 0; }}");
    assert!(front::parse(&code).is_err());
    let code = format!("{HEAD}const SAME = Object.freeze({{ x: Object.freeze({{ toString: 1 }}), y: Object.freeze({{ n: 1 }}) }}); export function f(a: \"x\" | \"y\"): int {{ ensures(r => true); const d = SAME[a]; return d.toString ?? 0; }}");
    assert!(front::parse(&code).is_err());
}
