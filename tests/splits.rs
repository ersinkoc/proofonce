//! `split` of texts and `join` of lists.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

fn report(code: &str) -> Report {
    let head = "import { type int, requires, ensures } from \"./proofonce.ts\";\n";
    let p = front::parse(&format!("{head}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

/// What it takes and gives, its `requires`, a claim that holds, one that does not, and
/// the code.
const CASES: [(&str, &str, &str, &str, &str); 26] = [
    ("(s: string): string[]", "true", "r.length > 0 && r.every(p => !p.includes(\",\"))", "r.length > 1", "return s.split(\",\");"),
    ("(s: string): string[]", "true", "(r.length === 1) === !s.includes(\",\")", "r.length === 1", "return s.split(\",\");"),
    ("(s: string): string[]", "true", "r.every(p => p.length <= s.length)", "r.every(p => p.length < s.length)", "const parts = s.split(\"--\"); return parts;"),
    ("(s: string): string", "true", "!r.includes(\"T\") && s.startsWith(r)", "r === s", "const day = s.split(\"T\")[0]!; return day;"),
    ("(s: string): string", "true", "!r.includes(\"T\") && s.startsWith(r)", "r !== s", "return s.split(\"T\")[0]!;"),
    ("(s: string): string", "true", "r === s", "r !== s", "return s.split(\", \").join(\", \");"),
    ("(s: string): boolean", "s.length < 1000", "r", "!r", "return s.split(\"a\").join(\"bc\") === s.replaceAll(\"a\", \"bc\");"),
    ("(s: string): int", "s.length < 1000", "r >= 1 && r <= s.length + 1", "r <= s.length", "return s.split(\" \").length;"),
    ("(k: \"a=1\" | \"b=2=3\"): int", "true", "r === 2 || r === 3", "r === 2", "return k.split(\"=\").length;"),
    ("(k: \"a=1\" | \"bc=1\"): string", "true", "r === \"1\"", "r === \"2\"", "const p = k.split(\"=\"); return p.length > 1 ? p[1]! : \"\";"),
    ("(s: string): string", "true", "!s.includes(\"=\") || s.endsWith(r)", "s.startsWith(r)", "const p = s.split(\"=\"); if (p.length !== 2) return s; return p[1]!;"),
    ("(s: string): boolean", "true", "r === s.includes(\"@\")", "r === !s.includes(\"@\")", "const p = s.split(\"@\"); return p.length > 1;"),
    ("(s: string): string[]", "true", "r.length > 0", "r.every(p => p !== \"\")", "return s.split(\",\").map(p => p.trim());"),
    ("(s: string): string[]", "true", "r.every(p => p !== \"\")", "r.length > 0", "return s.split(\",\").filter(p => p !== \"\");"),
    ("(s: string): int", "true", "r >= 0", "r > 0", "let n = 0; for (const p of s.split(\",\")) { if (p === \"\") n = n + 1; } return n;"),
    ("(xs: string[]): string", "xs.length < 9 && xs.every(x => x.length < 9)", "xs.length > 0 || r === \"\"", "r === \"\"", "return xs.join(\", \");"),
    ("(xs: string[]): string", "xs.length > 0 && xs.length < 9 && xs.every(x => x.length < 9)", "r.startsWith(xs[0]!) && r.endsWith(xs[xs.length - 1]!)", "r === xs[0]", "return xs.join(\", \");"),
    ("(xs: string[]): string", "xs.length < 9 && xs.every(x => x.length < 9)", "xs.every(x => r.includes(x))", "xs.every(x => r === x)", "return xs.join(\"\");"),
    ("(xs: string[]): string", "xs.length < 9 && xs.every(x => x.length < 9)", "xs.length < 2 || r.includes(\"-\")", "r.includes(\"-\")", "return xs.join(\"-\");"),
    ("(xs: string[]): int", "xs.length < 9 && xs.every(x => x.length < 9)", "r === xs.reduce((s, x) => s + x.length, 0)", "r === xs.length", "return xs.join(\"\").length;"),
    ("(xs: string[]): string", "xs.length === 1", "r === xs[0]", "r === \"\"", "return xs.join(\",\");"),
    ("(xs: int[]): string", "xs.length < 9", "xs.length > 0 || r === \"\"", "r !== \"0\"", "return xs.map(x => String(x)).join(\",\");"),
    ("(a: string, b: string): string", "a.length < 9 && b.length < 9", "r.length === a.length + b.length + 1", "r.length === a.length + b.length", "const both = [a, b]; return both.join(\" \");"),
    ("(a: string, b: string): string", "a.length < 9 && b.length < 9", "r === `${a} ${b}`", "r === a + b", "return [a, b].join(\" \");"),
    ("(a: string, n: int): string", "a.length < 9", "r === a + \"-\" + String(n) + \"-\" + \"x\"", "r === a", "return [a, String(n), \"x\"].join(\"-\");"),
    ("(xs: string[]): string", "xs.length < 9 && xs.every(x => x.length < 9)", "r === \"\" || r.length > 0", "r !== \"\"", "return xs.filter(x => x.length > 2).join(\"; \");"),
];

fn code(takes: &str, given: &str, claim: &str, body: &str) -> String {
    format!("export function f{takes} {{ requires({given}); ensures(r => {claim}); {body} }}")
}

#[test]
fn parts_of_texts_are_known() {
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
        assert!(!r.ok(), "{code}");
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn other_forms_are_refused() {
    for body in [
        "const p = s.split(\"\"); return s;",
        "const p = s.split(t); return s;",
        "const p = s.split(/,/); return s;",
        "const p = s.split(\",\", 2); return s;",
        "return xs.join(t);",
        "return xs.join();",
        "return [1, 2].join(\",\");",
        "return s === \"\" ? s : s.split(\",\")[0]!;",
        "return xs.map(x => xs.join(\",\")).join(\",\");",
    ] {
        let code = format!("import {{ ensures }} from \"./proofonce.ts\";\nexport function f(s: string, t: string, xs: string[]): string {{ ensures(r => true); {body} }}");
        assert!(front::parse(&code).is_err(), "{body}");
    }
}

/// The body of `do` is translated twice, and each round has lists of its own.
#[test]
fn every_round_of_a_loop_makes_its_own_lists() {
    for (first, count, made) in [
        ("xyz", 3, "n = t.split(\",\").join(\"+\").length;"),
        ("a,b,c", 3, "const p = t.split(\",\").toReversed(); n = p.length;"),
        ("a,b,c", 3, "n = 0; for (const p of t.split(\",\")) { n = n + 1; }"),
        ("a,b,c", 3, "n = 0; for (const p of t.split(\",\").filter(x => x !== \"\")) { n = n + 1; }"),
        ("a,b,c", 5, "n = t.split(\",\").map(x => x).join(\"+\").length;"),
        ("abc", 5, "n = [t, \"x\"].join(\"+\").length;"),
    ] {
        let code = |claim: String| format!("import {{ invariant, decreases }} from \"./proofonce.ts\";
            export function f(s: string): int {{ requires(s === \"{first}\"); ensures(r => {claim}); let t = s; let n = 0; let i = 0;
            do {{ decreases(() => 2 - i); invariant(() => i >= 0 && i <= 2 && (i === 0 ? t === \"{first}\" : t === \"a\")); {made} t = \"a\"; i = i + 1; }} while (i < 2); return n; }}");
        let r = report(&code(format!("r === {count}")));
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{made}");
    }
}

/// A small function that knows a list as it is now is never used with a list that has
/// changed.
#[test]
fn functions_in_a_function_do_not_keep_old_lists() {
    for (made, changed) in [
        ("[s]", "o.push(\"y\");"),
        ("s.split(\",\")", "o.push(\"y\");"),
        ("[s]", "if (s === \"a\") { o.push(\"y\"); }"),
        ("[s, \"b\"]", "o.reverse();"),
        ("[s, \"b\"]", "o.sort((a, b) => a.length - b.length);"),
    ] {
        for asked in ["o.join(\"-\")", "String(o.join(\"-\").length)"] {
            refused(&format!("export function f(s: string): string {{ ensures(r => r === s); const o = {made}; const g = (): string => {asked}; {changed} return g(); }}"));
        }
    }
    let r = report("export function f(s: string): string { requires(s.length < 99); ensures(r => r.length === s.length + 2); const o = [s]; o.push(\"y\"); const g = (): string => o.join(\"-\"); return g(); }");
    assert!(r.ok(), "{r:?}");
    let r = report("export function f(s: string, t: string): string { ensures(r => r === s + \"-\" + t); const o = [s]; o.push(t); return o.join(\"-\"); }");
    assert!(r.ok(), "{r:?}");
    let r = report("export function f(s: string, t: string): string { ensures(r => r === s + \"-\" + t); const o = [s]; o.push(t); o.push(s); return o.join(\"-\"); }");
    assert!(matches!(r.problems[0].verdict, Verdict::Refuted(_)), "{r:?}");
    refused("export function f(xs: string[], ys: string[]): boolean { ensures(r => r); const g = (): string => ys.join(\"-\"); return xs.every(x => x !== g()); }");
}

fn refused(code: &str) {
    let code = format!("import {{ ensures }} from \"./proofonce.ts\";\n{code}");
    assert!(front::parse(&code).is_err(), "{code}");
}

/// Each list has twice as many places as the one before.
#[test]
fn lists_that_double_again_and_again_come_to_an_end() {
    let lines: String = (1..=16).map(|i| format!("const a{i} = [...a{0}, ...a{0}]; ", i - 1)).collect();
    let start = std::time::Instant::now();
    let r = report(&format!("export function f(s: string): int {{ ensures(r => r === 131072); const a0 = [s, \"b\"]; {lines} return a16.length; }}"));
    assert!(r.ok(), "{r:?}");
    let r = report(&format!("export function f(s: string): string {{ ensures(r => r === \"q\"); const a0 = [s, \"b\"]; {lines} return a16.join(\"-\"); }}"));
    assert!(!r.ok());
    assert!(start.elapsed().as_secs() < 30);
}
