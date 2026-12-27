//! `slice` and `substring` of texts.

use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

fn report(code: &str) -> Report {
    let head = "import { type int, requires, ensures } from \"./proofonce.ts\";\n";
    let p = front::parse(&format!("{head}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

/// Each with a claim that holds and one that does not.
const CASES: [(&str, &str, &str, &str); 52] = [
    ("(s: string, n: int): string", "r.length <= n", "r.length < n", "requires(n >= 1); if (s.length <= n) return s; return s.slice(0, n - 1) + \"…\";"),
    ("(s: string): string", "r.length === s.length", "r.length === s.length + 1", "requires(s.length > 0); return \"X\" + s.slice(1);"),
    ("(s: string): string", "r.length <= 4 && s.endsWith(r)", "r.length === 4", "return s.slice(-4);"),
    ("(s: string): string", "s.length < 4 || r.length === 4", "r.length < 4", "return s.slice(-4);"),
    ("(s: string, a: int, b: int): string", "r.length <= s.length && s.includes(r)", "s.startsWith(r)", "return s.slice(a, b);"),
    ("(s: string, a: int, b: int): string", "r.length <= s.length && s.includes(r)", "s.endsWith(r)", "return s.substring(a, b);"),
    ("(s: string, a: int, b: int): boolean", "r", "!r", "return s.substring(a, b) === s.substring(b, a);"),
    ("(s: string, a: int): boolean", "r", "!r", "return s.substring(a) === s.slice(Math.max(a, 0));"),
    ("(s: string): string", "r === s", "r !== s", "return s.slice();"),
    ("(s: string, n: int): string", "r === s", "r === \"\"", "requires(n >= 0 && n <= s.length); return s.slice(0, n) + s.slice(n);"),
    ("(s: string, t: string): string", "r === t", "r === s", "requires(s.length + t.length < 1000); return (s + t).slice(s.length);"),
    ("(s: string, t: string): string", "r === s", "r === t", "requires(s.length + t.length < 1000); return (s + t).slice(0, s.length);"),
    ("(s: string): string", "r === \"\"", "r === s", "return s.slice(3, 2);"),
    ("(s: string): string", "r === \"\"", "r !== \"\"", "return s.slice(s.length);"),
    ("(s: string): string", "r === s[0]", "r === \"a\"", "requires(s.length > 0); return s.slice(0, 1);"),
    ("(s: string): string", "r === s.charAt(2)", "r === s.charAt(1)", "return s.slice(2, 3);"),
    ("(s: string): boolean", "r", "!r", "requires(s.length > 5); return s.slice(2)[1] === s[3];"),
    ("(s: string): boolean", "r === s.startsWith(\"ab\")", "r === s.endsWith(\"ab\")", "return s.slice(0, 2) === \"ab\";"),
    ("(s: string): boolean", "r === s.startsWith(\"--\")", "r", "return s.slice(0, 5).startsWith(\"--\");"),
    ("(s: string): string", "!s.startsWith(\"#\") || r.length === s.length - 1", "r.length < s.length", "return s.startsWith(\"#\") ? s.slice(1) : s;"),
    ("(k: \"2024-05\" | \"2023-11\"): string", "r === \"05\" || r === \"11\"", "r === \"05\"", "return k.slice(5);"),
    ("(k: \"2024-05\" | \"2023-11\"): string", "r === \"05\" || r === \"11\"", "r === \"11\"", "return k.slice(-2);"),
    ("(s: string): string", "r === \"é\" && s === s", "r === \"d\"", "return \"idée\".slice(2, -1);"),
    ("(s: string): int", "r === 1", "r === 2", "requires(s.length > 5); return \"a😀b\".slice(1, 2).length;"),
    ("(xs: string[]): string[]", "r.length === xs.length && r.every(x => x.length <= 3)", "r.every(x => x.length < 3)", "return xs.map(x => x.slice(0, 3));"),
    ("(s: string, n: int): string", "r.length <= 8", "r.length === 8", "return s.trim().slice(0, 8).toLowerCase() === \"\" ? \"none\" : s.slice(n, n).padStart(8, \"*\");"),
    ("(s: string): string", "s.includes(\":\") ? !r.includes(\":\") && s.startsWith(r) : r === s", "r === s", "const i = s.indexOf(\":\"); return i === -1 ? s : s.slice(0, i);"),
    ("(s: string): string", "!s.includes(\":\") || r.length < s.length && s.endsWith(r)", "!r.includes(\":\")", "const i = s.indexOf(\":\"); return s.slice(i + 1);"),
    ("(s: string, t: string): boolean", "r === s.includes(t)", "r !== s.includes(t)", "return s.indexOf(t) >= 0;"),
    ("(s: string, t: string): boolean", "r === s.startsWith(t)", "r !== s.startsWith(t)", "return s.indexOf(t) === 0;"),
    ("(s: string, t: string): int", "r >= -1 && r <= s.length", "r < s.length", "return s.indexOf(t);"),
    ("(s: string): string", "r === \"@\"", "r === s", "requires(s.includes(\"@\")); return s[s.indexOf(\"@\")]!;"),
    ("(k: \"a=1\" | \"bc=22\"): int", "r === 1 || r === 2", "r === 1", "return k.indexOf(\"=\");"),
    ("(s: string): int", "r === 3", "r === 2", "return \"a😀b\".indexOf(\"b\") + s.indexOf(\"\");"),
    ("(s: string): string", "r === s", "r !== s", "requires(s.includes(\"--\")); const i = s.indexOf(\"--\"); return s.slice(0, i) + s.slice(i);"),
    ("(s: string): string", "!s.includes(\"--\") || r === \"--\"", "r === \"--\"", "const i = s.indexOf(\"--\"); return s.slice(i, i + 2);"),
    ("(n: int): string", "r.length === n && (n === 0 || r.startsWith(\"*\"))", "r.startsWith(\"*\")", "requires(n >= 0 && n < 1000); return \"*\".repeat(n);"),
    ("(card: string): string", "r.length === card.length || card.length < 4", "r.length === card.length + 1", "requires(card.length < 1000); return \"*\".repeat(Math.max(0, card.length - 4)) + card.slice(-4);"),
    ("(s: string): string", "r === \"\"", "r === s", "return s.repeat(0);"),
    ("(s: string): string", "r === s", "r === \"\"", "return s.repeat(1);"),
    ("(k: \"a\" | \"bc\"): string", "r === \"aaa\" || r === \"bcbcbc\"", "r === \"aaa\"", "return k.repeat(3);"),
    ("(s: string, n: int): string", "r.length === s.length * n", "r.length === n", "requires(n >= 0 && n < 100 && s.length < 100); return s.repeat(n);"),
    ("(s: string): string", "!r.includes(\"-\") && r.length === s.length", "!r.includes(\"_\")", "return s.replaceAll(\"-\", \"_\");"),
    ("(s: string): string", "!r.includes(\" \") && r.length <= s.length", "r.length < s.length", "return s.replaceAll(\" \", \"\");"),
    ("(s: string): string", "s.includes(\"ab\") || r === s", "!r.includes(\"ab\")", "requires(s.length < 1000); return s.replaceAll(\"ab\", \"xaby\");"),
    ("(s: string): string", "r.length >= s.length && r.length <= 2 * s.length", "r.length === s.length", "requires(s.length < 1000); return s.replaceAll(\"&\", \"++\");"),
    ("(s: string): string", "!s.includes(\"/\") ? r === s : r.length === s.length - 1", "!r.includes(\"/\")", "return s.replace(\"/\", \"\");"),
    ("(s: string): string", "r === s || r.includes(\"b\")", "r === s", "return s.replace(\"a\", \"b\");"),
    ("(s: string): string", "!s.startsWith(\"http:\") || r.startsWith(\"https:\")", "r.startsWith(\"https:\")", "requires(s.length < 1000); return s.replace(\"http:\", \"https:\");"),
    ("(k: \"a-b-c\" | \"-\"): string", "r === \"a.b.c\" || r === \".\"", "r === \".\"", "return k.replaceAll(\"-\", \".\");"),
    ("(k: \"a-b-c\" | \"-\"): string", "r === \"ab-c\" || r === \"\"", "r === \"\"", "return k.replace(\"-\", \"\");"),
    ("(s: string): string", "r === \"é.é\"", "r === \"é-é\"", "requires(s === \"é😀é\"); return s.replaceAll(\"😀\", \".\");"),
];

#[test]
fn slices_of_texts_are_proved() {
    for (takes, right, _, body) in CASES {
        let code = format!("export function f{takes} {{ ensures(r => {right}); {body} }}").replace("requires(", "REQ(");
        let code = contract_first(&code);
        let r = report(&code);
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

#[test]
fn wrong_claims_about_slices_are_refuted() {
    for (takes, _, wrong, body) in CASES {
        let code = contract_first(&format!("export function f{takes} {{ ensures(r => {wrong}); {body} }}").replace("requires(", "REQ("));
        let r = report(&code);
        assert!(!r.ok(), "{code}");
        // The tool does not run code that makes a half of a letter.
        assert!(code.contains('😀') || r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

/// Moves `requires` in front of `ensures`.
fn contract_first(code: &str) -> String {
    let Some(at) = code.find("REQ(") else { return code.to_string() };
    let end = at + code[at..].find("; ").unwrap() + 2;
    let brace = code.find("{ ensures").unwrap() + 2;
    format!("{}requires({}{}{}", &code[..brace], &code[at + 4..end], &code[brace..at], &code[end..])
}

#[test]
fn other_slices_are_refused() {
    for body in ["return s?.slice(1);", "return s.slice(1, 2, 3);", "return s.slice(\"1\");", "return s.substr(1);", "return s.replace(s, \"a\");", "return s.replace(\"a\", \"$&\");", "return s.replaceAll(\"\", \"a\");", "return s.replace(/a/g, \"b\");"] {
        let code = format!("import {{ ensures }} from \"./proofonce.ts\";\nexport function f(s: string): string {{ ensures(r => true); {body} }}");
        assert!(front::parse(&code).is_err(), "{body}");
    }
}

/// Each call in a chain is only looked at once.
#[test]
fn long_chains_take_no_time() {
    let code = format!("export function f(s: string): string {{ ensures(r => s.endsWith(r)); return s{}; }}", ".slice(1)".repeat(30));
    let start = std::time::Instant::now();
    report(&code);
    assert!(start.elapsed().as_secs() < 30);
}

/// It throws for these.
#[test]
fn texts_are_not_repeated_less_than_0_times() {
    let r = report("export function f(s: string, n: int): string { requires(n < 9); ensures(r => true); return s.repeat(n); }");
    assert!(r.problems.iter().any(|p| p.fail == proofonce::ast::Fail::Repeat && matches!(p.verdict, Verdict::Refuted(_))), "{r:?}");
}
