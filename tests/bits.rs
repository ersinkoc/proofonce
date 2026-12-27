//! `&`, `|`, `^`, `~` and shifts, which JavaScript does with 32 bits.

use proofonce::ast::Bits;
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures } from \"./proofonce.ts\";
enum Can { Read = 1, Write = 2, Share = 4, Admin = 8 }
const READ = 1;
const WRITE = 1 << 1;
";

fn report(code: &str) -> Report {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    verify(&p, 0, &mut Smt::new(None))
}

/// What it takes and gives, its `requires`, a claim that holds, one that does not, and
/// the code.
const CASES: [(&str, &str, &str, &str, &str); 38] = [
    ("(n: int): boolean", "true", "r === (n % 2 !== 0)", "r === (n % 2 === 1)", "return (n & 1) === 1;"),
    ("(p: int): int", "true", "(r & 2) !== 0", "(r & 1) !== 0", "return p | 2;"),
    ("(p: int): int", "true", "(r & 2) === 0", "(r & 1) === 0", "return p & ~2;"),
    ("(p: int): int", "p >= 0 && p < 16", "(r & 1) === (p & 1) && (r & 4) === 4", "r === p", "return p | 4;"),
    ("(p: int): int", "p >= 0 && p < 16", "(p & 4) === 0 ? r === p + 4 : r === p - 4", "r > p", "return p ^ 4;"),
    ("(p: int): boolean", "true", "!r || (p & Can.Write) !== 0", "r === ((p & Can.Write) !== 0)", "return (p & (Can.Read | Can.Write)) === (Can.Read | Can.Write);"),
    ("(p: int, can: int): boolean", "p >= 0 && p < 1000 && can >= 0 && can < 1000", "r", "!r", "const q = p | can; return (q & can) === can;"),
    ("(p: int, can: int): int", "p >= 0 && p < 1000 && can >= 0 && can < 1000", "r === 0", "r === p", "const q = p & ~can; return q & can;"),
    ("(p: int, can: int): int", "p >= 0 && p < 1000 && can >= 0 && can < 1000", "r <= p && r <= can && r >= 0", "r === can", "return p & can;"),
    ("(p: int, can: int): int", "p >= 0 && p < 1000 && can >= 0 && can < 1000", "r >= p && r >= can && r <= p + can", "r === p + can", "return p | can;"),
    ("(a: int, b: int): boolean", "a >= -9 && a < 9 && b >= -9 && b < 9", "r", "!r", "return (a ^ b) === (b ^ a) && (a & b) === (b & a) && (a | b) === (b | a);"),
    ("(n: int): int", "n >= 0 && n < 1000", "r === Math.floor(n / 2)", "r === n", "return n >> 1;"),
    ("(n: int): int", "n >= 0 && n < 1000", "r === n * 8", "r === n", "return n << 3;"),
    ("(n: int): int", "true", "r >= 0", "r === n", "return n >>> 0;"),
    ("(n: int): int", "n >= 0 && n < 2147483648", "r === n", "r === 0", "return n | 0;"),
    ("(n: int): int", "n === 4294967296 + 5", "r === 5", "r === n", "return n | 0;"),
    ("(n: int): int", "n === 2147483648", "r === -2147483648", "r === n", "return n | 0;"),
    ("(n: int): int", "n > -1000 && n < 1000", "r === -n - 1", "r === -n", "return ~n;"),
    ("(n: int): int", "true", "r === n % 256 || n < 0", "r === n % 256", "return n & 255;"),
    ("(n: int): int", "true", "r >= 0 && r <= 15", "r > 0", "return (n >> 4) & 0xf;"),
    ("(r: int, g: int, b: int): int", "r >= 0 && r < 256 && g >= 0 && g < 256 && b >= 0 && b < 256", "v >= 0 && v < 16777216 && (v & 255) === b", "(v & 255) === g", "return (r << 16) | (g << 8) | b;"),
    ("(k: int): int", "k >= 0 && k < 5", "r > 0 && r <= 16", "r <= 8", "return 1 << k;"),
    ("(n: int, k: int): int", "n >= 0 && n < 100 && k >= 0 && k < 5", "r >= 0 && r <= n", "r < n", "return n >> k;"),
    ("(p: int): int", "p === 5", "r === 7", "r === 5", "let q = p; q |= WRITE; return q;"),
    ("(p: int): int", "p === 7", "r === 5", "r === 7", "let q = p; q &= ~WRITE; return q;"),
    ("(p: int): boolean", "true", "r === ((p & Can.Admin) !== 0 || (p & Can.Write) !== 0)", "r === ((p & Can.Admin) !== 0)", "return (p & (Can.Write | Can.Admin)) !== 0;"),
    ("(n: int): int", "n < 0 && n > -100", "r < 0", "r === 0", "return n >> 2;"),
    ("(n: int): int", "n === -8", "r === 4294967288", "r === 8", "return n >>> 0;"),
    ("(p: int): int", "true", "(r & Can.Read) !== 0 || (p & Can.Write) === 0", "(r & Can.Read) !== 0", "return (p & WRITE) !== 0 ? p | READ : p;"),
    ("(n: int): int", "true", "r === 0", "r === 1", "return n ^ n;"),
    ("(p: int, can: int): int", "p >= 0 && p < 16 && can >= 0 && can < 16", "r < 16 && (r & can) === can && (r & p) === p", "r < 15", "return p | can;"),
    ("(p: int, can: int): int", "p >= 0 && p < 16 && can >= 0 && can < 16", "(r ^ can) === p", "(r ^ p) === p", "return p ^ can;"),
    ("(p: int, can: int): int", "true", "(r & can) === 0", "(r & p) === 0", "return p & ~can;"),
    ("(n: int): boolean", "n > 0 && n < 1000", "(n !== 6 || !r) && (n !== 64 || r)", "n !== 64 || !r", "return (n & (n - 1)) === 0;"),
    ("(a: int, b: int): int", "a >= 0 && a < 1000 && b >= 0 && b < 1000", "r === a + b", "r === a - b", "return (a ^ b) + 2 * (a & b);"),
    ("(a: int, b: int, c: int): boolean", "true", "r", "!r", "return (a & (b | c)) === ((a & b) | (a & c));"),
    ("(n: int, k: int): int", "n >= 0 && n < 256 && k >= 0 && k < 8", "r === 0 || r === 1", "r === 0", "return (n >> k) & 1;"),
    ("(n: int, k: int): int", "n >= 0 && n < 256 && k >= 0 && k < 8", "((r >> k) & 1) === 1", "r > n", "return n | (1 << k);"),
];

fn code(takes: &str, given: &str, claim: &str, body: &str) -> String {
    let name = if takes.starts_with("(r:") { "v" } else { "r" };
    format!("export function f{takes} {{ requires({given}); ensures({name} => {claim}); {body} }}")
}

#[test]
fn bits_are_known() {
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
        assert!(!r.ok() && r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn numbers_are_cut_to_32_bits() {
    for (op, a, b, want) in [
        (Bits::And, -1, 255, 255),
        (Bits::Or, 1 << 32, 1, 1),
        (Bits::Xor, 5, -1, -6),
        (Bits::Left, 1, 31, -2147483648),
        (Bits::Left, 3, 33, 6),
        (Bits::Right, -8, 1, -4),
        (Bits::Unsigned, -1, 0, 4294967295),
        (Bits::Unsigned, -1, 28, 15),
    ] {
        assert_eq!(op.of(a, b), want);
    }
}

/// What is known about a number is only followed so far.
#[test]
fn long_chains_do_not_overflow_the_stack() {
    let r = report(&format!("export function f(a: int, b: int): int {{ ensures(r => true); let x = a & b; {} return x; }}", "x = x ^ 1; ".repeat(3000)));
    assert!(r.ok(), "{r:?}");
}

#[test]
fn sums_of_masked_items_stay_in_range() {
    let r = report("export function f(xs: int[]): int { requires(xs.length < 5); ensures(r => r >= 0 && r <= 28); return xs.reduce((s, x) => s + (x & 7), 0); }");
    assert!(r.ok(), "{r:?}");
}
