//! Parameters that are objects.

use proofonce::ast::Fail;
use proofonce::add::{Added, Options, add};
use proofonce::front;
use proofonce::smt::Smt;
use proofonce::verify::{Report, Verdict, verify};

const HEAD: &str = "import { type int, requires, ensures, invariant, idiv } from \"./proofonce.ts\";\n";

fn reports(code: &str) -> Vec<Report> {
    let p = front::parse(&format!("{HEAD}{code}")).unwrap_or_else(|d| panic!("{d:?}\n{code}"));
    let mut smt = Smt::new(None);
    (0..p.funcs.len()).map(|i| verify(&p, i, &mut smt)).collect()
}

fn proved(code: &str) {
    for r in reports(code) {
        assert!(r.ok(), "{r:?}\n{code}");
    }
}

fn refused(code: &str, why: &str) {
    match front::parse(&format!("{HEAD}{code}")) {
        Ok(_) => panic!("accepted: {code}"),
        Err(d) => assert!(d.iter().any(|d| d.msg.contains(why)), "{d:?}\n{code}"),
    }
}

fn whole(code: &str) -> Added {
    add(code, Options { int: true, ..Options::default() }, &mut Smt::new(None)).unwrap()
}

#[test]
fn fields_are_read_in_every_form() {
    proved("interface P { age: int } interface O { price: int; count: int; who: P }
function a(o: O): int { ensures(r => r === o.price); return o.price; }
function b({ price: p, who: { age } }: O): boolean { ensures(r => r === (p > age)); return p > age; }
function c({ who }: O): int { ensures(r => r === who.age); return d(who); }
function d(p: Readonly<P>): int { ensures(r => r === p.age); const { age } = p; return age; }
function e(o: { deep: { x: int } }): int { ensures(r => r === o.deep.x); let { x } = o.deep; return (o.deep).x; }
type Yes = boolean;
function f(o: { yes: Yes }): boolean { ensures(r => r === !o.yes); return !o.yes; }");
}

/// The order of fields says nothing, and neither does the name of the type.
#[test]
fn objects_are_passed_on_by_field_name() {
    let types = "interface A { x: int; y: int; name: string } interface B { y: int; z: boolean; x: int; name: string }\n";
    let minus = "function minus(a: A): int { requires(a.x === 5 && a.y === 3); ensures(r => r === a.x - a.y); return a.x - a.y; }\n";
    let call = |x: &str| format!("{types}{minus}function f(b: B): int {{ requires(b.x === {x} && b.y === 3); ensures(r => r === 2); return minus(b); }}");
    proved(&call("5"));
    assert!(!reports(&call("3"))[1].ok());
    refused(
        "interface A { x: int } interface B { x: boolean } function g(a: A): int { ensures(r => r === a.x); return a.x; }
function f(b: B): int { ensures(r => true); return g(b); }",
        "`b.x` has another type here",
    );
    refused(
        "interface A { x: int } interface B { x: number } function g(a: A): int { ensures(r => r === a.x); return a.x; }
function f(b: B): int { ensures(r => true); return g(b); }",
        "`b.x`: `number` may be fractional",
    );
    refused(
        "interface A { x: int } interface B { y: int } function g(a: A): int { ensures(r => r === a.x); return a.x; }
function f(b: B): int { ensures(r => true); return g(b); }",
        "`b.x` does not exist here",
    );
}

/// An unsupported field is only a problem for those who use it.
#[test]
fn unsupported_fields_can_be_around() {
    let ty = "class C { x = 1 } enum E { A = 'ab'.length } interface Node { next: Node; v: int } interface Twice { a: int } interface Twice { b: int }
type G<T> = { a: T };
interface O { ok: int; name: string; list: int[]; note?: Date; n: number; un: int | boolean; c: C; e: E; node: Node; g: G<int>; twice: Twice; f(): int; __proto__: int; get got(): int; other: Elsewhere }\n";
    proved(&format!("{ty}function f(o: O): int {{ ensures(r => r === o.ok); return o.ok; }}
function g(o: O): int {{ ensures(r => r === o.node.v); return f(o) === o.ok ? o.node.v : o.node.v; }}"));
    for (field, why) in [
        ("name", "expected `int`"),
        ("list", "a list can only be used"),
        ("note", "`Date` is not declared"),
        ("n", "`number` may be fractional"),
        ("un", "supported types"),
        ("c.x", "`C` is not a plain object type"),
        ("e", "the values of an `enum`"),
        ("node.next.v", "`Node` contains itself"),
        ("g.a", "generic types"),
        ("twice.a", "declared more than once"),
        ("got", "methods and accessors"),
        ("__proto__", "called `__proto__`"),
        ("other.x", "`Elsewhere` is not declared in this file"),
        ("missing", "no field `missing`"),
        ("ok.x", "only objects have fields"),
    ] {
        refused(&format!("{ty}function f(o: O): int {{ ensures(r => true); return o.{field}; }}"), why);
    }
}

#[test]
fn inherited_fields_can_be_replaced() {
    let ty = "interface Base { a: int; b: string } interface O extends Base { b: int }\n";
    proved(&format!("{ty}function f(o: O): int {{ requires(o.a < 5 && o.b < 5 && o.a > 0 && o.b > 0); ensures(r => r === o.a + o.b); return o.a + o.b; }}"));
    refused("interface O extends Missing { b: int } function f(o: O): int { ensures(r => true); return o.b; }", "`Missing` is not declared");
    refused("class Base { b: int = 1 } interface O extends Base { a: int } function f(o: O): int { ensures(r => true); return o.a; }", "not a plain object type");
}

/// Two parameters may be the same object, so a write to one would be seen
/// through the other.
#[test]
fn objects_are_never_written_to() {
    let f = |body: &str| format!("interface O {{ a: int; p: {{ x: int }} }} function f(o: O, q: O): int {{ ensures(r => true); {body} return o.a; }}");
    for write in ["q.a = 1;", "q.a += 1;", "q.a++;", "--q.p.x;"] {
        refused(&f(write), "fields cannot be changed");
    }
    for (body, why) in [
        ("for (const o2 of [o]) {}", "only a list"),
        ("const c = o.p; c.x = 1;", "fields cannot be changed"),
        ("const { p } = o; p.x++;", "fields cannot be changed"),
        ("const c = { ...o }; c.a = 1;", "fields cannot be changed"),
        ("const { p } = o; { const p = 1; }", "already the name of an object"),
        ("const { a = 1 } = o;", "needs no default value"),
        ("const { a, ...rest } = o;", "`...`"),
        ("const { [\"a\"]: b } = o;", "computed"),
        ("if (o === q) { return 1; }", "an object cannot be used here"),
        ("o[\"a\"] = 1;", "fields cannot be changed"),
        ("if (o?.a === 1) { return 1; }", "never missing here"),
        ("if (true) { const o = 1; }", "already the name of an object"),
        ("const { a: q } = o;", "already declared"),
        ("delete o.a;", "not supported"),
    ] {
        refused(&f(body), why);
    }
    proved("interface O { a: int } function g(o: O): int { ensures(r => r === o.a); return o.a; } function f(a: int): int { ensures(r => r === a); return g({ a }); }");
    proved("interface O { a: int } function f(o: O): O { ensures(r => r.a === o.a); return o; }");
    refused("interface O { a: int } function f({ a }: O, a: int): int { ensures(r => true); return a; }", "duplicate");
}

/// A name written into the source has to mean the parameter there.
#[test]
fn loops_over_a_field_get_their_invariants() {
    let code = format!("{HEAD}interface O {{ size: int; name: string }}
function f(o: O): int {{
  requires(o.size >= 0);
  ensures(r => r === o.size);
  let n = 0;
  for (let i = 0; i < o.size; i++) {{
    n += 1;
  }}
  return n;
}}");
    let p = front::parse(&code).unwrap();
    let mut smt = Smt::new(None);
    let edits = proofonce::suggest::suggest(&code, &p, 0, &mut smt);
    assert!(!edits.is_empty());
    let fixed = proofonce::suggest::apply(&code, &edits);
    assert!(verify(&front::parse(&fixed).unwrap(), 0, &mut smt).ok(), "{fixed}");
}

#[test]
fn whole_numbers_are_converted_where_they_are_used() {
    let code = "export interface Line { price: number; count: number; name: string; weight: number; spare: number }
interface Other { a: number }
type Cents = number;
const sample = { weight: 1.5 };
export function total(line: Line): number { return line.price * line.count; }
export function free(r: Line): boolean { return r.price === 0; }
export function heavy(line: Line): boolean { return line.weight > 10; }
function pack({ count }: Line, size: Cents): number { return Math.floor(count / size); }
export function name(line: Line): string { return line.name; }
";
    let added = whole(code);
    let s = &added.source;
    for line in [
        "{ price: int; count: int; name: string; weight: number; spare: number }",
        "interface Other { a: number }",
        "type Cents = int;",
        "requires(isInt(line.price, line.count));",
        "requires(isInt(line.price * line.count));",
        "requires(isInt(r.price));",
        "requires(size !== 0);",
        "import { type int, requires, isInt } from",
    ] {
        assert!(s.contains(line), "{line}\n{s}");
    }
    // Only code in this file could call it, and nothing does.
    assert!(!s.contains("isInt(count"), "{s}");
    let why = |name: &str| &added.skipped.iter().find(|f| f.0 == name).unwrap().1;
    assert!(why("heavy").ends_with("this file sets `weight` to 1.5"), "{}", why("heavy"));
    assert!(why("name").contains("nothing simple"));

    // Without the word of the user nothing changes, but it is offered.
    let asked = add(code, Options::default(), &mut Smt::new(None)).unwrap();
    assert_eq!(asked.source, code);
    let mut unclear = asked.unclear.clone();
    unclear.sort();
    assert_eq!(unclear, ["free", "pack", "total"]);
}

/// Types written in place follow the same rules.
#[test]
fn fields_that_are_not_read_stay_as_they_are() {
    let f = "export function f(o: { used: number; unused: number }, n: number): number { return Math.max(o.used, n); }\n";
    let added = whole(f);
    assert!(added.source.contains("f(o: { used: int; unused: number }, n: int): int {"), "{}", added.source);
    let f = "import { type int } from \"proofonce\";
export function f(o: { used: int; unused: number }): int { return Math.max(o.used, 0); }\n";
    let plain = add(f, Options::default(), &mut Smt::new(None)).unwrap();
    assert_eq!((plain.done.len(), plain.unclear.len()), (1, 0));
}

/// A guard would make each of these calls throw.
#[test]
fn traces_of_fractions_are_seen_through_aliases() {
    let field = "type Amount = number; type Price = Amount; interface O { price: Price }\nexport function f(o: O): boolean { return o.price > 0; }\n";
    for code in [
        "type N = number;\nexport function f(x: N): boolean { return x > 0; }\nf(1.5);\n".to_string(),
        "type N = number;\nconst half: N = 0.5;\nexport function f(x: N): boolean { return x > 0; }\nf(half);\n".to_string(),
        format!("{field}const sample: O = {{ price: 1.5 }};\nf(sample);\n"),
        format!("{field}const sample: O = {{ \"price\": -1.5 }};\nf(sample);\n"),
        format!("{field}const sample: O = {{ price: 0 }};\nsample[\"price\"] = 1.5;\nf(sample);\n"),
        format!("{field}const sample: O = {{ price: 0 }};\n(sample as O).price = 1.5;\nf(sample);\n"),
    ] {
        let added = whole(&code);
        assert!(added.done.is_empty(), "{}", added.source);
        assert_eq!(added.source, code);
    }
    assert_eq!(whole(field).done.len(), 1);
}

/// One function that cannot be handled must not keep the others from it, and
/// types that nobody needs changed stay as they are.
#[test]
fn types_do_not_get_in_the_way_of_other_functions() {
    let code = "interface L { price: number; tag: string }
export function tag(l: L): string { return l.tag; }
export function price(l: L): number { return l.price / 3; }
export function half(a: number, b: number): number { return Math.floor(a / b); }
";
    let added = whole(code);
    assert_eq!(added.done.len(), 1);
    assert!(added.source.contains("interface L { price: number; tag: string }"), "{}", added.source);
    let typed = "import { type int } from \"proofonce\";
interface L { price: number }
export function price(l: L): boolean { return l.price > 3; }
export function half(a: int, b: int): int { return Math.floor(a / b); }
";
    let plain = add(typed, Options::default(), &mut Smt::new(None)).unwrap();
    assert_eq!((plain.done.len(), &plain.unclear[..]), (1, &["price".to_string()][..]));
    assert!(plain.source.contains("price: number"));
}

/// An import can give a well-known name another meaning.
#[test]
fn imported_types_are_not_taken_for_others() {
    let f = "interface O { a: int }\nfunction f(o: Readonly<O>): int { ensures(r => r === o.a); return o.a; }";
    proved(f);
    refused(&format!("import type {{ Readonly }} from \"./types.ts\";\n{f}"), "generic types");
    let g = "function f(o: O): int { ensures(r => r === o.a); return o.a; }";
    refused(&format!("import {{ type P as O }} from \"./types.ts\";\n{g}"), "`O`: other files cannot be looked up here");
    refused(&format!("import O from \"./types.ts\";\ninterface O {{ a: int }}\n{g}"), "declared more than once");
}

/// Small files must not take forever.
#[test]
fn types_and_calls_that_multiply_end_soon() {
    let mut empty = "interface E0 {}\n".to_string();
    let mut deep = "interface D0 { a: int }\n".to_string();
    let mut calls = "interface O { a: int }\nfunction f0(o: O): int { ensures(r => true); return o.a; }\n".to_string();
    for i in 1..40 {
        let j = i - 1;
        empty += &format!("interface L{i} extends E{j} {{}} interface R{i} extends E{j} {{}} interface E{i} extends L{i}, R{i} {{}}\n");
        deep += &format!("interface D{i} {{ x: D{j}; y: D{j} }}\n");
        calls += &format!("function f{i}(o: O): int {{ ensures(r => true); return f{j}(o) > 0 ? f{j}(o) : f{j}(o); }}\n");
    }
    refused(&format!("{empty}function f(e: E39): int {{ ensures(r => true); return 1; }}"), "of this size");
    front::parse(&format!("{HEAD}{deep}function f(d: D39): int {{ ensures(r => true); return 1; }}")).ok();
    let p = front::parse(&format!("{HEAD}{calls}")).unwrap();
    assert_eq!(p.relevant_params(39), [true]);
}

/// Conditions could not be written with such names.
#[test]
fn field_names_that_are_not_plain_are_refused() {
    let head = "import { type int } from \"proofonce\";\n";
    for (ty, take) in [
        ("{ \"my field\": int }", "\"my field\": x"),
        ("{ \"a.b\": int; a: { b: int } }", "\"a.b\": x"),
        ("{ 1: int }", "1: x"),
        ("{ \"a²\": int }", "\"a²\": x"),
        ("{ \"\": int }", "\"\": x"),
    ] {
        let code = format!("{head}type O = {ty};\nexport function f(o: O): int {{ const {{ {take} }} = o; return x * 2; }}
export function g({{ {take} }}: O): int {{ return x * 2; }}\nexport function h(n: int): int {{ return n * 2; }}\n");
        let added = add(&code, Options::default(), &mut Smt::new(None)).unwrap();
        assert_eq!(added.done.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(), ["h"]);
        assert!(added.skipped.iter().all(|s| s.1.contains("not a plain name")), "{:?}", added.skipped);
    }
}

#[test]
fn field_names_can_use_letters_of_any_language() {
    let code = "import { type int } from \"proofonce\";
interface Ürün { ücret: int; şişe2: int; \"a²\": int }
function g(ü: Ürün): int { return Math.floor(ü.ücret / ü.şişe2); }
export function f(ü: Ürün): int { return g(ü); }
";
    let added = add(code, Options::default(), &mut Smt::new(None)).unwrap();
    assert_eq!(added.source.matches("requires(ü.şişe2 !== 0);").count(), 2, "{}", added.source);
}

#[test]
fn the_field_that_was_the_reason_is_named() {
    let code = "interface O { weight: number; price: number; size: number }
const sample = { weight: 1.5, price: 2.5 };
export function f(o: O): boolean { return o.price > 0; }
export function g(o: O): boolean { return o.size > 0; }
";
    let added = whole(code);
    assert_eq!(added.done.len(), 1);
    assert!(added.skipped[0].1.ends_with("the field `price`; this file sets `price` to 2.5"), "{:?}", added.skipped);
}

/// The usual name for the result can be taken by an object.
#[test]
fn drafts_do_not_reuse_the_name_of_an_object() {
    let code = "import { type int } from \"proofonce\";
interface O { a: int; s: string }
export function f(r: O): int { return Math.max(r.a, 0); }
export function g(r: { s: string }, n: int): int { return Math.max(n, 0); }
";
    let added = add(code, Options::default(), &mut Smt::new(None)).unwrap();
    assert!(added.source.contains("draft(result => result >= r.a);"), "{}", added.source);
    assert_eq!(added.done.len(), 2);
    let all = "import { type int } from \"proofonce\";
interface O { a: int }
export function f(r: O, result: O, returned: O, r1: O): int { return Math.max(r.a, result.a, returned.a, r1.a); }
";
    let added = add(all, Options::default(), &mut Smt::new(None)).unwrap();
    assert!(added.source.contains("draft(r2 => r2 >= r1.a);"), "{}", added.source);
}

const SPLIT: &str = "interface Split { net: int; tax: int }
interface Pair { first: Split; big: boolean; kind: \"a\" | \"b\" }
function split(gross: int, rate: int): Split {
  requires(gross >= 0 && gross <= 1_000_000 && rate >= 0 && rate <= 100);
  ensures(r => r.net + r.tax === gross);
  ensures(({ net, tax }) => net >= 0 && tax >= 0);
  const tax = Math.floor((gross * rate) / 100);
  return { net: gross - tax, tax };
}
";

#[test]
fn objects_are_returned() {
    for code in [
        "function f(a: int): int { requires(a >= 0 && a <= 100); ensures(r => r === a); const s = split(a, 20); return s.net + s.tax; }",
        "function f(a: int): int { requires(a >= 0 && a <= 100); ensures(r => r <= a); const { net: n } = split(a, 20); return n; }",
        "function f(a: int): int { requires(a >= 0 && a <= 100); ensures(r => r >= 0); return split(a, 20).tax; }",
        "function f(a: int): Split { requires(a >= 0 && a <= 100); ensures(r => r.net + r.tax === a); return split(a, 5); }",
        "function f(a: int): Split { ensures(r => r.net === (a > 5 ? 1 : 2) && r.tax === 3); return a > 5 ? { net: 1, tax: 3 } : { tax: 3, net: 2 }; }",
        "function f(s: Split): Split { ensures(r => r.net === s.net && r.tax === 0); return { ...s, tax: 0 }; }",
        "function f(a: int): Pair { requires(a >= 0 && a <= 100); ensures(r => r.first.net + r.first.tax === a && r.big === (a > 50) && r.kind !== \"b\");
           const first = split(a, 1); return { first, big: a > 50, kind: \"a\" }; }",
        "function f(a: int): int { requires(a >= 0 && a <= 100); ensures(r => r === a); const p = { s: split(a, 1), n: 1 }; const { s } = p; const t: Split = s; return t.net + s.tax; }",
        "function g(s: Split): int { requires(s.net >= 0 && s.net < 9); ensures(r => r === s.net); return s.net; }
         function f(a: int): int { requires(a > 0 && a < 9); ensures(r => r === a); return g({ net: a, tax: 1 }); }",
        "function f(a: int): { ok: boolean; at: int } { ensures(r => r.ok || r.at === -1); if (a < 0) return { ok: false, at: -1 }; return { ok: true, at: a }; }",
        // Another name for the same object: nothing can change it.
        "function f(p: Pair): int { ensures(r => r === p.first.net); const c = p.first; return c.net; }",
        "function f(n: int): Split { requires(n >= 0 && n <= 50); ensures(r => r.net === n); let c = 0; for (let i = 0; i < n; i++) { invariant(() => c === i); const s = { net: 1, tax: i }; c += s.net; } return { net: c, tax: c }; }",
    ] {
        proved(&format!("{SPLIT}{code}"));
    }
    for (code, why) in [
        ("function f(a: int): Split { requires(true); return { net: a }; }", "`tax` does not exist here"),
        ("function f(a: int): Split { requires(true); return { net: a, tax: 1, x: 2 }; }", "no field `x`"),
        ("function f(a: int): Split { requires(true); return { net: a, tax: true }; }", "expected `int`"),
        ("function f(a: int): Split { requires(true); return { net: a, net: 1, tax: 1 }; }", "given twice"),
        // The division would run, and nobody would look at it.
        ("function f(s: Split): Split { requires(true); return { net: idiv(1, s.tax), ...s }; }", "`...` has to come first"),
        // An object can have more fields than its type says, and those count too.
        ("function f(o: { net: int }): Split { ensures(r => r.tax === 1); return { tax: 1, ...o }; }", "`...` has to come first"),
        ("function f(s: Split, o: { net: int }): Split { ensures(r => r.tax === s.tax); return { ...s, ...o }; }", "`...` has to come first"),
        ("function f(a: int): Split { requires(true); const s = { net: 1 }; return { tax: 1, ...s }; }", "`...` has to come first"),
        ("function g(o: { a: int; list: int[] }): int { requires(true); return 1; } function f(a: int): int { requires(true); return g({ a, list: idiv(1, a) }); }", "`list` has another type here"),
        ("function f(a: int): Split { requires(true); return a; }", "another type"),
        ("function f(a: int): int { requires(true); return { net: a, tax: 1 }; }", "outside the verified subset"),
        ("function f(a: int): Split { requires(true); return { net: a, get tax() { return 1; } }; }", "plain fields"),
        ("function f(a: int): Split { requires(true); return { net: a, [\"tax\"]: 1 }; }", "plain fields"),
        ("function f(a: int): { l: int[] } { requires(true); return { l: 1 }; }", "`l`"),
        ("function f(a: int): {} { requires(true); return {}; }", "without fields"),
        ("function f(a: int): int { requires(a > 0 && a < 9); return a > 5 ? split(a, 1).net : split(a, 1); }", "gives an object"),
        ("function f(a: int): int { requires(true); const s = split(1, 1); s.net = 2; return s.net; }", "cannot be changed"),
        ("function f(a: int): int { requires(true); const s = split(1, 1); s = split(2, 1); return s.net; }", "cannot be reassigned"),
        ("function f(a: int): int { requires(true); const s = split(1, 1); return s.x; }", "no field `x`"),
        ("function f(a: int): int { requires(true); return split(1, 1).x; }", "no plain field `x`"),
        ("function f(a: int): Split { requires(true); const s = f(a); return s; }", "recursion"),
        ("function f(a: int): Split { requires(true); return f(a); }", "recursion"),
        ("function f(a: int): Split { ensures((r: { net: int }) => r.net > 0); return { net: 1, tax: 1 }; }", "return type of the function"),
        ("function f(a: int): Pair { requires(true); return { first: { net: 1, tax: 1 }, big: true, kind: \"c\" }; }", "a text that is not allowed"),
    ] {
        refused(&format!("{SPLIT}{code}"), why);
    }
}

#[test]
fn weak_contracts_of_objects_are_noticed() {
    let weak = |ensures: &str| {
        let code = format!("{HEAD}function f(a: int): {{ x: int; y: int }} {{ requires(a >= 0 && a < 99); ensures(r => {ensures}); return {{ x: a + 1, y: -1 }}; }}");
        let p = front::parse(&code).unwrap();
        let r = verify(&p, 0, &mut Smt::new(None));
        assert!(r.ok(), "{r:?}");
        !r.trivial.is_empty()
    };
    assert!(weak("r.x >= 0"));
    // All of it can be in one field.
    assert!(weak("r.x + r.y === a"));
    assert!(!weak("r.x + r.y === a && r.y < 0"));
}

#[test]
fn contracts_are_added_to_functions_that_give_objects() {
    let code = "interface Split { net: number; tax: number; note: number }
export function f(gross: number, parts: number): { net: number; rest: number } {
  const net = Math.floor(gross / parts);
  return { net, rest: gross - net };
}
";
    let added = whole(code);
    assert_eq!(added.done.len(), 1, "{:?}", added.skipped);
    assert!(added.source.contains("): { net: int; rest: int } {"), "{}", added.source);
    assert!(added.source.contains("requires(parts !== 0);"), "{}", added.source);
    assert!(added.source.contains("note: number"));
}

const ITEM: &str = "interface Item { id: int; price: int } interface L { n: int; xs: int[] } ";

#[test]
fn variables_with_objects_can_change() {
    for (good, bad) in [
        // Every field is computed before the first one is stored.
        ("function f(a: Item): Item { ensures(r => r.id === a.price && r.price === a.id); let b = a; b = { id: b.price, price: b.id }; return b; }", "r.price === a.id"),
        // Other names are copies.
        ("function f(a: Item, b: Item): int { ensures(r => r === a.price); let o = a; const old = o; const { price } = o; o = b; return price === old.price ? old.price : 0; }", "r === a.price"),
        ("function f(a: Item, b: Item): Item { ensures(r => r.price >= a.price && r.price >= b.price); let best = a; if (b.price > a.price) best = b; return best; }", "r.price >= b.price"),
        ("function f(a: Item, b: Item, c: boolean): Item { ensures(r => r.id === (c ? b.id : a.id)); let o = a; o = c ? b : o; return o; }", "r.id === (c ? b.id : a.id)"),
        ("function f(a: Item): Item { ensures(r => r.id === a.id && r.price === 7); let o = a; o = { ...o, price: 7 }; return o; }", "r.price === 7"),
        ("function f(a: Item, b: Item): int { ensures(r => r === a.id); let o = a; { let p = o; p = b; } return o.id; }", "r === a.id"),
        ("function f(xs: Item[], u: Item | null): int { ensures(r => r === (u?.id ?? 0)); let o: Item | null = null; if (u) o = u; return o ? o.id : 0; }", "r === (u?.id ?? 0)"),
        ("function f(items: Item[]): Item { requires(items.length > 0); ensures(r => items.every(i => i.price <= r.price)); let best = items[0]; for (const i of items) { if (i.price > best.price) best = i; } return best; }", "i.price <= r.price"),
    ] {
        proved(&format!("{ITEM}{good}"));
        let wrong = bad.replacen("===", "!==", 1).replacen("<=", "<", 1).replacen(">=", "<", 1);
        let code = format!("{ITEM}{}", good.replacen(bad, &wrong, 1));
        let r = reports(&code).pop().unwrap();
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
    for (code, why) in [
        ("function f(a: L, b: L): int { ensures(r => true); let o = a; const xs = o.xs; o = b; return xs.length; }", "because it is or has a list"),
        ("function f(a: Item, b: Item): int { ensures(r => true); const { id } = a; id = 1; return a.id; }", "(parameter or `const`)"),
        ("function f(a: Item, b: Item): int { ensures(r => true); const o = a; o = b; return o.id; }", "(parameter or `const`)"),
        ("function f(a: Item): int { ensures(r => true); let o = a; o.id = 5; return o.id; }", "fields cannot be changed"),
        ("function f(a: Item): int { ensures(r => true); let o = a; o = null; return o.id; }", "cannot be `null` here"),
        ("function f(a: Item, b: Item | null): int { ensures(r => true); let o = a; o = b?.id; return o.id; }", ""),
    ] {
        refused(&format!("{ITEM}{code}"), why);
    }
}

const THING: &str = "interface Item { id: int; price: int; on: boolean } ";

/// What `best = item` does is worked out, without an `invariant`.
#[test]
fn the_best_item_is_found() {
    for code in [
        r#"function f(items: Item[]): Item | undefined { ensures(r => r === undefined ? items.length === 0 : items.every(i => i.price <= r.price)); let best: Item | undefined; for (const i of items) { if (best === undefined || i.price > best.price) best = i; } return best; }"#,
        r#"function f(items: Item[]): Item | null { ensures(r => r === null ? items.length === 0 : items.every(i => i.price <= r.price)); let best: Item | null = null; for (const i of items) { if (!best || i.price > best.price) { best = i; } } return best; }"#,
        r#"function f(xs: int[]): int | undefined { ensures(r => r === undefined ? xs.length === 0 : xs.every(x => x <= r)); let m: int | undefined = undefined; for (const x of xs) { if (m === undefined || x > m) m = x; } return m; }"#,
        r#"function f(items: Item[]): Item { requires(items.length > 0); ensures(r => items.every(i => i.price <= r.price)); ensures(r => items.some(i => i.id === r.id && i.price === r.price)); let best = items[0]; for (const i of items) { if (i.price > best.price) best = i; } return best; }"#,
        r#"function f(items: Item[], id: int): Item | undefined { ensures(r => (r === undefined) === !items.some(i => i.id === id)); ensures(r => r === undefined || r.id === id); let found: Item | undefined; for (const i of items) { if (i.id === id) found = i; } return found; }"#,
        r#"function f(items: Item[], id: int): Item | undefined { ensures(r => (r === undefined) === !items.some(i => i.id === id)); ensures(r => r === undefined || r.id === id); let found: Item | undefined; for (const i of items) { if (i.id === id) { found = i; break; } } return found; }"#,
        r#"function f(items: Item[]): Item | null { ensures(r => r === null ? !items.some(i => i.on) : r.on && items.every(i => !i.on || i.price >= r.price)); let best: Item | null = null; for (const i of items) { if (!i.on) continue; if (!best || i.price < best.price) best = i; } return best; }"#,
        r#"function f(xs: int[]): int { requires(xs.length > 0); ensures(r => xs.some(x => x === r)); let last: int; for (const x of xs) { last = x; } return last; }"#,
        r#"function f(items: Item[]): int { ensures(r => r === 0 || items.some(i => i.id === r)); let best: Item | undefined; for (let k = 0; k < items.length; k++) { if (best === undefined || items[k].price > best.price) best = items[k]; } return best === undefined ? 0 : best.id; }"#,
        r#"function f(items: Item[]): Item | undefined { ensures(r => r === undefined || items.every(i => i.price <= r.price)); let best: Item | undefined; for (const i of items) { if (best !== undefined && i.price <= best.price) continue; best = i; } return best; }"#,
        r#"function f(xs: int[]): int | undefined { ensures(r => r === undefined ? xs.length === 0 : xs.every(x => x <= r)); let m: int | undefined; for (const x of xs) { m = m === undefined ? x : Math.max(m, x); } return m; }"#,
        r#"function f(xs: int[]): int | undefined { ensures(r => r === undefined ? xs.length === 0 : xs.every(x => x <= r)); let m: int | undefined; for (const x of xs) { if (m === undefined) { m = x; } else if (x > m) { m = x; } } return m; }"#,
        r#"function f(xs: Item[], ys: Item[]): Item | undefined { ensures(r => r === undefined || xs.every(i => i.price <= r.price) && ys.every(i => i.price <= r.price)); let best: Item | undefined; for (const i of xs) { if (!best || i.price > best.price) best = i; } for (const i of ys) { if (!best || i.price > best.price) best = i; } return best; }"#,
    ] {
        proved(&format!("{THING}{code}"));
    }
    for code in [
        r#"function f(items: Item[]): Item | undefined { ensures(r => items.every(i => r !== undefined && i.price < r.price)); let best: Item | undefined; for (const i of items) { if (best === undefined || i.price > best.price) best = i; } return best; }"#,
        // The price of one item with the id of another.
        r#"function f(items: Item[]): Item { requires(items.length > 0); ensures(r => items.some(i => i.id === r.id && i.price === r.price)); let best = items[0]; for (const i of items) { best = { ...best, price: i.price }; } return best; }"#,
        r#"function f(items: Item[]): Item | null { ensures(r => r !== null || items.length === 0); let best: Item | null = null; for (const i of items) { if (i.on) best = i; } return best; }"#,
    ] {
        let r = reports(&format!("{THING}{code}")).pop().unwrap();
        assert!(r.problems.iter().any(|p| matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
}

#[test]
fn variables_can_get_their_value_later() {
    for code in [
        "function f(n: int): int { ensures(r => r === (n > 0 ? 1 : 2)); let r: int; if (n > 0) { r = 1; } else { r = 2; } return r; }",
        "function f(n: int): int { ensures(r => r === (n === 1 ? 5 : 6)); let r: Item; switch (n) { case 1: r = { id: 5, price: 1, on: true }; break; default: r = { id: 6, price: 1, on: true }; } return r.id; }",
        "function f(n: int): int | undefined { ensures(r => r === (n > 0 ? n : undefined)); let r: int | undefined; if (n > 0) r = n; return r; }",
        "function f(n: int | undefined): int { requires(n === undefined || n < 100); ensures(r => r === (n ?? 0) + 2); let r: int | undefined = n; if (r === undefined) r = 0; r += 1; r++; return r; }",
        "function f(n: int): int { ensures(r => r === 1); let r: \"a\" | \"b\"; let t: string; r = \"a\"; t = r; return t === \"a\" ? 1 : 0; }",
    ] {
        proved(&format!("{THING}{code}"));
    }
    for code in [
        "function f(n: int): int { ensures(r => true); let r: int; if (n > 0) r = 1; return r; }",
        "function f(n: int): int { ensures(r => true); let r: Item; if (n > 0) r = { id: 1, price: 1, on: true }; return r.id; }",
        "function f(n: int): int { ensures(r => true); let r: int | undefined; if (n > 0) r = 1; r += 1; return r; }",
        // It is a new variable in every iteration.
        "function f(xs: int[]): int { ensures(r => true); let s = 0; for (const x of xs) { let y: int; if (x > 0) y = 1; s = y; } return s; }",
    ] {
        let r = reports(&format!("{THING}{code}")).pop().unwrap();
        assert!(r.problems.iter().any(|p| p.fail == Fail::Missing && matches!(p.verdict, Verdict::Refuted(_))), "{r:?}\n{code}");
    }
    refused("function f(n: int): int { ensures(r => true); let r; r = 1; return r; }", "or a type");
    refused("function f(n: int): int { ensures(r => true); let r: int | null; r = 1; return r; }", "such as `null`");
}
