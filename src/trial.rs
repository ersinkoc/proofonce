//! Runs two versions of a function that cannot be proved, with many arguments. The
//! modules of the user are never loaded: only the function and what it needs is cut out,
//! and only if that cannot reach anything outside of the language.

use crate::changed::{Before, Name, Outline, Piece, Pieces, Project, Stems, Taken, Uses, follow};
use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::{SourceType, Span};
use oxc_syntax::scope::ScopeFlags;
use serde_json::{Value, json};
use std::cell::{Cell, OnceCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// What came out of the runs.
#[derive(Clone, Debug)]
pub enum Trial {
    /// One input, and what both versions do with it.
    Different { input: String, before: String, now: String, differ: u64, runs: u64 },
    /// No difference, which is no proof. `threw` of the runs only threw.
    Alike { runs: u64, threw: u64, constant: bool },
    Not(String),
}

/// The language itself, without anything that can reach out of it.
const KNOWN: [&str; 54] = [
    "Array", "ArrayBuffer", "BigInt", "Boolean", "DataView", "Date", "Error", "EvalError", "Float32Array", "Float64Array", "Infinity", "Int16Array", "Int32Array", "Int8Array", "Intl", "JSON", "Map",
    "Math", "NaN", "Number", "Object", "Promise", "Proxy", "RangeError", "ReferenceError", "Reflect", "RegExp", "Set", "String", "Symbol", "SyntaxError", "TypeError", "URIError", "Uint16Array", "Uint32Array",
    "Uint8Array", "Uint8ClampedArray", "WeakMap", "WeakSet", "arguments", "console", "decodeURI", "decodeURIComponent", "encodeURI", "encodeURIComponent", "isFinite", "isNaN", "parseFloat", "parseInt", "undefined",
    "AggregateError", "BigInt64Array", "BigUint64Array", "Iterator",
];
/// How much of a type is looked at.
const STEPS: u32 = 4000;
/// How many parts the description of a type may have.
const PARTS: usize = 20_000;
/// How deep types are followed that contain themselves.
const NESTED: u32 = 6;
const PATIENCE: Duration = Duration::from_secs(20);

type Why = String;

/// All files at one time.
struct View<'a> {
    files: Vec<File<'a>>,
    stems: Stems,
    alloc: &'a Allocator,
    /// Constants that code of another file does something with when that is loaded.
    shared: OnceCell<HashSet<Name>>,
}

struct File<'a> {
    path: PathBuf,
    /// `None` if there was no such file.
    text: Option<&'a str>,
    parsed: OnceCell<Option<Parsed<'a>>>,
}

struct Parsed<'a> {
    pieces: Pieces<'a, 'a>,
    /// Names that get another value somewhere.
    assigned: HashSet<String>,
}

/// What is needed from one file, and what it takes from others under which name.
#[derive(Default)]
struct Needed {
    names: BTreeSet<String>,
    links: BTreeMap<String, Name>,
}

struct Cut {
    code: String,
    literals: Vec<Value>,
}

impl<'a> View<'a> {
    fn new(p: &'a Project, old: bool, alloc: &'a Allocator) -> View<'a> {
        let files: Vec<_> = p
            .files
            .iter()
            .map(|f| {
                let (path, text) = match &f.before {
                    Before::Was(path, text) if old => (path, Some(text.as_str())),
                    Before::New if old => (&f.path, None),
                    _ => (&f.path, Some(f.text.as_str())),
                };
                File { path: path.clone(), text, parsed: OnceCell::new() }
            })
            .collect();
        let stems = Stems::new(files.iter().enumerate().filter(|f| f.1.text.is_some()).map(|(i, f)| (i, f.path.as_path())));
        View { files, stems, alloc, shared: OnceCell::new() }
    }

    fn at(&self, i: usize) -> Option<&Parsed<'a>> {
        self.files[i].parsed.get_or_init(|| {
            let kind = SourceType::from_path(&self.files[i].path).unwrap_or(SourceType::ts());
            let ret = Parser::new(self.alloc, self.files[i].text?, kind).parse();
            if ret.panicked || !ret.errors.is_empty() {
                return None;
            }
            let program: &'a Program<'a> = self.alloc.alloc(ret.program);
            let mut assigned = Assigned(HashSet::new());
            assigned.visit_program(program);
            Some(Parsed { pieces: Pieces::of(program), assigned: assigned.0 })
        }).as_ref()
    }

    fn outline(&self, i: usize) -> Option<&Outline> {
        self.at(i).map(|p| &p.pieces.outline)
    }

    fn named(&self, at: usize, name: &str) -> Option<&Vec<Piece<'a, 'a>>> {
        self.at(at)?.pieces.named.iter().find(|n| n.0 == name).map(|n| &n.1)
    }

    /// Where a name is declared that a file imports.
    fn import(&self, by: usize, name: &str) -> Result<Name, Why> {
        let (from, taken) = self.outline(by).and_then(|o| o.imports.get(name)).ok_or_else(|| format!("it uses `{name}`"))?;
        let place = |by: usize, from: &str| self.stems.find(&self.files[by].path, from);
        let at = place(by, from).ok_or_else(|| format!("it uses `{name}` from `{from}`"))?;
        if *taken == Taken::All {
            return Err(format!("it imports all of `{from}`"));
        }
        let found = follow(at, taken, &|i| self.outline(i), &place, &mut HashSet::new());
        match &found[..] {
            [one] => Ok(one.clone()),
            _ => Err(format!("`{name}` was not found in `{from}`")),
        }
    }

    fn shared(&self) -> &HashSet<Name> {
        self.shared.get_or_init(|| {
            let mut out = HashSet::new();
            for i in 0..self.files.len() {
                let Some(o) = self.outline(i) else { continue };
                out.extend(o.imports.keys().filter(|n| o.loose.contains(*n)).filter_map(|n| self.import(i, n).ok()));
            }
            out
        })
    }

    /// Collects everything that a name needs to run.
    fn need(&self, at: usize, name: &str, all: &mut BTreeMap<usize, Needed>) -> Result<(), Why> {
        if !all.entry(at).or_default().names.insert(name.into()) {
            return Ok(());
        }
        let parsed = self.at(at).ok_or("a file has a syntax error")?;
        let pieces = self.named(at, name).ok_or_else(|| format!("it uses `{name}`"))?;
        for piece in pieces {
            let mut look = Look::default();
            look.piece(piece);
            if let Some(why) = look.why {
                return Err(why.into());
            }
            let mut uses = HashSet::new();
            piece.uses(&mut uses);
            let mut uses: Vec<_> = uses.into_iter().collect();
            uses.sort();
            for used in uses {
                let declared = self.named(at, &used).is_some_and(|p| !p.iter().all(|p| p.erased()));
                if declared {
                    self.need(at, &used, all)?;
                } else if look.bound.contains(&used) {
                    // Its own, or that of a function in it.
                } else if parsed.pieces.outline.imports.contains_key(&used) {
                    let target = self.import(at, &used)?;
                    if self.at(target.0).is_some_and(|p| p.assigned.contains(&target.1)) {
                        return Err(format!("`{used}` gets another value while the program runs"));
                    }
                    let object = |p: &Piece| matches!(p, Piece::Variable(v) if !p.function() && !v.init.as_ref().is_some_and(|e| e.is_literal()));
                    if self.named(target.0, &target.1).is_some_and(|p| p.iter().any(object)) && self.shared().contains(&target) {
                        return Err(format!("another file may change `{used}` when it is loaded"));
                    }
                    self.need(target.0, &target.1, all)?;
                    all.entry(at).or_default().links.insert(used, target);
                } else if !KNOWN.contains(&used.as_str()) {
                    return Err(format!("it uses `{used}`"));
                }
            }
        }
        Ok(())
    }

    /// The function with all that it needs, as one script.
    fn cut(&self, at: usize, name: &str) -> Result<Cut, Why> {
        let mut all = BTreeMap::new();
        self.need(at, name, &mut all)?;
        let mut order = vec![];
        let circle = !sorted(at, &all, &mut vec![], &mut order);
        // Files that import each other can share one scope if no name means two things.
        let mut seen = HashSet::new();
        let links = || all.values().flat_map(|n| &n.links);
        if circle && !(all.values().flat_map(|n| &n.names).all(|n| seen.insert(n)) && links().all(|(local, to)| *local == to.1)) {
            return Err("it uses files that import each other".into());
        }
        let (mut code, mut literals) = (String::new(), Literals::default());
        for i in &order {
            let needed = &all[i];
            if !circle {
                code += &format!("const __m{i} = (() => {{\n");
            }
            for (local, (from, name)) in needed.links.iter().filter(|_| !circle) {
                code += &format!("const {local} = __m{from}.{name};\n");
            }
            let text = self.files[*i].text.expect("it was parsed");
            let mut pieces: BTreeMap<u32, (Span, &Piece)> = BTreeMap::new();
            for piece in needed.names.iter().filter_map(|n| self.named(*i, n)).flatten() {
                pieces.insert(piece.span().start, (piece.span(), piece));
            }
            for (span, piece) in pieces.values() {
                literals.piece(piece);
                let written = &text[span.start as usize..span.end as usize];
                match piece {
                    // The first value counts for what is changed while the program runs.
                    Piece::Variable(_) => code += &format!("let {written};\n"),
                    Piece::Function(_) | Piece::Class(_) | Piece::Loose(_) => code += &format!("{written};\n"),
                    Piece::Other(Declaration::TSEnumDeclaration(e)) => code += &format!("const {} = {};\n", e.id.name, object(e)?),
                    Piece::Other(d) if matches!(d, Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_)) => {}
                    Piece::Other(_) | Piece::Value(_) => return Err("it is written in a way that is not supported here".into()),
                }
            }
            if !circle {
                code += &format!("return {{ {} }};\n}})();\n", needed.names.iter().cloned().collect::<Vec<_>>().join(", "));
            }
        }
        code += &match circle {
            true => format!("return {name};\n"),
            false => format!("return __m{at}.{name};\n"),
        };
        Ok(Cut { code, literals: literals.0 })
    }

    /// What the parameters are.
    fn parameters(&self, at: usize, name: &str) -> Result<Vec<Value>, Why> {
        fn peeled<'x, 'a>(e: &'x Expression<'a>) -> &'x Expression<'a> {
            match e {
                Expression::ParenthesizedExpression(e) => peeled(&e.expression),
                Expression::TSAsExpression(e) => peeled(&e.expression),
                Expression::TSSatisfiesExpression(e) => peeled(&e.expression),
                e => e,
            }
        }
        let pieces = self.named(at, name).ok_or("it was not found")?;
        // Of several signatures the one with a body.
        let (parameters, types) = pieces
            .iter()
            .find_map(|p| match p {
                Piece::Function(f) if f.body.is_some() => Some((&f.params, &f.type_parameters)),
                Piece::Variable(v) => match peeled(v.init.as_ref()?) {
                    Expression::ArrowFunctionExpression(f) => Some((&f.params, &f.type_parameters)),
                    Expression::FunctionExpression(f) => Some((&f.params, &f.type_parameters)),
                    _ => None,
                },
                _ => None,
            })
            .ok_or("it is not a plain function")?;
        let kinds = Kinds { view: self, steps: Cell::new(0), copied: Cell::new(0) };
        let env = kinds.generic(at, types.as_deref(), &Env::new(), 0);
        let mut out = vec![];
        for (n, p) in parameters.items.iter().enumerate() {
            let name = match &p.pattern {
                BindingPattern::BindingIdentifier(id) => id.name.to_string(),
                _ => format!("argument {}", n + 1),
            };
            let kind = match (&p.type_annotation, p.initializer.as_deref()) {
                (Some(t), _) => kinds.of(at, &t.type_annotation, &env, 0)?,
                (None, Some(Expression::NumericLiteral(_))) => json!({ "k": "number" }),
                (None, Some(Expression::StringLiteral(_) | Expression::TemplateLiteral(_))) => json!({ "k": "string" }),
                (None, Some(Expression::BooleanLiteral(_))) => json!({ "k": "boolean" }),
                _ => any(),
            };
            out.push(json!({ "name": name, "type": kind, "optional": p.optional || p.initializer.is_some() }));
        }
        if let Some(rest) = &parameters.rest {
            let kind = match &rest.type_annotation {
                Some(t) => kinds.of(at, &t.type_annotation, &env, 0)?,
                None => json!({ "k": "list", "of": any() }),
            };
            out.push(json!({ "name": "rest", "type": kind, "rest": true }));
        }
        Ok(out)
    }
}

/// Files after those that they take something from. `false` if some import each other.
fn sorted(at: usize, all: &BTreeMap<usize, Needed>, open: &mut Vec<usize>, out: &mut Vec<usize>) -> bool {
    if out.contains(&at) || open.contains(&at) {
        return out.contains(&at);
    }
    open.push(at);
    let mut good = true;
    for (to, _) in all[&at].links.values().filter(|l| l.0 != at) {
        good &= sorted(*to, all, open, out);
    }
    open.pop();
    out.push(at);
    good
}

/// An enum the way TypeScript writes it.
fn object(e: &TSEnumDeclaration) -> Result<String, Why> {
    let fields = members(e)?;
    Ok(format!("{{ {} }}", fields.iter().map(|(name, v)| format!("[{}]: {v}", Value::from(name.as_str()))).collect::<Vec<_>>().join(", ")))
}

/// Its fields in their order, with those that lead back from a number to its name.
fn members(e: &TSEnumDeclaration) -> Result<Vec<(String, Value)>, Why> {
    let odd = || format!("the enum `{}` has a value that is calculated", e.id.name);
    let (mut next, mut out) = (Some(0.0), vec![]);
    for m in &e.body.members {
        let name = match &m.id {
            TSEnumMemberName::Identifier(id) => id.name.to_string(),
            TSEnumMemberName::String(s) => s.value.to_string(),
            _ => return Err(odd()),
        };
        let number = match &m.initializer {
            None => next.ok_or_else(odd)?,
            Some(Expression::NumericLiteral(n)) => n.value,
            Some(Expression::StringLiteral(s)) => {
                out.push((name, s.value.as_str().into()));
                next = None;
                continue;
            }
            Some(Expression::UnaryExpression(u)) if u.operator == UnaryOperator::UnaryNegation => match &u.argument {
                Expression::NumericLiteral(n) => -n.value,
                _ => return Err(odd()),
            },
            Some(_) => return Err(odd()),
        };
        out.push((name.clone(), plain(number)));
        out.push((plain(number).to_string(), name.into()));
        next = Some(number + 1.0);
    }
    Ok(out)
}

/// `3` rather than `3.0`.
fn plain(n: f64) -> Value {
    match n.fract() == 0.0 && n.abs() < 9e15 {
        true => (n as i64).into(),
        false => n.into(),
    }
}

/// Names that get another value.
struct Assigned(HashSet<String>);

impl<'a> Visit<'a> for Assigned {
    fn visit_simple_assignment_target(&mut self, it: &SimpleAssignmentTarget<'a>) {
        if let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = it {
            self.0.insert(id.name.to_string());
        }
        walk::walk_simple_assignment_target(self, it);
    }

    fn visit_assignment_target_property_identifier(&mut self, it: &AssignmentTargetPropertyIdentifier<'a>) {
        self.0.insert(it.binding.name.to_string());
        walk::walk_assignment_target_property_identifier(self, it);
    }
}

/// What a piece declares itself, and whether it does something that cannot be run alone.
#[derive(Default)]
struct Look {
    bound: HashSet<String>,
    why: Option<&'static str>,
    /// How many functions and classes with a `this` of their own are around.
    own: u32,
}

impl Look {
    fn piece(&mut self, piece: &Piece) {
        match piece {
            // `this` of the function itself is whatever calls it.
            Piece::Function(f) => self.function(f),
            Piece::Variable(v) => {
                self.visit_binding_pattern(&v.id);
                match &v.init {
                    Some(Expression::FunctionExpression(f)) => self.function(f),
                    Some(e) => self.visit_expression(e),
                    None => {}
                }
            }
            Piece::Class(c) => self.visit_class(c),
            Piece::Other(d) => self.visit_declaration(d),
            Piece::Value(d) => self.visit_export_default_declaration_kind(d),
            Piece::Loose(s) => self.visit_statement(s),
        }
    }

    fn function(&mut self, f: &Function) {
        self.generator(f);
        walk::walk_function(self, f, ScopeFlags::Function);
    }

    fn generator(&mut self, f: &Function) {
        if f.generator {
            self.why = Some("it is a generator, or uses one");
        }
    }
}

impl<'a> Visit<'a> for Look {
    fn visit_binding_identifier(&mut self, id: &BindingIdentifier<'a>) {
        self.bound.insert(id.name.to_string());
    }

    fn visit_function(&mut self, f: &Function<'a>, flags: ScopeFlags) {
        self.generator(f);
        self.own += 1;
        walk::walk_function(self, f, flags);
        self.own -= 1;
    }

    fn visit_class(&mut self, c: &Class<'a>) {
        self.own += 1;
        walk::walk_class(self, c);
        self.own -= 1;
    }

    fn visit_this_expression(&mut self, _: &ThisExpression) {
        if self.own == 0 {
            self.why = Some("it uses `this`");
        }
    }

    fn visit_jsx_element(&mut self, _: &JSXElement<'a>) {
        self.why = Some("it uses JSX");
    }

    fn visit_jsx_fragment(&mut self, _: &JSXFragment<'a>) {
        self.why = Some("it uses JSX");
    }

    fn visit_import_expression(&mut self, _: &ImportExpression<'a>) {
        self.why = Some("it uses `import(...)`");
    }

    fn visit_meta_property(&mut self, _: &MetaProperty<'a>) {
        self.why = Some("it uses `import.meta` or `new.target`");
    }

    fn visit_static_member_expression(&mut self, m: &StaticMemberExpression<'a>) {
        if m.property.name == "random" && matches!(&m.object, Expression::Identifier(id) if id.name == "Math") {
            self.why = Some("it uses `Math.random`");
        }
        walk::walk_static_member_expression(self, m);
    }

    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
}

/// Numbers and short texts in the code: around them something happens.
#[derive(Default)]
struct Literals(Vec<Value>);

impl Literals {
    fn piece(&mut self, piece: &Piece) {
        match piece {
            Piece::Function(f) => self.visit_function(f, ScopeFlags::Function),
            Piece::Variable(v) => self.visit_variable_declarator(v),
            Piece::Class(c) => self.visit_class(c),
            Piece::Loose(s) => self.visit_statement(s),
            Piece::Other(Declaration::TSEnumDeclaration(e)) => members(e).into_iter().flatten().for_each(|m| self.add(m.1)),
            Piece::Other(_) | Piece::Value(_) => {}
        }
    }

    fn add(&mut self, v: Value) {
        if self.0.len() < 60 && !self.0.contains(&v) {
            self.0.push(v);
        }
    }
}

impl<'a> Visit<'a> for Literals {
    fn visit_string_literal(&mut self, s: &StringLiteral<'a>) {
        if s.value.len() < 40 {
            self.add(s.value.as_str().into());
        }
    }

    fn visit_numeric_literal(&mut self, n: &NumericLiteral<'a>) {
        self.add(plain(n.value));
    }
}

fn any() -> Value {
    json!({ "k": "any" })
}

fn is(v: Value) -> Value {
    json!({ "k": "is", "v": v })
}

type Env = HashMap<String, Value>;

/// How many parts this has, counted up to `most`.
fn parts(v: &Value, most: usize) -> usize {
    let all = |n: usize, x: &Value| if n >= most { n } else { n + parts(x, most - n) };
    match v {
        Value::Array(a) => a.iter().fold(1, all),
        Value::Object(o) => o.values().fold(1, all),
        _ => 1,
    }
}

/// Without anything that a terminal would obey.
pub fn harmless(text: &str) -> String {
    let odd = |c: char| c.is_control() || matches!(c, '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}' | '\u{feff}');
    text.chars().map(|c| if odd(c) { format!("\\u{{{:x}}}", c as u32) } else { c.to_string() }).collect()
}

/// Says for a type which values are made for it.
struct Kinds<'v, 'a> {
    view: &'v View<'a>,
    steps: Cell<u32>,
    /// Parts that were written again for a type parameter.
    copied: Cell<usize>,
}

/// The fields of an object: name, kind, and whether it may be missing.
fn fields(v: &Value) -> Option<&Vec<Value>> {
    (v["k"] == "object").then(|| v["fields"].as_array().expect("a list"))
}

/// Later ones go before earlier ones, in the order of their names.
fn with_fields(all: impl IntoIterator<Item = Value>) -> Value {
    let all: BTreeMap<String, Value> = all.into_iter().map(|f| (f[0].as_str().unwrap_or_default().to_string(), f)).collect();
    json!({ "k": "object", "fields": all.into_values().collect::<Vec<_>>() })
}

/// The texts that a type such as `"a" | "b"` stands for.
fn names(v: &Value) -> Option<Vec<String>> {
    let one = |v: &Value| (v["k"] == "is").then(|| v["v"].as_str().map(String::from)).flatten();
    match v["of"].as_array() {
        Some(all) if v["k"] == "or" => all.iter().map(one).collect(),
        _ => one(v).map(|n| vec![n]),
    }
}

impl<'v, 'a: 'v> Kinds<'v, 'a> {
    fn generic(&self, at: usize, types: Option<&TSTypeParameterDeclaration<'a>>, env: &Env, deep: u32) -> Env {
        let mut env = env.clone();
        for p in types.iter().flat_map(|t| &t.params) {
            let kind = p.constraint.as_ref().and_then(|c| self.of(at, c, &env, deep + 1).ok()).filter(|k| k["k"] != "any");
            env.insert(p.name.name.to_string(), kind.unwrap_or(json!({ "k": "some" })));
        }
        env
    }

    fn result(&self, at: usize, t: Option<&TSTypeAnnotation<'a>>, env: &Env, deep: u32) -> Value {
        let of = t.map_or_else(any, |t| self.of(at, &t.type_annotation, env, deep + 1).unwrap_or_else(|_| any()));
        json!({ "k": "function", "of": of })
    }

    fn of(&self, at: usize, t: &TSType<'a>, env: &Env, deep: u32) -> Result<Value, Why> {
        // `[T, T]` in itself doubles with every step.
        self.kind(at, t, env, deep).and_then(|v| match parts(&v, PARTS) < PARTS {
            true => Ok(v),
            false => Err("the type of a parameter is too large".into()),
        })
    }

    fn kind(&self, at: usize, t: &TSType<'a>, env: &Env, deep: u32) -> Result<Value, Why> {
        self.steps.set(self.steps.get() + 1);
        if self.steps.get() > STEPS || deep > 30 {
            return Err("the type of a parameter is too large".into());
        }
        let of = |t: &TSType<'a>| self.of(at, t, env, deep + 1);
        let kind = |k: &str| Ok(json!({ "k": k }));
        match t {
            TSType::TSNumberKeyword(_) => kind("number"),
            TSType::TSStringKeyword(_) | TSType::TSTemplateLiteralType(_) => kind("string"),
            TSType::TSBooleanKeyword(_) | TSType::TSTypePredicate(_) => kind("boolean"),
            TSType::TSAnyKeyword(_) | TSType::TSUnknownKeyword(_) | TSType::TSObjectKeyword(_) | TSType::TSConditionalType(_) => kind("any"),
            TSType::TSNullKeyword(_) => kind("null"),
            TSType::TSUndefinedKeyword(_) | TSType::TSVoidKeyword(_) => kind("undefined"),
            TSType::TSBigIntKeyword(_) => kind("bigint"),
            TSType::TSLiteralType(l) => match &l.literal {
                TSLiteral::StringLiteral(s) => Ok(is(s.value.as_str().into())),
                TSLiteral::NumericLiteral(n) => Ok(is(plain(n.value))),
                TSLiteral::BooleanLiteral(b) => Ok(is(b.value.into())),
                TSLiteral::TemplateLiteral(_) => kind("string"),
                TSLiteral::BigIntLiteral(_) => kind("bigint"),
                TSLiteral::UnaryExpression(u) => match &u.argument {
                    Expression::NumericLiteral(n) => Ok(is(plain(-n.value))),
                    _ => kind("number"),
                },
            },
            TSType::TSArrayType(a) => Ok(json!({ "k": "list", "of": of(&a.element_type)? })),
            TSType::TSTupleType(t) => {
                let all: Result<Vec<_>, Why> = t.element_types.iter().map(|e| match e {
                    TSTupleElement::TSOptionalType(o) => of(&o.type_annotation),
                    TSTupleElement::TSRestType(_) => Err("the type of a parameter is not supported".into()),
                    e => match e.to_ts_type() {
                        TSType::TSNamedTupleMember(m) => m.element_type.as_ts_type().map_or(Err("the type of a parameter is not supported".into()), of),
                        t => of(t),
                    },
                }).collect();
                Ok(json!({ "k": "tuple", "of": all? }))
            }
            TSType::TSParenthesizedType(p) => of(&p.type_annotation),
            TSType::TSUnionType(u) => {
                // One of them is enough to have something to try.
                let all: Vec<_> = u.types.iter().map(of).collect();
                let good: Vec<Value> = all.iter().flatten().cloned().collect();
                match all.into_iter().find_map(|r| r.err()) {
                    Some(why) if good.is_empty() => Err(why),
                    _ => Ok(json!({ "k": "or", "of": good })),
                }
            }
            TSType::TSIntersectionType(i) => {
                let mut all = vec![];
                for t in &i.types {
                    all.extend(fields(&of(t)?).ok_or("the type of a parameter is not supported")?.iter().cloned());
                }
                Ok(with_fields(all))
            }
            TSType::TSTypeLiteral(l) => self.members(at, &l.members, env, deep),
            TSType::TSFunctionType(f) => Ok(self.result(at, Some(&f.return_type), &self.generic(at, f.type_parameters.as_deref(), env, deep), deep)),
            TSType::TSTypeOperatorType(o) => {
                let v = of(&o.type_annotation)?;
                match o.operator {
                    TSTypeOperatorOperator::Keyof => match fields(&v) {
                        Some(all) if !all.is_empty() => Ok(json!({ "k": "or", "of": all.iter().map(|f| is(f[0].clone())).collect::<Vec<_>>() })),
                        _ => kind("string"),
                    },
                    _ => Ok(v),
                }
            }
            TSType::TSIndexedAccessType(i) => {
                let (object, key) = (of(&i.object_type)?, of(&i.index_type)?);
                if let (Some(all), Some(keys)) = (fields(&object), names(&key)) {
                    let all: Vec<_> = all.iter().filter(|f| keys.iter().any(|k| f[0] == **k)).map(|f| f[1].clone()).collect();
                    return Ok(json!({ "k": "or", "of": all })).and_then(|v| if v["of"] == json!([]) { Ok(any()) } else { Ok(v) });
                }
                match object["k"].as_str() {
                    Some("list" | "record") => Ok(object["of"].clone()),
                    Some("tuple") => Ok(json!({ "k": "or", "of": object["of"] })),
                    _ => Ok(any()),
                }
            }
            TSType::TSTypeQuery(q) => self.query(at, q),
            TSType::TSMappedType(m) => {
                let keys = of(&m.constraint)?;
                let mut env = env.clone();
                env.insert(m.key.name.to_string(), json!({ "k": "string" }));
                let value = m.type_annotation.as_ref().map_or_else(|| Ok(any()), |t| self.of(at, t, &env, deep + 1))?;
                let missing = matches!(m.optional, Some(TSMappedTypeModifierOperator::True | TSMappedTypeModifierOperator::Plus));
                match names(&keys) {
                    Some(keys) => Ok(with_fields(keys.into_iter().map(|k| json!([k, value, missing])))),
                    None => Ok(json!({ "k": "record", "of": value })),
                }
            }
            TSType::TSTypeReference(r) => {
                let TSTypeName::IdentifierReference(id) = &r.type_name else { return Err("the type of a parameter is not supported".into()) };
                let given: Vec<&TSType<'a>> = r.type_arguments.iter().flat_map(|a| &a.params).collect();
                self.reference(at, &id.name, &given, env, deep)
            }
            _ => Err("the type of a parameter is not supported".into()),
        }
    }

    /// `typeof LEVELS`, for a list or an object that is written there.
    fn query(&self, at: usize, q: &TSTypeQuery<'a>) -> Result<Value, Why> {
        let no = || "the type of a parameter is not supported".to_string();
        let TSTypeQueryExprName::IdentifierReference(id) = &q.expr_name else { return Err(no()) };
        let (at, name) = match self.view.named(at, &id.name) {
            Some(_) => (at, id.name.to_string()),
            None => self.view.import(at, &id.name)?,
        };
        let Some(Piece::Variable(v)) = self.view.named(at, &name).and_then(|p| p.first()) else { return Err(no()) };
        let mut e = v.init.as_ref().ok_or_else(no)?;
        while let Expression::TSAsExpression(x) = e {
            e = &x.expression;
        }
        let literal = |e: &Expression| match e {
            Expression::StringLiteral(s) => is(s.value.as_str().into()),
            Expression::NumericLiteral(n) => is(plain(n.value)),
            Expression::BooleanLiteral(b) => is(b.value.into()),
            _ => any(),
        };
        match e {
            Expression::ArrayExpression(a) => Ok(json!({ "k": "tuple", "of": a.elements.iter().map(|e| e.as_expression().map_or_else(any, literal)).collect::<Vec<_>>() })),
            Expression::ObjectExpression(o) => Ok(with_fields(o.properties.iter().filter_map(|p| match p {
                ObjectPropertyKind::ObjectProperty(p) => Some(json!([p.key.static_name()?, literal(&p.value), false])),
                _ => None,
            }))),
            _ => Err(no()),
        }
    }

    fn members(&self, at: usize, all: &[TSSignature<'a>], env: &Env, deep: u32) -> Result<Value, Why> {
        let (mut out, mut record) = (vec![], None);
        let named = |key: &PropertyKey| key.static_name().map(|n| n.to_string()).ok_or("the type of a parameter is not supported".to_string());
        for m in all {
            match m {
                TSSignature::TSPropertySignature(p) => {
                    let kind = p.type_annotation.as_ref().map_or_else(|| Ok(any()), |t| self.of(at, &t.type_annotation, env, deep + 1))?;
                    out.push(json!([named(&p.key)?, kind, p.optional]));
                }
                TSSignature::TSMethodSignature(p) => out.push(json!([named(&p.key)?, self.result(at, p.return_type.as_deref(), env, deep), p.optional])),
                TSSignature::TSIndexSignature(i) => record = Some(self.of(at, &i.type_annotation.type_annotation, env, deep + 1)?),
                TSSignature::TSCallSignatureDeclaration(c) => return Ok(self.result(at, c.return_type.as_deref(), env, deep)),
                TSSignature::TSConstructSignatureDeclaration(_) => return Err("the type of a parameter is not supported".into()),
            }
        }
        match record {
            Some(of) if out.is_empty() => Ok(json!({ "k": "record", "of": of })),
            _ => Ok(with_fields(out)),
        }
    }

    fn reference(&self, at: usize, name: &str, given: &[&TSType<'a>], env: &Env, deep: u32) -> Result<Value, Why> {
        if let Some(v) = env.get(name) {
            self.copied.set(self.copied.get() + parts(v, PARTS));
            if self.copied.get() > 10 * PARTS {
                return Err("the type of a parameter is too large".into());
            }
            return Ok(v.clone());
        }
        let of = |n: usize| given.get(n).map_or_else(|| Ok(any()), |t| self.of(at, t, env, deep + 1));
        let place = match self.view.named(at, name) {
            Some(_) => Some((at, name.to_string())),
            None if self.view.outline(at).is_some_and(|o| o.imports.contains_key(name)) => Some(self.view.import(at, name).map_err(|_| format!("the type `{name}` of a parameter comes from a package"))?),
            None => None,
        };
        let Some((at, name)) = place else { return self.standard(name, &of) };
        if deep > NESTED {
            // Types that contain themselves have to end somewhere.
            return Ok(json!({ "k": "undefined" }));
        }
        let bind = |types: Option<&TSTypeParameterDeclaration<'a>>| -> Result<Env, Why> {
            let mut out = Env::new();
            for (n, p) in types.iter().flat_map(|t| &t.params).enumerate() {
                let kind = match (given.get(n), &p.default) {
                    (None, Some(d)) => self.of(at, d, &out, deep + 1)?,
                    _ => of(n)?,
                };
                out.insert(p.name.name.to_string(), kind);
            }
            Ok(out)
        };
        let mut all = vec![];
        for piece in self.view.named(at, &name).into_iter().flatten() {
            match piece {
                Piece::Other(Declaration::TSTypeAliasDeclaration(t)) => return self.of(at, &t.type_annotation, &bind(t.type_parameters.as_deref())?, deep + 1),
                Piece::Other(Declaration::TSInterfaceDeclaration(i)) => {
                    let env = bind(i.type_parameters.as_deref())?;
                    for e in &i.extends {
                        let Expression::Identifier(id) = &e.expression else { return Err("the type of a parameter is not supported".into()) };
                        let given: Vec<&TSType<'a>> = e.type_arguments.iter().flat_map(|a| &a.params).collect();
                        all.extend(fields(&self.reference(at, &id.name, &given, &env, deep + 1)?).into_iter().flatten().cloned());
                    }
                    let own = self.members(at, &i.body.body, &env, deep)?;
                    match fields(&own) {
                        Some(own) => all.extend(own.iter().cloned()),
                        None => return Ok(own),
                    }
                }
                Piece::Other(Declaration::TSEnumDeclaration(e)) => {
                    let own = |name: &str| e.body.members.iter().any(|m| m.id.static_name() == name);
                    let of: Vec<_> = members(e)?.into_iter().filter(|m| own(&m.0)).map(|m| is(m.1)).collect();
                    return Ok(json!({ "k": "or", "of": of }));
                }
                Piece::Class(_) => return Err(format!("a parameter is an object of the class `{name}`")),
                _ => return Err("the type of a parameter is not supported".into()),
            }
        }
        Ok(with_fields(all))
    }

    /// Types that come with the language.
    fn standard(&self, name: &str, of: &dyn Fn(usize) -> Result<Value, Why>) -> Result<Value, Why> {
        let kind = |k: &str| Ok(json!({ "k": k }));
        // The same fields, all of them optional or none.
        let all = |v: Value, missing: bool| match fields(&v) {
            Some(all) => with_fields(all.iter().map(|f| json!([f[0], f[1], missing]))),
            None => v,
        };
        match name {
            "Array" | "ReadonlyArray" | "Iterable" | "ArrayLike" => Ok(json!({ "k": "list", "of": of(0)? })),
            "Record" => {
                let (keys, value) = (of(0)?, of(1)?);
                Ok(match names(&keys) {
                    Some(keys) => with_fields(keys.into_iter().map(|k| json!([k, value, false]))),
                    None => json!({ "k": "record", "of": value }),
                })
            }
            "Map" | "ReadonlyMap" => Ok(json!({ "k": "map", "key": of(0)?, "of": of(1)? })),
            "Set" | "ReadonlySet" => Ok(json!({ "k": "set", "of": of(0)? })),
            "Date" => kind("date"),
            "RegExp" => kind("regexp"),
            "Error" => kind("error"),
            "Function" => Ok(json!({ "k": "function", "of": any() })),
            "PropertyKey" => kind("string"),
            "Uint8Array" => kind("bytes"),
            "Promise" => Ok(json!({ "k": "promise", "of": of(0)? })),
            "Partial" => Ok(all(of(0)?, true)),
            "Required" => Ok(all(of(0)?, false)),
            "Readonly" | "NonNullable" | "Awaited" => of(0),
            "Pick" | "Omit" => {
                let (object, keys) = (of(0)?, names(&of(1)?).unwrap_or_default());
                Ok(match fields(&object) {
                    Some(all) => with_fields(all.iter().filter(|f| keys.iter().any(|k| f[0] == **k) == (name == "Pick")).cloned()),
                    None => object,
                })
            }
            "Exclude" | "Extract" | "ReturnType" | "Parameters" => Ok(any()),
            _ => Err(format!("a parameter has the type `{name}`")),
        }
    }
}

impl Piece<'_, '_> {
    fn uses(&self, all: &mut HashSet<String>) {
        self.used(&mut Uses(all));
    }
}

/// Runs both versions of these functions of the project. Each one gets a process of its own.
pub fn run(p: &Project, wanted: &[Name]) -> Vec<Trial> {
    if wanted.is_empty() {
        return vec![];
    }
    let (first, second) = (Allocator::default(), Allocator::default());
    let (old, new) = (View::new(p, true, &first), View::new(p, false, &second));
    let jobs: Vec<Result<String, Why>> = wanted.iter().map(|(at, name)| job(&old, &new, *at, name)).collect();
    let node = usable();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(vec![Trial::Not(String::new()); jobs.len()]);
    let threads = std::thread::available_parallelism().map_or(2, |n| n.get() / 2).clamp(1, 8);
    std::thread::scope(|s| {
        for _ in 0..threads.min(jobs.len()) {
            s.spawn(|| {
                while let Some((i, job)) = Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).and_then(|i| Some((i, jobs.get(i)?))) {
                    let trial = match (job, &node) {
                        (Err(why), _) | (_, Err(why)) => Trial::Not(why.clone()),
                        (Ok(job), Ok(())) => compare(job),
                    };
                    out.lock().expect("no thread panics here")[i] = trial;
                }
            });
        }
    });
    out.into_inner().expect("no thread panics here")
}

fn job(old: &View, new: &View, at: usize, name: &str) -> Result<String, Why> {
    let before = old.cut(at, name).map_err(|why| format!("before: {why}"))?;
    let now = new.cut(at, name).map_err(|why| format!("now: {why}"))?;
    let was = old.parameters(at, name)?;
    let mut parameters = new.parameters(at, name)?;
    // One more at the end that callers need not give is left out.
    if parameters.len() > was.len() && parameters[was.len()..].iter().all(|p| p["optional"] == true || p["rest"] == true) {
        parameters.truncate(was.len());
    }
    let kinds = |all: &[Value]| all.iter().map(|p| (p["type"].clone(), p["rest"] == true)).collect::<Vec<_>>();
    if kinds(&was) != kinds(&parameters) {
        return Err("the parameters have other types now".into());
    }
    let mut literals = before.literals;
    for l in now.literals {
        if !literals.contains(&l) {
            literals.push(l);
        }
    }
    Ok(json!({ "inside": include_str!("trial/inside.js"), "parameters": parameters, "literals": literals, "before": before.code, "now": now.code }).to_string())
}

fn node() -> Command {
    let mut c = Command::new("node");
    // Nothing of the surroundings, where secrets may be.
    c.env_clear();
    for name in ["PATH", "SYSTEMROOT", "TZ", "LANG", "LC_ALL"] {
        if let Some(v) = std::env::var_os(name) {
            c.env(name, v);
        }
    }
    c.args(["--permission", "--disable-warning=ExperimentalWarning", "--disallow-code-generation-from-strings", "--max-old-space-size=512"]);
    c.stderr(Stdio::null());
    c
}

/// Whether there is a Node that can take permissions away and read types.
fn usable() -> Result<(), Why> {
    let out = node().args(["-p", "typeof require('node:module').stripTypeScriptTypes"]).stdin(Stdio::null()).output();
    match out {
        Ok(o) if o.status.success() && o.stdout.starts_with(b"function") => Ok(()),
        _ => Err("trial runs need Node 22.13 or newer".into()),
    }
}

fn compare(job: &str) -> Trial {
    let not = |why: &str| Trial::Not(why.into());
    let Ok(mut child) = node().args(["-e", include_str!("trial/outside.js")]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn() else { return not("node did not start") };
    let (mut to, mut from) = (child.stdin.take().expect("a pipe"), child.stdout.take().expect("a pipe"));
    let text = std::thread::scope(|s| {
        s.spawn(move || to.write_all(job.as_bytes()));
        let reader = s.spawn(move || {
            let mut text = String::new();
            from.read_to_string(&mut text).map(|_| text)
        });
        let begin = Instant::now();
        while child.try_wait().is_ok_and(|done| done.is_none()) {
            if begin.elapsed() > PATIENCE {
                let _ = child.kill();
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        reader.join().ok().and_then(|r| r.ok())
    });
    let Some(v) = text.and_then(|t| serde_json::from_str::<Value>(&t).ok()) else { return not("it takes too long or needs too much memory") };
    if let Some(why) = v["refused"].as_str() {
        return not(&harmless(why));
    }
    let (number, text) = (|k: &str| v[k].as_u64().unwrap_or(0), |k: &str| harmless(v[k].as_str().unwrap_or_default()));
    match number("differ") {
        0 => Trial::Alike { runs: number("runs"), threw: number("threw"), constant: v["constant"] == true },
        differ => Trial::Different { input: text("input"), before: text("before"), now: text("now"), differ, runs: number("runs") },
    }
}
