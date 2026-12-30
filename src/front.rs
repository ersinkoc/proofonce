//! TypeScript source to the verified subset. This is an allowlist: any syntax
//! not handled here is an error inside a contracted function.

use crate::ast::{self, *};
use crate::found::{self, Found};
use crate::fractions::{CONSTANTS, Facts, Traces};
use crate::table::{self, Node, Step, Table, Uses};
use crate::types::{self, has_list, Files, Module, Texts, Type, Types};
use oxc_allocator::Allocator;
use oxc_ast::ast as js;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};
use oxc_syntax::scope::ScopeFlags;
use oxc_syntax::operator::{
    AssignmentOperator, BinaryOperator, LogicalOperator, UnaryOperator, UpdateOperator,
};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct Diag {
    pub span: Span,
    pub msg: String,
}

type Res<T> = Result<T, Diag>;

trait Bare {
    /// Without what changes nothing when the code runs: parentheses, `as const`
    /// and `satisfies T`.
    fn bare(&self) -> &Self;
}

impl Bare for js::Expression<'_> {
    fn bare(&self) -> &Self {
        match self {
            js::Expression::ParenthesizedExpression(e) => e.expression.bare(),
            js::Expression::TSSatisfiesExpression(e) => e.expression.bare(),
            js::Expression::TSAsExpression(e) if e.type_annotation.is_const_type_reference() => e.expression.bare(),
            e => e,
        }
    }
}

fn err<T>(span: Span, msg: impl Into<String>) -> Res<T> {
    Err(Diag { span, msg: msg.into() })
}

const CONTRACT: [&str; 7] = ["requires", "throws", "ensures", "draft", "assert", "invariant", "decreases"];
const LIBRARY: [&str; 10] =
    ["requires", "throws", "ensures", "draft", "assert", "invariant", "decreases", "isInt", "idiv", "int"];
/// Names with a fixed meaning for the verifier; rebinding them would make the
/// proof talk about different code than the one that runs.
const RESERVED: [&str; 14] = [
    "requires", "throws", "ensures", "draft", "assert", "invariant", "decreases", "isInt", "idiv", "int", "Math", "undefined", "NaN", "Infinity",
];

pub fn parse(src: &str) -> Result<Program, Vec<Diag>> {
    parse_at(src, &Files::default())
}

impl Program {
    /// Parses a changed version of the same file.
    pub fn parse_again(&self, src: &str) -> Result<Program, Vec<Diag>> {
        // Values of texts found with this version have to mean the same in the other.
        parse_with(src, &self.files, &self.texts)
    }

    /// Parses another file in a way that texts are the same numbers in both.
    pub(crate) fn parse_beside(&self, src: &str, files: &Files) -> Result<Program, Vec<Diag>> {
        parse_with(src, files, &self.texts)
    }
}

/// Parses a file that may take types from the ones around it.
pub fn parse_at(src: &str, files: &Files) -> Result<Program, Vec<Diag>> {
    parse_with(src, files, &[])
}

fn parse_with(src: &str, files: &Files, texts: &[Rc<str>]) -> Result<Program, Vec<Diag>> {
    let alloc = Allocator::default();
    let ret = Parser::new(&alloc, src, SourceType::ts()).parse();
    if ret.panicked || !ret.errors.is_empty() {
        let jsx = files.main().extension().is_some_and(|e| e == "tsx" || e == "jsx");
        let hint = if jsx { "; functions with contracts belong in a `.ts` file, because files with JSX are not supported" } else { "" };
        return Err(ret
            .errors
            .iter()
            .map(|e| {
                let at = e.labels.iter().flatten().next();
                let start = at.map_or(0, |l| l.offset() as u32);
                Diag {
                    span: Span::new(start, start + at.map_or(0, |l| l.len() as u32)),
                    msg: format!("syntax error: {e}{hint}"),
                }
            })
            .collect());
    }
    let root = Rc::new(Module::new(&ret.program, files.main(), src));
    let mut link = Link {
        files,
        texts: Rc::new(texts.to_vec().into()),
        root: root.clone(),
        funcs: vec![],
        sigs: vec![],
        open: vec![types::real(&files.main())],
        units: HashMap::new(),
        constants: HashMap::new(),
        patched: vec![],
        sets: vec![],
        converts: vec![],
        given: vec![],
    };
    let unit = lower_program(&ret.program, &root, &mut link)?;
    // Also files that only pass something on are run.
    if link.funcs.iter().flatten().any(|f| f.relies || f.converts) {
        let mut done = HashSet::new();
        while let Some(m) = files.loaded().into_iter().find(|m| !done.contains(&m.path)) {
            done.insert(m.path.clone());
            link.constants_of(&m);
        }
    }
    let out = Program {
        funcs: link.funcs.into_iter().map(|f| f.expect("every function was translated")).collect(),
        own: unit.index.len(),
        texts: link.texts.borrow().clone(),
        skipped: unit.skipped,
        runtime: unit.runtime,
        throws: unit.throws,
        import: unit.import,
        files: files.clone(),
        measured: false,
    };
    let mut diags = vec![];
    reject_recursion(&out, &mut diags);
    if diags.is_empty() {
        reject_unsure(&out, &mut diags);
        for f in out.funcs.iter().filter(|f| f.relies) {
            let own = f.source.as_ref().map_or_else(|| root.name(), |s| s.path.clone());
            if let Some(other) = link.patched.iter().find(|p| **p != own) {
                let msg = format!("`{}` relies on `Object` and `Array`, and {other} may replace a part of them", f.name);
                diags.push(Diag { span: if f.source.is_none() { f.name_span } else { Span::default() }, msg });
            }
        }
        for f in out.funcs.iter().filter(|f| f.sets) {
            let own = f.source.as_ref().map_or_else(|| root.name(), |s| s.path.clone());
            if let Some(other) = link.sets.iter().find(|p| **p != own) {
                let msg = format!("`{}` relies on `Set` or `Map`, and {other} may replace a part of them", f.name);
                diags.push(Diag { span: if f.source.is_none() { f.name_span } else { Span::default() }, msg });
            }
        }
        for f in out.funcs.iter().filter(|f| f.converts) {
            let own = f.source.as_ref().map_or_else(|| root.name(), |s| s.path.clone());
            let given = link.given.iter().filter(|_| f.methods);
            if let Some(other) = link.converts.iter().chain(given).find(|p| **p != own) {
                let msg = format!("`{}` relies on `String` and `Number`, and {other} may replace a part of them", f.name);
                diags.push(Diag { span: if f.source.is_none() { f.name_span } else { Span::default() }, msg });
            }
        }
    }
    for f in &out.funcs {
        if let Some((name, span)) = f.copied.iter().find(|c| root.has_getter(&c.0) || files.has_getter(&c.0)) {
            let msg = format!("`{name}` may not be copied by `...` in `{}`, because a class computes it with `get`; write it out", f.name);
            diags.push(Diag { span: if f.source.is_none() { *span } else { Span::default() }, msg });
        }
    }
    if diags.is_empty() { Ok(out) } else { Err(diags) }
}

/// What all files with functions that are used together have in common.
struct Link<'f> {
    /// Files that may replace the methods of lists.
    patched: Vec<String>,
    /// The same for `Set`.
    sets: Vec<String>,
    /// The same for `String` and `Number`.
    converts: Vec<String>,
    /// The same for their methods.
    given: Vec<String>,
    files: &'f Files,
    texts: Texts,
    root: Rc<Module>,
    /// The functions of all files; `None` while their file is being translated.
    funcs: Vec<Option<Func>>,
    sigs: Vec<Sig>,
    /// Files being translated, to notice those that need each other.
    open: Vec<PathBuf>,
    units: HashMap<PathBuf, Result<Rc<Unit>, String>>,
    constants: HashMap<PathBuf, Rc<Constants>>,
}

/// One file after its functions were translated.
struct Unit {
    /// Its contracted functions, by index into [`Program::funcs`].
    index: HashMap<String, usize>,
    skipped: Vec<String>,
    runtime: Vec<(String, Span)>,
    throws: bool,
    import: Option<(Vec<String>, u32)>,
}

/// A name that is imported as a value.
struct Imported {
    local: String,
    name: String,
    from: String,
}

fn imported(program: &js::Program) -> Vec<Imported> {
    let mut out = vec![];
    for s in &program.body {
        let js::Statement::ImportDeclaration(d) = s else { continue };
        let from = d.source.value.as_str();
        if d.import_kind.is_type() || is_library(from) {
            continue;
        }
        for s in d.specifiers.iter().flatten() {
            if let js::ImportDeclarationSpecifier::ImportSpecifier(s) = s
                && !s.import_kind.is_type()
            {
                out.push(Imported {
                    local: s.local.name.to_string(),
                    name: s.imported.name().to_string(),
                    from: from.to_string(),
                });
            }
        }
    }
    out
}

impl Link<'_> {
    /// The constants of a file. Those that it imports are known if they are used
    /// at one of the `places`, or for another constant.
    fn constants(&mut self, program: &js::Program, types: &Types, scan: &Scan, places: &[Span]) -> Constants {
        let uses = &scan.uses;
        let mut known = Constants::default();
        let mut places = places.to_vec();
        places.extend(program.body.iter().filter_map(|s| match s {
            js::Statement::VariableDeclaration(v) => Some(v.span),
            js::Statement::ExportNamedDeclaration(d) => match &d.declaration {
                Some(js::Declaration::VariableDeclaration(v)) => Some(v.span),
                _ => None,
            },
            _ => None,
        }));
        for i in imported(program) {
            if !used_at(&i.local, uses, &places) {
                continue;
            }
            if let Ok((m, name)) = types.value(&i.from, &i.name)
                && m.values.get(&name) == Some(&false)
            {
                let all = self.constants_of(&m);
                known.plain.insert(i.local.clone(), all.plain.get(&name).cloned().flatten());
                if let Some(n) = all.fractions.get(&name) {
                    known.fractions.insert(i.local.clone(), n.clone());
                }
                if let Some(t) = all.tables.get(&name) {
                    let t = t.clone().and_then(|t| scan.check(&i.local, t, false));
                    known.tables.insert(i.local, t);
                }
            }
        }
        constants(program, types, scan, known)
    }

    fn constants_of(&mut self, m: &Rc<Module>) -> Rc<Constants> {
        let path = types::real(&m.path);
        if let Some(done) = self.constants.get(&path) {
            return done.clone();
        }
        // Two files that need each other's constants find nothing.
        self.constants.insert(path.clone(), Rc::default());
        let alloc = Allocator::default();
        let kind = SourceType::from_path(&m.path).unwrap_or(SourceType::ts());
        let ret = Parser::new(&alloc, &m.text, kind).parse();
        let mut scan = Scan::default();
        scan.visit_program(&ret.program);
        let types = Types::new(self.files, &self.root, m, false, &self.texts);
        let out = Rc::new(self.constants(&ret.program, &types, &scan, &[]));
        if out.patched {
            self.patched.push(m.name());
        }
        if scan.changes_set() {
            self.sets.push(m.name());
        }
        if scan.tables.converts {
            self.converts.push(m.name());
        }
        if scan.tables.given {
            self.given.push(m.name());
        }
        self.constants.insert(path, out.clone());
        out
    }

    /// The function `name` of another file, by index into [`Program::funcs`].
    fn function(&mut self, m: &Rc<Module>, name: &str) -> Result<usize, String> {
        let unit = self.unit(m)?;
        unit.index.get(name).copied().ok_or_else(|| {
            let file = m.name();
            match unit.skipped.iter().any(|s| s == name) {
                true => format!("it has no contract in {file}; give it `requires`/`ensures` to call it here"),
                false => format!("it is not a contracted function in {file}"),
            }
        })
    }

    fn unit(&mut self, m: &Rc<Module>) -> Result<Rc<Unit>, String> {
        let path = types::real(&m.path);
        if let Some(done) = self.units.get(&path) {
            return done.clone();
        }
        let file = m.name();
        if self.open.contains(&path) {
            return Err(format!("{file} needs functions of a file that needs its own, which is not supported yet"));
        }
        if !["ts", "mts", "cts"].iter().any(|e| m.path.extension().is_some_and(|x| x == *e)) {
            return Err(format!("contracts in {file}, which can have JSX, are not supported yet"));
        }
        let before = self.funcs.len();
        self.open.push(path.clone());
        let alloc = Allocator::default();
        let ret = Parser::new(&alloc, &m.text, SourceType::ts()).parse();
        let unit = if ret.panicked || !ret.errors.is_empty() {
            Err(format!("{file} has a syntax error"))
        } else {
            lower_program(&ret.program, m, self).map(Rc::new).map_err(|diags| {
                let first = diags.first().expect("there is a reason");
                let line = m.text[..first.span.start as usize].matches('\n').count() + 1;
                format!("{file}:{line}: {}", first.msg)
            })
        };
        self.open.pop();
        if unit.is_err() {
            // Whatever was found through this file goes with it.
            self.funcs.truncate(before);
            self.sigs.truncate(before);
            self.units.retain(|_, u| !matches!(u, Ok(u) if u.index.values().any(|&i| i >= before)));
        }
        self.units.insert(path, unit.clone());
        unit
    }
}

fn used_at(name: &str, uses: &[(String, Span)], places: &[Span]) -> bool {
    uses.iter().any(|u| u.0 == name && places.iter().any(|p| p.contains_inclusive(u.1)))
}

/// The functions and imports of a file, whether or not they can be verified.
pub struct Outline {
    pub functions: Vec<Shape>,
    /// Arrow functions without braces: the name, all of it, and the value.
    pub values: Vec<(String, Span, Span)>,
    /// Names imported from the library.
    pub names: Vec<String>,
    /// Where the first library import that can take another function starts.
    pub import: Option<u32>,
    /// Path and end of the first library import of any kind.
    pub runtime: Option<(String, u32)>,
    /// Where an import can be added, and whether another import follows there.
    pub top: (u32, bool),
    /// Every `number` in an object type or type alias of this file, unless
    /// there is a trace of fractions.
    pub type_numbers: Vec<Span>,
    /// Signs of fractions in this file and in the others that were given.
    pub traces: Traces,
    /// Uses of names: where, and whether it is a plain call.
    uses: Vec<(String, Span, bool)>,
}

impl Outline {
    /// Whether code that is not verified can call this function: from another
    /// file, or from this one.
    pub fn open_to_unverified_code(&self, name: &str) -> bool {
        self.functions.iter().any(|f| f.name == name && f.exported)
            || self.uses.iter().filter(|u| u.0 == name).any(|(_, span, call)| {
                !call
                    || !self.functions.iter().any(|f| f.contracted && f.span.contains_inclusive(*span))
            })
    }
}

pub struct Shape {
    pub name: String,
    pub name_span: Span,
    pub span: Span,
    /// Byte offset just after the opening brace.
    pub body_start: u32,
    pub contracted: bool,
    pub exported: bool,
    /// Every `number` written as a type in this function, except for fields.
    pub numbers: Vec<Span>,
}

/// Every `number` that is written as a type.
pub(crate) fn numbers(src: &str) -> Vec<Span> {
    struct Numbers(Vec<Span>);
    impl<'a> Visit<'a> for Numbers {
        fn visit_ts_number_keyword(&mut self, it: &js::TSNumberKeyword) {
            self.0.push(it.span);
        }
    }
    let alloc = Allocator::default();
    let ret = Parser::new(&alloc, src, SourceType::ts()).parse();
    let mut all = Numbers(vec![]);
    all.visit_program(&ret.program);
    all.0
}

pub fn outline(src: &str) -> Result<Outline, Vec<Diag>> {
    outline_with(src, &Traces::default())
}

/// `more` are traces from other files that use the same types.
pub fn outline_with(src: &str, more: &Traces) -> Result<Outline, Vec<Diag>> {
    let alloc = Allocator::default();
    let ret = Parser::new(&alloc, src, SourceType::ts()).parse();
    if ret.panicked || !ret.errors.is_empty() {
        return Err(parse(src).err().unwrap_or_default());
    }
    let (mut raws, mut library) = (vec![], Library::default());
    for s in &ret.program.body {
        top_level(s, &mut raws, &mut library).map_err(|d| vec![d])?;
    }
    let mut scan = Scan::default();
    scan.visit_program(&ret.program);
    let traces = Facts::new(&ret.program, src, more.at.as_deref()).solve(more);
    let whole = scan.whole(&traces);
    let values = raws.iter().filter(|r| r.expression).map(|r| (r.name.name.to_string(), r.span, r.body.span)).collect();
    let functions = raws
        .iter()
        .filter(|r| !r.expression)
        .map(|r| Shape {
            name: r.name.name.to_string(),
            name_span: r.name.span,
            span: r.span,
            body_start: r.body.span.start + 1,
            contracted: !library.names.is_empty()
                && scan.markers.iter().any(|m| r.span.contains_inclusive(*m)),
            exported: r.exported,
            numbers: whole
                .iter()
                .filter(|n| r.span.contains_inclusive(n.0) && !matches!(n.1, Owner::Field(_)))
                .map(|n| n.0)
                .collect(),
        })
        .collect();
    // The types of parameters can be written in place.
    let in_place = raws.iter().map(|r| r.span);
    let types: Vec<Span> = ret
        .program
        .body
        .iter()
        .filter_map(|s| match s {
            js::Statement::ExportNamedDeclaration(d) => d.declaration.as_ref(),
            s => s.as_declaration(),
        })
        .filter(|d| {
            matches!(d, js::Declaration::TSInterfaceDeclaration(_) | js::Declaration::TSTypeAliasDeclaration(_))
        })
        .map(|d| d.span())
        .collect();
    let inside = |mut of: Box<dyn Iterator<Item = Span> + '_>, n: Span| of.any(|t| t.contains_inclusive(n));
    let type_numbers = whole
        .iter()
        .filter(|(span, owner)| {
            inside(Box::new(types.iter().copied()), *span)
                || matches!(owner, Owner::Field(_)) && inside(Box::new(in_place.clone()), *span)
        })
        .map(|n| n.0)
        .collect();
    let line_after = |at: u32| src[at as usize..].find('\n').map_or(src.len() as u32, |i| at + i as u32 + 1);
    let top = match ret.program.body.first() {
        Some(js::Statement::ImportDeclaration(d)) => (d.span.start, true),
        // Directives such as "use client" have to stay first.
        _ => match (ret.program.directives.last(), &ret.program.hashbang) {
            (Some(d), _) => (line_after(d.span.end), false),
            (None, Some(h)) => (line_after(h.span.end), false),
            (None, None) => (0, false),
        },
    };
    let uses = scan
        .uses
        .into_iter()
        .map(|(name, span)| {
            let call = scan.called.contains(&span);
            (name, span, call)
        })
        .collect();
    let runtime = library.files.first().map(|(from, span)| (from.clone(), span.end));
    Ok(Outline {
        functions,
        values,
        names: library.names.into_iter().collect(),
        import: library.start,
        runtime,
        top,
        type_numbers,
        traces,
        uses,
    })
}

/// A top-level function, whichever way it was written.
struct Raw<'b, 'a> {
    name: &'b js::BindingIdentifier<'a>,
    params: &'b js::FormalParameters<'a>,
    ret: Option<&'b js::TSTypeAnnotation<'a>>,
    body: &'b js::FunctionBody<'a>,
    span: Span,
    exported: bool,
    /// An arrow function without braces, which has no room for a contract.
    expression: bool,
    /// Set when the declaration itself is outside the subset.
    unsupported: Option<&'static str>,
}

/// `Math` functions that code outside the contracts may use as well. Methods
/// inherited from `Object` can hand out or change `Math` itself.
const PURE_MATH: [&str; 36] = [
    "abs", "acos", "acosh", "asin", "asinh", "atan", "atan2", "atanh", "cbrt", "ceil", "clz32", "cos",
    "cosh", "exp", "expm1", "floor", "fround", "hypot", "imul", "log", "log10", "log1p", "log2", "max",
    "min", "pow", "random", "round", "sign", "sin", "sinh", "sqrt", "tan", "tanh", "trunc", "f16round",
];

/// Facts about the whole file, at any depth.
#[derive(Default)]
struct Scan {
    markers: Vec<Span>,
    assigned: Vec<(String, Span)>,
    /// Every name that is bound, also as a type, and the part of the file that
    /// it is for, unless that is all of it.
    bound: Vec<(String, Span, Option<Span>)>,
    /// Functions and blocks around the current place, and whether `var` is for them.
    scopes: Vec<(Span, bool)>,
    /// The names among them that exist when the code runs, and their scope. Only
    /// these can keep an assignment from reaching a function of the file.
    values: HashMap<Span, Option<Span>>,
    /// Uses of `Math` that could replace one of its functions.
    math: Vec<Span>,
    uses: Vec<(String, Span)>,
    /// Names that are called directly.
    called: Vec<Span>,
    /// Every `number`, and what it is the type of.
    numbers: Vec<(Span, Owner)>,
    /// Every use of a type by its name, and what it is the type of.
    named: Vec<(Owner, String)>,
    /// What the type being visited belongs to.
    owner: Owner,
    tables: Uses,
}

/// What a type is written for.
#[derive(Clone, Default, PartialEq)]
enum Owner {
    #[default]
    Other,
    /// A field of an object type.
    Field(String),
    /// A type alias, unless it is for a field of the object it stands for.
    Alias(String),
}

impl Scan {
    /// Every `number` without a trace of fractions, and what it is the type of.
    fn whole(&self, traces: &Traces) -> Vec<(Span, Owner)> {
        // An alias shares the fate of the fields and aliases it is used for.
        let mut aliases: HashSet<&str> = HashSet::new();
        let fractional = |owner: &Owner, aliases: &HashSet<&str>| match owner {
            Owner::Field(name) => traces.of_field(name).is_some(),
            Owner::Alias(name) => traces.of_alias(name) || aliases.contains(name.as_str()),
            Owner::Other => false,
        };
        loop {
            let before = aliases.len();
            for (owner, name) in &self.named {
                if fractional(owner, &aliases) {
                    aliases.insert(name);
                }
            }
            if aliases.len() == before {
                break;
            }
        }
        self.numbers.iter().filter(|n| !fractional(&n.1, &aliases)).cloned().collect()
    }

    /// `Object` can be another one here, or have another `freeze`.
    fn has_object(&self) -> bool {
        !self.bound.iter().any(|b| b.0 == "Object")
    }

    /// Whether the file leaves the table `name` as it is, and if not, why.
    fn check(&self, name: &str, t: Rc<Table>, exported: bool) -> Result<Rc<Table>, String> {
        if self.patched() {
            return Err(PATCHED.into());
        }
        if t.has_set() && (self.changes_set() || self.bound.iter().any(|b| b.0 == "Set")) {
            return Err("this file may use another `Set`, or replace a part of it; it can only be used here as `new Set([...])`".into());
        }
        let exported = exported || self.tables.exported.contains(name);
        let places = self.uses.iter().filter(|u| u.0 == name && !self.is_local(name, u.1)).map(|u| u.1);
        match t.changes(&self.tables, self.has_object(), exported, places) {
            None => Ok(t),
            Some(why) => Err(why),
        }
    }

    /// Whether the file may replace `Set` or a part of it.
    fn changes_set(&self) -> bool {
        let is_set = |name: &str| matches!(name, "Set" | "Map");
        self.tables.sets
            || self.assigned.iter().any(|b| is_set(&b.0))
            || self.uses.iter().any(|u| is_set(&u.0) && !self.tables.is_plain(u.1))
    }

    fn within(&mut self, span: Span, function: bool, visit: impl FnOnce(&mut Self)) {
        self.scopes.push((span, function));
        visit(self);
        self.scopes.pop();
    }

    fn values<'i, 'a: 'i>(&mut self, ids: impl IntoIterator<Item = &'i js::BindingIdentifier<'a>>, scope: Option<Span>) {
        self.values.extend(ids.into_iter().map(|id| (id.span, scope)));
    }

    fn parameters(&mut self, params: &js::FormalParameters, function: Span) {
        for p in &params.items {
            self.values(p.pattern.get_binding_identifiers(), Some(function));
        }
        if let Some(rest) = &params.rest {
            self.values(rest.rest.argument.get_binding_identifiers(), Some(function));
        }
    }

    fn scope(&self) -> Option<Span> {
        self.scopes.last().map(|s| s.0)
    }

    /// Whether the file may replace a part of `Object` or `Array`.
    fn patched(&self) -> bool {
        let own = |name: &str, at: Span| {
            self.bound.iter().filter(|b| b.0 == name).any(|b| self.values.get(&b.1).is_some_and(|s| s.is_none_or(|s| s.contains_inclusive(at))))
        };
        // Another name could stand for `Array`, wherever that came from.
        let other = |name: &str| {
            let changes = self.assigned.iter().any(|a| a.0 == name);
            self.bound.iter().any(|b| b.0 == name && (changes || !self.tables.made.contains(&b.1)))
        };
        self.tables.patched
            || self.tables.global.iter().any(|(name, at)| !own(name, *at))
            || self.tables.prototypes.iter().any(|(name, _)| other(name))
    }

    /// Whether this use of a name means something that is bound around it, and
    /// not the function of the file.
    fn is_local(&self, name: &str, at: Span) -> bool {
        self.bound.iter().filter(|b| b.0 == name).any(|(_, binding, _)| {
            self.values.get(binding).copied().flatten().is_some_and(|s| s.contains_inclusive(at))
        })
    }
}

/// Whether the operand of `delete` is `Math.x` in any spelling.
fn deletes_from_math(e: &js::Expression) -> bool {
    let member = match e.get_inner_expression() {
        js::Expression::ChainExpression(c) => match &c.expression {
            js::ChainElement::TSNonNullExpression(e) => return deletes_from_math(&e.expression),
            c => c.as_member_expression(),
        },
        e => e.as_member_expression(),
    };
    member.is_some_and(|m| is_math(m.object()))
}

fn is_math(e: &js::Expression) -> bool {
    matches!(e, js::Expression::Identifier(id) if id.name == "Math")
}

impl<'a> Visit<'a> for Scan {
    fn visit_call_expression(&mut self, it: &js::CallExpression<'a>) {
        if let js::Expression::Identifier(id) = &it.callee
            && CONTRACT.contains(&id.name.as_str())
        {
            self.markers.push(it.span);
        }
        if let js::Expression::Identifier(id) = &it.callee {
            self.called.push(id.span);
        }
        self.tables.call(it);
        walk::walk_call_expression(self, it);
    }

    fn visit_expression(&mut self, it: &js::Expression<'a>) {
        self.tables.expression(it);
        walk::walk_expression(self, it);
    }

    fn visit_tagged_template_expression(&mut self, it: &js::TaggedTemplateExpression<'a>) {
        self.tables.tag(it);
        walk::walk_tagged_template_expression(self, it);
    }

    fn visit_export_specifier(&mut self, it: &js::ExportSpecifier<'a>) {
        self.tables.export(it);
        walk::walk_export_specifier(self, it);
    }

    fn visit_template_literal(&mut self, it: &js::TemplateLiteral<'a>) {
        for part in &it.quasis {
            // What it says once `\x63` and the like are read; without that it is not known.
            match &part.value.cooked {
                Some(text) => self.tables.field(text),
                None => self.tables.patched = true,
            }
        }
        walk::walk_template_literal(self, it);
    }

    fn visit_computed_member_expression(&mut self, it: &js::ComputedMemberExpression<'a>) {
        self.tables.computed(it);
        walk::walk_computed_member_expression(self, it);
    }

    fn visit_string_literal(&mut self, it: &js::StringLiteral<'a>) {
        self.tables.field(&it.value);
    }

    fn visit_binding_property(&mut self, it: &js::BindingProperty<'a>) {
        if let Some(name) = it.key.static_name() {
            self.tables.field(&name);
        }
        walk::walk_binding_property(self, it);
    }

    fn visit_assignment_target_property_property(&mut self, it: &js::AssignmentTargetPropertyProperty<'a>) {
        if let Some(name) = it.name.static_name() {
            self.tables.field(&name);
        }
        walk::walk_assignment_target_property_property(self, it);
    }

    fn visit_static_member_expression(&mut self, it: &js::StaticMemberExpression<'a>) {
        let name = it.property.name.as_str();
        self.tables.member(it);
        // Reading these changes nothing.
        if !is_math(&it.object) || !(PURE_MATH.contains(&name) || CONSTANTS.contains(&name)) {
            walk::walk_static_member_expression(self, it);
        }
    }

    fn visit_unary_expression(&mut self, it: &js::UnaryExpression<'a>) {
        if it.operator == UnaryOperator::Delete && deletes_from_math(&it.argument) {
            self.math.push(it.span);
        }
        if it.operator == UnaryOperator::Typeof {
            self.tables.type_of(&it.argument);
        }
        self.tables.unary(it);
        walk::walk_unary_expression(self, it);
    }

    fn visit_function(&mut self, it: &js::Function<'a>, flags: ScopeFlags) {
        // Without a body it only describes a function to `tsc`.
        if it.body.is_some() && !it.declare {
            // The name of a function expression is only for itself.
            let scope = if it.is_expression() { Some(it.span) } else { self.scope() };
            self.values(&it.id, scope);
            self.tables.made.extend(it.id.iter().map(|id| id.span));
            self.parameters(&it.params, it.span);
        }
        self.within(it.span, false, |s| walk::walk_function(s, it, flags));
    }

    fn visit_arrow_function_expression(&mut self, it: &js::ArrowFunctionExpression<'a>) {
        self.parameters(&it.params, it.span);
        self.within(it.span, false, |s| walk::walk_arrow_function_expression(s, it));
    }

    /// Not the same scope as the parameters: their default values do not see it.
    fn visit_function_body(&mut self, it: &js::FunctionBody<'a>) {
        self.within(it.span, true, |s| walk::walk_function_body(s, it));
    }

    fn visit_class(&mut self, it: &js::Class<'a>) {
        if !it.declare {
            let scope = if it.is_expression() { Some(it.span) } else { self.scope() };
            self.values(&it.id, scope);
            self.tables.made.extend(it.id.iter().map(|id| id.span));
        }
        self.within(it.span, false, |s| walk::walk_class(s, it));
    }

    fn visit_static_block(&mut self, it: &js::StaticBlock<'a>) {
        self.within(it.span, true, |s| walk::walk_static_block(s, it));
    }

    fn visit_block_statement(&mut self, it: &js::BlockStatement<'a>) {
        self.within(it.span, false, |s| walk::walk_block_statement(s, it));
    }

    fn visit_switch_statement(&mut self, it: &js::SwitchStatement<'a>) {
        // What is compared does not see the names of the cases.
        self.visit_expression(&it.discriminant);
        let cases = Span::new(it.discriminant.span().end, it.span.end);
        self.within(cases, false, |s| s.visit_switch_cases(&it.cases));
    }

    fn visit_catch_clause(&mut self, it: &js::CatchClause<'a>) {
        if let Some(p) = &it.param {
            self.values(p.pattern.get_binding_identifiers(), Some(it.span));
        }
        self.within(it.span, false, |s| walk::walk_catch_clause(s, it));
    }

    fn visit_for_statement(&mut self, it: &js::ForStatement<'a>) {
        self.within(it.span, false, |s| walk::walk_for_statement(s, it));
    }

    fn visit_for_of_statement(&mut self, it: &js::ForOfStatement<'a>) {
        self.tables.for_of(it);
        self.within(it.span, false, |s| walk::walk_for_of_statement(s, it));
    }

    fn visit_for_in_statement(&mut self, it: &js::ForInStatement<'a>) {
        self.within(it.span, false, |s| walk::walk_for_in_statement(s, it));
    }

    fn visit_variable_declaration(&mut self, it: &js::VariableDeclaration<'a>) {
        if !it.declare {
            let scope = match it.kind {
                js::VariableDeclarationKind::Var => self.scopes.iter().rev().find(|s| s.1).map(|s| s.0),
                _ => self.scope(),
            };
            self.values(it.declarations.iter().flat_map(|d| d.id.get_binding_identifiers()), scope);
        }
        walk::walk_variable_declaration(self, it);
    }

    /// Names of parameters in types are for reading only.
    fn visit_ts_type(&mut self, it: &js::TSType<'a>) {
        let (before, patched, global) = (self.uses.len(), self.tables.patched, self.tables.global.len());
        self.within(it.span(), true, |s| walk::walk_ts_type(s, it));
        self.tables.types(self.uses[before..].iter().map(|u| u.1));
        self.tables.patched = patched;
        self.tables.global.truncate(global);
    }

    fn visit_ts_interface_declaration(&mut self, it: &js::TSInterfaceDeclaration<'a>) {
        let patched = self.tables.patched;
        walk::walk_ts_interface_declaration(self, it);
        self.tables.patched = patched;
    }

    fn visit_new_expression(&mut self, it: &js::NewExpression<'a>) {
        self.tables.new_object(it);
        walk::walk_new_expression(self, it);
    }

    fn visit_binary_expression(&mut self, it: &js::BinaryExpression<'a>) {
        self.tables.binary(it);
        walk::walk_binary_expression(self, it);
    }

    fn visit_ts_interface_body(&mut self, it: &js::TSInterfaceBody<'a>) {
        self.within(it.span, true, |s| walk::walk_ts_interface_body(s, it));
    }

    fn visit_ts_module_block(&mut self, it: &js::TSModuleBlock<'a>) {
        self.within(it.span, true, |s| walk::walk_ts_module_block(s, it));
    }

    fn visit_simple_assignment_target(&mut self, it: &js::SimpleAssignmentTarget<'a>) {
        // A type assertion does not change what is assigned.
        if let Some(id) = it.get_expression().map_or_else(
            || match it {
                js::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => Some(&**id),
                _ => None,
            },
            |e| e.get_inner_expression().get_identifier_reference(),
        ) {
            self.assigned.push((id.name.to_string(), id.span));
        }
        let inner = it.get_expression().and_then(|e| e.get_inner_expression().as_member_expression());
        if it.as_member_expression().or(inner).is_some_and(|m| is_math(m.object())) {
            self.math.push(it.span());
        }
        self.tables.target(it);
        walk::walk_simple_assignment_target(self, it);
    }

    fn visit_assignment_target_property_identifier(
        &mut self,
        it: &js::AssignmentTargetPropertyIdentifier<'a>,
    ) {
        self.assigned.push((it.binding.name.to_string(), it.binding.span));
        self.tables.field(&it.binding.name);
        walk::walk_assignment_target_property_identifier(self, it);
    }

    fn visit_binding_identifier(&mut self, it: &js::BindingIdentifier<'a>) {
        let scope = self.values.get(&it.span).copied().unwrap_or(self.scope());
        self.bound.push((it.name.to_string(), it.span, scope));
    }

    fn visit_ts_number_keyword(&mut self, it: &js::TSNumberKeyword) {
        self.numbers.push((it.span, self.owner.clone()));
    }

    fn visit_ts_type_reference(&mut self, it: &js::TSTypeReference<'a>) {
        if let js::TSTypeName::IdentifierReference(id) = &it.type_name {
            self.named.push((self.owner.clone(), id.name.to_string()));
        }
        walk::walk_ts_type_reference(self, it);
    }

    fn visit_ts_type_alias_declaration(&mut self, it: &js::TSTypeAliasDeclaration<'a>) {
        let outer = std::mem::replace(&mut self.owner, Owner::Alias(it.id.name.to_string()));
        walk::walk_ts_type_alias_declaration(self, it);
        self.owner = outer;
    }

    fn visit_ts_property_signature(&mut self, it: &js::TSPropertySignature<'a>) {
        let field = Owner::Field(it.key.static_name().unwrap_or_default().to_string());
        let outer = std::mem::replace(&mut self.owner, field);
        walk::walk_ts_property_signature(self, it);
        self.owner = outer;
    }

    fn visit_identifier_reference(&mut self, it: &js::IdentifierReference<'a>) {
        self.uses.push((it.name.to_string(), it.span));
        self.tables.name(it);
        if it.name == "Math" {
            self.math.push(it.span);
        }
    }
}

/// Translates the functions of the file `m`, and those it calls in other files.
fn lower_program(program: &js::Program, m: &Rc<Module>, link: &mut Link) -> Result<Unit, Vec<Diag>> {
    let mut raws = vec![];
    let mut library = Library::default();
    let mut diags = vec![];
    for s in &program.body {
        if let Err(d) = top_level(s, &mut raws, &mut library) {
            diags.push(d);
        }
    }
    let imports = library.names;
    let mut scan = Scan::default();
    scan.visit_program(program);
    // Without the import, `assert` and friends are somebody else's functions.
    if imports.is_empty() {
        scan.markers.clear();
    }

    let has_contract = |r: &Raw| scan.markers.iter().any(|m| r.span.contains_inclusive(*m));
    for m in &scan.markers {
        if !raws.iter().any(|r| r.span.contains_inclusive(*m)) {
            diags.push(Diag {
                span: *m,
                msg: "contracts can only be verified in a top-level `function` or `const f = (...) => {...}`".into(),
            });
        }
    }

    let base = link.funcs.len();
    let mut index = HashMap::new();
    let mut names = HashSet::new();
    let import = library.start.map(|at| (imports.iter().cloned().collect(), at));
    let (contracted, rest): (Vec<_>, Vec<_>) = raws.iter().partition(|r| has_contract(r));
    for r in contracted.iter().chain(&rest) {
        if !names.insert(r.name.name.as_str()) {
            diags.push(Diag { span: r.name.span, msg: format!("`{}` is defined twice", r.name.name) });
        }
    }
    let skipped: Vec<String> = rest.iter().map(|r| r.name.name.to_string()).collect();
    for (i, r) in contracted.iter().enumerate() {
        index.insert(r.name.name.to_string(), base + i);
    }
    for (name, span) in &scan.assigned {
        let free = name == "throws" && !imports.contains("throws");
        if index.contains_key(name) && !scan.is_local(name, *span) || RESERVED.contains(&name.as_str()) && !free {
            diags.push(Diag { span: *span, msg: format!("`{name}` cannot be reassigned") });
        }
    }
    for (name, span, scope) in &scan.bound {
        // Older code can use this name for something else.
        let free = name == "throws" && !imports.contains("throws");
        if RESERVED.contains(&name.as_str()) && !free && !library.spans.contains(span) {
            diags.push(Diag {
                span: *span,
                msg: format!("`{name}` is reserved for the verifier and cannot be redefined"),
            });
        }
        // Inside a function or block it is something else, and seen as such.
        if scope.is_none() && index.get(name).is_some_and(|&i| contracted[i - base].name.span != *span) {
            diags.push(Diag {
                span: *span,
                msg: format!("`{name}` is a contracted function; use another name here"),
            });
        }
    }
    for span in &scan.math {
        diags.push(Diag { span: *span, msg: "`Math` can only be used for its functions and constants".into() });
    }

    let types = Types::new(link.files, &link.root, m, imports.contains("int"), &link.texts);
    let places: Vec<Span> = contracted.iter().map(|r| r.span).collect();
    let constants = link.constants(program, &types, &scan, &places);
    if constants.patched {
        link.patched.push(m.name());
    }
    if scan.changes_set() {
        link.sets.push(m.name());
    }
    if scan.tables.converts {
        link.converts.push(m.name());
    }
    if scan.tables.given {
        link.given.push(m.name());
    }
    let mut sigs = vec![];
    for r in &contracted {
        match signature(r, &types, &constants) {
            Ok(s) => sigs.push(s),
            Err(d) => diags.push(d),
        }
    }
    if !diags.is_empty() {
        return Err(diags);
    }
    let other = !Rc::ptr_eq(m, &link.root);
    if other {
        // The proofs are about the real `idiv`, also when it is used over there.
        for (from, span) in &library.files {
            if let Err(why) = types.library(from, imports.contains("throws")) {
                return err(*span, why).map_err(|d| vec![d]);
            }
        }
    }
    link.funcs.extend(contracted.iter().map(|_| None));
    link.sigs.extend(sigs);
    let own = index.clone();
    let mut unusable = HashMap::new();
    for i in imported(program) {
        if index.contains_key(&i.local) || !used_at(&i.local, &scan.uses, &places) {
            continue;
        }
        let found = types.value(&i.from, &i.name).and_then(|(m, name)| match m.values.get(&name) {
            Some(true) => link.function(&m, &name).map(Some),
            Some(false) => Ok(None),
            None => Err(format!("it is not a function or a constant in {}", m.name())),
        });
        match found {
            Ok(Some(f)) => {
                index.insert(i.local, f);
            }
            Ok(None) => {}
            Err(why) => {
                unusable.insert(i.local, why);
            }
        }
    }
    let source = other.then(|| Rc::new(Source { path: m.name(), text: m.text.clone() }));
    for (n, r) in contracted.iter().enumerate() {
        let lower = Lower {
            own: base + n,
            index: &index,
            unusable: &unusable,
            source: &source,
            sigs: &link.sigs,
            types: &types,
            constants: &constants,
            imports: &imports,
            skipped: &skipped,
            vars: vec![],
            lists: vec![],
            maybes: vec![],
            relies: Cell::new(false),
            sets: Cell::new(false),
            converts: Cell::new(false),
            methods: Cell::new(false),
            copied: vec![],
            fresh: HashMap::new(),
            unnamed: HashMap::new(),
            twice: false,
            throws: false,
            shared: Default::default(),
            expected: None,
            gives: None,
            unsure: vec![],
            given: vec![],
            copies: 1,
            most_copies: 1,
            computed: vec![],
            marks: HashMap::new(),
            found: vec![],
            mutable: vec![],
            changing: vec![],
            each: vec![],
            scopes: vec![Scope::new()],
            in_contract: false,
            for_item: false,
            nest: false,
            around: vec![],
        };
        match lower.func(r, &link.sigs[base + n]) {
            Ok(f) => link.funcs[base + n] = Some(f),
            Err(d) => diags.push(d),
        }
    }
    let unit = Unit { index: own, skipped, runtime: library.files, throws: imports.contains("throws"), import };
    if diags.is_empty() { Ok(unit) } else { Err(diags) }
}

/// What the file imports from the runtime library.
#[derive(Default)]
struct Library {
    names: HashSet<String>,
    spans: Vec<Span>,
    files: Vec<(String, Span)>,
    /// Where the first import that can take another function starts.
    start: Option<u32>,
}

/// Collects functions and library imports. Other declarations need no handling:
/// [`Scan`] sees every name bound anywhere in the file.
fn top_level<'b, 'a>(
    s: &'b js::Statement<'a>,
    raws: &mut Vec<Raw<'b, 'a>>,
    library: &mut Library,
) -> Res<()> {
    let before = raws.len();
    match s {
        js::Statement::ImportDeclaration(d) => return import(d, library),
        js::Statement::ExportNamedDeclaration(d) => match &d.declaration {
            Some(js::Declaration::FunctionDeclaration(f)) => function(f, raws),
            Some(js::Declaration::VariableDeclaration(v)) => variables(v, raws),
            _ => {}
        },
        js::Statement::ExportDefaultDeclaration(d) => {
            if let js::ExportDefaultDeclarationKind::FunctionDeclaration(f) = &d.declaration {
                function(f, raws);
            }
        }
        js::Statement::FunctionDeclaration(f) => function(f, raws),
        js::Statement::VariableDeclaration(v) => variables(v, raws),
        _ => {}
    }
    if matches!(s, js::Statement::ExportNamedDeclaration(_) | js::Statement::ExportDefaultDeclaration(_)) {
        raws[before..].iter_mut().for_each(|r| r.exported = true);
    }
    Ok(())
}

/// Name of the npm package, imported without a path.
const PACKAGE: &str = "proofonce";

fn import(d: &js::ImportDeclaration, library: &mut Library) -> Res<()> {
    let from = d.source.value.as_str();
    if !is_library(from) {
        return Ok(());
    }
    plain_library(from).map_err(|msg| Diag { span: d.source.span, msg })?;
    library.files.push((from.to_string(), d.source.span));
    for s in d.specifiers.iter().flatten() {
        let js::ImportDeclarationSpecifier::ImportSpecifier(s) = s else {
            return err(d.span, "import the names one by one: `import { requires, ensures } from ...`");
        };
        let name = s.imported.name().to_string();
        if !LIBRARY.contains(&name.as_str()) {
            return err(s.span, format!("proofonce has no `{name}`"));
        }
        if name != s.local.name.as_str() {
            return err(s.local.span, format!("`{name}` cannot be imported under another name"));
        }
        library.names.insert(name);
        if !d.import_kind.is_type() {
            library.start.get_or_insert(d.span.start);
        }
        library.spans.push(s.local.span);
    }
    Ok(())
}

pub(crate) fn is_relative(from: &str) -> bool {
    from.starts_with("./") || from.starts_with("../") || matches!(from, "." | "..")
}

pub(crate) fn is_library(from: &str) -> bool {
    let file = from.rsplit('/').next().unwrap_or_default();
    from == PACKAGE || is_relative(from) && matches!(file, "proofonce" | "proofonce.ts" | "proofonce.js")
}

/// Any other spelling may load a different file than the one that is checked.
fn plain_library(from: &str) -> Result<(), String> {
    let mut folders = from.trim_start_matches("./").trim_start_matches("../").split('/');
    let plain = |s: &str| {
        !matches!(s, "" | "." | "..")
            && s.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
    };
    if from == PACKAGE || from.ends_with("/proofonce.ts") && folders.all(plain) {
        return Ok(());
    }
    Err("import the runtime by its plain path, ending in `/proofonce.ts`".into())
}

/// The runtime that proofs are about, as a source file and as the npm package.
pub const RUNTIME: &str = include_str!("../runtime/proofonce.ts");

/// Version of the npm package that this verifier accepts.
pub fn runtime_version() -> String {
    let json: serde_json::Value =
        serde_json::from_str(PACKAGE_JSON).expect("the embedded package.json is valid");
    json["version"].as_str().unwrap_or_default().to_string()
}

const PACKAGE_JSON: &str = include_str!("../runtime/package.json");
const PACKAGE_FILES: [(&str, &str); 2] = [
    ("proofonce.js", include_str!("../runtime/proofonce.js")),
    ("proofonce.d.ts", include_str!("../runtime/proofonce.d.ts")),
];

/// A file that merely has the right name could define `idiv` differently, so the
/// imported file must be the one this verifier was built with.
pub fn check_runtime(prog: &Program, file: &Path) -> Vec<Diag> {
    let throws = prog.throws || prog.funcs.iter().any(|f| !f.throws.is_empty());
    prog.runtime
        .iter()
        .filter_map(|(from, span)| check_library(file, from, throws).err().map(|msg| Diag { span: *span, msg }))
        .collect()
}

/// The runtime as it was before `throws`, in one of its files. It still does for
/// whoever does not use that.
fn without_throws(text: &str) -> String {
    let start = text.find("/** The function throws if").expect("in each of these files");
    let end = start + 1 + text[start + 1..].find("/** ").expect("`ensures` comes next");
    format!("{}{}", &text[..start], &text[end..])
}
const VERSION_WITHOUT_THROWS: &str = "0.2.0";

/// Whether this import, written in `file`, leads to the real library, and to one
/// that has `throws` if that is needed.
pub(crate) fn check_library(file: &Path, from: &str, throws: bool) -> Result<(), String> {
    plain_library(from)?;
    // Node resolves imports from the real location of a file, not from a link.
    let file = &types::real(file);
    if from == PACKAGE { check_package(file, throws) } else { check_copy(file, from, throws) }
}

fn check_copy(file: &Path, from: &str, throws: bool) -> Result<(), String> {
    let path = file.parent().unwrap_or(Path::new("")).join(from);
    let text = read(&path)?;
    if same_lines(&text, RUNTIME) {
        return Ok(());
    }
    if same_lines(&text, &without_throws(RUNTIME)) {
        return if throws { Err("this file has no `throws` yet; delete it and run `proofonce init`".into()) } else { Ok(()) };
    }
    Err("this file differs from the runtime of this verifier; delete it and run `proofonce init`".into())
}

/// Finds the installed package the way Node does: in the nearest `node_modules`,
/// unless the project itself has the package's name.
fn check_package(file: &Path, throws: bool) -> Result<(), String> {
    // Node may accept a file that this parser does not, so failing to read one
    // must never pass for a file without anything of interest.
    let manifest = |path: &Path| {
        serde_json::from_str::<serde_json::Value>(&read(path)?)
            .map_err(|e| format!("cannot parse {}: {e}", plain(path)))
    };
    let ours: serde_json::Value =
        serde_json::from_str(PACKAGE_JSON).expect("the embedded package.json is valid");
    let install = format!("`npm install {PACKAGE}@{}`", runtime_version());
    let folders = || file.ancestors().skip(1);
    // `require` also takes a single file of that name. Stopping there makes the
    // checks below fail, which is right: it is not the package.
    let found = |d: &Path| d.exists() || ["js", "json", "node"].iter().any(|e| d.with_extension(e).exists());
    let mut itself = folders().find(|d| d.join("package.json").exists());
    if let Some(d) = itself {
        let project = manifest(&d.join("package.json"))?;
        itself = itself.filter(|_| project["name"] == PACKAGE && !project["exports"].is_null());
    }
    let dir = itself
        .map(Path::to_path_buf)
        .or_else(|| folders().map(|d| d.join("node_modules").join(PACKAGE)).find(|d| found(d)))
        .ok_or_else(|| format!("the package is not installed; run {install}"))?;
    let mut theirs = manifest(&dir.join("package.json"))?;
    // Many fields can redirect an import, some for bundlers only, so all of them
    // must match. Old versions of npm add notes of their own, marked with `_`.
    if let Some(fields) = theirs.as_object_mut() {
        fields.retain(|name, _| !name.starts_with('_'));
    }
    let mut old = ours.clone();
    old["version"] = VERSION_WITHOUT_THROWS.into();
    let (mut same, mut older) = (theirs == ours, theirs == old);
    for (name, text) in PACKAGE_FILES {
        let theirs = read(&dir.join(name))?;
        same &= same_lines(&theirs, text);
        older &= same_lines(&theirs, &without_throws(text));
    }
    if same || older && !throws {
        return Ok(());
    }
    if older {
        return Err(format!("{} has no `throws` yet; run {install}", plain(&dir)));
    }
    Err(format!("{} differs from the runtime of this verifier; run {install}", plain(&dir)))
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {e}", plain(path)))
}

/// Without the `\\?\` that Windows puts in front of canonical paths.
fn plain(path: &Path) -> String {
    let text = path.display().to_string();
    text.strip_prefix(r"\\?\").unwrap_or(&text).to_string()
}

/// Ignores the kind of line break, which Git may have changed.
fn same_lines(a: &str, b: &str) -> bool {
    a.lines().eq(b.lines())
}

fn function<'b, 'a>(f: &'b js::Function<'a>, raws: &mut Vec<Raw<'b, 'a>>) {
    let (Some(name), Some(body)) = (&f.id, &f.body) else { return };
    let unsupported = if f.r#async {
        Some("an `async` function")
    } else if f.generator {
        Some("a generator function")
    } else if f.type_parameters.is_some() {
        Some("a generic function")
    } else if f.this_param.is_some() {
        Some("a `this` parameter")
    } else {
        None
    };
    raws.push(Raw { name, params: &f.params, ret: f.return_type.as_deref(), body, span: f.span, exported: false, expression: false, unsupported });
}

fn variables<'b, 'a>(v: &'b js::VariableDeclaration<'a>, raws: &mut Vec<Raw<'b, 'a>>) {
    for d in &v.declarations {
        if let (js::BindingPattern::BindingIdentifier(name), Some(js::Expression::ArrowFunctionExpression(f))) =
            (&d.id, &d.init)
        {
            let unsupported = if f.r#async {
                Some("an `async` function")
            } else if f.type_parameters.is_some() {
                Some("a generic function")
            } else if f.expression {
                Some("an arrow function without braces")
            } else if v.kind != js::VariableDeclarationKind::Const {
                Some("a function variable that is not `const`")
            } else if d.type_annotation.is_some() {
                Some("a function type on the variable")
            } else {
                None
            };
            raws.push(Raw {
                name,
                params: &f.params,
                ret: f.return_type.as_deref(),
                body: &f.body,
                span: f.span,
                exported: false,
                expression: f.expression,
                unsupported,
            });
        }
    }
}

/// Variables of the file itself. `None` if the value is not known, or can change.
#[derive(Clone, Default)]
struct Constants {
    plain: HashMap<String, Option<Kind>>,
    /// `const VAT = 0.2`, which can only be used where it is rounded.
    fractions: HashMap<String, ast::Real>,
    /// Those of them that are objects or lists, or why they cannot be used.
    tables: HashMap<String, Result<Rc<Table>, String>>,
    /// The file may replace `indexOf` and the like.
    patched: bool,
    /// The same for `Map` and `Set`.
    sets: bool,
    /// `String` or `Number` is something else somewhere in the file.
    globals: bool,
    /// Whether their methods may be replaced.
    given: bool,
}

impl Constants {
    fn remove(&mut self, name: &str) {
        self.plain.remove(name);
        self.fractions.remove(name);
        self.tables.remove(name);
    }
}

/// `out` has the constants that are imported.
fn constants(program: &js::Program, types: &Types, scan: &Scan, mut out: Constants) -> Constants {
    let object = scan.has_object();
    out.patched = scan.patched();
    out.sets = scan.changes_set() || scan.bound.iter().any(|b| matches!(&*b.0, "Set" | "Map"));
    let global = |name: &String| matches!(name.as_str(), "String" | "Number");
    out.given = scan.tables.given;
    out.globals = scan.tables.converts || scan.bound.iter().any(|b| global(&b.0)) || scan.assigned.iter().any(|b| global(&b.0));
    for s in &program.body {
        let (e, exported) = match s {
            js::Statement::TSEnumDeclaration(e) => (Some(e), false),
            js::Statement::ExportNamedDeclaration(d) => match &d.declaration {
                Some(js::Declaration::TSEnumDeclaration(e)) => (Some(e), true),
                _ => (None, false),
            },
            _ => (None, false),
        };
        if let Some(e) = e {
            let name = e.id.name.to_string();
            let twice = out.plain.insert(name.clone(), None).is_some();
            out.tables.remove(&name);
            if !twice && !e.declare {
                let t = match types::unknown_member(e) {
                    Some(why) => Err(why),
                    None => scan.check(&name, Rc::new(Table::of_enum(types::enum_table(e))), exported),
                };
                out.tables.insert(name, t);
            }
            continue;
        }
        let (v, exported) = match s {
            js::Statement::VariableDeclaration(v) => (v, false),
            js::Statement::ExportNamedDeclaration(d) => match &d.declaration {
                Some(js::Declaration::VariableDeclaration(v)) => (v, true),
                _ => continue,
            },
            _ => continue,
        };
        for d in &v.declarations {
            let fixed = v.kind == js::VariableDeclarationKind::Const && !v.declare;
            let value = match (&d.id, &d.init) {
                // Only constants further up are known here, as when the file is loaded.
                (js::BindingPattern::BindingIdentifier(_), Some(e)) if fixed => constant(e, &out, types),
                _ => None,
            };
            let table = match (&d.id, &d.init) {
                (js::BindingPattern::BindingIdentifier(id), Some(e)) if fixed => {
                    Table::new(e, object, d.type_annotation.is_some(), &|e| constant(e, &out, types)).map(|t| {
                        // The type of TypeScript, and not another one with this name.
                        let typed = d.type_annotation.as_ref().map(|t| &t.type_annotation).filter(|_| !scan.bound.iter().any(|b| b.0 == "ReadonlySet"));
                        (id.name.to_string(), t.read_only_set(typed))
                    })
                }
                _ => None,
            };
            let part = match (&d.id, d.init.as_ref().map(|e| e.get_inner_expression())) {
                (js::BindingPattern::BindingIdentifier(_), Some(e)) if fixed => constant_part(e),
                _ => None,
            };
            for id in d.id.get_binding_identifiers() {
                let twice = out.plain.contains_key(id.name.as_str());
                out.fractions.remove(id.name.as_str());
                if let Some(n) = part.clone().filter(|_| !twice) {
                    out.fractions.insert(id.name.to_string(), n);
                }
                out.tables.remove(id.name.as_str());
                out.plain.insert(id.name.to_string(), value.clone().filter(|_| !twice));
                if let Some((name, t)) = table.clone().filter(|_| !twice) {
                    let t = scan.check(&name, Rc::new(t), exported);
                    out.tables.insert(name, t);
                }
            }
        }
    }
    out
}

/// The value of an expression that is the same every time. No step may leave the
/// safe range, where JavaScript would start to round.
fn constant(e: &js::Expression, known: &Constants, types: &Types) -> Option<Kind> {
    let int = |e: &js::Expression| match constant(e, known, types)? {
        Kind::Int(n) => Some(n),
        _ => None,
    };
    let n = match e.get_inner_expression() {
        js::Expression::BooleanLiteral(b) => return Some(Kind::Bool(b.value)),
        js::Expression::StringLiteral(s) => return text(s, types),
        js::Expression::Identifier(id) => return known.plain.get(id.name.as_str())?.clone(),
        e @ (js::Expression::StaticMemberExpression(_) | js::Expression::ComputedMemberExpression(_)) => {
            return entry(e, known, types);
        }
        js::Expression::NumericLiteral(n) if n.value.fract() == 0.0 && n.value <= MAX_SAFE as f64 => {
            n.value as i64
        }
        js::Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => -int(&u.argument)?,
        js::Expression::UnaryExpression(u) if u.operator == UnaryOperator::BitwiseNot => ast::Bits::Xor.of(int(&u.argument)?.into(), -1),
        js::Expression::TemplateLiteral(t) => {
            let mut all = String::new();
            for (n, part) in t.quasis.iter().enumerate() {
                all += part.value.cooked.as_ref().filter(|_| !part.lone_surrogates)?.as_str();
                if let Some(e) = t.expressions.get(n) {
                    all += &as_text(constant(e, known, types)?)?;
                }
            }
            return Some(Kind::Text(types.text(&all)?, all.into()));
        }
        js::Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            match (constant(&b.left, known, types)?, constant(&b.right, known, types)?) {
                (Kind::Int(x), Kind::Int(y)) => x.checked_add(y)?,
                (x, y) if matches!(x, Kind::Text(..)) || matches!(y, Kind::Text(..)) => {
                    let all = as_text(x)? + &as_text(y)?;
                    return Some(Kind::Text(types.text(&all)?, all.into()));
                }
                _ => return None,
            }
        }
        js::Expression::BinaryExpression(b) => {
            let (x, y) = (int(&b.left)?, int(&b.right)?);
            match b.operator {
                BinaryOperator::Subtraction => x.checked_sub(y)?,
                BinaryOperator::Multiplication => x.checked_mul(y)?,
                op => bits(op)?.of(x.into(), y.into()),
            }
        }
        _ => return None,
    };
    (-MAX_SAFE..=MAX_SAFE).contains(&n).then_some(Kind::Int(n))
}

fn bits(op: BinaryOperator) -> Option<ast::Bits> {
    Some(match op {
        BinaryOperator::BitwiseAnd => ast::Bits::And,
        BinaryOperator::BitwiseOR => ast::Bits::Or,
        BinaryOperator::BitwiseXOR => ast::Bits::Xor,
        BinaryOperator::ShiftLeft => ast::Bits::Left,
        BinaryOperator::ShiftRight => ast::Bits::Right,
        BinaryOperator::ShiftRightZeroFill => ast::Bits::Unsigned,
        _ => return None,
    })
}

/// What a constant is as a part of a text.
fn as_text(k: Kind) -> Option<String> {
    match k {
        Kind::Text(_, s) => Some(s.to_string()),
        Kind::Int(n) => Some(n.to_string()),
        _ => None,
    }
}

/// The value of `T.a` or `T["a"].b` for a table.
fn entry(e: &js::Expression, known: &Constants, types: &Types) -> Option<Kind> {
    let mut at = e;
    while let Some(m) = at.get_inner_expression().as_member_expression() {
        at = m.object();
    }
    let name = at.get_inner_expression().get_identifier_reference()?.name.as_str();
    let mut node = known.tables.get(name)?.as_ref().ok()?.node.clone();
    for step in table::chain(e)?.1 {
        let Step::Entry(name) = step else { return None };
        node = node.entry(&name)?;
    }
    literal_of(&node, types).ok()
}

/// The literal for a value in a table.
fn literal_of(node: &Node, types: &Types) -> Result<Kind, &'static str> {
    Ok(match node {
        Node::Int(n) => Kind::Int(*n),
        Node::Bool(b) => Kind::Bool(*b),
        Node::Text(s) => Kind::Text(types.text(s).ok_or(types::TOO_MANY_TEXTS)?, s.clone()),
        Node::Object(_) => return Err("this gives an object; use one of its fields"),
        Node::List(_) => return Err("this gives a list; only `indexOf`, `includes`, `some`, `every`, `length` and single items such as `LIST[0]` are supported"),
        Node::Set(_) => return Err("of a set, only `has` is supported"),
        Node::Unknown => return Err("only values that are written there as a whole number, a boolean or a text can be used"),
    })
}

fn text(s: &js::StringLiteral, types: &Types) -> Option<Kind> {
    // Half of a surrogate pair cannot be told from its replacement here.
    let value = Some(s.value.as_str()).filter(|_| !s.lone_surrogates)?;
    Some(Kind::Text(types.text(value)?, value.into()))
}

/// The type of a literal.
fn literal(kind: &Kind) -> Ty {
    match kind {
        Kind::Bool(_) => Ty::Bool,
        Kind::Text(i, _) => Ty::Text(1 << i),
        _ => Ty::Int,
    }
}

/// Whether TypeScript takes a variable with this start value for any `string`.
fn widens(e: &Expr) -> bool {
    match &e.kind {
        // Not for what stands for a missing value, see [`anything`].
        Kind::Text(_, s) => !s.is_empty() || e.span.start < e.span.end,
        Kind::Ite(_, a, b) => widens(a) || widens(b),
        Kind::Pick(_, rows, last) => widens(last) || rows.iter().any(|r| widens(&r.1)),
        _ => false,
    }
}

struct Sig {
    /// With the value for calls that leave it out.
    params: Vec<(Type, Option<Kind>)>,
    ret: Type,
}

/// Every value in a type, in the order of [`Lower::parameter`].
fn values(ty: &Type, path: &str, out: &mut Vec<(String, Ty)>) {
    match ty {
        Type::Plain(ty) => out.push((path.to_string(), *ty)),
        Type::Object(fields) => {
            for (f, t) in fields {
                values(t, &if path.is_empty() { f.clone() } else { format!("{path}.{f}") }, out);
            }
        }
        Type::Maybe(a, ty) => {
            out.push((format!("({path} !== {})", a.text()), Ty::Bool));
            values(ty, &format!("{path}!"), out);
        }
        Type::List(item) => {
            out.push((if path.is_empty() { "length".into() } else { format!("{path}.length") }, Ty::Int));
            let first = out.len();
            values(item, &format!("{path}[]"), out);
            out[first..].iter_mut().for_each(|v| v.1 = column(v.1));
        }
        // Not as a result, but `same` compares the parameters by this.
        Type::Keyed(of, item) => {
            let first = out.len();
            values(&Type::List(item.clone()), path, out);
            out[first].0 = format!("{path}.size of a {of:?}");
        }
        Type::Only(_, ty) => values(ty, path, out),
        Type::Flag(_) | Type::Digits(..) => unreachable!("never in a type that is resolved"),
        // Refused as results, see [`incomplete`].
        Type::Unsupported(_) => {}
    }
}

/// The lists in a type, by the places of [`values`].
fn made(ty: &Type, next: &mut usize, out: &mut Vec<List>) {
    match ty {
        Type::Plain(_) => *next += 1,
        Type::Object(fields) => fields.iter().for_each(|f| made(&f.1, next, out)),
        Type::Maybe(_, ty) => {
            *next += 1;
            made(ty, next, out);
        }
        Type::List(item) => {
            let length = *next;
            *next += 1;
            made(item, next, out);
            out.push(List { length, columns: (length + 1..*next).collect(), keyed: None });
        }
        Type::Only(_, ty) => made(ty, next, out),
        Type::Flag(_) | Type::Digits(..) => unreachable!("never in a type that is resolved"),
        Type::Keyed(..) | Type::Unsupported(_) => {}
    }
}

/// What may be missing in a type, by the places of [`values`], from the inside out.
fn absent_values(ty: &Type, next: &mut usize, out: &mut Vec<Maybe>, types: &Types) {
    match ty {
        Type::Plain(_) => *next += 1,
        Type::Object(fields) => {
            let mut places = vec![];
            for (_, ty) in fields {
                let first = *next;
                absent_values(ty, next, out, types);
                places.push(first..*next);
            }
            for (n, (_, ty)) in fields.iter().enumerate() {
                let Type::Only(tag, ty) = ty else { continue };
                let i = fields.iter().position(|f| f.0 == tag.field).expect("in every type of the union");
                let kinds = Some(kinds(&fields[i].1, tag.set, types));
                out.push(Maybe { there: places[i].start, values: places[n].clone().collect(), object: matches!(**ty, Type::Object(_)), absent: Absent::Undefined, kinds });
            }
        }
        Type::Maybe(absent, ty) => {
            let there = *next;
            *next += 1;
            absent_values(ty, next, out, types);
            let object = matches!(**ty, Type::Object(_));
            out.push(Maybe { there, values: (there + 1..*next).collect(), object, absent: *absent, kinds: None });
        }
        Type::List(item) => {
            *next += 1;
            absent_values(item, next, out, types);
        }
        Type::Only(_, ty) => absent_values(ty, next, out, types),
        Type::Flag(_) | Type::Digits(..) => unreachable!("never in a type that is resolved"),
        Type::Keyed(..) | Type::Unsupported(_) => {}
    }
}

/// The values of the field that tells the types of a union apart.
fn kinds(tag: &Type, set: u128, types: &Types) -> Kinds {
    let texts = match tag {
        Type::Plain(Ty::Text(_)) => Ty::Text(set).members().into_iter().map(|i| types.known(i)).collect(),
        _ => vec![],
    };
    Kinds { set, texts }
}

/// Whether nothing in it can be missing.
fn is_plain(ty: &Type) -> bool {
    match ty {
        Type::Maybe(..) | Type::Only(..) => false,
        Type::Object(all) => all.iter().all(|f| is_plain(&f.1)),
        _ => true,
    }
}

/// Why an object of this type cannot be returned.
fn incomplete(ty: &Type) -> Option<String> {
    match ty {
        Type::Plain(_) => None,
        Type::Object(fields) if fields.is_empty() => Some("an object without fields cannot be returned".into()),
        Type::Object(fields) => {
            fields.iter().find_map(|(f, t)| incomplete(t).map(|why| format!("`{f}`: {why}")))
        }
        Type::List(item) => incomplete(item),
        Type::Keyed(..) => Some("a `Map` or `Set` cannot be returned yet".into()),
        Type::Maybe(_, ty) | Type::Only(_, ty) => incomplete(ty),
        Type::Flag(_) | Type::Digits(..) => unreachable!("never in a type that is resolved"),
        Type::Unsupported(why) => Some(why.clone()),
    }
}

/// Whether a value for a type that only has these numbers is one of them.
fn one_of_them(kind: &Kind, numbers: &[(Vec<String>, Vec<i64>)]) -> bool {
    numbers.iter().all(|(_, all)| matches!(kind, Kind::Int(n) if all.contains(n)))
}

fn signature(r: &Raw, types: &Types, constants: &Constants) -> Res<Sig> {
    if let Some(what) = r.unsupported {
        return err(r.name.span, format!("{what} cannot be verified"));
    }
    if let Some(rest) = &r.params.rest {
        return err(rest.span, "rest parameters are not supported");
    }
    let mut params = vec![];
    let mut names = HashSet::new();
    // A default value sees the other parameters before the constants of the file.
    let mut constants = constants.clone();
    for id in r.params.items.iter().flat_map(|p| p.pattern.get_binding_identifiers()) {
        constants.remove(id.name.as_str());
    }
    for p in &r.params.items {
        for id in p.pattern.get_binding_identifiers() {
            if !names.insert(id.name.as_str()) {
                return err(id.span, "duplicate parameter name");
            }
        }
        let Some(t) = &p.type_annotation else {
            return err(p.span, "the parameter needs a type (`int`, `boolean` or an object type)");
        };
        let ty = match (types.resolve(&t.type_annotation), &p.pattern) {
            (Type::Unsupported(why), _) => return err(t.type_annotation.span(), why),
            (ty @ Type::Object(_), js::BindingPattern::ObjectPattern(_)) if !p.optional => ty,
            (Type::Object(all), js::BindingPattern::ArrayPattern(_)) if !p.optional && types::is_tuple(&all) => Type::Object(all),
            (ty, _) if p.optional && has_list(&ty) => return err(p.span, types::maybe_list(Absent::Undefined)),
            (ty @ (Type::Plain(_) | Type::Object(_)), js::BindingPattern::BindingIdentifier(_)) if p.optional => {
                Type::Maybe(Absent::Undefined, Box::new(ty))
            }
            (Type::Maybe(Absent::Null, _), _) if p.optional => return err(p.span, types::BOTH),
            (ty, js::BindingPattern::BindingIdentifier(_)) => ty,
            _ => return err(p.span, "a parameter must be a plain name, or take apart an object or a tuple"),
        };
        let default = match &p.initializer {
            None => None,
            Some(e) => match (constant(e, &constants, types), &ty) {
                (Some(kind), Type::Plain(ty)) if literal(&kind).fits(*ty) && one_of_them(&kind, &types.numbers(&t.type_annotation)) => Some(kind),
                _ => return err(e.span(), "a default value must be a constant of the type of the parameter"),
            },
        };
        params.push((ty, default));
    }
    let Some(ret) = r.ret else {
        return err(r.name.span, "the return type must be written, such as `int`");
    };
    let span = ret.type_annotation.span();
    let ret = match types.resolve(&ret.type_annotation) {
        ty @ (Type::Object(_) | Type::List(_) | Type::Maybe(..)) => ty,
        _ => Type::Plain(ty(&ret.type_annotation, types)?),
    };
    match incomplete(&ret) {
        Some(why) => err(span, why),
        None => Ok(Sig { params, ret }),
    }
}

/// The type of a single value.
fn ty(t: &js::TSType, types: &Types) -> Res<Ty> {
    match types.resolve(t) {
        Type::Plain(ty) => Ok(ty),
        Type::Object(_) => err(t.span(), "an object cannot be used here"),
        Type::List(_) => err(t.span(), LIST),
        Type::Keyed(..) => err(t.span(), KEYED),
        Type::Only(..) | Type::Flag(_) | Type::Digits(..) => unreachable!("never on its own"),
        Type::Maybe(a, _) => err(t.span(), format!("a type with `{}` is not supported here yet", a.text())),
        Type::Unsupported(why) if why == types::SUPPORTED => err(t.span(), "supported types here: `int`, `boolean`, `string`, and texts such as `\"a\" | \"b\"`"),
        Type::Unsupported(why) => err(t.span(), why),
    }
}

/// An object can have more fields than its type says, which is only a problem if
/// somebody reads them.
fn reject_unsure(p: &Program, diags: &mut Vec<Diag>) {
    for f in &p.funcs {
        for (callee, n, span, msg) in &f.unsure {
            if p.relevant_params(*callee)[*n] {
                diags.push(match &f.source {
                    None => Diag { span: *span, msg: msg.clone() },
                    Some(s) => Diag { span: Span::default(), msg: format!("`{}` in {}: {msg}", f.name, s.path) },
                });
            }
        }
    }
}

fn reject_recursion(p: &Program, diags: &mut Vec<Diag>) {
    // Callee contracts are assumed, so a cycle could justify itself.
    for start in 0..p.funcs.len() {
        let mut seen = vec![];
        let mut todo = p.funcs[start].callees();
        while let Some(f) = todo.pop() {
            if f == start {
                let f = &p.funcs[start];
                let msg = "recursion is not supported yet (termination cannot be proved)";
                diags.push(match &f.source {
                    None => Diag { span: f.name_span, msg: msg.into() },
                    Some(s) => Diag { span: Span::default(), msg: format!("`{}` in {}: {msg}", f.name, s.path) },
                });
                break;
            }
            if !seen.contains(&f) {
                seen.push(f);
                todo.extend(p.funcs[f].callees());
            }
        }
    }
}

/// `None` marks a name declared further down in the block. JavaScript refuses
/// to read it there, even when an outer variable has the same name.
type Scope = HashMap<String, Option<Bound>>;

/// What a name or a field stands for. Fields are never written to: another
/// parameter may be the same object, and would change as well.
#[derive(Clone, Debug)]
enum Bound {
    Var(VarId),
    Object(Vec<(String, Bound)>),
    /// A list of constants.
    Table(Rc<Table>),
    /// A list that is given: its length, and its items with columns for variables.
    List(VarId, Box<Bound>),
    /// A `Map` or `Set`, as such a list. Without the kind, it is `new Set(list)`, whose
    /// items can be in the list more than once.
    Keyed(Option<Keyed>, Box<Bound>),
    /// What is in a column, at the place that the second variable has.
    At(VarId, VarId),
    /// What is in a column of a list, at the place that is computed there.
    Item(VarId, VarId, Rc<Expr>),
    /// Whether a value or object is there, and what it is.
    Maybe(Absent, Box<Bound>, Box<Bound>),
    /// Something that has to be computed.
    Value(Rc<Expr>),
    /// Whether the field that tells the types of a union apart, with this name, has
    /// one of these values: see [`types::Tag`].
    Is(String, Box<Bound>, u128),
    /// A function that is written in this one.
    Local(Rc<Local>),
    Unsupported(String),
}

/// A function inside of another one. A call is its value with the arguments in it.
#[derive(Debug)]
struct Local {
    name: String,
    params: Vec<Type>,
    /// What stands for the arguments in the value, in the order of [`Lower::fit`].
    vars: Vec<VarId>,
    value: Tree,
    /// Whether it looks through a list.
    asks: bool,
    /// How often a condition about constant lists is written out in it.
    copies: usize,
}

/// A value that is computed, or the fields of an object with the names of those
/// that are written there.
#[derive(Clone, Debug)]
enum Tree {
    One(Expr),
    /// With whether the object has no other fields than these.
    Fields(Vec<(String, Tree)>, Vec<String>, bool),
    /// A [`Bound::Maybe`].
    Maybe(Absent, Expr, Box<Tree>),
    /// `undefined` or `null`.
    Absent(Absent, Span),
    /// A [`Bound::List`].
    List(VarId, Box<Bound>),
    Unsupported(String),
}

/// What has to work while this is computed: places of lists that are read, calls,
/// and values that have to be there, each with where that is written.
fn places(e: &Expr, out: &mut Vec<(VarId, String)>) {
    e.walk(&mut |e| match &e.kind {
        Kind::Item(list, _, place) => out.push((*list, format!("{place:?}"))),
        // Every part of a result is the same call.
        Kind::Call(i, args, _) => out.push((*i, format!("call {args:?}"))),
        Kind::Needs(there, _) if marked(there).is_none() => out.push((0, format!("needs {there:?}"))),
        Kind::Letter(Outside::Fails, a, i) => out.push((0, format!("letter {a:?} {i:?}"))),
        Kind::Place(place, length) => out.push((0, format!("place {place:?} {length:?}"))),
        _ => {}
    });
}

/// Expressions that do not always work.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Failing {
    Arith,
    Div,
    Place,
    Missing,
    /// With the function that is called.
    Call(usize),
    /// Something in one call of a function in this one, see [`mark`].
    Mark(u32),
}

/// Places from here on are in no file.
const MARKS: u32 = 1 << 31;

/// The number of a mark: `true` at a place that is in no file.
fn marked(e: &Expr) -> Option<u32> {
    matches!(e.kind, Kind::Bool(true)).then(|| e.span.start.checked_sub(MARKS)).flatten()
}

/// Marks everything that can fail, in place of older marks. A function in this one
/// is translated once, so each call has the same places in the source: these tell
/// which of them is still there in the end.
fn mark(e: &mut Expr, new: &mut dyn FnMut() -> u32) {
    while let Kind::Needs(there, value) = &mut e.kind
        && marked(there).is_some()
    {
        *e = (**value).clone();
    }
    e.children_mut().into_iter().for_each(|c| mark(c, new));
    if can_fail(&e.kind).is_none() {
        return;
    }
    let at = MARKS + new();
    let at = Span::new(at, at);
    let put = |e: &mut Expr| {
        let end = Span::new(e.span.end, e.span.end);
        let there = Expr { kind: Kind::Bool(true), ty: Ty::Bool, span: at };
        *e = needs(there, e.clone(), end);
    };
    match &mut e.kind {
        // Sums are recognised by their variable, and divisions by what they divide by.
        Kind::Arith(_, a, b) => put(if matches!((&a.kind, &b.kind), (k, Kind::Var(_)) if !matches!(k, Kind::Var(_))) { a } else { b }),
        Kind::Div(_, a, _) => put(a),
        _ => put(e),
    }
}

fn can_fail(k: &Kind) -> Option<Failing> {
    Some(match k {
        Kind::Arith(..) => Failing::Arith,
        Kind::Div(..) | Kind::Real(..) => Failing::Div,
        Kind::Item(..) | Kind::Upto(..) => Failing::Place,
        Kind::Needs(there, _) if marked(there).is_none() => Failing::Missing,
        Kind::Place(..) | Kind::Letter(Outside::Fails, ..) | Kind::Repeat(..) => Failing::Missing,
        Kind::Call(i, ..) => Failing::Call(*i),
        _ => return None,
    })
}

/// Whether something leaves the loop that the statements are in, or goes on with it.
fn jumps(all: &[Stmt]) -> bool {
    all.iter().any(|s| match s {
        Stmt::Break(_) | Stmt::Continue(_) => true,
        Stmt::If(_, a, b, _) => jumps(a) || b.as_deref().is_some_and(jumps),
        Stmt::Block(b) => jumps(b),
        _ => false,
    })
}

const NESTED: &str = "for each item of a list, only `every`, `some` and `includes` can look through a list, and only one of them in the other";

/// `continue;`, or `return;` in a `forEach`.
fn goes_on(s: &js::Statement, each: bool) -> bool {
    match s {
        js::Statement::ContinueStatement(c) => c.label.is_none() && !each,
        js::Statement::ReturnStatement(r) => each && r.argument.is_none(),
        js::Statement::BlockStatement(b) => matches!(b.body.as_slice(), [s] if goes_on(s, each)),
        _ => false,
    }
}

/// Whether this always gives a list that nothing else knows, and if so, whether
/// there is nothing in it.
fn makes_list(e: &js::Expression) -> Option<bool> {
    match e.bare() {
        js::Expression::ArrayExpression(a) => Some(a.elements.is_empty()),
        js::Expression::CallExpression(c) => match &c.callee {
            js::Expression::StaticMemberExpression(m) => {
                match reorders(c) {
                    // The same list as before, which has to be a new one.
                    Some((list, true)) => makes_list(list),
                    Some(_) => Some(false),
                    None => ["map", "filter", "concat", "slice", "split"].contains(&m.property.name.as_str()).then_some(false),
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// `list.toSorted(...)` and the like: the list, and whether the call changes it.
fn reorders<'e, 'a>(c: &'e js::CallExpression<'a>) -> Option<(&'e js::Expression<'a>, bool)> {
    let js::Expression::StaticMemberExpression(m) = &c.callee else { return None };
    match m.property.name.as_str() {
        "toSorted" | "toReversed" => Some((&m.object, false)),
        "sort" | "reverse" => Some((&m.object, true)),
        _ => None,
    }
}

/// `text.split(...)`: the text.
fn splits<'e, 'a>(c: &'e js::CallExpression<'a>) -> Option<&'e js::Expression<'a>> {
    let js::Expression::StaticMemberExpression(m) = &c.callee else { return None };
    (m.property.name == "split").then_some(&m.object)
}

/// `out.push(...)`: the name of the list, and the call.
fn pushed<'e, 'a>(s: &'e js::Statement<'a>) -> Option<(&'e str, &'e js::CallExpression<'a>)> {
    match s {
        js::Statement::ExpressionStatement(e) => push_call(&e.expression),
        js::Statement::BlockStatement(b) => match b.body.as_slice() {
            [s] => pushed(s),
            _ => None,
        },
        _ => None,
    }
}

fn push_call<'e, 'a>(e: &'e js::Expression<'a>) -> Option<(&'e str, &'e js::CallExpression<'a>)> {
    let js::Expression::CallExpression(c) = e.bare() else { return None };
    let js::Expression::StaticMemberExpression(m) = &c.callee else { return None };
    let js::Expression::Identifier(id) = &m.object else { return None };
    (m.property.name == "push" && !m.optional && !c.optional && c.type_arguments.is_none()).then(|| (id.name.as_str(), &**c))
}

/// The statements in this one, without blocks around them.
fn flat<'e, 'a>(s: &'e js::Statement<'a>) -> Vec<&'e js::Statement<'a>> {
    match s {
        js::Statement::BlockStatement(b) => b.body.iter().flat_map(flat).collect(),
        s => vec![s],
    }
}

/// The list that this adds to, if it does nothing else.
fn only_pushes<'e>(s: &'e js::Statement) -> Option<&'e str> {
    let same = |all: &mut dyn Iterator<Item = &'e js::Statement<'e>>| {
        let mut names = all.map(only_pushes);
        let first = names.next()??;
        names.all(|n| n == Some(first)).then_some(first)
    };
    match s {
        js::Statement::IfStatement(i) => same(&mut std::iter::once(&i.consequent).chain(&i.alternate)),
        js::Statement::BlockStatement(b) => same(&mut b.body.iter()),
        s => pushed(s).map(|p| p.0),
    }
}

/// The list that the last statement of a loop adds to.
fn filled<'e>(body: &'e [js::Statement]) -> Option<&'e str> {
    let last = body.last()?;
    match last {
        js::Statement::IfStatement(i) => match &i.alternate {
            Some(other) => pushed(&i.consequent).filter(|p| pushed(other).is_some_and(|q| q.0 == p.0)),
            None => pushed(&i.consequent),
        },
        s => pushed(s),
    }
    .map(|p| p.0)
}

/// Names that something is assigned to.
#[derive(Default)]
struct Assigned(HashSet<String>);

impl<'a> Visit<'a> for Assigned {
    fn visit_simple_assignment_target(&mut self, it: &js::SimpleAssignmentTarget<'a>) {
        if let js::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = it {
            self.0.insert(id.name.to_string());
        }
        walk::walk_simple_assignment_target(self, it);
    }
}

/// The name for the place of an item.
fn place_name<'e, 'a>(i: &'e js::FormalParameter<'a>, place: VarId, known: bool) -> Res<(&'e js::BindingIdentifier<'a>, Bound)> {
    let js::BindingPattern::BindingIdentifier(id) = &i.pattern else { return err(i.span, "only a name is supported here") };
    if !known {
        return err(id.span, "the place is only known for a list that has a name");
    }
    let i = Expr { kind: Kind::Var(place), ty: Ty::Int, span: Span::new(id.span.end, id.span.end) };
    Ok((&**id, Bound::Value(Rc::new(i))))
}

/// The value of `x => value` or `x => { return value; }`.
fn value_of<'e, 'a>(f: &'e js::ArrowFunctionExpression<'a>) -> Option<&'e js::Expression<'a>> {
    match f.body.statements.as_slice() {
        [js::Statement::ExpressionStatement(e)] if f.expression => Some(&e.expression),
        [js::Statement::ReturnStatement(r)] => r.argument.as_ref(),
        _ => None,
    }
}

/// Whether a method is called on something with a name, and not on another call.
fn on_name(c: &js::CallExpression) -> bool {
    // The list from `toSorted(...)` is made before, see [`Lower::unnamed_lists`].
    !matches!(&c.callee, js::Expression::StaticMemberExpression(m) if matches!(m.object.bare(), js::Expression::CallExpression(c) if reorders(c).is_none()))
}

/// Whether a call has `map(...)` in the chain before it, or is one.
fn has_map(c: &js::CallExpression) -> bool {
    let js::Expression::StaticMemberExpression(m) = &c.callee else { return false };
    m.property.name == "map" || matches!(m.object.bare(), js::Expression::CallExpression(c) if has_map(c))
}

/// The condition, which also computes what `map(...)` does before it. A step that
/// looks at such a value only sometimes, as in `y => c || y > 0`, would hide a
/// failure. Nothing is added for those that one of `next` always computes.
fn also(only: Option<Expr>, computed: &mut Vec<Expr>, next: &[&Expr], at: Span) -> Option<Expr> {
    let boolean = |kind| Expr { kind, ty: Ty::Bool, span: at };
    computed.drain(..).filter(|e| !next.iter().any(|n| always(n, &format!("{:?}", e.kind)))).fold(only, |only, e| {
        // True, once it is computed.
        let done = boolean(Kind::Cmp(Cmp::Eq, Box::new(e.clone()), Box::new(e)));
        Some(match only {
            Some(only) => boolean(Kind::And(Box::new(only), Box::new(done))),
            None => done,
        })
    })
}

/// The value, which also computes these before it.
fn all_computed(computed: Vec<Expr>, value: Tree, at: Span) -> Res<Tree> {
    if computed.is_empty() {
        return Ok(value);
    }
    if value.has_absent() {
        return err(at, "something is computed here that can fail, also where the result is missing; make this a contracted function of its own");
    }
    let end = Span::new(at.end, at.end);
    let value = value.change(&mut |e| match also(None, &mut computed.clone(), &[&e], end) {
        Some(done) => needs(done, e, end),
        None => e,
    });
    // Calls in calls would double it each time.
    let mut size = 0;
    value.each(&mut |e| e.walk(&mut |_| size += 1));
    if size > MOST_COPIED { err(at, TOO_LONG) } else { Ok(value) }
}

/// Refuses what was translated and can fail, but is not in any of these.
fn lost<'e>(computed: &[(Failing, Span)], all: impl Iterator<Item = &'e Expr>) -> Res<()> {
    let mut kept: HashMap<Failing, Vec<Span>> = HashMap::new();
    for e in all {
        e.walk(&mut |e| {
            if let Some(what) = can_fail(&e.kind) {
                kept.entry(what).or_default().push(e.span);
            }
            if let Some(n) = marked(e) {
                kept.entry(Failing::Mark(n)).or_default().push(e.span);
            }
        });
    }
    for (what, at) in computed {
        if let Failing::Mark(_) = what {
            match kept.contains_key(what) {
                true => continue,
                false => return err(*at, "nothing uses a part of what this computes; put it into a `const` first"),
            }
        }
        // Parts of a result are at the end of the call, or are written as `f(x).a`.
        let part = |s: &Span| s.start == at.start && s.end > at.end && matches!(what, Failing::Call(_));
        let same = |s: &Span| s.end == at.end || part(s);
        if !kept.get(what).is_some_and(|all| all.iter().any(same)) {
            return err(*at, "nothing uses what this gives; put it into a `const` first");
        }
    }
    Ok(())
}

/// Whether this only makes an error, without running anything else first.
fn is_quiet(e: &js::Expression) -> bool {
    match e.bare() {
        js::Expression::NewExpression(n) => {
            matches!(&n.callee, js::Expression::Identifier(_)) && n.arguments.iter().all(|a| a.as_expression().is_some_and(is_quiet))
        }
        js::Expression::CallExpression(c) => {
            let known = match &c.callee {
                js::Expression::Identifier(id) => matches!(id.name.as_str(), "Error" | "TypeError" | "RangeError" | "String" | "Number"),
                js::Expression::StaticMemberExpression(m) => match m.property.name.as_str() {
                    "stringify" => matches!(&m.object, js::Expression::Identifier(id) if id.name == "JSON"),
                    name => ["toFixed", "toString", "join", "toLowerCase", "toUpperCase", "trim", "slice"].contains(&name) && is_quiet(&m.object),
                },
                _ => false,
            };
            known && c.arguments.iter().all(|a| a.as_expression().is_some_and(is_quiet))
        }
        js::Expression::TemplateLiteral(t) => t.expressions.iter().all(is_quiet),
        js::Expression::BinaryExpression(b) => is_quiet(&b.left) && is_quiet(&b.right),
        js::Expression::ConditionalExpression(c) => is_quiet(&c.test) && is_quiet(&c.consequent) && is_quiet(&c.alternate),
        js::Expression::LogicalExpression(l) => is_quiet(&l.left) && is_quiet(&l.right),
        js::Expression::UnaryExpression(u) => is_quiet(&u.argument),
        js::Expression::StaticMemberExpression(m) => is_quiet(&m.object),
        js::Expression::ComputedMemberExpression(m) => is_quiet(&m.object) && is_quiet(&m.expression),
        js::Expression::ObjectExpression(o) => o.properties.iter().all(|p| matches!(p, js::ObjectPropertyKind::ObjectProperty(p) if !p.computed && !p.method && is_quiet(&p.value))),
        js::Expression::Identifier(_)
        | js::Expression::StringLiteral(_)
        | js::Expression::NumericLiteral(_)
        | js::Expression::BooleanLiteral(_)
        | js::Expression::NullLiteral(_) => true,
        _ => false,
    }
}

/// Whether `e` computes this part whenever it is computed itself.
fn always(e: &Expr, part: &str) -> bool {
    if format!("{:?}", e.kind) == part {
        return true;
    }
    let one = |e: &Expr| always(e, part);
    match &e.kind {
        Kind::Neg(a) | Kind::Not(a) | Kind::Abs(a) | Kind::Length(a) | Kind::Digits(a) | Kind::Changed(_, a) | Kind::Swap(_, a, ..) | Kind::And(a, _) | Kind::Or(a, _) | Kind::Ite(a, ..) | Kind::Needs(a, _) | Kind::Place(a, _) => one(a),
        Kind::Slice(a, from, to) => one(a) || one(from) || to.as_ref().is_some_and(|e| one(e)),
        Kind::Arith(_, a, b) | Kind::Bits(_, a, b) | Kind::Concat(a, b) | Kind::Within(_, a, b) | Kind::IndexOf(a, b) | Kind::Repeat(a, b) | Kind::Letter(_, a, b) | Kind::Pad(_, a, b, _) | Kind::Div(_, a, b) | Kind::Cmp(_, a, b) => one(a) || one(b),
        Kind::Min(all) | Kind::Max(all) | Kind::IsInt(all) | Kind::Real(_, _, all) | Kind::Call(_, all, _) => all.iter().any(one),
        _ => false,
    }
}

/// `test ? a : b` for objects and what is in them.
///
/// `plain` says that no object has fields that nobody gave it.
fn either(test: &Expr, a: Tree, b: Tree, at: Span, plain: bool) -> Res<Tree> {
    let end = Span::new(at.end, at.end);
    let boolean = |kind| Expr { kind, ty: Ty::Bool, span: end };
    let choose = |a: Expr, b: Expr| match a.ty.or(b.ty) {
        Some(ty) => Ok(Expr { kind: Kind::Ite(Box::new(test.clone()), Box::new(a), Box::new(b)), ty, span: end }),
        None => err(end, "both sides need the same type"),
    };
    let known = |b| boolean(Kind::Bool(b));
    // What one side does not know is not known.
    let hidden = |t: &Tree| matches!(t, Tree::Maybe(Absent::Hidden, ..) | Tree::Absent(Absent::Hidden, _));
    let hide = |t: Tree| match t {
        Tree::Maybe(Absent::Undefined, there, value) => Tree::Maybe(Absent::Hidden, there, value),
        Tree::Absent(Absent::Undefined, at) => Tree::Absent(Absent::Hidden, at),
        t => t,
    };
    let (a, b) = if hidden(&a) || hidden(&b) { (hide(a), hide(b)) } else { (a, b) };
    Ok(match (a, b) {
        (Tree::Unsupported(why), _) | (_, Tree::Unsupported(why)) => Tree::Unsupported(why),
        (Tree::One(a), Tree::One(b)) => Tree::One(choose(a, b)?),
        (Tree::Fields(a, written, x), Tree::Fields(mut b, more, y)) => {
            let mut all = vec![];
            // What only one of them has is missing if it is the other one.
            let single = |name: &str, value: Tree, when: bool, other_is_exact: bool| {
                let (yes, no) = (known(when), known(!when));
                match value {
                    _ if !(other_is_exact && plain) => Ok(Tree::Unsupported(format!("only one of the two objects has `{name}`"))),
                    Tree::Maybe(kind @ (Absent::Undefined | Absent::Hidden), there, value) => {
                        let there = if when { choose(there, no)? } else { choose(yes, there)? };
                        Ok(Tree::Maybe(kind, there, Box::new(only_if(test, when, *value, end))))
                    }
                    value @ (Tree::One(_) | Tree::Fields(..)) => {
                        let there = choose(yes, no)?;
                        Ok(Tree::Maybe(Absent::Undefined, there, Box::new(only_if(test, when, value, end))))
                    }
                    _ => Ok(Tree::Unsupported(format!("only one of the two objects has `{name}`"))),
                }
            };
            for (name, a) in a {
                let value = match b.iter().position(|f| f.0 == name) {
                    Some(i) => either(test, a, b.swap_remove(i).1, at, plain)?,
                    None => single(&name, a, true, y)?,
                };
                all.push((name, value));
            }
            for (name, b) in b {
                let value = single(&name, b, false, x)?;
                all.push((name, value));
            }
            Tree::Fields(all, [written, more].concat(), x && y)
        }
        (Tree::Maybe(a, ..), Tree::Maybe(b, ..) | Tree::Absent(b, _)) | (Tree::Absent(a, _), Tree::Maybe(b, ..)) if a != b => {
            return err(end, types::BOTH);
        }
        (Tree::Maybe(kind, x, a), Tree::Maybe(_, y, b)) => Tree::Maybe(kind, choose(x, y)?, Box::new(either(test, *a, *b, at, plain)?)),
        (Tree::Maybe(kind, x, a), Tree::Absent(..)) => Tree::Maybe(kind, choose(x, known(false))?, Box::new(only_if(test, true, *a, end))),
        (Tree::Absent(..), Tree::Maybe(kind, y, b)) => Tree::Maybe(kind, choose(known(false), y)?, Box::new(only_if(test, false, *b, end))),
        (a @ (Tree::One(_) | Tree::Fields(..)), Tree::Absent(kind, _)) => Tree::Maybe(kind, choose(known(true), known(false))?, Box::new(only_if(test, true, a, end))),
        (Tree::Absent(kind, _), b @ (Tree::One(_) | Tree::Fields(..))) => Tree::Maybe(kind, choose(known(false), known(true))?, Box::new(only_if(test, false, b, end))),
        (Tree::Maybe(kind, x, a), b) => Tree::Maybe(kind, choose(x, known(true))?, Box::new(either(test, *a, b, at, plain)?)),
        (a, Tree::Maybe(kind, y, b)) => Tree::Maybe(kind, choose(known(true), y)?, Box::new(either(test, a, *b, at, plain)?)),
        _ => return err(end, "both sides need the same type"),
    })
}

/// A value that is only computed if the test gives `when`, and otherwise some value
/// that nobody uses.
fn only_if(test: &Expr, when: bool, t: Tree, end: Span) -> Tree {
    let one = |e: Expr| {
        let mut other = vec![];
        anything(&Type::Plain(e.ty), end, &mut other);
        let (ty, other) = (e.ty, Box::new(other.pop().expect("one value")));
        let (a, b) = if when { (Box::new(e), other) } else { (other, Box::new(e)) };
        Expr { kind: Kind::Ite(Box::new(test.clone()), a, b), ty, span: end }
    };
    match t {
        Tree::One(e) => Tree::One(one(e)),
        Tree::Fields(all, written, exact) => Tree::Fields(all.into_iter().map(|(n, t)| (n, only_if(test, when, t, end))).collect(), written, exact),
        Tree::Maybe(a, there, value) => Tree::Maybe(a, one(there), Box::new(only_if(test, when, *value, end))),
        other => other,
    }
}

/// Whether nothing can go wrong while this is computed.
fn is_known(e: &Expr) -> bool {
    matches!(e.kind, Kind::Var(_) | Kind::Int(_) | Kind::Bool(_) | Kind::Text(..) | Kind::At(..))
}

impl Tree {
    fn each<'t>(&'t self, f: &mut dyn FnMut(&'t Expr)) {
        match self {
            Tree::One(e) => f(e),
            Tree::Fields(all, ..) => all.iter().for_each(|t| t.1.each(f)),
            Tree::Maybe(_, there, value) => {
                f(there);
                value.each(f);
            }
            Tree::List(..) | Tree::Absent(..) | Tree::Unsupported(_) => {}
        }
    }

    fn change(self, f: &mut dyn FnMut(Expr) -> Expr) -> Tree {
        match self {
            Tree::One(e) => Tree::One(f(e)),
            Tree::Fields(all, written, exact) => {
                Tree::Fields(all.into_iter().map(|(n, t)| (n, t.change(f))).collect(), written, exact)
            }
            Tree::Maybe(a, there, value) => Tree::Maybe(a, f(there), Box::new(value.change(f))),
            other => other,
        }
    }

    /// Whether a part of it is always missing, and so has nothing to compute.
    fn has_absent(&self) -> bool {
        match self {
            Tree::Absent(..) => true,
            Tree::Fields(all, ..) => all.iter().any(|t| t.1.has_absent()),
            Tree::Maybe(_, _, value) => value.has_absent(),
            _ => false,
        }
    }

    /// The values in it whose computation can fail.
    fn failing(&self, out: &mut Vec<Expr>) {
        let mut one = |e: &Expr| {
            let mut fails = false;
            e.walk(&mut |e| fails |= can_fail(&e.kind).is_some());
            if fails {
                out.push(e.clone());
            }
        };
        match self {
            Tree::One(e) => one(e),
            Tree::Fields(all, ..) => all.iter().for_each(|f| f.1.failing(out)),
            Tree::Maybe(_, there, value) => {
                one(there);
                value.failing(out);
            }
            Tree::List(..) | Tree::Absent(..) | Tree::Unsupported(_) => {}
        }
    }

    fn places(&self, out: &mut Vec<(VarId, String)>) {
        match self {
            Tree::One(e) => places(e, out),
            Tree::Fields(all, ..) => all.iter().for_each(|f| f.1.places(out)),
            Tree::Maybe(_, there, value) => {
                places(there, out);
                value.places(out);
            }
            Tree::List(..) | Tree::Absent(..) | Tree::Unsupported(_) => {}
        }
    }

    /// Whether any of it is more than the current value of a variable.
    fn is_written(&self) -> bool {
        match self {
            Tree::One(e) => e.span.start < e.span.end || !is_known(e) && !matches!(e.kind, Kind::Item(..)),
            Tree::Maybe(_, there, value) => !is_known(there) || value.is_written(),
            Tree::Fields(all, written, _) => !written.is_empty() || all.iter().any(|f| f.1.is_written()),
            Tree::List(..) | Tree::Absent(..) | Tree::Unsupported(_) => false,
        }
    }

    /// The type of what is there for good, which can say which texts it has.
    fn exact(&self, vars: &[Var]) -> Type {
        match self {
            Tree::One(e) => Type::Plain(e.ty),
            Tree::Fields(all, ..) => Type::Object(all.iter().map(|(n, t)| (n.clone(), t.exact(vars))).collect()),
            Tree::Maybe(a, _, value) => Type::Maybe(*a, Box::new(value.exact(vars))),
            other => other.ty(vars),
        }
    }

    /// The type of a variable that starts with this value.
    fn ty(&self, vars: &[Var]) -> Type {
        match self {
            Tree::List(_, item) => Type::List(Box::new(item_type(item, vars))),
            // The fields of an object that is written down can be any `string`.
            Tree::One(e) if widens(e) => Type::Plain(ANY_TEXT),
            Tree::One(e) => Type::Plain(e.ty),
            Tree::Maybe(a, _, value) => Type::Maybe(*a, Box::new(value.ty(vars))),
            Tree::Absent(a, _) => Type::Unsupported(format!("this is always `{}`; write the type of the variable", a.text())),
            Tree::Fields(all, ..) => Type::Object(all.iter().map(|(n, t)| (n.clone(), t.ty(vars))).collect()),
            Tree::Unsupported(why) => Type::Unsupported(why.clone()),
        }
    }
}

fn column(ty: Ty) -> Ty {
    Ty::Column(match ty {
        Ty::Int => Item::Int,
        Ty::Bool => Item::Bool,
        Ty::Text(set) => Item::Text(set),
        Ty::Column(item) => item,
    })
}

/// These fields as an object, where those that only some types of a union have can be
/// missing.
fn only(fields: &[(String, Type)], all: Vec<(String, Bound)>) -> Bound {
    let tags: HashMap<String, Bound> = fields.iter().filter_map(|(_, ty)| {
        let Type::Only(tag, _) = ty else { return None };
        Some((tag.field.clone(), all.iter().find(|b| b.0 == tag.field)?.1.clone()))
    }).collect();
    Bound::Object(all.into_iter().zip(fields).map(|((name, b), (_, ty))| match ty {
        Type::Only(tag, _) => {
            let is = Bound::Is(tag.field.clone(), Box::new(tags[&tag.field].clone()), tag.set);
            (name, Bound::Maybe(Absent::Hidden, Box::new(is), Box::new(b)))
        }
        _ => (name, b),
    }).collect())
}

/// Whether a value is one of those that tell a type of a union apart.
fn is_one_of(tag: &Expr, set: u128, types: &Types) -> Expr {
    let end = Span::new(tag.span.end, tag.span.end);
    let boolean = |kind| Expr { kind, ty: Ty::Bool, span: end };
    let Ty::Text(_) = tag.ty else {
        return match set {
            1 => boolean(Kind::Not(Box::new(tag.clone()))),
            2 => tag.clone(),
            _ => boolean(Kind::Bool(true)),
        };
    };
    let one = |i: usize| {
        let text = Expr { kind: Kind::Text(i, types.known(i)), ty: Ty::Text(1 << i), span: end };
        boolean(Kind::Cmp(Cmp::Eq, Box::new(tag.clone()), Box::new(text)))
    };
    Ty::Text(set).members().into_iter().map(one).reduce(|a, b| boolean(Kind::Or(Box::new(a), Box::new(b)))).expect("at least one")
}

/// Whether this is a field that only some types of a union have.
fn of_union(b: &Bound) -> bool {
    matches!(b, Bound::Maybe(Absent::Hidden, ..))
}

/// Something that is computed, as if it had a name.
fn bound_of(tree: Tree, span: Span) -> Res<Bound> {
    Ok(match tree {
        Tree::One(e) => Bound::Value(Rc::new(e)),
        Tree::Fields(all, ..) => Bound::Object(all.into_iter().map(|(n, t)| Ok((n, bound_of(t, span)?))).collect::<Res<_>>()?),
        Tree::Maybe(a, there, value) => Bound::Maybe(a, Box::new(Bound::Value(Rc::new(there))), Box::new(bound_of(*value, span)?)),
        Tree::Unsupported(why) => Bound::Unsupported(why),
        Tree::Absent(a, _) => return err(span, format!("this is always `{}`", a.text())),
        Tree::List(..) => return err(span, "lists in lists are not supported yet"),
    })
}

/// The item of a list at the place that a variable has.
fn at(item: &Bound, place: VarId) -> Bound {
    match item {
        Bound::Var(column) => Bound::At(*column, place),
        Bound::Object(all) => Bound::Object(all.iter().map(|(n, b)| (n.clone(), at(b, place))).collect()),
        Bound::Maybe(a, there, value) => Bound::Maybe(*a, Box::new(at(there, place)), Box::new(at(value, place))),
        Bound::Is(name, tag, set) => Bound::Is(name.clone(), Box::new(at(tag, place)), *set),
        other => other.clone(),
    }
}

/// `list[i]` in `list[i]!`. The mark only tells TypeScript that there is an item,
/// which is proved here anyway.
fn of_place<'e, 'a>(e: &'e js::Expression<'a>) -> Option<&'e js::Expression<'a>> {
    let js::Expression::TSNonNullExpression(e) = e.bare() else { return None };
    let e = e.expression.bare();
    matches!(e, js::Expression::ComputedMemberExpression(_)).then_some(e)
}

/// A text that is known keeps its type, also for a variable that gets it.
fn known_texts(b: Bound, end: Span) -> Bound {
    match b {
        Bound::Value(e) if widens(&e) => {
            let yes = Expr { kind: Kind::Bool(true), ty: Ty::Bool, span: end };
            Bound::Value(Rc::new(needs(yes, (*e).clone(), end)))
        }
        b => b,
    }
}

/// What an entry of a constant table is.
fn bound(node: &Node, types: &Types, end: Span) -> Bound {
    match node {
        // It would be taken for a tuple, which has a `length`.
        Node::Object(all) if types::is_tuple(all) => {
            Bound::Unsupported("an object with numbers as names is only supported as a constant itself, as in `T[n]`, and not as an entry of another one".into())
        }
        Node::Object(all) => Bound::Object(all.iter().map(|(n, x)| (n.to_string(), bound(x, types, end))).collect()),
        node => match literal_of(node, types) {
            Ok(kind) => Bound::Value(Rc::new(Expr { ty: literal(&kind), kind, span: end })),
            Err(why) => Bound::Unsupported(why.into()),
        },
    }
}

/// The item of a list at a place that is computed.
fn picked(item: &Bound, list: VarId, place: &Rc<Expr>) -> Bound {
    match item {
        Bound::Var(column) => Bound::Item(list, *column, place.clone()),
        Bound::Object(all) => {
            Bound::Object(all.iter().map(|(n, b)| (n.clone(), picked(b, list, place))).collect())
        }
        Bound::Maybe(a, there, value) => {
            Bound::Maybe(*a, Box::new(picked(there, list, place)), Box::new(picked(value, list, place)))
        }
        Bound::Is(name, tag, set) => Bound::Is(name.clone(), Box::new(picked(tag, list, place)), *set),
        other => other.clone(),
    }
}

/// Whether a value has to be read before it can have a name of its own.
fn is_read(b: &Bound) -> bool {
    match b {
        Bound::At(..) | Bound::Item(..) | Bound::Value(_) => true,
        Bound::Is(_, tag, _) => is_read(tag),
        Bound::Object(all) => all.iter().any(|f| is_read(&f.1)),
        Bound::Maybe(_, there, value) => is_read(there) || is_read(value),
        _ => false,
    }
}

fn holds_list(b: &Bound) -> bool {
    match b {
        Bound::List(..) | Bound::Keyed(..) => true,
        Bound::Object(all) => all.iter().any(|f| holds_list(&f.1)),
        Bound::Maybe(_, _, value) => holds_list(value),
        _ => false,
    }
}

/// Every variable in it, in the order of [`Lower::parameter`].
fn all_vars(b: &Bound, out: &mut Vec<VarId>) {
    match b {
        Bound::Var(v) => out.push(*v),
        Bound::Object(all) => all.iter().for_each(|f| all_vars(&f.1, out)),
        Bound::Maybe(_, there, value) => {
            all_vars(there, out);
            all_vars(value, out);
        }
        _ => {}
    }
}

/// Whether no number, boolean or text has these fields. TypeScript takes `""` for
/// a `{ length: number }`, and anything for a `{}`.
fn is_object(b: &Bound) -> bool {
    let Bound::Object(all) = b else { return false };
    all.iter().any(|(name, b)| {
        let given = !matches!(b, Bound::Maybe(..) | Bound::Unsupported(_) | Bound::Object(_));
        given && name != "length"
    })
}

/// Whether it takes a computation to get it.
fn is_computed(b: &Bound) -> bool {
    match b {
        Bound::Item(..) | Bound::Value(_) => true,
        Bound::Is(_, tag, _) => is_computed(tag),
        Bound::Object(all) => all.iter().any(|f| is_computed(&f.1)),
        Bound::Maybe(_, there, _) => is_computed(there),
        _ => false,
    }
}

fn item_type(item: &Bound, vars: &[Var]) -> Type {
    match item {
        Bound::Var(v) => match vars[*v].ty {
            Ty::Column(item) => Type::Plain(item.ty()),
            _ => unreachable!("a column"),
        },
        Bound::Object(all) => Type::Object(all.iter().map(|(n, b)| (n.clone(), item_type(b, vars))).collect()),
        Bound::Maybe(a, there, value) => {
            let ty = Box::new(item_type(value, vars));
            match &**there {
                Bound::Is(field, _, set) => Type::Only(types::Tag { field: field.clone(), set: *set }, ty),
                _ => Type::Maybe(*a, ty),
            }
        }
        Bound::Unsupported(why) => Type::Unsupported(why.clone()),
        Bound::Table(_) | Bound::Local(_) | Bound::List(..) | Bound::Keyed(..) | Bound::At(..) | Bound::Item(..) | Bound::Value(_) | Bound::Is(..) => unreachable!("never in a list"),
    }
}

/// Something that a step such as `.a` or `[k]` leads to.
enum Row {
    Node(Node),
    Bound(Bound),
}

/// The value that is there, if `there` says so.
fn needs(there: Expr, value: Expr, span: Span) -> Expr {
    Expr { ty: value.ty, kind: Kind::Needs(Box::new(there), Box::new(value)), span }
}

/// What is written with `as const` keeps the types of its texts.
fn as_const(t: Tree) -> Tree {
    match t {
        // Only a text by itself is taken for any other, see [`widens`].
        Tree::One(e) if widens(&e) => {
            let there = Expr { kind: Kind::Bool(true), ty: Ty::Bool, span: Span::new(e.span.end, e.span.end) };
            Tree::One(needs(there, e.clone(), e.span))
        }
        Tree::Fields(all, written, exact) => Tree::Fields(all.into_iter().map(|(n, t)| (n, as_const(t))).collect(), written, exact),
        t => t,
    }
}

/// The same for every part of an object.
fn tree_needs(there: &Expr, given: Tree, span: Span) -> Tree {
    let inside = |t: Tree| tree_needs(there, t, span);
    match given {
        Tree::One(e) => Tree::One(needs(there.clone(), e, span)),
        Tree::Fields(all, written, exact) => {
            Tree::Fields(all.into_iter().map(|(n, t)| (n, inside(t))).collect(), written, exact)
        }
        Tree::Maybe(a, inner, value) => {
            Tree::Maybe(a, needs(there.clone(), inner, span), Box::new(inside(*value)))
        }
        other => other,
    }
}

/// Whether something was found at this place.
fn found_at(place: &Expr, end: Span) -> Expr {
    let zero = Expr { kind: Kind::Int(0), ty: Ty::Int, span: end };
    Expr { kind: Kind::Cmp(Cmp::Ge, Box::new(place.clone()), Box::new(zero)), ty: Ty::Bool, span: end }
}

fn both(a: Expr, b: Expr) -> Expr {
    let span = b.span;
    Expr { kind: Kind::And(Box::new(a), Box::new(b)), ty: Ty::Bool, span }
}

/// Something that may be missing.
enum Optional {
    /// The value is missing here if it is an object.
    Maybe(Absent, Expr, Option<Expr>),
    Absent(Absent),
}

struct Lower<'c> {
    /// The function itself, by index.
    own: usize,
    index: &'c HashMap<String, usize>,
    /// Imported names that cannot be used, and why.
    unusable: &'c HashMap<String, String>,
    source: &'c Option<Rc<Source>>,
    sigs: &'c [Sig],
    types: &'c Types,
    constants: &'c Constants,
    imports: &'c HashSet<String>,
    skipped: &'c [String],
    vars: Vec<Var>,
    lists: Vec<List>,
    maybes: Vec<Maybe>,
    /// See [`Func::relies`].
    relies: Cell<bool>,
    /// See [`Func::sets`].
    sets: Cell<bool>,
    /// See [`Func::converts`].
    converts: Cell<bool>,
    methods: Cell<bool>,
    /// See [`Func::copied`].
    copied: Vec<(String, Span)>,
    /// Lists that the function made and gave one name, by their length: only these
    /// can get more items. Whether there is nothing in them.
    fresh: HashMap<VarId, bool>,
    /// Lists that were made without a name, by the call. See [`Self::unnamed_lists`].
    unnamed: HashMap<Span, Bound>,
    /// Lists that something else may know as well.
    shared: std::cell::RefCell<HashSet<VarId>>,
    /// In a `do ... while`, whose body is there twice.
    twice: bool,
    /// Whether the contract says when it throws.
    throws: bool,
    /// The type that the next value is for, if that is written.
    expected: Option<Type>,
    /// The type of what the small function around this gives.
    gives: Option<Type>,
    unsure: Vec<(usize, usize, Span, String)>,
    /// The same for values that [`Self::fit`] gave last, by their place.
    given: Vec<(usize, Span, String)>,
    /// How often the condition of a constant list is being written out, with those around it.
    copies: usize,
    /// The most of these so far.
    most_copies: usize,
    /// Everything that was translated and can fail.
    computed: Vec<(Failing, Span)>,
    /// The numbers of [`mark`], by the place of the call. The same call can be
    /// translated more than once.
    marks: HashMap<(Span, usize), u32>,
    found: Vec<Found>,
    mutable: Vec<bool>,
    /// Objects that can be assigned to: their name, variables and type.
    changing: Vec<(String, Vec<VarId>, Type)>,
    /// For every `forEach` around this, how many of `around` are not in it.
    each: Vec<usize>,
    scopes: Vec<Scope>,
    in_contract: bool,
    /// Whether this is about an item of a list.
    for_item: bool,
    /// Whether the condition about an item can ask about all items of a list again.
    nest: bool,
    /// What `break` would leave here: loops, and `switch` as `false`.
    around: Vec<bool>,
}

impl Lower<'_> {
    fn func(mut self, r: &Raw, sig: &Sig) -> Res<Func> {
        let (mut params, mut shown) = (vec![], vec![]);
        let mut item_number = 0;
        for (item, (ty, _)) in r.params.items.iter().zip(&sig.params) {
            item_number += 1;
            match &item.pattern {
                js::BindingPattern::BindingIdentifier(id) => {
                    let bound = self.parameter(id.name.as_str(), ty, &mut params);
                    self.scopes[0].insert(id.name.to_string(), Some(bound));
                    shown.extend(params[shown.len()..].iter().map(|&p| self.vars[p].name.clone()));
                }
                p @ (js::BindingPattern::ObjectPattern(_) | js::BindingPattern::ArrayPattern(_)) => {
                    // A name with a space cannot be meant by anything in the
                    // source. Fields that are taken out get a better one.
                    let bound = self.parameter(" ", ty, &mut params);
                    let place = format!("argument {}", item_number);
                    let new = &params[shown.len()..];
                    shown.extend(new.iter().map(|&p| self.vars[p].name.replacen(' ', &place, 1)));
                    let names = match p {
                        js::BindingPattern::ObjectPattern(p) => self.take_apart(p, &bound)?,
                        js::BindingPattern::ArrayPattern(p) => self.tuple_items(p, &bound)?,
                        _ => unreachable!("just seen"),
                    };
                    for (id, bound) in names {
                        self.rename(&bound, id.name.as_str());
                        self.scopes[0].insert(id.name.to_string(), Some(bound));
                    }
                }
                _ => unreachable!("refused with the signature"),
            }
        }
        // Contracts are in the same scope as the body: a name that it declares
        // further down must not be taken for a constant of the file.
        self.open(&r.body.statements)?;
        let (mut requires, mut throws, mut ensures) = (vec![], vec![], vec![]);
        // `level: 1 | 2 | 3` is an `int` that callers prove to be one of them.
        for p in &r.params.items {
            let (js::BindingPattern::BindingIdentifier(id), Some(t)) = (&p.pattern, &p.type_annotation) else { continue };
            if !p.optional && let Some(Some(bound)) = self.scopes[0].get(id.name.as_str()).cloned() {
                requires.extend(self.numbered(&bound, &t.type_annotation, p.span)?);
            }
        }
        let given = requires.len();
        let sure: usize = r.params.items.iter().filter_map(|p| p.type_annotation.as_ref()).map(|t| self.types.sure(&t.type_annotation)).sum();
        let loose = sure > given;
        if let Some(t) = r.ret.filter(|t| !self.types.numbers(&t.type_annotation).is_empty()) {
            let mut result = vec![];
            let bound = self.parameter("result", &sig.ret, &mut result);
            for pred in self.numbered(&bound, &t.type_annotation, t.type_annotation.span())? {
                ensures.push(Ensures { draft: false, result: result.clone(), pred });
            }
        }
        let mut contract_end = r.body.span.start + 1;
        let mut statements = r.body.statements.iter().peekable();
        while let Some(call) = statements.peek().and_then(|s| annotation(s, &["requires", "throws", "ensures", "draft"])) {
            self.imported(&call.1.callee)?;
            self.in_contract = true;
            match call.0 {
                "requires" => {
                    for a in &call.1.arguments {
                        requires.push(self.test(argument(a)?)?);
                    }
                }
                "throws" => {
                    if call.1.arguments.is_empty() {
                        return err(call.1.span, "say when it throws: `throws(n < 0)`");
                    }
                    for a in &call.1.arguments {
                        throws.push(self.test(argument(a)?)?);
                    }
                }
                name => ensures.push(self.ensures(call.1, name == "draft")?),
            }
            self.in_contract = false;
            contract_end = statements.next().expect("peeked").span().end;
        }
        let mut body = vec![];
        self.throws = !throws.is_empty();
        self.changing_parameters(r, sig, &mut body)?;
        for s in statements {
            self.stmt(s, &mut body)?;
        }
        let mut expects = Expects::default();
        for p in &r.params.items {
            let (js::BindingPattern::BindingIdentifier(id), Some(t)) = (&p.pattern, &p.type_annotation) else { continue };
            for (path, numbers, _) in self.types.numbered(&t.type_annotation) {
                let mut name = id.name.to_string() + if p.optional { "!" } else { "" };
                path.iter().for_each(|p| name += &if p == "!" { p.clone() } else { format!(".{p}") });
                expects.values.extend(params.iter().find(|&&v| self.vars[v].name == name).map(|&v| (v, numbers)));
            }
        }
        if let Some(t) = r.ret
            && let [(path, numbers, sure)] = self.types.numbered(&t.type_annotation).as_slice()
            && path.is_empty()
        {
            expects.result = Some((numbers.clone(), *sure));
        }
        let before: Vec<_> = requires.iter().chain(&throws).cloned().collect();
        self.nothing_is_lost(&before, &ensures, &body)?;
        Ok(Func {
            name: r.name.name.to_string(),
            objects: self.scopes[0]
                .iter()
                .filter(|(_, b)| matches!(b, Some(Bound::Object(_))))
                .map(|(name, _)| name.clone())
                .collect(),
            found: self.found,
            maybes: self.maybes,
            relies: self.relies.get(),
            sets: self.sets.get(),
            converts: self.converts.get(),
            methods: self.methods.get(),
            copied: self.copied,
            expects,
            takes: {
                let mut all = vec![];
                sig.params.iter().enumerate().for_each(|(i, p)| values(&p.0, &i.to_string(), &mut all));
                all.into_iter().map(|v| v.0).collect()
            },
            defaults: sig.params.iter().map(|p| p.1.as_ref().map(|k| format!("{k:?}"))).collect(),
            unsure: self.unsure,
            lists: self.lists.into_iter().filter(|l| params.contains(&l.length)).collect(),
            vars: self.vars,
            params,
            shown,
            results: {
                let mut all = vec![];
                values(&sig.ret, "", &mut all);
                all
            },
            made: {
                let mut all = vec![];
                made(&sig.ret, &mut 0, &mut all);
                all
            },
            absent_results: {
                let mut all = vec![];
                absent_values(&sig.ret, &mut 0, &mut all, self.types);
                all
            },
            requires,
            given,
            loose,
            throws,
            ensures,
            body,
            name_span: r.name.span,
            source: self.source.clone(),
            contract_end,
            body_end: r.body.span.end - 1,
        })
    }

    /// That a value is one of the numbers that its type names, for each place where
    /// the type does.
    fn numbered(&self, value: &Bound, t: &js::TSType, span: Span) -> Res<Vec<Expr>> {
        let mut out = vec![];
        for (path, numbers) in self.types.numbers(t) {
            let value = path.iter().try_fold(value.clone(), |b, name| self.field(&b, name, span))?;
            let value = self.leaf(Row::Bound(value), span)?;
            let boolean = |kind| Expr { kind, ty: Ty::Bool, span };
            let is = |n: &i64| {
                let n = Expr { kind: Kind::Int(*n), ty: Ty::Int, span };
                boolean(Kind::Cmp(Cmp::Eq, Box::new(value.clone()), Box::new(n)))
            };
            out.extend(numbers.iter().map(is).reduce(|a, b| boolean(Kind::Or(Box::new(a), Box::new(b)))));
        }
        Ok(out)
    }

    /// Contracts are about what the function got, so the body works on copies of the
    /// parameters that it assigns to.
    fn changing_parameters(&mut self, r: &Raw, sig: &Sig, out: &mut Vec<Stmt>) -> Res<()> {
        let mut names = Assigned::default();
        names.visit_function_body(r.body);
        for (item, (ty, _)) in r.params.items.iter().zip(&sig.params) {
            let js::BindingPattern::BindingIdentifier(id) = &item.pattern else { continue };
            let name = id.name.as_str();
            if !names.0.contains(name) || has_list(ty) {
                continue;
            }
            let Some(Some(old)) = self.scopes[0].get(name).cloned() else { continue };
            let end = Span::new(id.span.end, id.span.end);
            let mut values = vec![];
            let old = self.copy(&old, end);
            self.fit(ty, old, "", end, &mut values)?;
            let mut vars = vec![];
            let new = self.parameter(name, ty, &mut vars);
            self.scopes[0].insert(name.to_string(), Some(new));
            match ty {
                Type::Plain(_) => vars.iter().for_each(|&v| self.mutable[v] = true),
                _ if vars.is_empty() => {}
                _ => self.changing.push((name.to_string(), vars.clone(), ty.clone())),
            }
            out.extend(vars.into_iter().zip(values).map(|(v, e)| Stmt::Set(v, e)));
        }
        Ok(())
    }

    /// What the source computes has to be in the translation, whether or not its
    /// value is used: it can fail, and calls can go round in circles.
    fn nothing_is_lost(&self, requires: &[Expr], ensures: &[Ensures], body: &[Stmt]) -> Res<()> {
        let mut all: Vec<&Expr> = requires.iter().chain(ensures.iter().map(|e| &e.pred)).collect();
        crate::ast::each_expr(body, &mut |e| all.push(e));
        lost(&self.computed, all.into_iter())
    }

    fn ensures(&mut self, c: &js::CallExpression, draft: bool) -> Res<Ensures> {
        let shape = "must have the form `ensures(r => condition)`";
        let [arg] = c.arguments.as_slice() else { return err(c.span, shape) };
        let js::Expression::ArrowFunctionExpression(f) = argument(arg)? else {
            return err(c.span, shape);
        };
        let ([p], [js::Statement::ExpressionStatement(body)], None, true, false) = (
            f.params.items.as_slice(),
            f.body.statements.as_slice(),
            &f.params.rest,
            f.expression,
            f.r#async,
        ) else {
            return err(c.span, shape);
        };
        if p.initializer.is_some() || p.optional {
            return err(c.span, shape);
        }
        let sigs = self.sigs;
        let ret = &sigs[self.own].ret;
        if let Some(t) = &p.type_annotation
            && !same(&self.types.resolve(&t.type_annotation), ret)
        {
            return err(p.span, "the result must have the return type of the function");
        }
        // Nothing is ever written in here, so this may hide an object parameter.
        let mut result = vec![];
        let mut scope = Scope::new();
        match (&p.pattern, ret) {
            (js::BindingPattern::BindingIdentifier(id), _) => {
                let bound = self.parameter(id.name.as_str(), ret, &mut result);
                scope.insert(id.name.to_string(), Some(bound));
            }
            (js::BindingPattern::ObjectPattern(_) | js::BindingPattern::ArrayPattern(_), Type::Object(_)) => {
                let bound = self.parameter(" ", ret, &mut result);
                let names = match &p.pattern {
                    js::BindingPattern::ArrayPattern(p) => self.tuple_items(p, &bound)?,
                    js::BindingPattern::ObjectPattern(p) => self.take_apart(p, &bound)?,
                    _ => unreachable!("just seen"),
                };
                for (id, bound) in names {
                    self.rename(&bound, id.name.as_str());
                    scope.insert(id.name.to_string(), Some(bound));
                }
                // The others still need a name to be shown by.
                for &v in &result {
                    if let Some(field) = self.vars[v].name.strip_prefix(" .") {
                        self.vars[v].name = format!("result.{field}");
                    }
                }
            }
            _ => return err(c.span, shape),
        }
        self.scopes.push(scope);
        let pred = self.test(&body.expression)?;
        self.scopes.pop();
        Ok(Ensures { draft, result, pred })
    }

    fn can_bind(&self, name: &str, span: Span) -> Res<()> {
        if matches!(self.scopes.last().and_then(|s| s.get(name)), Some(Some(_))) {
            return err(span, format!("`{name}` is already declared in this block"));
        }
        // Conditions are written into the source with names like `name.field`.
        if self.scopes.iter().any(|s| matches!(s.get(name), Some(Some(Bound::Object(_))))) {
            return err(span, format!("`{name}` is already the name of an object; use another name here"));
        }
        Ok(())
    }

    fn bind(&mut self, name: &str, ty: Ty, mutable: bool, span: Span) -> Res<VarId> {
        self.can_bind(name, span)?;
        let id = self.variable(name.to_string(), ty, mutable);
        let scope = self.scopes.last_mut().expect("at least one scope");
        scope.insert(name.to_string(), Some(Bound::Var(id)));
        Ok(id)
    }

    fn variable(&mut self, name: String, ty: Ty, mutable: bool) -> VarId {
        self.vars.push(Var { name, ty });
        self.mutable.push(mutable);
        self.vars.len() - 1
    }

    /// One variable for a plain parameter, and one for every field of an object
    /// that can be used, in the order in which [`Self::fit`] passes them.
    fn parameter(&mut self, name: &str, ty: &Type, params: &mut Vec<VarId>) -> Bound {
        match ty {
            Type::Plain(ty) => {
                params.push(self.variable(name.to_string(), *ty, false));
                Bound::Var(params[params.len() - 1])
            }
            Type::Object(fields) => {
                let all = fields.iter().map(|(f, t)| (f.clone(), self.parameter(&format!("{name}.{f}"), t, params))).collect();
                self.object(fields, all)
            }
            Type::Only(_, ty) => self.parameter(name, ty, params),
            Type::Flag(_) | Type::Digits(..) => unreachable!("never in a type that is resolved"),
            Type::List(item) => {
                let length = self.variable(format!("{name}.length"), Ty::Int, false);
                params.push(length);
                let first = params.len();
                let item = self.columns(&format!("{name}[]"), item, params);
                self.lists.push(List { length, columns: params[first..].to_vec(), keyed: None });
                Bound::List(length, Box::new(item))
            }
            Type::Keyed(of, item) => {
                let list = self.parameter(name, &Type::List(item.clone()), params);
                let made = self.lists.last_mut().expect("just added");
                made.keyed = Some(*of);
                self.vars[made.length].name = format!("{name}.size");
                Bound::Keyed(Some(*of), Box::new(list))
            }
            Type::Maybe(a, ty) => {
                let there = self.variable(format!("({name} !== {})", a.text()), Ty::Bool, false);
                params.push(there);
                let value = self.parameter(&format!("{name}!"), ty, params);
                self.maybe(*a, there, value)
            }
            Type::Unsupported(why) => Bound::Unsupported(why.clone()),
        }
    }

    /// An object with these variables, where a field that only some types of a union
    /// have is there if the field that tells them apart says so.
    fn object(&mut self, fields: &[(String, Type)], all: Vec<(String, Bound)>) -> Bound {
        for (f, ty) in fields {
            let Type::Only(tag, _) = ty else { continue };
            let bound = |name: &str| &all.iter().find(|b| b.0 == name).expect("in every type of the union").1;
            if let Bound::Var(there) = bound(&tag.field) {
                let mut values = vec![];
                all_vars(bound(f), &mut values);
                let of = &fields.iter().find(|f| f.0 == tag.field).expect("just seen").1;
                let kinds = Some(kinds(of, tag.set, self.types));
                self.maybes.push(Maybe { there: *there, values, object: matches!(bound(f), Bound::Object(_)), absent: Absent::Undefined, kinds });
            }
        }
        only(fields, all)
    }

    fn maybe(&mut self, absent: Absent, there: VarId, bound: Bound) -> Bound {
        let mut values = vec![];
        all_vars(&bound, &mut values);
        self.maybes.push(Maybe { there, values, object: matches!(bound, Bound::Object(_)), absent, kinds: None });
        Bound::Maybe(absent, Box::new(Bound::Var(there)), Box::new(bound))
    }

    /// The same for the items of a list.
    fn columns(&mut self, name: &str, ty: &Type, params: &mut Vec<VarId>) -> Bound {
        match ty {
            Type::Plain(ty) => {
                params.push(self.variable(name.to_string(), column(*ty), false));
                Bound::Var(params[params.len() - 1])
            }
            Type::Object(fields) => {
                let all = fields.iter().map(|(f, t)| (f.clone(), self.columns(&format!("{name}.{f}"), t, params))).collect();
                self.object(fields, all)
            }
            Type::Only(_, ty) => self.columns(name, ty, params),
            Type::Flag(_) | Type::Digits(..) => unreachable!("never in a type that is resolved"),
            Type::Maybe(a, ty) => {
                let there = self.variable(format!("({name} !== {})", a.text()), column(Ty::Bool), false);
                params.push(there);
                let value = self.columns(&format!("{name}!"), ty, params);
                self.maybe(*a, there, value)
            }
            Type::List(_) | Type::Keyed(..) => unreachable!("lists in lists are refused with the type"),
            Type::Unsupported(why) => Bound::Unsupported(why.clone()),
        }
    }

    /// The methods of lists are only known as long as nobody replaces them.
    fn unpatched(&self, span: Span) -> Res<()> {
        self.relies.set(true);
        if self.constants.patched { err(span, format!("a list cannot be used: {PATCHED}")) } else { Ok(()) }
    }

    /// The same for `Map` and `Set`.
    fn unpatched_sets(&self, span: Span) -> Res<()> {
        self.unpatched(span)?;
        self.sets.set(true);
        if self.constants.sets { err(span, "this file may replace `Map`, `Set` or a part of them; they can only be used here as `new Map(...)` and `new Set(...)`") } else { Ok(()) }
    }

    /// The method, the list it is called on, and up to which place, if that is what
    /// this is.
    fn on_list<'e, 'a>(&mut self, c: &'e js::CallExpression<'a>) -> Res<Option<(&'e str, Bound, Expr)>> {
        let js::Expression::StaticMemberExpression(m) = &c.callee else { return Ok(None) };
        if reorders(c).is_some() {
            return Ok(None);
        }
        let name = m.property.name.as_str();
        // `list.filter(...).reduce(...)`: see [`Self::callback`] for the conditions.
        if let js::Expression::CallExpression(part) = m.object.bare()
            && !self.unnamed.contains_key(&part.span)
            && part.callee.as_member_expression().is_some_and(|m| matches!(m.static_property_name(), Some("filter" | "map")))
            && let Some((before @ ("filter" | "map"), list, upto)) = self.on_list(part)?
        {
            return match name {
                "find" if before == "map" || has_map(part) => err(c.span, NAME_LIST),
                "every" | "some" | "find" | "reduce" | "filter" | "map" => Ok(Some((name, list, upto))),
                _ => err(c.span, "after `filter(...)`, only `length`, `every`, `some`, `find`, `reduce` and `filter` are supported"),
            };
        }
        // `list.slice(0, n)`, which is only a part of it.
        if let js::Expression::CallExpression(part) = m.object.bare()
            && let js::Expression::StaticMemberExpression(s) = &part.callee
            && s.property.name == "slice"
            && let Some(b @ Bound::List(length, _)) = self.place(&s.object)?
        {
            self.unpatched(c.span)?;
            let [from, to] = part.arguments.as_slice() else { return err(part.span, SLICE) };
            let zero = matches!(argument(from)?, js::Expression::NumericLiteral(n) if n.value == 0.0);
            if !zero || part.optional || s.optional || part.type_arguments.is_some() {
                return err(part.span, SLICE);
            }
            let to = self.typed(argument(to)?, Ty::Int)?;
            let span = to.span;
            let upto = Expr { kind: Kind::Upto(length, Box::new(to)), ty: Ty::Int, span };
            if matches!(name, "at" | "forEach") {
                return err(c.span, SLICE);
            }
            return Ok(Some((name, b, upto)));
        }
        // `item.name.trim()`, where the item is one of a constant list.
        if m.object.bare().as_member_expression().is_some() && self.table(&m.object)?.is_some() {
            return Ok(None);
        }
        Ok(match self.place(&m.object)? {
            Some(b @ Bound::List(length, _)) => {
                self.unpatched(c.span)?;
                let end = Span::new(c.span.end, c.span.end);
                Some((name, b, Expr { kind: Kind::Var(length), ty: Ty::Int, span: end }))
            }
            _ => None,
        })
    }

    /// `(x => ...)` in `list.every(x => ...)`: the variable for the place, and
    /// the condition.
    fn about_items(&mut self, list: &Bound, upto: Expr, c: &js::CallExpression) -> Res<(VarId, Box<Expr>, VarId, Box<Expr>)> {
        let [f] = c.arguments.as_slice() else { return err(c.span, ITEMS) };
        let (length, _, place, holds) = self.callback(list, c, argument(f)?, false)?;
        Ok((length, Box::new(upto), place, Box::new(holds)))
    }

    /// `list.findIndex(...)`, and what the others that look for an item build on.
    fn first(&mut self, name: &str, list: &Bound, upto: Expr, c: &js::CallExpression) -> Res<Expr> {
        let first = |(length, upto, place, holds)| {
            Expr { kind: Kind::First(length, upto, place, holds), ty: Ty::Int, span: c.span }
        };
        if matches!(name, "find" | "findIndex") {
            return self.about_items(list, upto, c).map(first);
        }
        if self.for_item && (!self.nest || name != "includes") {
            return err(c.span, NESTED);
        }
        let Bound::List(length, item) = list else { unreachable!("asked before") };
        let [x] = c.arguments.as_slice() else { return err(c.span, format!("`{name}` takes one value here")) };
        if c.optional || c.type_arguments.is_some() {
            return err(c.span, "this form of call is not supported");
        }
        let Bound::Var(column) = **item else {
            return err(c.span, format!("`{name}` compares objects themselves and not what is in them; use `findIndex` or `some`"));
        };
        // It is compared with every item, so the same has to be possible in it.
        let outside = std::mem::replace(&mut self.for_item, true);
        let x = self.expr(argument(x)?);
        self.for_item = outside;
        let x = x?;
        let end = Span::new(c.span.end, c.span.end);
        let place = self.variable(" place".into(), Ty::Int, false);
        let Tree::One(one) = self.copy(&Bound::At(column, place), end) else { unreachable!("a single value") };
        self.comparable(&one, &x)?;
        let same = |a: &Expr, b: &Expr| Expr {
            kind: Kind::Cmp(Cmp::Eq, Box::new(a.clone()), Box::new(b.clone())),
            ty: Ty::Bool,
            span: end,
        };
        let e = match self.for_item {
            // Which one it is does not matter: see where `includes` is translated.
            true => {
                let boolean = |kind| Expr { kind, ty: Ty::Bool, span: end };
                let differs = boolean(Kind::Not(Box::new(same(&one, &x))));
                boolean(Kind::Not(Box::new(boolean(Kind::Every(*length, Box::new(upto), place, Box::new(differs))))))
            }
            false => first((*length, Box::new(upto), place, Box::new(same(&one, &x)))),
        };
        Ok(match x.kind {
            Kind::Var(_) | Kind::Int(_) | Kind::Bool(_) | Kind::Text(..) => e,
            // It is computed even if the list is empty.
            _ => Expr { span: c.span, ..needs(same(&x, &x), e, end) },
        })
    }

    /// `map.get(key)`, `map.has(key)` and `set.has(key)`: the name, the keys as a list,
    /// and the list with everything.
    fn keyed(&mut self, c: &js::CallExpression) -> Res<Option<(&'static str, Bound, Bound)>> {
        let js::Expression::StaticMemberExpression(m) = &c.callee else { return Ok(None) };
        if !matches!(m.object.bare(), js::Expression::Identifier(_) | js::Expression::StaticMemberExpression(_)) || self.table(&m.object)?.is_some() {
            return Ok(None);
        }
        let Some(Bound::Keyed(of, list)) = self.place(&m.object)? else { return Ok(None) };
        let name = match (m.property.name.as_str(), of) {
            ("has", _) => "has",
            ("get", Some(Keyed::Map)) => "get",
            (_, None) => return err(c.span, SET_OF),
            _ => return err(c.span, KEYED),
        };
        if c.optional || m.optional || c.type_arguments.is_some() {
            return err(c.span, "this form of call is not supported");
        }
        self.unpatched_sets(c.span)?;
        let Bound::List(length, item) = &*list else { unreachable!("made as a list") };
        let key = match &**item {
            Bound::Object(all) => all[0].1.clone(),
            key => key.clone(),
        };
        Ok(Some((name, Bound::List(*length, Box::new(key)), *list)))
    }

    /// `list.find(...)`, if that is what this is: the place, and the item there.
    /// With `out`, the place gets a variable, so that it is only asked for once.
    fn find(&mut self, c: &js::CallExpression, out: Option<&mut Vec<Stmt>>) -> Res<Option<Bound>> {
        let end = Span::new(c.span.end, c.span.end);
        let (name, list, mut at) = match self.keyed(c)? {
            Some(("get", keys, list)) => {
                let Bound::List(length, _) = &list else { unreachable!("made as a list") };
                let upto = Expr { kind: Kind::Var(*length), ty: Ty::Int, span: end };
                let at = self.first("indexOf", &keys, upto, c)?;
                ("get", list, at)
            }
            Some(_) => return Ok(None),
            None => {
                let Some((name @ ("find" | "at"), list, upto)) = self.on_list(c)? else { return Ok(None) };
                let at = match name {
                    "at" => self.counted(c, upto)?,
                    _ => self.first("find", &list, upto, c)?,
                };
                (name, list, at)
            }
        };
        if let Some(out) = out {
            let v = self.variable(" found".into(), Ty::Int, false);
            out.push(Stmt::Set(v, at));
            at = Expr { kind: Kind::Var(v), ty: Ty::Int, span: end };
        }
        let Bound::List(length, item) = &list else { unreachable!("asked before") };
        let there = match name {
            "at" => {
                let cmp = |op, a: &Expr, kind| Box::new(Expr {
                    kind: Kind::Cmp(op, Box::new(a.clone()), Box::new(Expr { kind, ty: Ty::Int, span: end })),
                    ty: Ty::Bool,
                    span: end,
                });
                let both = Kind::And(cmp(Cmp::Ge, &at, Kind::Int(0)), cmp(Cmp::Lt, &at, Kind::Var(*length)));
                Expr { kind: both, ty: Ty::Bool, span: end }
            }
            _ => found_at(&at, end),
        };
        let item = match &**item {
            Bound::Object(all) if name == "get" => &all[1].1,
            item => item,
        };
        let item = self.or_anything(&there, &picked(item, *length, &Rc::new(at)), end);
        Ok(Some(Bound::Maybe(Absent::Undefined, Box::new(Bound::Value(Rc::new(there))), Box::new(item))))
    }

    /// The place in `list.at(i)`, which counts from the end if it is negative.
    fn counted(&mut self, c: &js::CallExpression, length: Expr) -> Res<Expr> {
        let [i] = c.arguments.as_slice() else { return err(c.span, "`at` takes one place here") };
        if c.optional || c.type_arguments.is_some() || matches!(&c.callee, js::Expression::StaticMemberExpression(m) if m.optional) {
            return err(c.span, "this form of call is not supported");
        }
        let i = self.typed(argument(i)?, Ty::Int)?;
        let end = length.span;
        let int = |kind| Expr { kind, ty: Ty::Int, span: end };
        let from_end = Box::new(int(Kind::Arith(Arith::Add, Box::new(length), Box::new(i.clone()))));
        let negative = Kind::Cmp(Cmp::Lt, Box::new(i.clone()), Box::new(int(Kind::Int(0))));
        Ok(int(Kind::Ite(Box::new(Expr { kind: negative, ty: Ty::Bool, span: end }), from_end, Box::new(i))))
    }

    /// These values if the condition holds, and otherwise some that nobody uses.
    fn or_anything(&self, when: &Expr, b: &Bound, end: Span) -> Bound {
        let one = |b: &Bound| self.or_anything(when, b, end);
        match b {
            Bound::Object(all) => Bound::Object(all.iter().map(|(n, b)| (n.clone(), one(b))).collect()),
            Bound::Maybe(a, there, value) => Bound::Maybe(*a, Box::new(one(there)), Box::new(one(value))),
            Bound::Unsupported(_) => b.clone(),
            b => {
                let Tree::One(e) = self.copy(b, end) else { unreachable!("lists in lists are refused with the type") };
                let mut other = vec![];
                anything(&Type::Plain(e.ty), end, &mut other);
                let other = other.pop().expect("one value");
                let ty = e.ty;
                Bound::Value(Rc::new(Expr { kind: Kind::Ite(Box::new(when.clone()), Box::new(e), Box::new(other)), ty, span: end }))
            }
        }
    }

    /// `list.every(isValid)`, with a contracted function.
    fn named_callback(
        &mut self,
        item: &Bound,
        id: &js::IdentifierReference,
    ) -> Res<Expr> {
        match self.called_for(item, id)? {
            Tree::One(e) if e.ty == Ty::Bool => Ok(e),
            _ => err(id.span, format!("`{}` has to take one item and return a `boolean` here", id.name)),
        }
    }

    /// A function that is called with the item.
    fn called_for(&mut self, item: &Bound, id: &js::IdentifierReference) -> Res<Tree> {
        let name = id.name.as_str();
        if let Some(Bound::Local(f)) = self.lookup(name, id.span)? {
            // It also gets the place and the list, which another parameter would take.
            let [ty] = f.params.as_slice() else { return err(id.span, format!("`{name}` has to take one item here")) };
            let given = self.copy(item, id.span);
            let mut args = vec![];
            self.fit(ty, given, "item", id.span, &mut args)?;
            let outside = std::mem::replace(&mut self.for_item, true);
            let value = self.put_in(&f, args, id.span, false);
            self.for_item = outside;
            return value;
        }
        let index = self.index.get(name).copied().filter(|_| !self.in_contract);
        let (None, Some(i)) = (self.lookup(name, id.span)?, index) else { return err(id.span, "only a contracted function can be used by its name here") };
        let sigs = self.sigs;
        // It also gets the place and the list, which another parameter would take.
        let ([(ty, _)], Type::Plain(ret)) = (sigs[i].params.as_slice(), &sigs[i].ret) else {
            return err(id.span, format!("`{name}` has to take one item and return a `boolean` here, or a plain value for `map`"));
        };
        if has_list(ty) {
            return err(id.span, "a function that takes a list cannot be called for each item of a list yet");
        }
        let given = self.copy(item, id.span);
        let mut args = vec![];
        self.pass(ty, given, "item", id.span, &mut args)?;
        self.unsure.extend(self.given.drain(..).map(|(n, span, why)| (i, n, span, why)));
        Ok(Tree::One(Expr { kind: Kind::Call(i, args, 0), ty: *ret, span: id.span }))
    }

    /// `list.reduce((sum, item) => sum + item.price, 0)`
    fn reduce(&mut self, list: &Bound, upto: Expr, c: &js::CallExpression) -> Res<Expr> {
        let (f, start) = match c.arguments.as_slice() {
            [f, start] => (f, Some(self.typed(argument(start)?, Ty::Int)?)),
            [f] => (f, None),
            _ => return err(c.span, SUMS),
        };
        let before = self.computed.len();
        let (length, sum, place, value) = self.callback(list, c, argument(f)?, true)?;
        // `sum > x ? sum : x` has the same `x` twice, and only one is kept.
        if let (Kind::Ite(..), Some((_, term))) = (&value.kind, found::largest(&value, sum.expect("asked for"))) {
            let mut kept = vec![];
            term.walk(&mut |e| kept.push(e.span));
            let mut n = 0;
            self.computed.retain(|c| {
                n += 1;
                n <= before || !value.span.contains_inclusive(c.1) || kept.contains(&c.1)
            });
        }
        let start = match start {
            Some(start) => start,
            None => self.first_item(list, &upto, sum.expect("asked for"), place, &value, c)?,
        };
        let sum = sum.expect("asked for");
        let end = Span::new(c.span.end, c.span.end);
        if matches!(upto.kind, Kind::Var(_))
            && let Some((max, term)) = found::largest(&value, sum)
        {
            return Ok(self.extreme(length, upto, start, max, &term, place, c.span));
        }
        let Some(term) = found::added(&value, sum) else { return err(value.span, SUMS) };
        let step = Some(ast::Step { sum, start, value });
        let term = found::placed(&term, end);
        let kind = Kind::Sum(Box::new(Sum { list: length, upto, place, term, step }));
        Ok(Expr { kind, ty: Ty::Int, span: c.span })
    }

    /// What `reduce` starts with if nothing is given: it throws for an empty list, and
    /// goes on with the first item. A sum can start with 0 and take that one as well.
    fn first_item(&mut self, list: &Bound, upto: &Expr, sum: VarId, place: VarId, value: &Expr, c: &js::CallExpression) -> Res<Expr> {
        const FORM: &str = "without a start value, `reduce` is only supported for a list of whole numbers itself, as in `xs.reduce((a, b) => a + b)`; give it a start value";
        let end = Span::new(c.span.end, c.span.end);
        let part = matches!(&c.callee, js::Expression::StaticMemberExpression(m) if matches!(m.object.bare(), js::Expression::CallExpression(_)));
        let Bound::List(list, item) = list else { unreachable!("asked before") };
        // Of an object, JavaScript would take all of it and not only one field.
        if part || !matches!(upto.kind, Kind::Var(_)) || !matches!(item_type(item, &self.vars), Type::Plain(Ty::Int)) {
            return err(c.span, FORM);
        }
        let list = *list;
        let most = found::largest(value, sum);
        let added = most.is_none();
        let Some(Kind::At(column, at)) = most.map(|m| m.1).or_else(|| found::added(value, sum)).map(|e| e.kind) else {
            return err(c.span, FORM);
        };
        if at != place {
            return err(c.span, FORM);
        }
        let int = |n| Box::new(Expr { kind: Kind::Int(n), ty: Ty::Int, span: end });
        let first = match added {
            false => Expr { kind: Kind::Item(list, column, int(0)), ty: Ty::Int, span: c.span },
            true => {
                let length = Expr { kind: Kind::Var(list), ty: Ty::Int, span: end };
                let there = Expr { kind: Kind::Cmp(Cmp::Gt, Box::new(length), int(0)), ty: Ty::Bool, span: end };
                needs(there, *int(0), c.span)
            }
        };
        self.computed.extend(can_fail(&first.kind).map(|what| (what, first.span)));
        Ok(first)
    }

    /// `list.reduce((most, item) => Math.max(most, item.price), start)`: the value
    /// for the first item that no other one is above, or `start` if that is more.
    fn extreme(&mut self, list: VarId, upto: Expr, start: Expr, max: bool, term: &Expr, place: VarId, span: Span) -> Expr {
        let end = Span::new(span.end, span.end);
        let of = |kind, ty| Expr { kind, ty, span: end };
        let other = self.variable(" place".into(), Ty::Int, false);
        let there = found::moved(term, place, &|column| Kind::At(column, other), Kind::Var(other));
        let least = of(Kind::Cmp(if max { Cmp::Le } else { Cmp::Ge }, Box::new(there), Box::new(term.clone())), Ty::Bool);
        let all = of(Kind::Every(list, Box::new(upto.clone()), other, Box::new(least)), Ty::Bool);
        let first = of(Kind::First(list, Box::new(upto), place, Box::new(all)), Ty::Int);
        let value = found::moved(term, place, &|column| Kind::Item(list, column, Box::new(first.clone())), first.kind.clone());
        let both = vec![start.clone(), value];
        let more = of(if max { Kind::Max(both) } else { Kind::Min(both) }, Ty::Int);
        Expr { kind: Kind::Ite(Box::new(found_at(&first, end)), Box::new(more), Box::new(start)), ty: Ty::Int, span }
    }

    /// The function that is given to a method of a list: the length of the list,
    /// the variable for the sum, that for the place, and the value.
    fn callback(
        &mut self,
        list: &Bound,
        c: &js::CallExpression,
        f: &js::Expression,
        sum: bool,
    ) -> Res<(VarId, Option<VarId>, VarId, Expr)> {
        let Bound::List(length, _) = list else { unreachable!("asked before") };
        let method = match &c.callee {
            js::Expression::StaticMemberExpression(m) => m.property.name.as_str(),
            _ => "",
        };
        if self.for_item && (!self.nest || !matches!(method, "every" | "some")) {
            return err(c.span, NESTED);
        }
        let outside = std::mem::replace(&mut self.nest, !self.for_item && !sum);
        let done = self.about_all(*length, list, c, f, sum);
        self.nest = outside;
        done
    }

    fn about_all(
        &mut self,
        length: VarId,
        list: &Bound,
        c: &js::CallExpression,
        f: &js::Expression,
        sum: bool,
    ) -> Res<(VarId, Option<VarId>, VarId, Expr)> {
        let place = self.variable(" place".into(), Ty::Int, false);
        let (item, only, mut computed) = self.layers(list, place, c)?;
        let end = Span::new(c.span.end, c.span.end);
        let boolean = |kind| Expr { kind, ty: Ty::Bool, span: end };
        let (sum, value) = self.about_item(&item, c, f, sum, place)?;
        let only = also(only, &mut computed, &[&value], end);
        let Some(only) = only.map(Box::new) else { return Ok((length, sum, place, value)) };
        let every = matches!(&c.callee, js::Expression::StaticMemberExpression(m) if m.property.name == "every");
        let value = match sum {
            // Other items leave the sum as it is.
            Some(sum) => {
                let same = Box::new(Expr { kind: Kind::Var(sum), ty: Ty::Int, span: end });
                Expr { kind: Kind::Ite(only, Box::new(value), same), ty: Ty::Int, span: end }
            }
            None if every => boolean(Kind::Or(Box::new(boolean(Kind::Not(only))), Box::new(value))),
            None => boolean(Kind::And(only, Box::new(value))),
        };
        Ok((length, sum, place, value))
    }

    /// What the `filter(...)` and `map(...)` before a call make of the item at a
    /// place, and when they keep it.
    ///
    /// The third part is what `map(...)` computes for each of them, whether or not
    /// it is looked at later: see [`also`].
    fn layers(&mut self, list: &Bound, place: VarId, c: &js::CallExpression) -> Res<(Bound, Option<Expr>, Vec<Expr>)> {
        let mut before = vec![];
        let mut last = c;
        while let js::Expression::StaticMemberExpression(m) = &last.callee
            && let js::Expression::CallExpression(part) = m.object.bare()
            && let js::Expression::StaticMemberExpression(m) = &part.callee
            && matches!(m.property.name.as_str(), "filter" | "map")
        {
            before.push((&**part, m.property.name == "map"));
            last = part;
        }
        let Bound::List(_, item) = list else { unreachable!("asked before") };
        let (mut item, mut only, mut computed) = (at(item, place), None, vec![]);
        for (part, map) in before.into_iter().rev() {
            if map {
                let (value, _) = self.mapped(&item, place, part)?;
                value.failing(&mut computed);
                item = bound_of(value, part.span)?;
            } else {
                only = Some(self.kept(&item, only, &mut computed, place, part)?);
            }
        }
        Ok((item, only, computed))
    }

    /// The condition of `filter(...)`, after those before it.
    fn kept(&mut self, item: &Bound, before: Option<Expr>, computed: &mut Vec<Expr>, place: VarId, c: &js::CallExpression) -> Res<Expr> {
        let [f] = c.arguments.as_slice() else { return err(c.span, ITEMS) };
        let (_, holds) = self.about_item(item, c, argument(f)?, false, place)?;
        let before = also(before, computed, &[&holds], Span::new(c.span.end, c.span.end));
        Ok(match before {
            Some(first) => {
                let end = Span::new(c.span.end, c.span.end);
                Expr { kind: Kind::And(Box::new(first), Box::new(holds)), ty: Ty::Bool, span: end }
            }
            None => holds,
        })
    }

    /// One function for the item at this place: the variable for the sum, and the
    /// value.
    fn about_item(
        &mut self,
        item: &Bound,
        c: &js::CallExpression,
        f: &js::Expression,
        sum: bool,
        place: VarId,
    ) -> Res<(Option<VarId>, Expr)> {
        let form = if sum { SUMS } else { ITEMS };
        let optional = matches!(&c.callee, js::Expression::StaticMemberExpression(m) if m.optional);
        let f = match f.bare() {
            js::Expression::Identifier(id) if !sum && !c.optional && !optional && c.type_arguments.is_none() => {
                return self.named_callback(item, id).map(|e| (None, e));
            }
            js::Expression::ArrowFunctionExpression(f) => f,
            f => return err(f.span(), form),
        };
        let (sum, p, i) = match (sum, f.params.items.as_slice()) {
            (false, [p]) => (None, p, None),
            (false, [p, i]) => (None, p, Some(i)),
            (true, [s, p, i @ ..]) if i.len() < 2 => match &s.pattern {
                js::BindingPattern::BindingIdentifier(id) if s.initializer.is_none() => (Some(&**id), p, i.first()),
                _ => return err(s.span, form),
            },
            _ => return err(f.span, form),
        };
        let plain = !c.optional && !optional && !f.r#async && f.type_parameters.is_none() && c.type_arguments.is_none();
        if !plain || f.params.rest.is_some() || p.initializer.is_some() || i.is_some_and(|i| i.initializer.is_some()) {
            return err(f.span, form);
        }
        let mut names = match &p.pattern {
            js::BindingPattern::BindingIdentifier(id) => vec![(&**id, item.clone())],
            js::BindingPattern::ObjectPattern(p) => self.take_apart(p, item)?,
            js::BindingPattern::ArrayPattern(p) => self.tuple_items(p, item)?,
            _ => return err(p.span, form),
        };
        if let Some(i) = i {
            names.push(place_name(i, place, on_name(c))?);
        }
        self.scopes.push(Scope::new());
        for (id, bound) in names {
            self.can_bind(id.name.as_str(), id.span)?;
            self.scopes.last_mut().expect("just added").insert(id.name.to_string(), Some(bound));
        }
        let sum = match sum {
            Some(id) => {
                self.can_bind(id.name.as_str(), id.span)?;
                // The name has a space, because it only means something in here.
                let v = self.variable(format!(" {}", id.name), Ty::Int, false);
                self.scopes.last_mut().expect("just added").insert(id.name.to_string(), Some(Bound::Var(v)));
                Some(v)
            }
            None => None,
        };
        let outside = std::mem::replace(&mut self.for_item, true);
        let value = match (sum, value_of(f)) {
            (Some(_), Some(body)) => self.typed(body, Ty::Int),
            (None, Some(body)) => self.test(body),
            (_, None) => self.steps(&f.body.statements, None, f.body.span).and_then(|value| match value {
                Tree::One(e) if sum.is_some() => self.want(&e, Ty::Int).map(|()| e),
                Tree::One(e) => self.counts(e),
                _ => err(f.body.span, form),
            }),
        };
        self.for_item = outside;
        let value = value?;
        self.scopes.pop();
        self.not_too_deep(&value, sum.is_none() && !outside, f.span)?;
        Ok((sum, value))
    }

    /// The value of an object, field by field, or of anything else. A call that
    /// gives an object goes to `out`, which is missing where not every value is
    /// computed each time.
    fn tree(&mut self, e: &js::Expression, mut out: Option<&mut Vec<Stmt>>) -> Res<Tree> {
        if table::is_const(e) {
            return self.tree(e.bare(), out).map(|t| as_const(t));
        }
        let e = of_place(e).unwrap_or(e).bare();
        if let js::Expression::CallExpression(c) = e
            && let Some(f) = self.local_callee(c)?
        {
            return self.call_local(&f, c, false);
        }
        if let js::Expression::CallExpression(c) = e
            && let Some((list, changes)) = reorders(c)
        {
            if changes && makes_list(list).is_none() {
                return err(c.span, CHANGES);
            }
            let Some(out) = out else { return err(c.span, NAME_LIST) };
            let Tree::List(length, item) = self.copied_list(list, out)? else { return err(list.span(), "only a list can be sorted or reversed") };
            return self.reordered(length, &item, c, out);
        }
        if let js::Expression::ChainExpression(_) | js::Expression::TSNonNullExpression(_) = e
            && let Some(bound) = self.place(e)?
        {
            return Ok(self.copy(&bound, e.span()));
        }
        if let js::Expression::CallExpression(c) = e
            && let Some(bound) = self.find(c, out.as_deref_mut())?
        {
            return Ok(self.copy(&bound, e.span()));
        }
        if !matches!(e, js::Expression::ArrayExpression(_) | js::Expression::ObjectExpression(_)) && self.table(e)?.is_some() {
            // `PRICES[plan]` can be an object.
            if let js::Expression::ComputedMemberExpression(_) = e
                && let Some(bound) = self.place(e)?
            {
                return Ok(self.copy(&bound, e.span()));
            }
            // `NEXT[state].start` can be missing.
            if let js::Expression::StaticMemberExpression(_) = e
                && let Some(bound) = self.looked_up(e.as_member_expression().expect("just seen"))?
            {
                return Ok(self.copy(&bound, e.span()));
            }
            return self.expr(e).map(Tree::One);
        }
        // What is written in there is for a part of that type.
        let fields = match (e, self.expected.take()) {
            (js::Expression::ObjectExpression(_), Some(Type::Object(all))) => all,
            (js::Expression::ObjectExpression(_), Some(Type::Maybe(_, ty))) => match *ty {
                Type::Object(all) => all,
                _ => vec![],
            },
            (js::Expression::ArrayExpression(a), Some(Type::Object(all))) if types::is_tuple(&all) => return self.tuple(a, all, out),
            (js::Expression::ArrayExpression(a), Some(Type::Maybe(_, ty))) if matches!(&*ty, Type::Object(all) if types::is_tuple(all)) => {
                let Type::Object(all) = *ty else { unreachable!("just seen") };
                return self.tuple(a, all, out);
            }
            (_, other) => {
                self.expected = other;
                vec![]
            }
        };
        let part = |name: &str| fields.iter().find(|f| f.0 == name).map(|f| f.1.clone());
        match e {
            js::Expression::ObjectExpression(o) => {
                let mut fields: Vec<(String, Tree)> = vec![];
                // Names that are written, and not only copied with `...`.
                let mut written: Vec<String> = vec![];
                for p in &o.properties {
                    match p {
                        js::ObjectPropertyKind::ObjectProperty(p) => {
                            let name = p.key.static_name().filter(|_| {
                                p.kind == js::PropertyKind::Init && !p.computed && !p.method
                            });
                            let Some(name) = name.filter(|n| n != "__proto__") else {
                                return err(p.span, "only plain fields such as `name: value` are supported here");
                            };
                            // Only tuples have such names here.
                            if name.starts_with(|c: char| c.is_ascii_digit()) {
                                return err(p.span, "a number as the name of a field is not supported");
                            }
                            if written.iter().any(|w| **w == *name) {
                                return err(p.span, format!("`{name}` is given twice"));
                            }
                            self.expected = part(&name);
                            let value = self.tree(&p.value, out.as_deref_mut())?;
                            self.expected = None;
                            fields.retain(|f| f.0 != *name);
                            fields.push((name.to_string(), value));
                            written.push(name.to_string());
                        }
                        js::ObjectPropertyKind::SpreadProperty(p) => {
                            // The object can have more fields than its type says,
                            // and they would replace what comes before.
                            if o.properties[0].span() != p.span {
                                return err(p.span, "`...` has to come first, and only once");
                            }
                            // Nothing of a missing object would be copied, but nobody means that.
                            let from = match self.place(&p.argument)? {
                                Some(b @ Bound::Maybe(..)) if !is_computed(&b) => Some(self.present(b, p.argument.span())),
                                b => b.filter(|b| !is_computed(b)),
                            };
                            let Some(Bound::Object(all)) = from else {
                                return err(p.span, "only an object that has a name can be copied with `...`");
                            };
                            // That would be an object without `length`, which cannot be taken apart.
                            if types::is_tuple(&all) {
                                return err(p.span, "`{ ...pair }` is no tuple any more; write `[pair[0], pair[1]]`");
                            }
                            for (name, bound) in all {
                                // Lists and texts have one that `...` does not copy.
                                let tree = match name == "length" {
                                    true => Tree::Unsupported("`...` may not copy a field called `length`; write it out".into()),
                                    false => self.copy(&bound, p.span),
                                };
                                fields.push((name, tree));
                            }
                        }
                    }
                }
                let exact = !o.properties.iter().any(|p| matches!(p, js::ObjectPropertyKind::SpreadProperty(_)));
                if !exact {
                    let copied = fields.iter().filter(|f| !written.contains(&f.0));
                    self.copied.extend(copied.map(|f| (f.0.clone(), o.properties[0].span())));
                }
                Ok(Tree::Fields(fields, written, exact))
            }
            js::Expression::CallExpression(c) if matches!(self.on_list(c)?, Some(("concat" | "slice", ..))) => {
                let (name, list, _) = self.on_list(c)?.expect("just seen");
                match out {
                    Some(out) => self.part_or_more(name, &list, c, out),
                    None => err(c.span, NAME_LIST),
                }
            }
            js::Expression::CallExpression(c) if matches!(self.on_list(c)?, Some(("map" | "filter", ..))) => {
                let (name, list, upto) = self.on_list(c)?.expect("just seen");
                match out {
                    Some(out) => self.new_list(name == "map", &list, upto, c, out),
                    None => err(c.span, NAME_LIST),
                }
            }
            js::Expression::CallExpression(c) if self.unnamed.contains_key(&c.span) => {
                let bound = self.unnamed[&c.span].clone();
                Ok(self.copy(&bound, c.span))
            }
            js::Expression::CallExpression(c) if splits(c).is_some() => match out {
                Some(out) => self.split(c, out),
                None => err(c.span, "give the new list a name first: `const parts = text.split(...)`"),
            },
            js::Expression::CallExpression(c) if self.gives_object(c).is_some() => {
                let Some(out) = out else {
                    return match self.given(c)? {
                        Some(b @ Bound::Maybe(..)) => Ok(self.copy(&b, e.span())),
                        _ => err(c.span, NAME_IT),
                    };
                };
                let (i, args) = self.arguments(c)?;
                let ty = self.sigs[i].ret.clone();
                let mut vars = vec![];
                // The name has a space, so nothing in the source can refer to it.
                let bound = self.parameter("the result", &ty, &mut vars);
                let call = Expr { kind: Kind::Call(i, args, 0), ty: self.vars[vars[0]].ty, span: c.span };
                out.push(Stmt::Call(vars, call));
                Ok(self.copy(&bound, c.span))
            }
            js::Expression::Identifier(_)
            | js::Expression::StaticMemberExpression(_)
            | js::Expression::ComputedMemberExpression(_) => match self.place(e)? {
                Some(bound @ Bound::Maybe(..)) if of_union(&bound) => {
                    let Tree::Maybe(_, there, value) = self.copy(&bound, e.span()) else { unreachable!("just seen") };
                    Ok(tree_needs(&there, *value, e.span()))
                }
                Some(bound @ (Bound::Object(_) | Bound::List(..) | Bound::Maybe(..) | Bound::Unsupported(_))) => {
                    Ok(self.copy(&bound, e.span()))
                }
                _ => match self.optional(e)? {
                    Some(Optional::Absent(a)) => Ok(Tree::Absent(a, e.span())),
                    _ => self.expr(e).map(Tree::One),
                },
            },
            js::Expression::NullLiteral(_) => Ok(Tree::Absent(Absent::Null, e.span())),
            js::Expression::ConditionalExpression(c) if self.gives_fields(e)? => {
                let expected = self.expected.take();
                let test = self.test(&c.test)?;
                self.expected = expected.clone();
                let a = self.tree(&c.consequent, None)?;
                self.expected = expected;
                let b = self.tree(&c.alternate, None)?;
                self.expected = None;
                self.relies.set(true);
                either(&test, a, b, c.span, !self.constants.patched)
            }
            js::Expression::ArrayExpression(a) => match out {
                Some(out) => self.written_list(a, out),
                None => err(a.span, NAME_LIST),
            },
            js::Expression::LogicalExpression(_) | js::Expression::ConditionalExpression(_) => match self.optional(e)? {
                Some(Optional::Maybe(a, there, Some(value))) => Ok(Tree::Maybe(a, there, Box::new(Tree::One(value)))),
                _ => self.expr(e).map(Tree::One),
            },
            _ => self.expr(e).map(Tree::One),
        }
    }

    /// Whether this is an object, as far as can be seen.
    fn gives_fields(&mut self, e: &js::Expression) -> Res<bool> {
        Ok(match e.bare() {
            js::Expression::ObjectExpression(_) => true,
            js::Expression::ArrayExpression(_) => matches!(&self.expected, Some(Type::Object(all)) if types::is_tuple(all)),
            js::Expression::ConditionalExpression(c) => self.gives_fields(&c.consequent)? || self.gives_fields(&c.alternate)?,
            e @ (js::Expression::Identifier(_) | js::Expression::StaticMemberExpression(_) | js::Expression::ComputedMemberExpression(_)) => {
                match self.place(e)? {
                    Some(Bound::Object(_)) => true,
                    Some(Bound::Maybe(_, _, value)) => matches!(*value, Bound::Object(_)),
                    _ => false,
                }
            }
            _ => false,
        })
    }

    /// `[a, b]` where the type says that it is a tuple.
    fn tuple(&mut self, a: &js::ArrayExpression, types: Vec<(String, Type)>, mut out: Option<&mut Vec<Stmt>>) -> Res<Tree> {
        self.unpatched(a.span)?;
        if a.elements.len() != types.len() {
            return err(a.span, format!("this needs {} items", types.len()));
        }
        let (mut fields, mut written) = (vec![], vec![]);
        for (e, (name, ty)) in a.elements.iter().zip(types) {
            let Some(e) = e.as_expression() else { return err(e.span(), "write each item of a tuple on its own") };
            self.expected = Some(ty);
            let value = self.tree(e, out.as_deref_mut())?;
            self.expected = None;
            fields.push((name.clone(), value));
            written.push(name);
        }
        Ok(Tree::Fields(fields, written, true))
    }

    /// `[a, ...xs]`
    fn written_list(&mut self, a: &js::ArrayExpression, out: &mut Vec<Stmt>) -> Res<Tree> {
        self.unpatched(a.span)?;
        let expected = self.expected.take();
        let mut parts = vec![];
        for e in &a.elements {
            match e {
                js::ArrayExpressionElement::SpreadElement(s) => match self.copied_list(&s.argument, out)? {
                    list @ Tree::List(..) => parts.push((list, s.span)),
                    _ => return err(s.span, "only a list can be copied with `...` here"),
                },
                js::ArrayExpressionElement::Elision(e) => return err(e.span, "a value is missing here"),
                e => {
                    let e = e.to_expression();
                    self.expected = match &expected {
                        Some(Type::List(ty)) => Some((**ty).clone()),
                        _ => None,
                    };
                    match self.tree(e, Some(&mut *out))? {
                        Tree::List(..) => return err(e.span(), "lists in lists are not supported yet"),
                        value => parts.push((value, e.span())),
                    }
                    self.expected = None;
                }
            }
        }
        let parts = parts.into_iter().map(|(t, at)| (t, None, at)).collect();
        self.join(expected, parts, a.span, out)
    }

    /// `xs.concat(ys)` and `xs.slice(from, upto)`
    fn part_or_more(&mut self, name: &str, list: &Bound, c: &js::CallExpression, out: &mut Vec<Stmt>) -> Res<Tree> {
        let expected = self.expected.take();
        let Bound::List(length, _) = list else { unreachable!("asked before") };
        if c.optional || c.type_arguments.is_some() || !on_name(c) || matches!(&c.callee, js::Expression::StaticMemberExpression(m) if m.optional) {
            return err(c.span, "this form of call is not supported");
        }
        let whole = self.copy(list, c.span);
        if name == "concat" {
            let mut parts = vec![(whole, None, c.span)];
            for a in &c.arguments {
                let a = argument(a)?;
                parts.push((self.tree(a, Some(&mut *out))?, None, a.span()));
            }
            return self.join(expected, parts, c.span, out);
        }
        let end = Span::new(c.span.end, c.span.end);
        let int = |kind| Expr { kind, ty: Ty::Int, span: end };
        let length = int(Kind::Var(*length));
        // Places before the start count from the end, and none is outside.
        let inside = |lower: &mut Self, a: &js::Argument| {
            let a = lower.typed(argument(a)?, Ty::Int)?;
            let first = |e: Expr| int(Kind::Min(vec![e, length.clone()]));
            let last = |e: Expr| int(Kind::Max(vec![int(Kind::Arith(Arith::Add, Box::new(length.clone()), Box::new(e))), int(Kind::Int(0))]));
            Ok(match a.kind {
                Kind::Int(n) if n >= 0 => first(a),
                Kind::Int(_) => last(a),
                _ => {
                    let negative = Expr { kind: Kind::Cmp(Cmp::Lt, Box::new(a.clone()), Box::new(int(Kind::Int(0)))), ty: Ty::Bool, span: end };
                    int(Kind::Ite(Box::new(negative), Box::new(last(a.clone())), Box::new(first(a))))
                }
            })
        };
        let (from, upto) = match c.arguments.as_slice() {
            [] => (int(Kind::Int(0)), length.clone()),
            [a] => (inside(self, a)?, length.clone()),
            [a, b] => (inside(self, a)?, inside(self, b)?),
            _ => return err(c.span, "`slice` takes two places"),
        };
        let upto = int(Kind::Max(vec![upto, from.clone()]));
        self.join(expected, vec![(whole, Some((from, upto)), c.span)], c.span, out)
    }

    /// A new list from these, one after the other: lists or a part of them, and
    /// single items.
    fn join(&mut self, expected: Option<Type>, parts: Vec<(Tree, Option<(Expr, Expr)>, Span)>, span: Span, out: &mut Vec<Stmt>) -> Res<Tree> {
        if self.for_item || self.in_contract {
            return err(span, "a new list is not supported here");
        }
        let item = |t: &Tree, vars: &[Var]| match t {
            Tree::List(_, item) => item_type(item, vars),
            t => t.exact(vars),
        };
        let ty = match (expected, parts.first()) {
            (Some(Type::List(ty)), _) => *ty,
            (_, None) => return err(span, "write the type of the list, as in `const xs: int[] = []`"),
            (_, Some((first, ..))) => {
                let mut ty = item(first, &self.vars);
                for (p, ..) in &parts[1..] {
                    if let (Type::Plain(a), Type::Plain(b)) = (&ty, item(p, &self.vars))
                        && let Some(both) = a.or(b)
                    {
                        ty = Type::Plain(both);
                    }
                }
                known(ty, first, "")
            }
        };
        match &ty {
            Type::Unsupported(why) => return err(span, why.clone()),
            Type::Maybe(..) => return err(span, "lists with items that may be missing are not supported yet"),
            _ => {}
        }
        let end = Span::new(span.end, span.end);
        let mut pieces = vec![];
        for (tree, part, at) in parts {
            let mut all = vec![];
            pieces.push(match tree {
                Tree::List(length, given) => {
                    self.fit_items(&ty, &given, "the list", at, &mut all)?;
                    if let Some((_, span, why)) = self.given.drain(..).next() {
                        return err(span, why);
                    }
                    let length = Expr { kind: Kind::Var(length), ty: Ty::Int, span: end };
                    let (from, upto) = part.unwrap_or_else(|| (Expr { kind: Kind::Int(0), ty: Ty::Int, span: end }, length.clone()));
                    Piece::Part { list: length, columns: all, from, upto }
                }
                Tree::Unsupported(why) => return err(at, why),
                value => {
                    self.fit(&ty, value, "", at, &mut all)?;
                    Piece::One(None, all)
                }
            });
        }
        let mut new = vec![];
        let bound = self.parameter("the list", &Type::List(Box::new(ty)), &mut new);
        if new.len() < 2 {
            return err(span, "none of the fields of these items can be used");
        }
        out.push(Stmt::Join(Box::new(Joined { new, pieces, span })));
        Ok(self.copy(&bound, span))
    }

    /// `const parts = text.split(",")`
    fn split(&mut self, c: &js::CallExpression, out: &mut Vec<Stmt>) -> Res<Tree> {
        if self.for_item || self.in_contract {
            return err(c.span, "a new list is not supported here");
        }
        let js::Expression::StaticMemberExpression(m) = &c.callee else { unreachable!("asked before") };
        if c.optional || m.optional || c.type_arguments.is_some() {
            return err(c.span, "this form of call is not supported");
        }
        let Some(text) = self.text(&m.object) else { return err(m.object.span(), "this expression is outside the verified subset; `split` works on texts") };
        self.by_method("split", c.span)?;
        self.unpatched(c.span)?;
        let between = self.between(c)?;
        if between.1.is_empty() {
            return err(c.span, "splitting a text into its letters is not supported; use `text[i]` in a loop");
        }
        let mut new = vec![];
        let bound = self.parameter("the list", &Type::List(Box::new(Type::Plain(ANY_TEXT))), &mut new);
        out.push(Stmt::Join(Box::new(Joined { new, pieces: vec![Piece::Split(text, between)], span: c.span })));
        Ok(self.copy(&bound, c.span))
    }

    /// The text in `split(",")` and `join(",")`, which has to be written there.
    fn between(&mut self, c: &js::CallExpression) -> Res<(usize, Rc<str>)> {
        const FORM: &str = "only one text that is written here is supported, as in `\", \"`";
        // Others are never empty.
        if self.types.text("").is_none() {
            return err(c.span, types::TOO_MANY_TEXTS);
        }
        let [a] = c.arguments.as_slice() else { return err(c.span, FORM) };
        match self.expr(argument(a)?).map(|e| e.kind) {
            Ok(Kind::Text(i, t)) => Ok((i, t)),
            _ => err(a.span(), FORM),
        }
    }

    /// `list.join(", ")`
    fn glue(&mut self, list: &Bound, upto: &Expr, c: &js::CallExpression) -> Res<Expr> {
        if c.optional || c.type_arguments.is_some() {
            return err(c.span, "this form of call is not supported");
        }
        let Bound::List(length, item) = list else { unreachable!("asked before") };
        if self.for_item || !matches!(upto.kind, Kind::Var(_)) {
            return err(c.span, "`join` is not supported here; give the list a name first");
        }
        let column = match **item {
            Bound::Var(v) if matches!(self.vars[v].ty, Ty::Column(Item::Text(_))) => v,
            _ => return err(c.span, "only a list of texts can be joined; make texts of the items first: `list.map(x => String(x)).join(\", \")`"),
        };
        self.by_method("join", c.span)?;
        let between = self.between(c)?;
        let place = self.variable(" place".into(), Ty::Int, false);
        Ok(Expr { kind: Kind::Glue(Box::new(ast::Glue { list: *length, column, place, between })), ty: ANY_TEXT, span: c.span })
    }

    /// A list that can get more items here: it was made by the function, has no
    /// other name, and is declared in the block that this is directly in, so that
    /// it always gets them.
    fn growing(&self, name: &str, scope: usize, at: Span) -> Res<(Bound, bool)> {
        const HERE: &str = "`push`, `sort` and `reverse` are only supported for a list that is made in the same block, as in `const out: int[] = []`, and has no other name; an `if` can do nothing else than `push` to it";
        if let Some(Some(Bound::Table(_))) = self.scopes[scope].get(name) {
            return err(at, "write the type of the list, as in `const out: int[] = [3, 1, 2]`; without it, its items are taken for constants");
        }
        let Some(Some(b @ Bound::List(length, _))) = self.scopes[scope].get(name) else { return err(at, HERE) };
        match self.fresh.get(length) {
            Some(empty) if !self.shared.borrow().contains(length) => Ok((b.clone(), *empty)),
            _ => err(at, HERE),
        }
    }

    /// Whatever has the name from here on is the list with the new items.
    fn grown(&mut self, name: &str, scope: usize, list: Bound) {
        let Bound::List(length, _) = &list else { unreachable!("made as a list") };
        self.fresh.insert(*length, false);
        self.scopes[scope].insert(name.to_string(), Some(list));
    }

    /// The list in `list.toSorted(...).slice(0, 3)` is made before the rest is
    /// computed, as if it had a name. Only where the code always gets to it.
    fn unnamed_lists(&mut self, e: &js::Expression, out: &mut Vec<Stmt>) -> Res<()> {
        let e = e.bare();
        match e {
            js::Expression::StaticMemberExpression(m) => self.unnamed_list(&m.object, out),
            js::Expression::ComputedMemberExpression(m) => {
                self.unnamed_list(&m.object, out)?;
                self.unnamed_lists(&m.expression, out)
            }
            js::Expression::CallExpression(c) => {
                if let js::Expression::StaticMemberExpression(m) = &c.callee {
                    self.unnamed_list(&m.object, out)?;
                    // `[a, b].join(" ")`
                    if m.property.name == "join"
                        && let js::Expression::ArrayExpression(list) = m.object.bare()
                        && !list.elements.is_empty()
                        && let Tree::List(length, item) = self.written_list(list, out)?
                    {
                        self.unnamed.insert(list.span, Bound::List(length, item));
                    }
                    // `list.map(...).join(", ")`
                    if m.property.name == "join"
                        && let js::Expression::CallExpression(list) = m.object.bare()
                        && splits(list).is_none()
                    {
                        self.unnamed.remove(&list.span);
                        if matches!(self.on_list(list)?, Some(("map" | "filter" | "slice" | "concat", ..)))
                            && let Tree::List(length, item) = self.tree(m.object.bare(), Some(&mut *out))?
                        {
                            self.unnamed.insert(list.span, Bound::List(length, item));
                        }
                    }
                }
                c.arguments.iter().filter_map(|a| a.as_expression()).try_for_each(|a| self.unnamed_lists(a, out))
            }
            js::Expression::UnaryExpression(u) => self.unnamed_lists(&u.argument, out),
            js::Expression::TSNonNullExpression(n) => self.unnamed_lists(&n.expression, out),
            js::Expression::BinaryExpression(b) => {
                self.unnamed_lists(&b.left, out)?;
                self.unnamed_lists(&b.right, out)
            }
            js::Expression::TemplateLiteral(t) => t.expressions.iter().try_for_each(|e| self.unnamed_lists(e, out)),
            js::Expression::LogicalExpression(l) => self.unnamed_lists(&l.left, out),
            js::Expression::ConditionalExpression(c) => self.unnamed_lists(&c.test, out),
            _ => Ok(()),
        }
    }

    fn unnamed_list(&mut self, of: &js::Expression, out: &mut Vec<Stmt>) -> Res<()> {
        let of = of.bare();
        if let js::Expression::CallExpression(c) = of
            && (reorders(c).is_some() || splits(c).is_some())
        {
            // The body of `do` is translated twice, and each time makes its own.
            self.unnamed.remove(&c.span);
            self.unnamed_lists(of, out)?;
            if let Tree::List(length, item) = self.tree(of, Some(out))? {
                self.unnamed.insert(c.span, Bound::List(length, item));
            }
            return Ok(());
        }
        self.unnamed_lists(of, out)
    }

    /// `new Set(list)`: the items that the list has now, whatever happens to it later.
    fn set_of(&mut self, span: Span, items: &js::Expression, out: &mut Vec<Stmt>) -> Res<Bound> {
        self.unpatched_sets(span)?;
        self.unnamed_lists(items, out)?;
        match self.copied_list(items, out)? {
            Tree::List(length, item) if matches!(*item, Bound::Var(_)) => Ok(Bound::Keyed(None, Box::new(Bound::List(length, item)))),
            Tree::Unsupported(why) => err(items.span(), why),
            _ => err(items.span(), "a `Set` can only be made of a list of numbers, booleans or texts here"),
        }
    }

    /// A list whose items are copied, so nothing else knows it afterwards.
    fn copied_list(&mut self, e: &js::Expression, out: &mut Vec<Stmt>) -> Res<Tree> {
        let before = self.shared.borrow().clone();
        let tree = self.tree(e, Some(out))?;
        if let js::Expression::Identifier(_) = e.bare() {
            *self.shared.borrow_mut() = before;
        }
        Ok(tree)
    }

    /// The items of this list in another order: `toSorted(...)` and `toReversed()`.
    fn reordered(&mut self, list: VarId, item: &Bound, c: &js::CallExpression, out: &mut Vec<Stmt>) -> Res<Tree> {
        const FORM: &str = "only `(a, b) => a - b` and `(a, b) => b - a` are supported here, also with fields: `(a, b) => a.price - b.price`";
        self.unpatched(c.span)?;
        if self.for_item || self.in_contract {
            return err(c.span, "a new list is not supported here");
        }
        let js::Expression::StaticMemberExpression(m) = &c.callee else { unreachable!("asked before") };
        if c.optional || m.optional || c.type_arguments.is_some() {
            return err(c.span, "this form of call is not supported");
        }
        let end = Span::new(c.span.end, c.span.end);
        let place = self.variable(" place".into(), Ty::Int, false);
        let sorts = m.property.name.ends_with("ort") || m.property.name.ends_with("orted");
        let (from, by) = match (sorts, c.arguments.as_slice()) {
            (false, []) => {
                (at(item, place), Order::Reversed)
            }
            (true, []) => return err(c.span, "without a function, the items are sorted as texts, so `10` comes before `9`; write `(a, b) => a - b`"),
            (true, [f]) => {
                let js::Expression::ArrowFunctionExpression(f) = argument(f)?.bare() else { return err(c.span, FORM) };
                let ([a, b], None, false, None) = (f.params.items.as_slice(), &f.params.rest, f.r#async, &f.type_parameters) else { return err(f.span, FORM) };
                let (js::BindingPattern::BindingIdentifier(a), js::BindingPattern::BindingIdentifier(b)) = (&a.pattern, &b.pattern) else { return err(f.span, FORM) };
                let Some(js::Expression::BinaryExpression(e)) = value_of(f).map(|e| e.bare()) else { return err(f.span, FORM) };
                if e.operator != BinaryOperator::Subtraction || a.name == b.name {
                    return err(f.span, FORM);
                }
                // The same fields of both, and nothing else.
                let (Some(left), Some(right)) = (key_path(&e.left), key_path(&e.right)) else { return err(e.span, FORM) };
                let split = |p: &str| p.split_once('.').map_or((p.to_string(), String::new()), |(n, f)| (n.to_string(), f.to_string()));
                let ((x, field), (y, other)) = (split(&left), split(&right));
                let down = match (x == *a.name && y == *b.name, x == *b.name && y == *a.name) {
                    (true, _) => false,
                    (_, true) => true,
                    _ => return err(e.span, FORM),
                };
                if field != other {
                    return err(e.span, FORM);
                }
                let one = at(item, place);
                let mut key = one.clone();
                for f in field.split('.').filter(|f| !f.is_empty()) {
                    key = self.field(&key, f, e.span)?;
                }
                let key = match self.copy(&key, end) {
                    Tree::Maybe(_, there, value) => match *value {
                        Tree::One(key) => Tree::One(needs(there, key, e.span)),
                        value => value,
                    },
                    key => key,
                };
                match key {
                    Tree::One(key) if key.ty == Ty::Int => (one, Order::By(key, down)),
                    Tree::Unsupported(why) => return err(e.span, why),
                    _ => return err(e.span, "items can only be sorted by a whole number"),
                }
            }
            _ => return err(c.span, "this takes no arguments here"),
        };
        let ty = item_type(item, &self.vars);
        let mut values = vec![];
        let given = self.copy(&from, end);
        self.fit(&ty, given, "", c.span, &mut values)?;
        if values.is_empty() {
            return err(c.span, "none of the fields of these items can be used");
        }
        let mut new = vec![];
        let bound = self.parameter("the list", &Type::List(Box::new(ty)), &mut new);
        out.push(Stmt::Map(Box::new(Mapped { new, list, place, only: None, values, by: Some(by), span: c.span })));
        Ok(self.copy(&bound, c.span))
    }

    /// `out.sort(...)` and `out.reverse()` for a list that only has this name.
    fn reorder(&mut self, name: &str, c: &js::CallExpression, out: &mut Vec<Stmt>) -> Res<()> {
        let scope = self.scopes.len() - 1;
        let (old, _) = self.growing(name, scope, c.span)?;
        let Bound::List(length, item) = &old else { unreachable!("just seen") };
        let Tree::List(length, item) = self.reordered(*length, item, c, out)? else { unreachable!("made as a list") };
        self.shared.borrow_mut().remove(&length);
        self.grown(name, scope, Bound::List(length, item));
        Ok(())
    }

    /// `out.push(a, b)`
    fn push(&mut self, name: &str, c: &js::CallExpression, out: &mut Vec<Stmt>) -> Res<()> {
        self.unpatched(c.span)?;
        let scope = self.scopes.len() - 1;
        let (old, _) = self.growing(name, scope, c.span)?;
        let Bound::List(length, item) = &old else { unreachable!("just seen") };
        let ty = item_type(item, &self.vars);
        let mut parts = vec![(Tree::List(*length, item.clone()), None, c.span)];
        for a in &c.arguments {
            let a = argument(a)?;
            self.expected = Some(ty.clone());
            let value = self.tree(a, Some(&mut *out))?;
            self.expected = None;
            match value {
                Tree::List(..) => return err(a.span(), "lists in lists are not supported yet"),
                t => parts.push((t, None, a.span())),
            }
        }
        // What is added could have looked at the list, but not kept it.
        self.growing(name, scope, c.span)?;
        let new = self.join(Some(Type::List(Box::new(ty))), parts, c.span, out)?;
        let Tree::List(length, item) = new else { unreachable!("made as a list") };
        self.shared.borrow_mut().remove(&length);
        self.grown(name, scope, Bound::List(length, item));
        Ok(())
    }

    /// `if (...) out.push(x);`, also with `else` and several of them: one new list
    /// where some of the items are only there if a condition holds.
    fn push_if(&mut self, i: &js::IfStatement, out: &mut Vec<Stmt>) -> Res<()> {
        self.unpatched(i.span)?;
        self.unnamed_lists(&i.test, out)?;
        let scope = self.scopes.len() - 1;
        let name = only_pushes(&i.consequent).expect("asked before");
        let (old, _) = self.growing(name, scope, i.span)?;
        let Bound::List(length, item) = &old else { unreachable!("just seen") };
        let ty = item_type(item, &self.vars);
        let first = self.test(&i.test)?;
        // The condition comes first and could have looked at the list, but not kept it.
        self.growing(name, scope, i.span)?;
        let busy = Bound::Unsupported(format!("`{name}` cannot be looked at in an `if` that adds to it"));
        self.scopes[scope].insert(name.to_string(), Some(busy));
        let mut parts = vec![];
        self.pushes_of(i, first, None, &ty, &mut parts, out)?;
        let mut all = vec![(Tree::List(*length, item.clone()), None, i.span)];
        let mut conditions = vec![];
        for (tree, only, at) in parts {
            all.push((tree, None, at));
            conditions.push(only);
        }
        let new = self.join(Some(Type::List(Box::new(ty))), all, i.span, out)?;
        let Some(Stmt::Join(j)) = out.last_mut() else { unreachable!("just made") };
        for (p, condition) in j.pieces[1..].iter_mut().zip(conditions) {
            let Piece::One(only, _) = p else { unreachable!("lists in lists were refused") };
            *only = Some(condition);
        }
        let Tree::List(length, item) = new else { unreachable!("made as a list") };
        self.shared.borrow_mut().remove(&length);
        self.grown(name, scope, Bound::List(length, item));
        Ok(())
    }

    /// What this adds, each with its condition. `within` is what holds around it.
    fn pushes_of(&mut self, i: &js::IfStatement, test: Expr, within: Option<Expr>, ty: &Type, parts: &mut Vec<(Tree, Expr, Span)>, out: &mut Vec<Stmt>) -> Res<()> {
        let end = Span::new(i.test.span().end, i.test.span().end);
        let boolean = |kind| Expr { kind, ty: Ty::Bool, span: end };
        let both = |a: &Option<Expr>, b: Expr| match a {
            Some(a) => boolean(Kind::And(Box::new(a.clone()), Box::new(b))),
            None => b,
        };
        // Computed once, whatever it is asked for later.
        let holds = self.variable(" if".into(), Ty::Bool, false);
        out.push(Stmt::Set(holds, both(&within, test)));
        let yes = boolean(Kind::Var(holds));
        let no = both(&within, boolean(Kind::Not(Box::new(yes.clone()))));
        for (s, only) in [(Some(&i.consequent), yes), (i.alternate.as_ref(), no)] {
            let Some(s) = s else { continue };
            for s in flat(s) {
                if let js::Statement::IfStatement(i) = s {
                    let test = self.test(&i.test)?;
                    self.pushes_of(i, test, Some(only.clone()), ty, parts, out)?;
                    continue;
                }
                let (_, c) = pushed(s).expect("asked before");
                for a in &c.arguments {
                    let a = argument(a)?;
                    self.expected = Some(ty.clone());
                    let value = self.tree(a, None)?;
                    self.expected = None;
                    if let Tree::List(..) = value {
                        return err(a.span(), "lists in lists are not supported yet");
                    }
                    parts.push((value, only.clone(), a.span()));
                }
            }
        }
        Ok(())
    }

    /// The condition for an item of a new list, which can ask about all items of a list.
    fn taken(&mut self, test: &js::Expression) -> Res<Expr> {
        let outside = std::mem::replace(&mut self.nest, true);
        let c = self.test(test);
        self.nest = outside;
        let c = c?;
        self.not_too_deep(&c, true, test.span())?;
        Ok(c)
    }

    /// `for (const x of xs) { if (...) out.push(...); }`, which is the same as a new
    /// list from `filter(...)` and `map(...)`. The innermost scope is for the item.
    fn fill(&mut self, name: &str, list: &Bound, pattern: &js::BindingPattern, i: Option<&js::FormalParameter>, body: &[js::Statement], each: bool, span: Span) -> Res<Vec<Stmt>> {
        const FORM: &str = "a loop with `push` can only have `const`, `if (...) continue;` and one `push` at the end, which can be in an `if`";
        let Bound::List(length, item) = list else { unreachable!("asked before") };
        let scope = self.scopes.len() - 2;
        let (old, empty) = self.growing(name, scope, span)?;
        // `for...of` would go on with the new items, and never end.
        if matches!(&old, Bound::List(same, _) if same == length) {
            return err(span, "a loop cannot add to the list that it goes through");
        }
        if self.for_item {
            return err(span, FORM);
        }
        // Nothing can look at the list while it is made.
        let busy = Bound::Unsupported(format!("`{name}` cannot be looked at while a loop adds to it"));
        self.scopes[scope].insert(name.to_string(), Some(busy));
        let place = self.variable(" place".into(), Ty::Int, false);
        let item = at(item, place);
        let mut names = match pattern {
            js::BindingPattern::BindingIdentifier(id) => vec![(&**id, item)],
            js::BindingPattern::ObjectPattern(p) => self.take_apart(p, &item)?,
            js::BindingPattern::ArrayPattern(p) => self.tuple_items(p, &item)?,
            _ => return err(pattern.span(), "taking arrays apart is not supported"),
        };
        if let Some(i) = i {
            names.push(place_name(i, place, true)?);
        }
        for (id, bound) in names {
            self.can_bind(id.name.as_str(), id.span)?;
            self.scopes.last_mut().expect("just added").insert(id.name.to_string(), Some(bound));
        }
        self.open(body)?;
        self.for_item = true;
        let (mut only, mut computed): (Option<Expr>, Vec<Expr>) = (None, vec![]);
        let end = Span::new(span.end, span.end);
        let boolean = |kind| Expr { kind, ty: Ty::Bool, span: end };
        let (last, before) = body.split_last().expect("there is a `push`");
        let and = |only: &mut Option<Expr>, computed: &mut Vec<Expr>, c: Expr| {
            let first = also(only.take(), computed, &[&c], end);
            *only = Some(match first {
                Some(first) => boolean(Kind::And(Box::new(first), Box::new(c))),
                None => c,
            });
        };
        for s in before {
            match s {
                js::Statement::VariableDeclaration(v) if v.kind == js::VariableDeclarationKind::Const => {
                    for d in &v.declarations {
                        let (js::BindingPattern::BindingIdentifier(id), Some(init), None) = (&d.id, &d.init, &d.type_annotation) else { return err(d.span, FORM) };
                        let value = self.tree(init, None)?;
                        value.failing(&mut computed);
                        let bound = bound_of(value, init.span())?;
                        self.can_bind(id.name.as_str(), id.span)?;
                        self.scopes.last_mut().expect("just opened").insert(id.name.to_string(), Some(bound));
                    }
                }
                js::Statement::IfStatement(i) if i.alternate.is_none() && goes_on(&i.consequent, each) => {
                    let c = self.taken(&i.test)?;
                    let not = Expr { kind: Kind::Not(Box::new(c)), ty: Ty::Bool, span: end };
                    and(&mut only, &mut computed, not);
                }
                s => return err(s.span(), FORM),
            }
        }
        let one = |lower: &mut Self, s: &js::Statement| {
            let (_, c) = pushed(s).expect("seen before");
            let [a] = c.arguments.as_slice() else { return err(c.span, "`push` takes one value here") };
            let a = argument(a)?;
            let Bound::List(_, item) = &old else { unreachable!("just seen") };
            lower.expected = Some(item_type(item, &lower.vars));
            let value = lower.tree(a, None)?;
            lower.expected = None;
            Ok((value, a.span()))
        };
        // The item, or something in the loop, could have the same name.
        if self.scopes.iter().rposition(|s| s.contains_key(name)) != Some(scope) {
            return err(span, FORM);
        }
        let (value, at_value) = match last {
            js::Statement::IfStatement(i) => {
                let c = if i.alternate.is_none() { self.taken(&i.test)? } else { self.test(&i.test)? };
                match &i.alternate {
                    None => {
                        and(&mut only, &mut computed, c);
                        one(self, &i.consequent)?
                    }
                    Some(other) => {
                        let ((a, at), (b, _)) = (one(self, &i.consequent)?, one(self, other)?);
                        self.relies.set(true);
                        (either(&c, a, b, at, !self.constants.patched)?, at)
                    }
                }
            }
            s => one(self, s)?,
        };
        self.for_item = false;
        self.scopes.pop();
        self.unpatched(span)?;
        let Bound::List(old_length, old_item) = &old else { unreachable!("just seen") };
        let ty = item_type(old_item, &self.vars);
        let mut values = vec![];
        match value {
            Tree::List(..) => return err(at_value, "lists in lists are not supported yet"),
            Tree::Unsupported(why) => return err(at_value, why),
            value => self.fit(&ty, value, "", at_value, &mut values)?,
        }
        let only = also(only, &mut computed, &values.iter().collect::<Vec<_>>(), end);
        let mut out = vec![];
        let mut new = vec![];
        let mut bound = self.parameter("the list", &Type::List(Box::new(ty.clone())), &mut new);
        out.push(Stmt::Map(Box::new(Mapped { new, list: *length, place, only, values, by: None, span })));
        if !empty {
            let Bound::List(more, item) = &bound else { unreachable!("made as a list") };
            let parts = vec![(Tree::List(*old_length, old_item.clone()), None, span), (Tree::List(*more, item.clone()), None, span)];
            let Tree::List(all, item) = self.join(Some(Type::List(Box::new(ty))), parts, span, &mut out)? else { unreachable!("made as a list") };
            self.shared.borrow_mut().remove(&all);
            bound = Bound::List(all, item);
        }
        self.grown(name, scope, bound);
        Ok(out)
    }

    /// `list.map(item => ...)` and `list.filter(item => ...)`
    fn new_list(&mut self, map: bool, list: &Bound, upto: Expr, c: &js::CallExpression, out: &mut Vec<Stmt>) -> Res<Tree> {
        let Bound::List(length, _) = list else { unreachable!("asked before") };
        if !matches!(upto.kind, Kind::Var(_)) || self.for_item {
            return err(c.span, "a new list is not supported after `slice`, or for each item of a list");
        }
        let place = self.variable(" place".into(), Ty::Int, false);
        let expected = self.expected.take();
        // Whether an item is taken can depend on all items of a list.
        let outside = std::mem::replace(&mut self.nest, true);
        let before = self.layers(list, place, c);
        self.nest = outside;
        let (item, mut only, mut computed) = before?;
        // What a union says about its fields is only known by its type.
        let mut declared = match (&expected, list) {
            (_, Bound::List(_, item)) if !has_map(c) => Some(item_type(item, &self.vars)),
            (Some(Type::List(ty)), _) => Some((**ty).clone()),
            _ => None,
        };
        self.expected = expected;
        let (value, at_body) = match map {
            true => self.mapped(&item, place, c)?,
            false => {
                let outside = std::mem::replace(&mut self.nest, true);
                let holds = self.kept(&item, only, &mut computed, place, c);
                self.nest = outside;
                only = Some(holds?);
                (self.copy(&item, Span::new(c.span.end, c.span.end)), c.span)
            }
        };
        if let Some(js::Expression::ArrowFunctionExpression(f)) = c.arguments.first().and_then(|a| a.as_expression())
            && let Some(t) = &f.return_type
            && map
        {
            declared = Some(self.types.resolve(&t.type_annotation));
        }
        let ty = match declared {
            Some(Type::Object(all)) if types::is_union(&all) => Type::Object(all),
            _ => known(value.exact(&self.vars), &value, ""),
        };
        if let Type::Unsupported(why) = ty {
            return err(at_body, why);
        }
        let mut values = vec![];
        self.fit(&ty, value, "", at_body, &mut values)?;
        if values.is_empty() {
            return err(at_body, "none of the fields of these items can be used");
        }
        let only = also(only, &mut computed, &values.iter().collect::<Vec<_>>(), Span::new(c.span.end, c.span.end));
        let mut new = vec![];
        let bound = self.parameter("the list", &Type::List(Box::new(ty)), &mut new);
        out.push(Stmt::Map(Box::new(Mapped { new, list: *length, place, only, values, by: None, span: c.span })));
        Ok(self.copy(&bound, c.span))
    }

    /// What `map(...)` makes of the item at a place, and where that is written.
    fn mapped(&mut self, item: &Bound, place: VarId, c: &js::CallExpression) -> Res<(Tree, Span)> {
        const FORM: &str = "only the form `list.map(item => value)` or `list.map((item, i) => value)` is supported";
        let optional = c.optional || matches!(&c.callee, js::Expression::StaticMemberExpression(m) if m.optional);
        let ([f], false, None) = (c.arguments.as_slice(), optional, &c.type_arguments) else { return err(c.span, FORM) };
        if let js::Expression::Identifier(id) = argument(f)?.bare() {
            let value = self.called_for(item, id)?;
            return self.for_new_list(value, id.span);
        }
        let js::Expression::ArrowFunctionExpression(f) = argument(f)?.bare() else { return err(c.span, FORM) };
        let (p, i) = match f.params.items.as_slice() {
            [p] => (p, None),
            [p, i] => (p, Some(i)),
            _ => return err(f.span, FORM),
        };
        let plain = !f.r#async && f.type_parameters.is_none() && f.params.rest.is_none();
        if !plain || p.initializer.is_some() || i.is_some_and(|i| i.initializer.is_some()) {
            return err(f.span, FORM);
        }
        let mut names = match &p.pattern {
            js::BindingPattern::BindingIdentifier(id) => vec![(&**id, item.clone())],
            js::BindingPattern::ObjectPattern(p) => self.take_apart(p, item)?,
            js::BindingPattern::ArrayPattern(p) => self.tuple_items(p, item)?,
            _ => return err(p.span, FORM),
        };
        if let Some(i) = i {
            names.push(place_name(i, place, on_name(c))?);
        }
        self.scopes.push(Scope::new());
        for (id, bound) in names {
            self.can_bind(id.name.as_str(), id.span)?;
            self.scopes.last_mut().expect("just added").insert(id.name.to_string(), Some(bound));
        }
        let outside = std::mem::replace(&mut self.for_item, true);
        let list = self.expected.take();
        self.gives = match (&f.return_type, list) {
            (Some(t), _) => Some(self.types.resolve(&t.type_annotation)),
            (None, Some(Type::List(ty))) => Some(*ty),
            _ => None,
        };
        let (value, at_body) = match value_of(f) {
            Some(body) => {
                self.expected = self.gives.clone();
                (self.tree(body, None), body.span())
            }
            None => (self.steps(&f.body.statements, None, f.body.span), f.body.span),
        };
        self.for_item = outside;
        (self.gives, self.expected) = (None, None);
        let value = value?;
        self.scopes.pop();
        let mut parts = vec![];
        value.each(&mut |e| parts.push(e));
        parts.into_iter().try_for_each(|e| self.not_too_deep(e, false, at_body))?;
        self.for_new_list(value, at_body)
    }

    /// A name can stand for a question about a list, which is asked where the name
    /// is used.
    fn not_too_deep(&self, e: &Expr, one: bool, at: Span) -> Res<()> {
        let asks = |e: &Expr| e.kind.goes_through().is_some();
        let mut wrong = false;
        e.walk(&mut |e| {
            if asks(e) {
                let mut inside = 0;
                e.walk(&mut |e| inside += asks(e) as usize);
                wrong |= !one || inside > 1 || !matches!(e.kind, Kind::Every(..));
            }
        });
        if wrong { err(at, NESTED) } else { Ok(()) }
    }

    /// Whether this can be an item of a new list.
    fn for_new_list(&self, value: Tree, at_body: Span) -> Res<(Tree, Span)> {
        match &value {
            Tree::Unsupported(why) => err(at_body, why.clone()),
            Tree::Maybe(..) | Tree::Absent(..) => err(at_body, "lists with items that may be missing are not supported yet"),
            Tree::List(..) => err(at_body, "lists in lists are not supported yet"),
            _ => Ok((value, at_body)),
        }
    }

    /// The current value of something that has a name.
    fn copy(&self, bound: &Bound, at: Span) -> Tree {
        match bound {
            // Zero-width span: there is nothing in the source to edit.
            Bound::Var(v) => {
                let span = Span::new(at.end, at.end);
                Tree::One(Expr { kind: Kind::Var(*v), ty: self.vars[*v].ty, span })
            }
            Bound::Object(all) => {
                Tree::Fields(all.iter().map(|(n, b)| (n.clone(), self.copy(b, at))).collect(), vec![], false)
            }
            Bound::Maybe(a, there, value) => match self.copy(there, at) {
                Tree::One(there) => Tree::Maybe(*a, there, Box::new(self.copy(value, at))),
                _ => unreachable!("a single value"),
            },
            Bound::Table(_) => Tree::Unsupported(TABLE.into()),
            Bound::Local(_) => Tree::Unsupported(FUNCTION.into()),
            Bound::Is(_, tag, set) => {
                let Tree::One(tag) = self.copy(tag, at) else { unreachable!("a single value") };
                Tree::One(is_one_of(&tag, *set, self.types))
            }
            Bound::Keyed(..) => Tree::Unsupported(KEYED.into()),
            Bound::List(length, item) => {
                self.shared.borrow_mut().insert(*length);
                Tree::List(*length, item.clone())
            }
            Bound::Item(list, column, place) => {
                let Ty::Column(item) = self.vars[*column].ty else { unreachable!("a column") };
                let span = Span::new(at.end, at.end);
                let kind = Kind::Item(*list, *column, Box::new((**place).clone()));
                Tree::One(Expr { kind, ty: item.ty(), span })
            }
            Bound::At(column, place) => {
                let Ty::Column(item) = self.vars[*column].ty else { unreachable!("a column") };
                let span = Span::new(at.end, at.end);
                Tree::One(Expr { kind: Kind::At(*column, *place), ty: item.ty(), span })
            }
            Bound::Value(e) => Tree::One((**e).clone()),
            Bound::Unsupported(why) => Tree::Unsupported(why.clone()),
        }
    }

    /// Takes the values out of `given` that a variable of this type has, in the
    /// order of [`Self::parameter`]. Fields are found by their names: the object
    /// may be known by another type here.
    fn fit(&mut self, ty: &Type, given: Tree, path: &str, span: Span, out: &mut Vec<Expr>) -> Res<()> {
        self.pass(ty, given, path, span, out)?;
        match self.given.drain(..).next() {
            Some((_, span, why)) => err(span, why),
            None => Ok(()),
        }
    }

    /// The same for an argument of a function, which may not read all of it.
    fn pass(&mut self, ty: &Type, given: Tree, path: &str, span: Span, out: &mut Vec<Expr>) -> Res<()> {
        let mut read = vec![];
        given.places(&mut read);
        let before = out.len();
        self.fit_fields(ty, given, path, span, out)?;
        // Each item that is read has to exist, also if no field of it is left.
        let mut kept = vec![];
        out[before..].iter().filter(|_| !read.is_empty()).for_each(|e| places(e, &mut kept));
        match read.iter().all(|r| kept.contains(r)) {
            true => Ok(()),
            false => err(span, "none of the fields of this item is used there; put it into a `const` first"),
        }
    }

    fn fit_fields(&mut self, ty: &Type, given: Tree, path: &str, span: Span, out: &mut Vec<Expr>) -> Res<()> {
        match (ty, given) {
            // TypeScript takes an object with any `x` for one that has no `x` in its type.
            (Type::Maybe(Absent::Undefined | Absent::Null, ty), Tree::Maybe(Absent::Hidden, ..)) => {
                let why = format!("`{path}` can be there where the type of this object does not mention it, as only some of the types in its union have it; write out a new object");
                self.given.push((out.len(), span, why));
                absent(ty, span, out);
                Ok(())
            }
            (Type::Maybe(a, _), Tree::Maybe(b, ..) | Tree::Absent(b, _)) if *a != b && !(*a == Absent::Hidden && b == Absent::Undefined) => {
                err(span, format!("`{path}` can be `{}` here, but not `{}`", a.text(), b.text()))
            }
            (Type::Maybe(_, ty), Tree::Maybe(_, there, value)) => {
                out.push(there);
                self.fit_fields(ty, *value, path, span, out)
            }
            (Type::Maybe(_, ty), Tree::Absent(..)) => {
                absent(ty, span, out);
                Ok(())
            }
            (Type::Only(..) | Type::Flag(_) | Type::Digits(..), _) => unreachable!("seen with the object"),
            // The type does not say what is in there, or says something else.
            (Type::Maybe(_, ty), Tree::Unsupported(why)) => {
                self.given.push((out.len(), span, format!("`{path}`: {why}")));
                absent(ty, span, out);
                Ok(())
            }
            (Type::Maybe(_, ty), given) => {
                let end = Span::new(span.end, span.end);
                out.push(Expr { kind: Kind::Bool(true), ty: Ty::Bool, span: end });
                self.fit_fields(ty, given, path, span, out)
            }
            (Type::Plain(_) | Type::Object(_), Tree::Maybe(_, there, value)) => {
                let before = out.len();
                self.fit_fields(ty, tree_needs(&there, *value, span), path, span, out)?;
                // That it is there would be forgotten together with the values.
                match out.len() > before {
                    true => Ok(()),
                    false => err(span, format!("none of the fields of `{path}` is used there")),
                }
            }
            (Type::Plain(_) | Type::Object(_) | Type::List(_), Tree::Absent(a, at)) => {
                err(at, format!("`{path}` cannot be `{}` here", a.text()))
            }
            // A value that was written here would be computed, but never checked.
            (Type::Unsupported(why), given) if given.is_written() => err(span, format!("`{path}`: {why}")),
            (Type::Unsupported(_), _) => Ok(()),
            (Type::Plain(ty), Tree::One(e)) if e.ty.fits(*ty) => {
                out.push(e);
                Ok(())
            }
            (Type::Plain(ty), Tree::One(e)) if e.span.start < e.span.end => self.want(&e, *ty),
            (Type::Object(fields), Tree::Fields(mut given, written, exact)) => {
                let union = given.iter().any(|g| matches!(g.1, Tree::Maybe(Absent::Hidden, ..)));
                let tag = fields.iter().find_map(|(_, ty)| if let Type::Only(tag, _) = ty { Some(&tag.field) } else { None });
                let tag = tag.and_then(|tag| given.iter().find(|g| g.0 == *tag)).and_then(|g| if let Tree::One(e) = &g.1 { Some(e.clone()) } else { None });
                for (f, t) in fields {
                    let path = match (path.is_empty(), f.starts_with(|c: char| c.is_ascii_digit())) {
                        (_, true) => format!("{path}[{f}]"),
                        (true, _) => f.clone(),
                        _ => format!("{path}.{f}"),
                    };
                    if let Type::Only(only, ty) = t {
                        let Some(tag) = &tag else { return err(span, format!("`{}` has to be known here", only.field)) };
                        let given = given.iter().position(|g| g.0 == *f).map(|i| given.swap_remove(i).1);
                        self.fit_only(only, ty, tag, given, &path, span, out)?;
                        continue;
                    }
                    // `if (s.kind === "a") return f(s);`: that it is one of these is proved.
                    if union
                        && let Type::Plain(ty @ Ty::Text(set)) = t
                        && let Some(i) = given.iter().position(|g| g.0 == *f)
                        && let Tree::One(e) = &given[i].1
                        && matches!(e.ty, Ty::Text(_))
                        && !e.ty.fits(*ty)
                    {
                        let is = is_one_of(e, *set, self.types);
                        let value = needs(is, e.clone(), Span::new(span.end, span.end));
                        given.swap_remove(i);
                        out.push(Expr { ty: *ty, ..value });
                        continue;
                    }
                    match (given.iter().position(|g| g.0 == *f), t) {
                        (Some(i), _) => self.fit_fields(t, given.swap_remove(i).1, &path, span, out)?,
                        (None, Type::Unsupported(_)) => {}
                        (None, Type::Maybe(Absent::Undefined | Absent::Hidden, _)) if exact && self.constants.patched => {
                            return err(span, format!("`{path}` is not given, and {PATCHED}"));
                        }
                        (None, Type::Maybe(Absent::Undefined | Absent::Hidden, ty)) if exact => {
                            self.relies.set(true);
                            absent(ty, span, out);
                        }
                        // TypeScript allows this, although anything could be in there.
                        (None, Type::Maybe(_, ty)) => {
                            // Whoever reads anything in there also reads whether it is there.
                            self.given.push((out.len(), span, unknown(&path)));
                            absent(ty, span, out);
                        }
                        (None, _) => return err(span, format!("`{path}` does not exist here")),
                    }
                }
                match given.iter().find(|g| written.contains(&g.0)) {
                    Some((name, _)) => err(span, format!("the type has no field `{name}`")),
                    None => Ok(()),
                }
            }
            (Type::List(ty), Tree::List(length, item)) => {
                self.column(length, span, out);
                self.fit_items(ty, &item, path, span, out)
            }
            (_, Tree::Unsupported(why)) => err(span, format!("`{path}`: {why}")),
            _ => err(span, format!("`{path}` has another type here")),
        }
    }

    /// A field that only some types of a union have.
    #[allow(clippy::too_many_arguments)]
    fn fit_only(&mut self, only: &types::Tag, ty: &Type, tag: &Expr, given: Option<Tree>, path: &str, span: Span, out: &mut Vec<Expr>) -> Res<()> {
        let possible = match (&tag.kind, tag.ty) {
            (_, Ty::Text(set)) => set,
            (Kind::Bool(b), _) => if *b { 2 } else { 1 },
            _ => 3,
        };
        match given {
            None | Some(Tree::Absent(Absent::Undefined, _)) if possible & only.set == 0 => {
                anything(ty, Span::new(span.end, span.end), out);
                Ok(())
            }
            None | Some(Tree::Absent(..)) => err(span, format!("`{path}` is missing here, which the type only allows for another `{}`", only.field)),
            Some(Tree::Maybe(_, there, value)) => {
                let needed = is_one_of(tag, only.set, self.types);
                let bare = |e: &Expr| format!("{:?}", found::placed(e, Span::default()));
                let value = match bare(&needed) == bare(&there) {
                    true => *value,
                    false => {
                        let end = Span::new(span.end, span.end);
                        let boolean = |kind| Expr { kind, ty: Ty::Bool, span: end };
                        let there = boolean(Kind::Or(Box::new(boolean(Kind::Not(Box::new(needed)))), Box::new(there)));
                        tree_needs(&there, *value, span)
                    }
                };
                self.fit_fields(ty, value, path, span, out)
            }
            Some(given) => self.fit_fields(ty, given, path, span, out),
        }
    }

    fn column(&self, v: VarId, span: Span, out: &mut Vec<Expr>) {
        out.push(Expr { kind: Kind::Var(v), ty: self.vars[v].ty, span: Span::new(span.end, span.end) });
    }

    /// Columns that nobody may read, for a value that may be missing.
    fn unknown_items(&mut self, ty: &Type, why: String, span: Span, out: &mut Vec<Expr>) {
        self.given.push((out.len(), span, why));
        let mut all = vec![];
        absent(ty, span, &mut all);
        for ty in all.into_iter().map(|e| e.ty) {
            let v = self.variable(" unknown".into(), column(ty), false);
            self.column(v, span, out);
        }
    }

    /// Passes the columns of a list, in the order of [`Self::parameter`].
    fn fit_items(&mut self, ty: &Type, given: &Bound, path: &str, span: Span, out: &mut Vec<Expr>) -> Res<()> {
        match (ty, given) {
            (Type::Unsupported(_), _) => Ok(()),
            (Type::Plain(ty), Bound::Var(v)) if self.vars[*v].ty.fits(column(*ty)) => {
                self.column(*v, span, out);
                Ok(())
            }
            (Type::Object(fields), Bound::Object(given)) => {
                for (f, t) in fields {
                    match (given.iter().find(|g| g.0 == *f), t) {
                        (Some((_, Bound::Maybe(_, there, value))), Type::Only(tag, ty)) => match &**there {
                            Bound::Is(field, _, set) if *field == tag.field && *set == tag.set => self.fit_items(ty, value, path, span, out)?,
                            _ => return err(span, format!("the items of `{path}` have another type here")),
                        },
                        (Some(g), Type::Only(_, ty)) => self.fit_items(ty, &g.1, path, span, out)?,
                        (Some(g), _) => self.fit_items(t, &g.1, path, span, out)?,
                        (None, Type::Unsupported(_)) => {}
                        (None, Type::Maybe(_, ty)) => self.unknown_items(ty, unknown(&format!("{path}[].{f}")), span, out),
                        (None, _) => return err(span, format!("the items of `{path}` have no `{f}` here")),
                    }
                }
                Ok(())
            }
            (Type::Maybe(a, ty), Bound::Maybe(b, there, value)) if a == b => {
                self.fit_items(&Type::Plain(Ty::Bool), there, path, span, out)?;
                self.fit_items(ty, value, path, span, out)
            }
            (Type::Maybe(_, ty), Bound::Maybe(Absent::Hidden, ..)) => {
                self.unknown_items(ty, format!("the items of `{path}` can have fields that their type only mentions for others"), span, out);
                Ok(())
            }
            (Type::Maybe(_, ty), Bound::Unsupported(why)) => {
                self.unknown_items(ty, format!("the items of `{path}`: {why}"), span, out);
                Ok(())
            }
            (_, Bound::Unsupported(why)) => err(span, format!("the items of `{path}`: {why}")),
            _ => err(span, format!("the items of `{path}` have another type here")),
        }
    }

    /// The function that is called, if its result is an object.
    fn gives_object(&self, c: &js::CallExpression) -> Option<usize> {
        let name = callee(c)?;
        let local = self.scopes.iter().any(|s| s.contains_key(name));
        self.index.get(name).copied().filter(|&i| !local && matches!(self.sigs[i].ret, Type::Object(_) | Type::Maybe(..) | Type::List(_)))
    }

    /// What a call gives, if that is an object or may be missing. Every part of it
    /// is the same call.
    fn given(&mut self, c: &js::CallExpression) -> Res<Option<Bound>> {
        let Some(i) = self.gives_object(c) else { return Ok(None) };
        // That needs a name, which the caller asks for.
        if has_list(&self.sigs[i].ret) {
            return Ok(None);
        }
        let (_, args) = self.arguments(c)?;
        let mut size = 0;
        args.iter().for_each(|a| a.walk(&mut |_| size += 1));
        if size > MOST_COPIED {
            return err(c.span, NAME_IT);
        }
        let end = Span::new(c.span.end, c.span.end);
        let part = |n: usize, ty: Ty| Bound::Value(Rc::new(Expr { kind: Kind::Call(i, args.clone(), n), ty, span: end }));
        fn build(ty: &Type, next: &mut usize, part: &dyn Fn(usize, Ty) -> Bound) -> Bound {
            let mut one = |ty| {
                *next += 1;
                part(*next - 1, ty)
            };
            match ty {
                Type::Plain(ty) => one(*ty),
                Type::Object(all) => only(all, all.iter().map(|(n, t)| (n.clone(), build(t, next, part))).collect()),
                Type::Only(_, ty) => build(ty, next, part),
                Type::Flag(_) | Type::Digits(..) => unreachable!("never in a type that is resolved"),
                Type::Maybe(a, ty) => {
                    let there = Box::new(one(Ty::Bool));
                    Bound::Maybe(*a, there, Box::new(build(ty, next, part)))
                }
                Type::List(_) | Type::Keyed(..) | Type::Unsupported(_) => unreachable!("refused as a result"),
            }
        }
        let sigs = self.sigs;
        Ok(Some(build(&sigs[i].ret, &mut 0, &part)))
    }

    /// The same for a function in this one.
    fn given_here(&mut self, c: &js::CallExpression) -> Res<Option<Bound>> {
        match self.local_callee(c)? {
            Some(f) if !matches!(f.value, Tree::One(_)) => {
                let value = self.call_local(&f, c, true)?;
                bound_of(value, c.span).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// `f(x).a.b`: the call, and the path of the field.
    fn field_of_call<'e, 'a>(&self, e: &'e js::Expression<'a>) -> Option<(&'e js::CallExpression<'a>, String)> {
        let js::Expression::StaticMemberExpression(m) = e.bare() else { return None };
        let name = m.property.name.as_str();
        match m.object.bare() {
            js::Expression::CallExpression(c) => self.gives_object(c).map(|_| (&**c, name.to_string())),
            inner => self.field_of_call(inner).map(|(c, path)| (c, format!("{path}.{name}"))),
        }
    }

    fn give_back(&mut self, e: &js::Expression, out: &mut Vec<Stmt>) -> Res<()> {
        let sigs = self.sigs;
        let ty = &sigs[self.own].ret;
        if let Type::Plain(ty) = ty {
            let e = self.typed(e, *ty)?;
            let span = e.span;
            out.push(Stmt::Return(vec![e], span));
            return Ok(());
        }
        if let js::Expression::ConditionalExpression(c) = e.bare() {
            let test = self.test(&c.test)?;
            let (mut a, mut b) = (vec![], vec![]);
            self.give_back(&c.consequent, &mut a)?;
            self.give_back(&c.alternate, &mut b)?;
            out.push(Stmt::If(test, a, Some(b), c.span));
            return Ok(());
        }
        self.expected = Some(ty.clone());
        let tree = self.tree(e, Some(out))?;
        self.expected = None;
        let mut values = vec![];
        self.fit(ty, tree, "", e.span(), &mut values)?;
        out.push(Stmt::Return(values, e.span()));
        Ok(())
    }

    /// Gives a name to an object. It cannot be assigned to.
    fn bind_object(&mut self, name: &str, ty: &Type, span: Span) -> Res<Vec<VarId>> {
        self.can_bind(name, span)?;
        let mut vars = vec![];
        let bound = self.parameter(name, ty, &mut vars);
        self.scopes.last_mut().expect("at least one scope").insert(name.to_string(), Some(bound));
        Ok(vars)
    }

    /// The names in `{ a, b: { c } }` and the fields they stand for.
    fn take_apart<'p, 's>(
        &self,
        p: &'p js::ObjectPattern<'s>,
        from: &Bound,
    ) -> Res<Vec<(&'p js::BindingIdentifier<'s>, Bound)>> {
        let mut out = vec![];
        if let Some(rest) = &p.rest {
            return err(rest.span, "`...` is not supported here");
        }
        for f in &p.properties {
            let Some(name) = f.key.static_name().filter(|_| !f.computed) else {
                return err(f.span, "computed names are not supported");
            };
            let bound = self.field(from, &name, f.span)?;
            match &f.value {
                js::BindingPattern::BindingIdentifier(id) => out.push((&**id, bound)),
                js::BindingPattern::ObjectPattern(p) if matches!(bound, Bound::Maybe(..)) => {
                    return err(p.span, "this may be missing, so it cannot be taken apart here; check it first");
                }
                js::BindingPattern::ObjectPattern(p) => out.extend(self.take_apart(p, &bound)?),
                js::BindingPattern::ArrayPattern(p) => out.extend(self.tuple_items(p, &bound)?),
                js::BindingPattern::AssignmentPattern(d) => {
                    let js::BindingPattern::BindingIdentifier(id) = &d.left else {
                        return err(f.span, "only a plain name can have a default value here");
                    };
                    out.push((&**id, self.or_default(bound, &d.right)?));
                }
            }
        }
        Ok(out)
    }

    /// The names in `[a, , b]` and the items of a tuple they stand for.
    fn tuple_items<'p, 's>(&self, p: &'p js::ArrayPattern<'s>, from: &Bound) -> Res<Vec<(&'p js::BindingIdentifier<'s>, Bound)>> {
        match from {
            Bound::Object(all) if types::is_tuple(all) => {}
            _ => return err(p.span, "only a tuple, such as `[int, string]`, can be taken apart like this here"),
        }
        // Anybody could change how that is done.
        self.unpatched(p.span)?;
        if let Some(rest) = &p.rest {
            return err(rest.span, "`...` is not supported here");
        }
        let mut out = vec![];
        for (i, e) in p.elements.iter().enumerate() {
            let Some(e) = e else { continue };
            let bound = self.field(from, &i.to_string(), e.span())?;
            match e {
                js::BindingPattern::BindingIdentifier(id) => out.push((&**id, bound)),
                js::BindingPattern::ObjectPattern(p) => out.extend(self.take_apart(p, &bound)?),
                js::BindingPattern::ArrayPattern(p) => out.extend(self.tuple_items(p, &bound)?),
                _ => return err(e.span(), "a default value is not supported here"),
            }
        }
        Ok(out)
    }

    /// `const [a, b] = xs`, which is the same as `const a = xs[0], b = xs[1]`.
    fn items(&mut self, p: &js::ArrayPattern, init: &js::Expression, mutable: bool, out: &mut Vec<Stmt>) -> Res<()> {
        self.unpatched(p.span)?;
        if let Some(rest) = &p.rest {
            return err(rest.span, "`...` is not supported here; use `slice`");
        }
        let Some(Bound::List(list, item)) = self.place(init)? else {
            return err(init.span(), "only a list that has a name can be taken apart like this");
        };
        for (i, e) in p.elements.iter().enumerate() {
            let Some(e) = e else { continue };
            let js::BindingPattern::BindingIdentifier(id) = e else {
                return err(e.span(), "only plain names are supported here");
            };
            let place = Expr { kind: Kind::Int(i as i64), ty: Ty::Int, span: id.span };
            let bound = picked(&item, list, &Rc::new(place));
            if !is_read(&bound) {
                return err(id.span, "none of the fields of these items can be used");
            }
            match self.copy(&bound, id.span) {
                Tree::One(e) => {
                    let v = self.bind(id.name.as_str(), e.ty, mutable, id.span)?;
                    out.push(Stmt::Set(v, e));
                }
                tree => {
                    let ty = tree.ty(&self.vars);
                    let mut values = vec![];
                    self.fit(&ty, tree, "", id.span, &mut values)?;
                    let vars = self.bind_object(id.name.as_str(), &ty, id.span)?;
                    out.extend(vars.into_iter().zip(values).map(|(v, e)| Stmt::Set(v, e)));
                }
            }
        }
        Ok(())
    }

    /// `{ size = 20 }`: the default is used if the field is `undefined`.
    fn or_default(&self, bound: Bound, default: &js::Expression) -> Res<Bound> {
        // Without the constants of the file, because the name may mean something else here.
        let Some(kind) = constant(default, &Constants::default(), self.types) else {
            return err(default.span(), "a default value here must be a whole number, a boolean or a text");
        };
        let default = Expr { ty: literal(&kind), kind, span: default.span() };
        match bound {
            Bound::Maybe(Absent::Undefined, there, value) if !matches!(*value, Bound::Object(_)) => {
                let (Tree::One(there), Tree::One(value)) = (self.copy(&there, default.span), self.copy(&value, default.span)) else {
                    unreachable!("single values")
                };
                let Some(ty) = value.ty.or(default.ty) else { return err(default.span, "the default value has another type") };
                let end = Span::new(default.span.end, default.span.end);
                let kind = Kind::Ite(Box::new(there), Box::new(value), Box::new(default));
                Ok(Bound::Value(Rc::new(Expr { kind, ty, span: end })))
            }
            Bound::Unsupported(why) => err(default.span, why),
            _ => err(default.span, "this is never `undefined`, so it needs no default value"),
        }
    }

    fn rename(&mut self, bound: &Bound, name: &str) {
        match bound {
            // Taken out twice: the first name is as good as the second.
            Bound::Var(v) if !self.vars[*v].name.starts_with(' ') => {}
            Bound::Var(v) => self.vars[*v].name = name.to_string(),
            Bound::Object(fields) => {
                for (f, b) in fields {
                    self.rename(b, &format!("{name}.{f}"));
                }
            }
            Bound::List(length, item) => {
                self.rename(&Bound::Var(*length), &format!("{name}.length"));
                self.rename(item, &format!("{name}[]"));
            }
            Bound::Keyed(_, list) => {
                self.rename(list, name);
                let Bound::List(length, _) = **list else { unreachable!("made as a list") };
                self.vars[length].name = format!("{name}.size");
            }
            Bound::Maybe(_, there, value) if matches!(**there, Bound::Is(..)) => self.rename(value, name),
            Bound::Maybe(a, there, value) => {
                if let Bound::Var(there) = **there
                    && self.vars[there].name.starts_with("( ")
                {
                    self.vars[there].name = format!("({name} !== {})", a.text());
                    self.rename(value, &format!("{name}!"));
                }
            }
            Bound::Table(_) | Bound::Local(_) | Bound::At(..) | Bound::Item(..) | Bound::Value(_) | Bound::Is(..) | Bound::Unsupported(_) => {}
        }
    }

    /// An object that has to be there, if it is one that may be missing.
    fn present(&self, b: Bound, span: Span) -> Bound {
        let Bound::Maybe(a, there, value) = b else { return b };
        if !matches!(*value, Bound::Object(_)) {
            return Bound::Maybe(a, there, value);
        }
        let Tree::One(there) = self.copy(&there, span) else { unreachable!("a single value") };
        self.inside(&there, &value, span)
    }

    fn inside(&self, there: &Expr, b: &Bound, span: Span) -> Bound {
        let one = |b: &Bound| self.inside(there, b, span);
        match b {
            Bound::Object(all) => Bound::Object(all.iter().map(|(n, b)| (n.clone(), one(b))).collect()),
            Bound::Maybe(a, there, value) => Bound::Maybe(*a, Box::new(one(there)), Box::new(one(value))),
            Bound::Unsupported(_) => b.clone(),
            b => match self.copy(b, span) {
                Tree::One(e) => Bound::Value(Rc::new(needs(there.clone(), e, span))),
                _ => unreachable!("refused with the type"),
            },
        }
    }

    /// How long a text is.
    fn length(&self, text: Expr, span: Span) -> Res<Expr> {
        // Others are never empty.
        if self.types.text("").is_none() {
            return err(span, types::TOO_MANY_TEXTS);
        }
        // Zero-width span: there is no number here to edit.
        let end = Span::new(span.end, span.end);
        let kind = match &text.kind {
            Kind::Text(_, s) if !s.is_empty() => Kind::Int(length_of(s)),
            _ => Kind::Length(Box::new(text)),
        };
        Ok(Expr { kind, ty: Ty::Int, span: end })
    }

    fn field(&self, of: &Bound, name: &str, span: Span) -> Res<Bound> {
        match of {
            Bound::Object(fields) => match fields.iter().find(|f| f.0 == name) {
                Some((_, b)) => Ok(b.clone()),
                None if types::is_tuple(fields) && name == "length" => {
                    let end = Span::new(span.end, span.end);
                    let length = Expr { ty: Ty::Int, kind: Kind::Int(fields.len() as i64), span: end };
                    // The tuple itself has to be there, which reading an item asks for.
                    let mut computed = vec![];
                    self.copy(of, span).failing(&mut computed);
                    Ok(Bound::Value(Rc::new(match also(None, &mut computed.drain(..).take(1).collect(), &[], end) {
                        Some(done) => needs(done, length, end),
                        None => length,
                    })))
                }
                None => err(span, format!("the type of this object has no field `{name}`")),
            },
            Bound::Table(_) => err(span, TABLE),
            Bound::Local(_) => err(span, FUNCTION),
            Bound::Keyed(None, _) => err(span, SET_OF),
            Bound::Keyed(_, list) if name == "size" => {
                self.unpatched_sets(span)?;
                let Bound::List(length, _) = **list else { unreachable!("made as a list") };
                Ok(Bound::Var(length))
            }
            Bound::Keyed(..) => err(span, KEYED),
            Bound::List(length, _) if name == "length" => Ok(Bound::Var(*length)),
            Bound::List(..) => err(span, LIST),
            Bound::Maybe(..) if matches!(self.present(of.clone(), span), Bound::Object(_)) => {
                self.field(&self.present(of.clone(), span), name, span)
            }
            Bound::Var(_) | Bound::At(..) | Bound::Item(..) | Bound::Value(_) | Bound::Is(..) | Bound::Maybe(..) => {
                let e = match self.copy(of, span) {
                    Tree::One(e) => e,
                    Tree::Maybe(_, there, value) => match *value {
                        Tree::One(e) => needs(there, e, span),
                        _ => return err(span, "only objects have fields"),
                    },
                    _ => return err(span, "only objects have fields"),
                };
                match e.ty {
                    Ty::Text(_) if name == "length" => Ok(Bound::Value(Rc::new(self.length(e, span)?))),
                    Ty::Text(_) => err(span, "of a text, only `length` is supported here"),
                    _ => err(span, "only objects have fields"),
                }
            }
            Bound::Unsupported(why) => err(span, why.clone()),
        }
    }

    /// What `e` stands for, if it is a name or a field such as `a.b.c`.
    fn place(&mut self, e: &js::Expression) -> Res<Option<Bound>> {
        let e = of_place(e).unwrap_or(e);
        if let Some(m) = e.bare().as_member_expression()
            && let Some(all) = self.looked_up(m)?
        {
            return Ok(Some(all));
        }
        match e.bare() {
            js::Expression::ComputedMemberExpression(m) if !m.optional => match self.place(&m.object)? {
                Some(Bound::List(list, item)) => {
                    let i = self.typed(&m.expression, Ty::Int)?;
                    let mut of_item = false;
                    i.walk(&mut |e| of_item |= matches!(e.kind, Kind::At(..)));
                    if self.for_item && of_item {
                        return err(m.expression.span(), "a place that depends on the item is not supported in a condition about all items");
                    }
                    let item = picked(&item, list, &Rc::new(i));
                    // The place is computed with the first field that is read.
                    if !is_read(&item) {
                        return err(m.span, "none of the fields of these items can be used");
                    }
                    Ok(Some(item))
                }
                Some(of) => {
                    let of = self.present(of, m.object.span());
                    match (&of, m.expression.bare()) {
                        (Bound::Object(all), js::Expression::NumericLiteral(n)) if types::is_tuple(all) => {
                            self.field(&of, &n.value.to_string(), m.span).map(Some)
                        }
                        (Bound::Object(all), i) if types::is_tuple(all) => err(i.span(), "the place in a tuple has to be written as a number"),
                        // Plain values are for [`Self::entry`].
                        (Bound::Object(all), js::Expression::StringLiteral(s)) => match all.iter().find(|f| *f.0 == *s.value) {
                            Some((_, Bound::Object(_) | Bound::Maybe(..))) => self.field(&of, &s.value, m.span).map(Some),
                            _ => Ok(None),
                        },
                        (Bound::Object(_), _) => self.chosen(e, m),
                        _ => Ok(None),
                    }
                }
                None if self.table(&m.object)?.is_some() => self.chosen(e, m),
                None => Ok(None),
            },
            js::Expression::Identifier(id) => self.lookup(id.name.as_str(), id.span),
            js::Expression::CallExpression(c) if self.unnamed.contains_key(&c.span) => Ok(self.unnamed.get(&c.span).cloned()),
            js::Expression::ArrayExpression(a) if self.unnamed.contains_key(&a.span) => Ok(self.unnamed.get(&a.span).cloned()),
            js::Expression::CallExpression(c) if splits(c).is_some() => Ok(None),
            js::Expression::CallExpression(c) if reorders(c).is_some() => match self.unnamed.get(&c.span) {
                Some(b) => Ok(Some(b.clone())),
                None if reorders(c).is_some_and(|(list, changes)| changes && makes_list(list).is_none()) => err(c.span, CHANGES),
                None => err(c.span, NAME_LIST),
            },
            js::Expression::CallExpression(c) => match self.find(c, None)? {
                Some(b) => Ok(Some(b)),
                None => match self.given_here(c)? {
                    Some(b) => Ok(Some(b)),
                    None => self.given(c),
                },
            },
            js::Expression::TSNonNullExpression(n) => match self.place(&n.expression)? {
                Some(b @ Bound::Maybe(..)) => {
                    let of_object = matches!(&b, Bound::Maybe(_, _, value) if matches!(**value, Bound::Object(_)));
                    if !of_object {
                        return Ok(None);
                    }
                    // That it is there would be forgotten without any value in it.
                    match self.present(b, n.span) {
                        b if is_computed(&b) => Ok(Some(b)),
                        _ => err(n.span, "none of the fields of this object can be used"),
                    }
                }
                _ => Ok(None),
            },
            js::Expression::ChainExpression(c) => {
                let Some(m) = c.expression.as_member_expression() else { return Ok(None) };
                let Some((there, bound)) = self.chain(m)? else { return Ok(None) };
                let Some(there) = there else {
                    return err(c.span, "this is never missing here; use `.` instead of `?.`");
                };
                // What `?.` finds is `undefined` if the object is missing, also if that is `null`.
                let value = |e| Box::new(Bound::Value(Rc::new(e)));
                Ok(Some(match bound {
                    Bound::Maybe(Absent::Null, ..) => return err(c.span, types::BOTH),
                    Bound::Maybe(a, inner, bound) => {
                        let Tree::One(inner) = self.copy(&inner, c.span) else { unreachable!("a single value") };
                        Bound::Maybe(a, value(both(there, inner)), bound)
                    }
                    Bound::Unsupported(why) => return err(c.span, why),
                    Bound::List(..) | Bound::Table(_) => return err(c.span, LIST),
                    bound => Bound::Maybe(Absent::Undefined, value(there), Box::new(bound)),
                }))
            }
            // Those in a chain never get here.
            js::Expression::StaticMemberExpression(m) if m.optional => err(m.span, "`!` is not supported after `?.`"),
            js::Expression::StaticMemberExpression(m) => match self.place(&m.object)? {
                Some(of) => match self.field(&of, m.property.name.as_str(), m.span)? {
                    // The place would be forgotten together with the value.
                    Bound::Unsupported(why) if is_computed(&of) => err(m.span, why),
                    b if is_computed(&of) && !is_computed(&b) => {
                        err(m.span, "none of the fields of this item can be used")
                    }
                    b => Ok(Some(b)),
                },
                None => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// `o[key]` where that is an object or may be missing. [`Self::entry`] is for
    /// plain values.
    fn chosen(&mut self, e: &js::Expression, m: &js::ComputedMemberExpression) -> Res<Option<Bound>> {
        if m.expression.is_literal() {
            return Ok(None);
        }
        let (Some(key), rows) = self.rows(e)? else { return Ok(None) };
        let end = Span::new(m.span.end, m.span.end);
        let mut names: Vec<(String, Node)> = vec![];
        for (_, row) in &rows {
            if let Row::Node(Node::Object(all)) = row {
                for (name, node) in all.iter() {
                    if !names.iter().any(|n| n.0 == *name) {
                        names.push((name.clone(), node.clone()));
                    }
                }
            }
        }
        // Everything about a constant object is known, also what it does not have.
        let lacks = |all: &[(String, Node)], name: &str| !all.iter().any(|e| e.0 == name) && !table::OF_ALL.contains(&name);
        let rows: Vec<_> = rows.iter().map(|(text, row)| (text.clone(), match row {
            Row::Bound(b) => b.clone(),
            Row::Node(node) => match (bound(node, self.types, end), node) {
                (Bound::Object(mut fields), Node::Object(all)) => {
                    for (name, other) in names.iter().filter(|n| lacks(all, &n.0)) {
                        let no = Expr { kind: Kind::Bool(false), ty: Ty::Bool, span: end };
                        let value = known_texts(bound(other, self.types, end), end);
                        fields.push((name.clone(), Bound::Maybe(Absent::Undefined, Box::new(Bound::Value(Rc::new(no))), Box::new(value))));
                    }
                    Bound::Object(fields)
                }
                (b, _) => b,
            },
        })).collect();
        if !rows.iter().any(|r| matches!(r.1, Bound::Object(_) | Bound::Maybe(..))) {
            return Ok(None);
        }
        let all = self.pick(&key, rows, end)?;
        match all {
            Bound::Unsupported(why) => err(m.span, why),
            // The key would be forgotten together with the values.
            all if !is_computed(&all) => err(m.span, "none of the fields of these objects can be used"),
            Bound::Object(fields) => Ok(Some(Bound::Object(fields.into_iter().map(|(name, b)| (name, match b {
                Bound::Maybe(a, there, value) => Bound::Maybe(a, there, Box::new(known_texts(*value, end))),
                b => b,
            })).collect()))),
            all => Ok(Some(all)),
        }
    }

    /// `T[a][b]`, or `T[a]` where some of the keys lead to nothing, which is
    /// `undefined`.
    fn looked_up(&mut self, m: &js::MemberExpression) -> Res<Option<Bound>> {
        // Every object has these.
        const OF_ALL: &str = "`constructor`, `toString` and the like are there in every object, so they are not supported as keys that may be missing";
        let refused = match m {
            js::MemberExpression::ComputedMemberExpression(m) => m.optional || matches!(m.expression.bare(), js::Expression::NumericLiteral(_)),
            // `T[a].b`
            js::MemberExpression::StaticMemberExpression(m) => m.optional || !matches!(m.object.bare(), js::Expression::ComputedMemberExpression(_)),
            js::MemberExpression::PrivateFieldExpression(_) => true,
        };
        if refused || self.table(m.object())?.is_none() {
            return Ok(None);
        }
        let end = Span::new(m.span().end, m.span().end);
        let before = self.computed.len();
        let (first, rows) = self.rows(m.object())?;
        let rows: Option<Vec<_>> = rows.into_iter().map(|(text, row)| match row {
            Row::Node(Node::Object(all)) if !types::is_tuple(&all) => Some((text, all)),
            _ => None,
        }).collect();
        let nothing = |lower: &mut Self| {
            lower.computed.truncate(before);
            Ok(None)
        };
        let Some(rows) = rows else { return nothing(self) };
        let key = match m {
            js::MemberExpression::ComputedMemberExpression(m) => self.expr(&m.expression)?,
            m => {
                let name = m.static_property_name().unwrap_or_default();
                // As a key it would be new here.
                let Some(i) = self.types.text(name).filter(|_| first.is_some()) else { return nothing(self) };
                Expr { kind: Kind::Text(i, name.into()), ty: Ty::Text(1 << i), span: end }
            }
        };
        if key.ty == ANY_TEXT || !matches!(key.ty, Ty::Text(_)) {
            return nothing(self);
        }
        let texts: Vec<Rc<str>> = key.ty.members().into_iter().map(|i| self.types.known(i)).collect();
        let there = |all: &[(String, Node)], t: &str| all.iter().find(|e| e.0 == t).map(|e| e.1.clone());
        let full = rows.iter().all(|r| texts.iter().all(|t| there(&r.1, t).is_some()));
        let some = rows.iter().find_map(|r| texts.iter().find_map(|t| there(&r.1, t)));
        let Some(some) = some.filter(|_| first.is_some() || !full) else { return nothing(self) };
        if !full && texts.iter().any(|t| table::OF_ALL.contains(&&**t)) {
            return err(m.span(), OF_ALL);
        }
        let mut all = vec![];
        for (text, entries) in rows {
            let mut inside = vec![];
            for t in &texts {
                let found = there(&entries, t);
                let value = bound(found.as_ref().unwrap_or(&some), self.types, end);
                inside.push((t.clone(), if full {
                    value
                } else {
                    let is = Expr { kind: Kind::Bool(found.is_some()), ty: Ty::Bool, span: end };
                    Bound::Maybe(Absent::Undefined, Box::new(Bound::Value(Rc::new(is))), Box::new(value))
                }));
            }
            all.push((text, self.pick(&key, inside, end)?));
        }
        let all = match first {
            Some(first) => self.pick(&first, all, end)?,
            None => all.pop().expect("one row without a key").1,
        };
        match all {
            Bound::Unsupported(why) => err(m.span(), why),
            // The texts are known here, also for a variable that gets one of them.
            Bound::Maybe(a, there, value) => Ok(Some(Bound::Maybe(a, there, Box::new(known_texts(*value, end))))),
            all => Ok(Some(all)),
        }
    }

    /// The one of these that has the key.
    fn pick(&self, key: &Expr, rows: Vec<(Rc<str>, Bound)>, end: Span) -> Res<Bound> {
        const DIFFERENT: &str = "the entries that this can give have different types";
        let no = |why: &str| Ok(Bound::Unsupported(why.into()));
        if let Some(Bound::Unsupported(why)) = rows.iter().map(|r| &r.1).find(|b| matches!(b, Bound::Unsupported(_))) {
            return no(why);
        }
        if rows.iter().any(|r| matches!(r.1, Bound::List(..) | Bound::Table(_) | Bound::Local(_))) {
            return no("a list cannot be looked up with a key yet");
        }
        if let Some(absent) = rows.iter().find_map(|r| if let Bound::Maybe(a, ..) = r.1 { Some(a) } else { None }) {
            let (mut there, mut values) = (vec![], vec![]);
            for (text, b) in rows {
                match b {
                    Bound::Maybe(a, ..) if a != absent => return no(types::BOTH),
                    Bound::Maybe(_, x, value) => {
                        there.push((text.clone(), *x));
                        values.push((text, *value));
                    }
                    b => {
                        let yes = Expr { kind: Kind::Bool(true), ty: Ty::Bool, span: end };
                        there.push((text.clone(), Bound::Value(Rc::new(yes))));
                        values.push((text, b));
                    }
                }
            }
            return Ok(match self.pick(key, values, end)? {
                b @ Bound::Unsupported(_) => b,
                value => Bound::Maybe(absent, Box::new(self.pick(key, there, end)?), Box::new(value)),
            });
        }
        if rows.iter().any(|r| matches!(r.1, Bound::Object(_))) {
            let mut objects = vec![];
            for (text, b) in rows {
                let Bound::Object(fields) = b else { return no(DIFFERENT) };
                objects.push((text, fields));
            }
            let mut names: Vec<String> = vec![];
            for (name, _) in objects.iter().flat_map(|o| &o.1) {
                if !names.contains(name) {
                    names.push(name.clone());
                }
            }
            let mut out = vec![];
            for name in names {
                let of = |(text, fields): &(Rc<str>, Vec<(String, Bound)>)| Some((text.clone(), fields.iter().find(|f| f.0 == name)?.1.clone()));
                let value = match objects.iter().map(of).collect::<Option<Vec<_>>>() {
                    Some(rows) => self.pick(key, rows, end)?,
                    None => Bound::Unsupported(format!("not all of these objects have `{name}`")),
                };
                out.push((name, value));
            }
            return Ok(Bound::Object(out));
        }
        let mut all = vec![];
        for (text, b) in rows {
            let Tree::One(value) = self.copy(&b, end) else { unreachable!("a single value") };
            let kind = self.key_literal(key, text, end)?;
            all.push((Expr { ty: literal(&kind), kind, span: end }, Expr { span: end, ..value }));
        }
        let Some(first) = all.first().map(|r| r.1.ty) else { return no("there is no such entry") };
        let Some(ty) = all.iter().try_fold(first, |ty, r| ty.or(r.1.ty)) else { return no(DIFFERENT) };
        let last = Box::new(all.pop().expect("not empty").1);
        Ok(Bound::Value(Rc::new(Expr { kind: Kind::Pick(Box::new(key.clone()), all, last), ty, span: end })))
    }

    /// `a?.b.c`: whether everything before a `?.` is there, and what the rest is.
    fn chain(&mut self, m: &js::MemberExpression) -> Res<Option<(Option<Expr>, Bound)>> {
        let js::MemberExpression::StaticMemberExpression(m) = m else { return Ok(None) };
        let before = match m.object.as_member_expression() {
            Some(inner) if !matches!(m.object, js::Expression::ParenthesizedExpression(_)) => match self.chain(inner)? {
                Some(b) => Some(b),
                None => self.place(&m.object)?.map(|b| (None, b)),
            },
            _ => self.place(&m.object)?.map(|b| (None, b)),
        };
        let Some((there, of)) = before else { return Ok(None) };
        let (there, of) = match of {
            // It may be there although the type only mentions it for others.
            of if m.optional && of_union(&of) => return err(m.span, "only some of the types in this union have this; check which one it is, and use `.`"),
            Bound::Maybe(_, flag, value) if m.optional => {
                let Tree::One(flag) = self.copy(&flag, m.span) else { unreachable!("a single value") };
                let flag = match there {
                    Some(there) => both(there, flag),
                    None => flag,
                };
                (Some(flag), *value)
            }
            _ if m.optional => return err(m.span, "this is never missing here; use `.` instead of `?.`"),
            of => (there, of),
        };
        let bound = self.field(&of, m.property.name.as_str(), m.span)?;
        Ok(Some((there, bound)))
    }

    /// What `e` is, if that may be missing.
    fn optional(&mut self, e: &js::Expression) -> Res<Option<Optional>> {
        let found = self.any_optional(e)?;
        if let Some(Optional::Maybe(_, there, value)) = &found {
            // Both parts have a copy of what they depend on.
            let mut size = 0;
            [Some(there), value.as_ref()].into_iter().flatten().for_each(|e| e.walk(&mut |_| size += 1));
            if size > MOST_COPIED {
                return err(e.span(), "this is too long; put a part of it into a `const` first");
            }
        }
        Ok(found)
    }

    fn any_optional(&mut self, e: &js::Expression) -> Res<Option<Optional>> {
        let e = e.bare();
        match e {
            js::Expression::NullLiteral(_) => return Ok(Some(Optional::Absent(Absent::Null))),
            js::Expression::Identifier(id) if id.name == "undefined" => {
                return Ok(Some(Optional::Absent(Absent::Undefined)));
            }
            js::Expression::ChainExpression(_) => {}
            js::Expression::CallExpression(c) => return self.optional_call(c),
            js::Expression::ConditionalExpression(c) => {
                let sides = (self.optional(&c.consequent)?, self.optional(&c.alternate)?);
                let end = Span::new(c.span.end, c.span.end);
                let known = |b| Expr { kind: Kind::Bool(b), ty: Ty::Bool, span: end };
                // It is there once it is computed, which is easy to forget if only that is asked.
                let computed = |e: &Expr| match is_known(e) {
                    true => known(true),
                    false => Expr { kind: Kind::Cmp(Cmp::Eq, Box::new(e.clone()), Box::new(e.clone())), ty: Ty::Bool, span: end },
                };
                let side = |lower: &mut Self, o: Option<Optional>, e: &js::Expression| {
                    Ok(match o {
                        Some(Optional::Maybe(a, there, Some(value))) => Some((Some(a), there, Some(value))),
                        Some(Optional::Maybe(_, _, None)) => None,
                        Some(Optional::Absent(a)) => Some((Some(a), known(false), None)),
                        None => {
                            let e = lower.expr(e)?;
                            Some((None, computed(&e), Some(e)))
                        }
                    })
                };
                // Without anything that may be missing, it is like any other value.
                if sides.0.is_none() && sides.1.is_none() {
                    return Ok(None);
                }
                let (x, y) = (side(self, sides.0, &c.consequent)?, side(self, sides.1, &c.alternate)?);
                let (Some((a, x, v)), Some((b, y, w))) = (x, y) else { return Ok(None) };
                let absent = match (a, b) {
                    (Some(a), Some(b)) if a != b => return err(e.span(), types::BOTH),
                    (a, b) => a.or(b).expect("one of them may be missing"),
                };
                let Some(ty) = v.as_ref().or(w.as_ref()).map(|e| e.ty) else { return Ok(None) };
                let other = || {
                    let mut out = vec![];
                    anything(&Type::Plain(ty), end, &mut out);
                    out.pop().expect("one value")
                };
                let (v, w) = (v.unwrap_or_else(other), w.unwrap_or_else(other));
                let Some(ty) = v.ty.or(w.ty) else { return self.want(&w, v.ty).map(|()| None) };
                let test = Box::new(self.test(&c.test)?);
                let choose = |a, b, ty| Expr { kind: Kind::Ite(test.clone(), Box::new(a), Box::new(b)), ty, span: end };
                return Ok(Some(Optional::Maybe(absent, choose(x, y, Ty::Bool), Some(choose(v, w, ty)))));
            }
            // `a ?? b` is missing if both are.
            js::Expression::LogicalExpression(l) if l.operator == LogicalOperator::Coalesce => {
                let Some(Optional::Maybe(_, x, Some(v))) = self.optional(&l.left)? else { return Ok(None) };
                let Some(Optional::Maybe(a, y, Some(w))) = self.optional(&l.right)? else { return Ok(None) };
                let Some(ty) = v.ty.or(w.ty) else { return Ok(None) };
                let end = Span::new(l.span.end, l.span.end);
                let there = Expr { kind: Kind::Or(Box::new(x.clone()), Box::new(y)), ty: Ty::Bool, span: end };
                let value = Expr { kind: Kind::Ite(Box::new(x), Box::new(v), Box::new(w)), ty, span: end };
                return Ok(Some(Optional::Maybe(a, there, Some(value))));
            }
            js::Expression::Identifier(_) | js::Expression::StaticMemberExpression(_) if self.table(e)?.is_none() => {}
            js::Expression::ComputedMemberExpression(_) => {}
            // `TABLE[key].name`
            js::Expression::StaticMemberExpression(_) => {
                let b = self.looked_up(e.as_member_expression().expect("just seen"))?;
                return Ok(self.optional_bound(b, e.span()));
            }
            _ => return Ok(None),
        }
        let b = self.place(e)?;
        Ok(self.optional_bound(b, e.span()))
    }

    fn optional_call(&mut self, c: &js::CallExpression) -> Res<Option<Optional>> {
        let b = match self.find(c, None)? {
            Some(b) => Some(b),
            None => match self.given_here(c)? {
                Some(b) => Some(b),
                None => self.given(c)?,
            },
        };
        Ok(self.optional_bound(b, c.span))
    }

    fn optional_bound(&self, b: Option<Bound>, span: Span) -> Option<Optional> {
        // A field that only some types of a union have is no optional one: where it is
        // read, it has to be there.
        let b = b.filter(|b| matches!(b, Bound::Maybe(..)) && !of_union(b))?;
        match self.copy(&b, span) {
            Tree::Maybe(a, there, value) => Some(match *value {
                Tree::One(value) => Optional::Maybe(a, there, Some(value)),
                _ => Optional::Maybe(a, there, None),
            }),
            _ => unreachable!("just seen"),
        }
    }

    /// `a === b` or `a !== b`, if one of them may be missing.
    fn presence(&mut self, b: &js::BinaryExpression, loose: bool, equal: bool) -> Res<Option<Expr>> {
        let (l, r) = (self.optional(&b.left)?, self.optional(&b.right)?);
        let end = Span::new(b.span.end, b.span.end);
        let boolean = |kind| Expr { kind, ty: Ty::Bool, span: end };
        let same = |a, b| boolean(Kind::Cmp(Cmp::Eq, Box::new(a), Box::new(b)));
        let not = |e| boolean(Kind::Not(Box::new(e)));
        let is = match (l, r) {
            (None, None) => return Ok(None),
            (Some(Optional::Maybe(x, there, _)), Some(Optional::Absent(y)))
            | (Some(Optional::Absent(y)), Some(Optional::Maybe(x, there, _))) => {
                if x != y && !loose {
                    return err(end, format!("this can be `{}`, but never `{}`", x.text(), y.text()));
                }
                // No detour for what is written most.
                let e = if equal { not(there) } else { there };
                return Ok(Some(Expr { span: b.span, ..e }));
            }
            _ if loose => return Ok(None),
            (Some(Optional::Absent(_)), _) | (_, Some(Optional::Absent(_))) => {
                // The type of the other side may have a better reason.
                for e in [&b.left, &b.right] {
                    if self.optional(e)?.is_none() {
                        self.expr(e)?;
                    }
                }
                return err(b.span, "this is never missing here");
            }
            (Some(Optional::Maybe(_, _, None)), _) | (_, Some(Optional::Maybe(_, _, None))) => {
                return err(b.span, "objects can only be compared with `undefined` or `null`");
            }
            (Some(Optional::Maybe(k, x, Some(v))), Some(Optional::Maybe(m, y, Some(w)))) => {
                self.comparable(&v, &w)?;
                // `null` and `undefined` differ, so both have to be there.
                if k != m {
                    let both = boolean(Kind::And(Box::new(x), Box::new(y)));
                    let is = boolean(Kind::And(Box::new(same(v, w)), Box::new(both)));
                    let kind = if equal { is.kind } else { Kind::Not(Box::new(is)) };
                    return Ok(Some(Expr { kind, ty: Ty::Bool, span: b.span }));
                }
                let value = Kind::Or(Box::new(not(x.clone())), Box::new(same(v, w)));
                boolean(Kind::And(Box::new(same(x, y)), Box::new(boolean(value))))
            }
            // The other side is always computed, so it cannot come after `&&`.
            (Some(Optional::Maybe(_, there, Some(v))), None) => {
                let r = self.expr(&b.right)?;
                self.comparable(&v, &r)?;
                boolean(Kind::And(Box::new(same(v, r)), Box::new(there)))
            }
            (None, Some(Optional::Maybe(_, there, Some(v)))) => {
                let l = self.expr(&b.left)?;
                self.comparable(&l, &v)?;
                boolean(Kind::And(Box::new(same(l, v)), Box::new(there)))
            }
        };
        let kind = if equal { is.kind } else { Kind::Not(Box::new(is)) };
        Ok(Some(Expr { kind, ty: Ty::Bool, span: b.span }))
    }

    fn lookup(&self, name: &str, span: Span) -> Res<Option<Bound>> {
        match self.scopes.iter().rev().find_map(|s| s.get(name)) {
            Some(None) => err(span, format!("`{name}` is used before its declaration")),
            Some(Some(b)) => Ok(Some(b.clone())),
            None => Ok(None),
        }
    }

    /// Opens a scope for these statements, knowing what they will declare.
    fn open<'s, 'a: 's>(&mut self, stmts: impl IntoIterator<Item = &'s js::Statement<'a>>) -> Res<()> {
        let mut functions = vec![];
        self.hoist(stmts.into_iter().filter_map(|s| match s {
            js::Statement::VariableDeclaration(v) => Some(&**v),
            js::Statement::FunctionDeclaration(f) => {
                functions.extend(&f.id);
                None
            }
            _ => None,
        }))?;
        for id in functions {
            let name = id.name.as_str();
            let scope = self.scopes.len() - 1;
            if self.scopes[scope].contains_key(name) || scope == 1 && self.scopes[0].contains_key(name) {
                return err(id.span, format!("`{name}` is already declared in this block"));
            }
            self.scopes[scope].insert(name.to_string(), None);
        }
        Ok(())
    }

    fn hoist<'s, 'a: 's>(
        &mut self,
        declarations: impl IntoIterator<Item = &'s js::VariableDeclaration<'a>>,
    ) -> Res<()> {
        let mut scope = Scope::new();
        for v in declarations {
            for d in &v.declarations {
                for id in d.id.get_binding_identifiers() {
                    let name = id.name.as_str();
                    // The body of a function shares its scope with the parameters.
                    if self.scopes.len() == 1 && self.scopes[0].contains_key(name) {
                        return err(id.span, format!("`{name}` is already declared in this block"));
                    }
                    scope.insert(name.to_string(), None);
                }
            }
        }
        self.scopes.push(scope);
        Ok(())
    }

    fn block(&mut self, s: &js::Statement) -> Res<Vec<Stmt>> {
        let mut out = vec![];
        match s {
            js::Statement::BlockStatement(b) => {
                self.open(&b.body)?;
                for s in &b.body {
                    self.stmt(s, &mut out)?;
                }
            }
            s => {
                self.open([])?;
                self.stmt(s, &mut out)?;
            }
        }
        self.scopes.pop();
        Ok(out)
    }

    fn stmt(&mut self, s: &js::Statement, out: &mut Vec<Stmt>) -> Res<()> {
        match s {
            js::Statement::EmptyStatement(_) => {}
            js::Statement::BlockStatement(_) => out.push(Stmt::Block(self.block(s)?)),
            js::Statement::ReturnStatement(r) if !self.each.is_empty() => {
                let inside = self.each.last().expect("just seen");
                if r.argument.is_some() || self.around[*inside..].contains(&true) {
                    return err(r.span, "in `forEach`, only `return;` outside of other loops is supported, which goes on with the next item");
                }
                out.push(Stmt::Continue(r.span));
            }
            js::Statement::ReturnStatement(r) => match &r.argument {
                Some(e) => {
                    // `return out.sort(...)`
                    if let js::Expression::CallExpression(c) = e.bare()
                        && let Some((list @ js::Expression::Identifier(id), true)) = reorders(c)
                        && self.growing(id.name.as_str(), self.scopes.len() - 1, c.span).is_ok()
                    {
                        self.reorder(id.name.as_str(), c, out)?;
                        self.give_back(list, out)?;
                        return Ok(());
                    }
                    self.unnamed_lists(e, out)?;
                    self.give_back(e, out)?;
                }
                None if matches!(self.sigs[self.own].ret, Type::Maybe(Absent::Undefined, _)) => {
                    let sigs = self.sigs;
                    let mut values = vec![];
                    self.fit(&sigs[self.own].ret, Tree::Absent(Absent::Undefined, r.span), "", r.span, &mut values)?;
                    out.push(Stmt::Return(values, r.span));
                }
                None => return err(r.span, "`return` needs a value"),
            },
            js::Statement::ThrowStatement(t) => {
                // One that never runs can say anything.
                if self.throws && !is_quiet(&t.argument) {
                    return err(t.argument.span(), "only a new error with a plain message is supported here, such as `new Error(`no ${id}`)`");
                }
                out.push(Stmt::Throw(t.span));
            }
            js::Statement::IfStatement(i) if only_pushes(s).is_some_and(|name| self.growing(name, self.scopes.len() - 1, s.span()).is_ok()) => {
                self.push_if(i, out)?;
            }
            js::Statement::IfStatement(i) => {
                self.unnamed_lists(&i.test, out)?;
                let c = self.test(&i.test)?;
                let then = self.block(&i.consequent)?;
                let other = i.alternate.as_ref().map(|s| self.block(s)).transpose()?;
                out.push(Stmt::If(c, then, other, i.span));
            }
            js::Statement::VariableDeclaration(v) => self.declare(v, out)?,
            js::Statement::FunctionDeclaration(f) => {
                let (Some(id), Some(body)) = (&f.id, &f.body) else { return err(f.span, INNER) };
                if f.r#async || f.generator || f.type_parameters.is_some() || f.this_param.is_some() {
                    return err(id.span, INNER);
                }
                self.local(id, &f.params, f.return_type.as_deref(), None, body)?;
            }
            js::Statement::ExpressionStatement(e) => self.expr_stmt(&e.expression, out)?,
            js::Statement::WhileStatement(w) => out.push(self.while_loop(w)?),
            js::Statement::ForStatement(f) => out.push(self.for_loop(f)?),
            js::Statement::SwitchStatement(s) => self.switch(s, out)?,
            js::Statement::BreakStatement(_) | js::Statement::ContinueStatement(_) if self.leaves_each(s) => {
                return err(s.span(), "`forEach` cannot be left like this; use `return;` for the next item, or `for (const item of list)`");
            }
            js::Statement::BreakStatement(b) => match (&b.label, self.around.last()) {
                (None, Some(true)) => out.push(Stmt::Break(b.span)),
                (None, _) => return err(b.span, "in a `switch`, `break` is only supported at the end of a `case`"),
                _ => return err(b.span, LABEL),
            },
            js::Statement::ContinueStatement(c) => match (&c.label, self.around.contains(&true)) {
                (None, true) => out.push(Stmt::Continue(c.span)),
                (None, false) => return err(c.span, "`continue` is only possible in a loop"),
                _ => return err(c.span, LABEL),
            },
            js::Statement::ForOfStatement(f) => {
                let one = self.for_of(f, out)?;
                out.push(one);
            }
            js::Statement::DoWhileStatement(w) => self.do_while(w, out)?,
            js::Statement::ForInStatement(_) => {
                return err(s.span(), "only `while`, `do ... while`, `for (...; ...; ...)` and `for (... of list)` loops are supported so far");
            }
            _ => return err(s.span(), "this statement is outside the verified subset"),
        }
        Ok(())
    }

    /// Whether `break` or `continue` is for a loop outside the innermost `forEach`.
    fn leaves_each(&self, s: &js::Statement) -> bool {
        let Some(&n) = self.each.last() else { return false };
        let of_switch = matches!(s, js::Statement::BreakStatement(_)) && self.around.len() > n;
        !of_switch && !self.around[n..].contains(&true)
    }

    /// Becomes a chain of `if`, which tries the cases in the same order.
    fn switch(&mut self, s: &js::SwitchStatement, out: &mut Vec<Stmt>) -> Res<()> {
        let value = self.expr(&s.discriminant)?;
        let ty = value.ty;
        // The names have spaces, so nothing in the source can refer to them.
        let subject = self.variable("the value of `switch`".into(), ty, false);
        out.push(Stmt::Set(subject, value));
        let mut clauses = vec![];
        let mut test: Option<Expr> = None;
        for (i, c) in s.cases.iter().enumerate() {
            let last = i + 1 == s.cases.len();
            if let Some(t) = &c.test {
                let t = self.expr(t)?;
                let span = t.span;
                // Zero-width span: the comparison is not in the source.
                let v = Expr { kind: Kind::Var(subject), ty, span: Span::new(span.start, span.start) };
                self.comparable(&v, &t)?;
                let same = Expr { kind: Kind::Cmp(Cmp::Eq, Box::new(v), Box::new(t)), ty: Ty::Bool, span };
                test = Some(match test.take() {
                    Some(a) => Expr { kind: Kind::Or(Box::new(a), Box::new(same)), ty: Ty::Bool, span },
                    None => same,
                });
                // `case 1: case 2:` share what follows.
                if c.consequent.is_empty() && !last {
                    continue;
                }
            } else if !last {
                return err(c.span, "`default` has to come last");
            }
            let mut body = self.clause(c, last)?;
            let test = match (&c.test, test.take()) {
                (Some(_), test) => test,
                (None, Some(before)) => {
                    // These cases lead to `default` as well, but are still computed.
                    let v = self.variable("the cases before `default`".into(), Ty::Bool, false);
                    body.insert(0, Stmt::Set(v, before));
                    None
                }
                (None, None) => None,
            };
            clauses.push((test, body, Span::new(c.span.start, s.span.end)));
        }
        let mut rest: Option<Vec<Stmt>> = None;
        for (test, body, span) in clauses.into_iter().rev() {
            rest = Some(match test {
                Some(test) => vec![Stmt::If(test, body, rest, span)],
                None => body,
            });
        }
        out.push(Stmt::Block(rest.unwrap_or_default()));
        Ok(())
    }

    /// The statements of one `case`, without the `break` at the end.
    fn clause(&mut self, c: &js::SwitchCase, last: bool) -> Res<Vec<Stmt>> {
        let own = match c.consequent.as_slice() {
            [js::Statement::BlockStatement(b)] => b.body.as_slice(),
            // All cases share one scope, and may see each other's variables.
            all => match all.iter().find(|s| matches!(s, js::Statement::VariableDeclaration(_) | js::Statement::FunctionDeclaration(_))) {
                Some(d) => return err(d.span(), "put braces around the statements of this `case`"),
                None => all,
            },
        };
        let (statements, leaves) = match own.split_last() {
            Some((js::Statement::BreakStatement(b), before)) if b.label.is_none() => (before, true),
            Some((end, _)) => (own, leaves(end)),
            None => (own, false),
        };
        if !last && !leaves {
            return err(c.span, "this `case` must end with `break`, `return`, `throw` or `continue`; going on with the next one is not supported");
        }
        self.open(statements)?;
        self.around.push(false);
        let mut out = vec![];
        for s in statements {
            self.stmt(s, &mut out)?;
        }
        self.around.pop();
        self.scopes.pop();
        Ok(out)
    }

    /// The body once, and then a `while` loop: what the annotations say has to hold
    /// whenever the condition is about to be evaluated, which is not before the body
    /// ran for the first time.
    fn do_while(&mut self, w: &js::DoWhileStatement, out: &mut Vec<Stmt>) -> Res<()> {
        if std::mem::replace(&mut self.twice, true) {
            return err(w.span, "a `do ... while` in another one is not supported");
        }
        let first = self.loop_body(&w.body)?.body;
        if jumps(&first) {
            return err(w.span, "`break` and `continue` are not supported in `do ... while`; use `while`");
        }
        out.push(Stmt::Block(first));
        let head = Span::new(w.test.span().start, w.test.span().end + 1);
        out.push(self.repeat(&w.test, &w.body, head, w.span)?);
        self.twice = false;
        Ok(())
    }

    fn while_loop(&mut self, w: &js::WhileStatement) -> Res<Stmt> {
        self.repeat(&w.test, &w.body, Span::new(w.span.start, w.test.span().end + 1), w.span)
    }

    fn repeat(&mut self, test: &js::Expression, body: &js::Statement, head: Span, span: Span) -> Res<Stmt> {
        let cond = self.test(test)?;
        let at = body.span();
        let LoopBody { invariants, decreases, body, annotations_end, bare } = self.loop_body(body)?;
        let Some(decreases) = decreases else {
            if annotations_end.is_none() {
                return err(at, "the loop body needs braces");
            }
            return err(
                head,
                format!("the loop needs {DECREASES}"),
            );
        };
        Ok(Stmt::While(Box::new(While {
            cond,
            invariants,
            decreases,
            body,
            update: vec![],
            annotations_end,
            bare,
            span,
        })))
    }

    /// Becomes a `while` loop. For a plain counter the range and `decreases` are
    /// filled in. They are proved like hand-written ones, so a mistake in
    /// recognising counters could not make a proof wrong.
    fn for_loop(&mut self, f: &js::ForStatement) -> Res<Stmt> {
        let mut out = vec![];
        let outside = self.vars.len();
        match &f.init {
            None => self.hoist([])?,
            Some(js::ForStatementInit::VariableDeclaration(v)) => {
                self.hoist([&**v])?;
                self.declare(v, &mut out)?;
                // The update is in the same scope, but runs again and again: no list
                // from here can get more items, however that is written.
                let here = self.scopes.last().expect("the scope of the loop");
                for b in here.values().flatten() {
                    if let Bound::List(length, _) = b {
                        self.fresh.remove(length);
                    }
                }
            }
            Some(init) => return err(init.span(), "declare the loop variable with `let` here"),
        }
        let head = Span::new(f.span.start, f.body.span().start);
        let cond = match &f.test {
            Some(c) => self.test(c)?,
            None => Expr { kind: Kind::Bool(true), ty: Ty::Bool, span: Span::new(head.end, head.end) },
        };
        let LoopBody { invariants: written, mut decreases, body, annotations_end, bare } =
            self.loop_body(&f.body)?;
        let mut update = vec![];
        if let Some(u) = &f.update {
            self.expr_stmt(u, &mut update)?;
        }
        self.scopes.pop();

        let mut invariants = vec![];
        match self.counter(&cond, &update, &body) {
            Ok(c) => {
                let i = Expr { kind: Kind::Var(c.var), ty: Ty::Int, span: Span::new(head.end, head.end) };
                // Not a valid name in the source, so nothing can refer to it.
                let start = self.vars.len();
                self.vars.push(Var { name: format!("{} at the start", self.vars[c.var].name), ty: Ty::Int });
                self.mutable.push(false);
                out.push(Stmt::Set(start, i));
                invariants.extend(c.range(start, cond.span));
                decreases.get_or_insert_with(|| c.measure(cond.span));
                // `list[i]` for every `i` from zero is as good as `for (... of list)`.
                let from_zero = matches!(out.as_slice(), [Stmt::Set(v, Expr { kind: Kind::Int(0), .. }), _] if *v == c.var);
                let mut list = None;
                walk_stmts(&body, &mut |e| {
                    if let Kind::Item(l, _, i) = &e.kind
                        && matches!(i.kind, Kind::Var(v) if v == c.var)
                    {
                        list.get_or_insert(*l);
                    }
                });
                if let (true, Cmp::Lt, Some(list)) = (from_zero, c.op, list) {
                    let at = Span::new(head.end, head.end);
                    let around = found::Loop { vars: &mut self.vars, list, index: c.var, body: &body, outside, groups: self.changing.iter().map(|c| (c.0.clone(), c.1.clone())).collect(), maybes: &self.maybes, at };
                    let (before, found, said) = around.invariants();
                    self.mutable.resize(self.vars.len(), false);
                    self.found.extend(said);
                    out.extend(before);
                    invariants.extend(found);
                }
            }
            Err(why) if decreases.is_none() => {
                return err(head, format!("{why}, so the loop needs {DECREASES}"));
            }
            Err(_) => {}
        }
        invariants.extend(written);
        let decreases = decreases.expect("written, or inferred above");
        out.push(Stmt::While(Box::new(While {
            cond,
            invariants,
            decreases,
            body,
            update,
            annotations_end,
            bare,
            span: f.span,
        })));
        Ok(Stmt::Block(out))
    }

    /// Becomes a `while` loop over the places of the list. A list never changes
    /// here, so the loop ends.
    fn for_of(&mut self, f: &js::ForOfStatement, before: &mut Vec<Stmt>) -> Res<Stmt> {
        let head = Span::new(f.span.start, f.body.span().start);
        let js::ForStatementLeft::VariableDeclaration(v) = &f.left else {
            return err(f.left.span(), "declare the variable with `const` here");
        };
        let [d] = v.declarations.as_slice() else { return err(v.span, "one variable is needed here") };
        if f.r#await || v.kind == js::VariableDeclarationKind::Var || d.type_annotation.is_some() {
            return err(head, "only the form `for (const item of list) { ... }` is supported");
        }
        let at_head = Span::new(head.end, head.end);
        // `xs` in `of xs` is the variable of the loop already, if that is its name.
        self.hoist([&**v])?;
        // `of text.split(",")` or `of list.filter(...)` makes one first.
        if let js::Expression::CallExpression(c) = f.right.bare()
            && makes_list(&f.right).is_some()
        {
            self.unnamed.remove(&c.span);
            self.unnamed_lists(&f.right, before)?;
            if let Tree::List(length, item) = self.tree(&f.right, Some(before))? {
                self.unnamed.insert(c.span, Bound::List(length, item));
            }
        }
        let Some(Bound::List(list, item)) = self.place(&f.right)? else {
            return err(f.right.span(), "only a list that is a parameter, or a field of one, can be used here");
        };
        self.unpatched(f.right.span())?;
        let statements = match &f.body {
            js::Statement::BlockStatement(b) => &b.body[..],
            s => std::slice::from_ref(s),
        };
        if let Some(name) = filled(statements) {
            // The scope for the item is there already.
            let of = Bound::List(list, item);
            let stmt = self.fill(name, &of, &d.id, None, statements, false, f.span);
            self.scopes.pop();
            return stmt.map(Stmt::Block);
        }
        let outside = self.vars.len();
        let index = self.variable(" place in the list".into(), Ty::Int, false);
        let item = at(&item, index);
        let names = match &d.id {
            js::BindingPattern::BindingIdentifier(id) => vec![(&**id, item)],
            js::BindingPattern::ObjectPattern(p) => self.take_apart(p, &item)?,
            js::BindingPattern::ArrayPattern(p) => self.tuple_items(p, &item)?,
            _ => return err(d.span, "taking arrays apart is not supported"),
        };
        for (id, bound) in names {
            self.can_bind(id.name.as_str(), id.span)?;
            self.scopes.last_mut().expect("just added").insert(id.name.to_string(), Some(bound));
        }
        let body = self.loop_body(&f.body)?;
        self.scopes.pop();
        self.each_item(list, index, outside, body, at_head, f.span)
    }

    /// `list.forEach(item => { ... })`, which is the same loop with `return` for
    /// `continue`.
    fn for_each(&mut self, list: &Bound, c: &js::CallExpression) -> Res<Stmt> {
        const FORM: &str = "only the form `list.forEach(item => { ... })` or `list.forEach((item, i) => { ... })` is supported";
        let Bound::List(length, item) = list else { unreachable!("asked before") };
        let ([f], false, None) = (c.arguments.as_slice(), c.optional, &c.type_arguments) else { return err(c.span, FORM) };
        let js::Expression::ArrowFunctionExpression(f) = argument(f)?.bare() else { return err(c.span, FORM) };
        let (p, i) = match f.params.items.as_slice() {
            [p] => (p, None),
            [p, i] => (p, Some(i)),
            _ => return err(f.span, FORM),
        };
        let plain = !f.r#async && f.type_parameters.is_none() && f.params.rest.is_none();
        if !plain || p.initializer.is_some() || i.is_some_and(|i| i.initializer.is_some()) {
            return err(f.span, FORM);
        }
        if let Some(name) = filled(&f.body.statements) {
            self.scopes.push(Scope::new());
            let stmt = self.fill(name, list, &p.pattern, i, &f.body.statements, true, c.span);
            self.scopes.pop();
            return stmt.map(Stmt::Block);
        }
        let outside = self.vars.len();
        let index = self.variable(" place in the list".into(), Ty::Int, false);
        let item = at(item, index);
        let mut names = match &p.pattern {
            js::BindingPattern::BindingIdentifier(id) => vec![(&**id, item)],
            js::BindingPattern::ObjectPattern(p) => self.take_apart(p, &item)?,
            js::BindingPattern::ArrayPattern(p) => self.tuple_items(p, &item)?,
            _ => return err(p.span, FORM),
        };
        match i.map(|i| &i.pattern) {
            Some(js::BindingPattern::BindingIdentifier(id)) => {
                let place = Expr { kind: Kind::Var(index), ty: Ty::Int, span: Span::new(id.span.end, id.span.end) };
                names.push((&**id, Bound::Value(Rc::new(place))));
            }
            Some(_) => return err(f.span, FORM),
            None => {}
        }
        self.scopes.push(Scope::new());
        for (id, bound) in names {
            self.can_bind(id.name.as_str(), id.span)?;
            self.scopes.last_mut().expect("just added").insert(id.name.to_string(), Some(bound));
        }
        let start = (!f.expression).then_some(f.body.span.start + 1);
        self.each.push(self.around.len() + 1);
        let body = self.loop_statements(&f.body.statements, start)?;
        self.each.pop();
        self.scopes.pop();
        let head = Span::new(f.body.span.start, f.body.span.start);
        self.each_item(*length, index, outside, body, head, c.span)
    }

    fn each_item(&mut self, list: VarId, index: VarId, outside: usize, body: LoopBody, at_head: Span, span: Span) -> Res<Stmt> {
        let LoopBody { invariants: written, decreases, body, annotations_end, bare } = body;
        if let Some(d) = decreases {
            return err(d.span, "this loop ends with the list; `decreases` is not needed");
        }
        let int = |kind| Expr { kind, ty: Ty::Int, span: at_head };
        let boolean = |kind| Expr { kind, ty: Ty::Bool, span: at_head };
        let (i, length) = (|| Box::new(int(Kind::Var(index))), || Box::new(int(Kind::Var(list))));
        let number = |n| Box::new(int(Kind::Int(n)));
        let around = found::Loop { vars: &mut self.vars, list, index, body: &body, outside, groups: self.changing.iter().map(|c| (c.0.clone(), c.1.clone())).collect(), maybes: &self.maybes, at: at_head };
        let (before, found, said) = around.invariants();
        self.mutable.resize(self.vars.len(), false);
        self.found.extend(said);
        let mut out = vec![Stmt::Set(index, *number(0))];
        out.extend(before);
        let mut invariants = vec![
            boolean(Kind::Cmp(Cmp::Ge, i(), number(0))),
            boolean(Kind::Cmp(Cmp::Le, i(), length())),
        ];
        invariants.extend(found);
        invariants.extend(written);
        out.push(Stmt::While(Box::new(While {
            cond: boolean(Kind::Cmp(Cmp::Lt, i(), length())),
            invariants,
            decreases: int(Kind::Arith(Arith::Sub, length(), i())),
            body,
            update: vec![Stmt::Set(index, int(Kind::Arith(Arith::Add, i(), number(1))))],
            annotations_end,
            bare,
            span,
        })));
        Ok(Stmt::Block(out))
    }

    /// Recognises `i < bound; i++` and its variants, or says what is in the way.
    fn counter(&self, cond: &Expr, update: &[Stmt], body: &[Stmt]) -> Result<Counter, String> {
        let is = |e: &Expr, v: VarId| matches!(e.kind, Kind::Var(w) if w == v);
        let one = |e: &Expr| matches!(e.kind, Kind::Int(1));
        let step = match update {
            [Stmt::Set(v, Expr { kind: Kind::Arith(op, a, b), .. })] => match op {
                Arith::Add if (is(a, *v) && one(b)) || (one(a) && is(b, *v)) => Some((*v, true)),
                Arith::Sub if is(a, *v) && one(b) => Some((*v, false)),
                _ => None,
            },
            _ => None,
        };
        let Some((var, up)) = step else {
            return Err("this does not count with `i++` or `i--`".into());
        };
        let name = &self.vars[var].name;
        let (op, bound) = match &cond.kind {
            Kind::Cmp(op, a, b) if is(a, var) => (*op, b),
            Kind::Cmp(op, a, b) if is(b, var) => (op.flip(), a),
            _ => return Err(format!("the condition does not compare `{name}` with a bound")),
        };
        if !matches!((op, up), (Cmp::Lt | Cmp::Le, true) | (Cmp::Gt | Cmp::Ge, false)) {
            return Err(format!("`{name}` does not count towards its bound"));
        }
        let mut changed = vec![];
        assigned(body, &mut changed);
        if changed.contains(&var) {
            return Err(format!("the loop body changes `{name}`"));
        }
        let mut problem = None;
        bound.walk(&mut |e| match e.kind {
            Kind::Var(v) if v == var || changed.contains(&v) => {
                problem = Some(format!("the bound depends on `{}`, which changes", self.vars[v].name));
            }
            Kind::Call(..) => problem = Some("the bound calls a function".into()),
            _ => {}
        });
        match problem {
            Some(p) => Err(p),
            None => Ok(Counter { var, op, bound: (**bound).clone() }),
        }
    }

    /// Annotations at the start of a loop body, and the rest of it.
    fn loop_body(&mut self, s: &js::Statement) -> Res<LoopBody> {
        match s {
            js::Statement::BlockStatement(b) => self.loop_statements(&b.body, Some(b.span.start + 1)),
            s => Ok(LoopBody { bare: Some(s.span()), ..self.loop_statements(std::slice::from_ref(s), None)? }),
        }
    }

    /// `annotations_end` is where they would start, if there can be any.
    fn loop_statements(&mut self, body: &[js::Statement], mut annotations_end: Option<u32>) -> Res<LoopBody> {
        self.open(body)?;
        let (mut invariants, mut decreases) = (vec![], None);
        let mut statements = body.iter().peekable();
        while let Some((name, c)) =
            statements.peek().and_then(|s| annotation(s, &["invariant", "decreases"]))
        {
            self.imported(&c.callee)?;
            if name == "invariant" {
                invariants.push(self.thunk(c, Ty::Bool)?);
            } else if decreases.replace(self.thunk(c, Ty::Int)?).is_some() {
                return err(c.span, "a loop takes one `decreases`");
            }
            annotations_end = Some(statements.next().expect("peeked").span().end);
        }
        self.around.push(true);
        let mut body = vec![];
        for s in statements {
            self.stmt(s, &mut body)?;
        }
        self.around.pop();
        self.scopes.pop();
        Ok(LoopBody { invariants, decreases, body, annotations_end, bare: None })
    }

    /// The single argument `() => expression` of an annotation.
    fn thunk(&mut self, c: &js::CallExpression, ty: Ty) -> Res<Expr> {
        let shape = "must have the form `(() => expression)`";
        let [arg] = c.arguments.as_slice() else { return err(c.span, shape) };
        let js::Expression::ArrowFunctionExpression(f) = argument(arg)? else {
            return err(c.span, shape);
        };
        let ([], [js::Statement::ExpressionStatement(body)], None, true, false) = (
            f.params.items.as_slice(),
            f.body.statements.as_slice(),
            &f.params.rest,
            f.expression,
            f.r#async,
        ) else {
            return err(c.span, shape);
        };
        self.in_contract = true;
        let e = self.typed(&body.expression, ty)?;
        self.in_contract = false;
        Ok(e)
    }

    fn declare(&mut self, v: &js::VariableDeclaration, out: &mut Vec<Stmt>) -> Res<()> {
        let mutable = match v.kind {
            js::VariableDeclarationKind::Const => false,
            js::VariableDeclarationKind::Let => true,
            _ => return err(v.span, "only `let` and `const` are supported"),
        };
        for d in &v.declarations {
            let Some(init) = &d.init else {
                self.declare_empty(d, out)?;
                continue;
            };
            if let js::Expression::ArrowFunctionExpression(f) = init.bare() {
                let js::BindingPattern::BindingIdentifier(id) = &d.id else { return err(d.span, INNER) };
                if mutable || d.type_annotation.is_some() || f.r#async || f.type_parameters.is_some() {
                    return err(id.span, INNER);
                }
                self.local(id, &f.params, f.return_type.as_deref(), value_of(f), &f.body)?;
                continue;
            }
            let new = matches!(init.bare(), js::Expression::CallExpression(c) if reorders(c).is_some());
            match &d.id {
                js::BindingPattern::ArrayPattern(_) => self.unnamed_list(init, out)?,
                _ => self.unnamed_lists(init, out)?,
            }
            // All of it gets a name, so no part has to stand for the rest.
            let here = match init.bare() {
                js::Expression::CallExpression(c) => self.local_callee(c)?.is_some(),
                _ => false,
            };
            if let js::BindingPattern::ArrayPattern(p) = &d.id
                && !here
                && (matches!(self.place(init)?, Some(Bound::List(..))) || !p.elements.iter().any(Option::is_some))
            {
                self.items(p, init, mutable, out)?;
                continue;
            }
            if let js::BindingPattern::ObjectPattern(_) | js::BindingPattern::ArrayPattern(_) = &d.id {
                if matches!(&d.id, js::BindingPattern::ObjectPattern(p) if p.properties.is_empty()) {
                    return err(d.id.span(), "take at least one field");
                }
                let place = if here { None } else { self.place(init)? };
                let from = match place.map(|b| self.present(b, init.span())) {
                    Some(from) if !is_read(&from) => from,
                    from => {
                        let tree = match (self.tree(init, Some(&mut *out))?, from) {
                            (Tree::Maybe(..), Some(from)) => self.copy(&from, init.span()),
                            (tree, _) => tree,
                        };
                        let ty = tree.ty(&self.vars);
                        let (mut vars, mut values) = (vec![], vec![]);
                        let bound = self.parameter("the object", &ty, &mut vars);
                        self.fit(&ty, tree, "", init.span(), &mut values)?;
                        out.extend(vars.into_iter().zip(values).map(|(v, e)| Stmt::Set(v, e)));
                        bound
                    }
                };
                let names = match &d.id {
                    js::BindingPattern::ArrayPattern(p) => self.tuple_items(p, &from)?,
                    js::BindingPattern::ObjectPattern(p) if matches!(from, Bound::Object(_)) => self.take_apart(p, &from)?,
                    _ => return err(init.span(), "only an object can be taken apart"),
                };
                for (id, bound) in names {
                    let v = match bound {
                        Bound::Var(v) => v,
                        Bound::Object(_) | Bound::Maybe(..) => {
                            let tree = self.copy(&bound, id.span);
                            let ty = tree.ty(&self.vars);
                            let mut values = vec![];
                            self.fit(&ty, tree, "", id.span, &mut values)?;
                            let vars = self.bind_object(id.name.as_str(), &ty, id.span)?;
                            out.extend(vars.into_iter().zip(values).map(|(v, e)| Stmt::Set(v, e)));
                            continue;
                        }
                        Bound::Table(_) => return err(id.span, TABLE),
                        Bound::Local(_) => return err(id.span, FUNCTION),
                        list @ Bound::List(length, _) if !mutable => {
                            self.shared.borrow_mut().insert(length);
                            self.can_bind(id.name.as_str(), id.span)?;
                            let scope = self.scopes.last_mut().expect("at least one scope");
                            scope.insert(id.name.to_string(), Some(list));
                            continue;
                        }
                        // With a default value.
                        Bound::Value(e) => {
                            let v = self.bind(id.name.as_str(), e.ty, mutable, id.span)?;
                            out.push(Stmt::Set(v, (*e).clone()));
                            continue;
                        }
                        Bound::Keyed(..) => return err(id.span, KEYED),
                        Bound::List(..) | Bound::At(..) | Bound::Item(..) | Bound::Is(..) => return err(id.span, LIST),
                        Bound::Unsupported(why) => return err(id.span, why),
                    };
                    let ty = self.vars[v].ty;
                    // Zero-width span: there is no expression here to edit.
                    let span = Span::new(id.span.end, id.span.end);
                    let var = self.bind(id.name.as_str(), ty, mutable, id.span)?;
                    out.push(Stmt::Set(var, Expr { kind: Kind::Var(v), ty, span }));
                }
                continue;
            }
            let js::BindingPattern::BindingIdentifier(id) = &d.id else {
                return err(d.span, "a default value is not supported here");
            };
            let written = |t: &js::Expression| matches!(t.get_inner_expression(), js::Expression::ArrayExpression(a) if !a.elements.is_empty());
            let as_list = d.type_annotation.as_ref().is_some_and(|t| matches!(self.types.resolve(&t.type_annotation), Type::List(_) | Type::Object(_)));
            if written(init) && !mutable && !as_list {
                // Verified code cannot change it, and cannot give it away.
                let mut known = self.constants.clone();
                self.scopes.iter().flat_map(|s| s.keys()).for_each(|name| known.remove(name));
                let types = self.types;
                if known.patched {
                    return err(init.span(), format!("a list cannot be used: {PATCHED}"));
                }
                // Whatever else is in there would run, and have to be translated.
                // Whether `Set` is the one of JavaScript is only asked for constants of the file.
                let table = Table::new(init, false, false, &|e| constant(e, &known, types)).filter(|t| !t.has_set());
                if let Some(table) = table.filter(Table::is_known) {
                    self.can_bind(id.name.as_str(), id.span)?;
                    let scope = self.scopes.last_mut().expect("at least one scope");
                    scope.insert(id.name.to_string(), Some(Bound::Table(Rc::new(table))));
                    continue;
                }
            }
            if let js::Expression::NewExpression(n) = init.bare()
                && matches!(&n.callee, js::Expression::Identifier(id) if id.name == "Set")
                && let [items] = n.arguments.as_slice()
            {
                let set = self.set_of(n.span, argument(items)?, out)?;
                let right = d.type_annotation.as_ref().is_none_or(|t| matches!(self.types.resolve(&t.type_annotation), Type::Keyed(Keyed::Set, _)));
                if mutable || !right {
                    return err(d.span, "write `const` and no other type for a `Set` that is made here");
                }
                self.can_bind(id.name.as_str(), id.span)?;
                self.scopes.last_mut().expect("at least one scope").insert(id.name.to_string(), Some(set));
                continue;
            }
            // Nobody can change a list here, so a second name is no copy.
            if !mutable && !here && !new && let Some(list @ Bound::List(length, _)) = self.place(init)? {
                self.shared.borrow_mut().insert(length);
                self.can_bind(id.name.as_str(), id.span)?;
                self.scopes.last_mut().expect("at least one scope").insert(id.name.to_string(), Some(list));
                continue;
            }
            // A value that is there now, in a variable where it could be missing.
            let annotated = d.type_annotation.as_ref().is_some_and(|t| matches!(self.types.resolve(&t.type_annotation), Type::Maybe(..)));
            self.expected = d.type_annotation.as_ref().map(|t| self.types.resolve(&t.type_annotation));
            let tree = self.tree(init, Some(&mut *out))?;
            self.expected = None;
            let e = match tree {
                Tree::One(e) if !annotated => e,
                Tree::Unsupported(why) => return err(init.span(), why),
                tree => {
                    let ty = match &d.type_annotation {
                        Some(t) => self.types.resolve(&t.type_annotation),
                        None => tree.ty(&self.vars),
                    };
                    if let Type::Unsupported(why) = ty {
                        return err(d.span, why);
                    }
                    let ty = known(ty, &tree, "");
                    let mut values = vec![];
                    self.fit(&ty, tree, "", init.span(), &mut values)?;
                    let vars = self.bind_object(id.name.as_str(), &ty, id.span)?;
                    if let Type::List(_) = ty
                        && let Some(empty) = makes_list(init)
                    {
                        self.fresh.insert(vars[0], empty);
                    }
                    // Lists are never copied, so other names for them would change as well.
                    if mutable && !vars.is_empty() && !has_list(&ty) {
                        self.changing.push((id.name.to_string(), vars.clone(), ty));
                    }
                    out.extend(vars.into_iter().zip(values).map(|(v, e)| Stmt::Set(v, e)));
                    continue;
                }
            };
            let of = match &d.type_annotation {
                Some(t) => ty(&t.type_annotation, self.types)?,
                None if mutable && widens(&e) => ANY_TEXT,
                None => e.ty,
            };
            if !e.ty.fits(of) {
                return err(d.span, "the value does not match the written type");
            }
            // Bound after the initialiser; using it inside is an error in JS too.
            let var = self.bind(id.name.as_str(), of, mutable, id.span)?;
            out.push(Stmt::Set(var, e));
        }
        Ok(())
    }

    /// A function in this one. What it says about names around it is about their
    /// values when it is called, and it cannot change them.
    fn local(
        &mut self,
        id: &js::BindingIdentifier,
        params: &js::FormalParameters,
        ret: Option<&js::TSTypeAnnotation>,
        value: Option<&js::Expression>,
        body: &js::FunctionBody,
    ) -> Res<()> {
        let name = id.name.as_str();
        self.can_bind(name, id.span)?;
        if let Some(rest) = &params.rest {
            return err(rest.span, "rest parameters are not supported");
        }
        let (mut types, mut vars, mut scope) = (vec![], vec![], Scope::new());
        for p in &params.items {
            let Some(t) = p.type_annotation.as_ref().filter(|_| p.initializer.is_none() && !p.optional) else {
                return err(p.span, "a parameter of a function in another one needs a type, and no default value");
            };
            let ty = match self.types.resolve(&t.type_annotation) {
                Type::Unsupported(why) => return err(t.type_annotation.span(), why),
                ty if has_list(&ty) => return err(t.type_annotation.span(), "a function in another one cannot take a list yet; it can use those around it"),
                ty => ty,
            };
            let bound = self.parameter(" ", &ty, &mut vars);
            let names = match &p.pattern {
                js::BindingPattern::BindingIdentifier(id) => vec![(&**id, bound)],
                js::BindingPattern::ObjectPattern(p) if matches!(bound, Bound::Object(_)) => self.take_apart(p, &bound)?,
                js::BindingPattern::ArrayPattern(p) => self.tuple_items(p, &bound)?,
                _ => return err(p.span, "a parameter must be a plain name, or take apart an object"),
            };
            for (id, bound) in names {
                if scope.insert(id.name.to_string(), Some(bound)).is_some() {
                    return err(id.span, "duplicate parameter name");
                }
            }
            types.push(ty);
        }
        self.scopes.push(scope);
        // It computes nothing before it is called.
        let before = std::mem::take(&mut self.computed);
        let copies = std::mem::replace(&mut self.most_copies, self.copies);
        self.gives = ret.map(|t| self.types.resolve(&t.type_annotation));
        let value = match value {
            Some(e) => {
                self.expected = self.gives.clone();
                self.tree(e, None)
            }
            None => self.steps(&body.statements, None, body.span),
        }?;
        (self.gives, self.expected) = (None, None);
        let computed = std::mem::replace(&mut self.computed, before);
        let copies = std::mem::replace(&mut self.most_copies, copies);
        self.scopes.pop();
        let value = match (value, ret.map(|t| self.types.resolve(&t.type_annotation))) {
            // It is always there, but callers can ask.
            (value @ (Tree::One(_) | Tree::Fields(..)), Some(Type::Maybe(a, _))) => {
                let yes = Expr { kind: Kind::Bool(true), ty: Ty::Bool, span: Span::new(id.span.end, id.span.end) };
                Tree::Maybe(a, yes, Box::new(value))
            }
            (value, _) => value,
        };
        let mut parts = vec![];
        value.each(&mut |e| parts.push(e));
        lost(&computed, parts.iter().copied())?;
        match (&value, ret.map(|t| (self.types.resolve(&t.type_annotation), t.type_annotation.span()))) {
            (Tree::Unsupported(why), _) => return err(id.span, why.clone()),
            (Tree::List(..), _) => return err(id.span, "a function in another one cannot return a list yet"),
            (_, Some((Type::Unsupported(why), at))) => return err(at, why),
            (Tree::One(e), Some((Type::Plain(ty), _))) => self.want(e, ty)?,
            _ => {}
        }
        let mut asks = false;
        for e in parts {
            e.walk(&mut |e| {
                let list = match &e.kind {
                    Kind::Var(l) | Kind::Item(l, ..) | Kind::Upto(l, _) => *l,
                    kind => {
                        let Some(l) = kind.goes_through() else { return };
                        asks = true;
                        l
                    }
                };
                // It knows the list as it is now, so `push` cannot change that later.
                if self.fresh.contains_key(&list) {
                    self.shared.borrow_mut().insert(list);
                }
            });
        }
        let local = Local { name: name.to_string(), params: types, vars, value, asks, copies };
        self.scopes.last_mut().expect("at least one scope").insert(name.to_string(), Some(Bound::Local(Rc::new(local))));
        Ok(())
    }

    /// What `const`, `if` and `return` in the body of a small function give.
    /// `after` is what comes after these statements, if they go on.
    fn steps(&mut self, all: &[js::Statement], after: Option<&Tree>, span: Span) -> Res<Tree> {
        self.open(all)?;
        let value = self.step_by_step(all, after, span)?;
        self.scopes.pop();
        let mut size = 0;
        value.each(&mut |e| e.walk(&mut |_| size += 1));
        if size > MOST_COPIED { err(span, TOO_LONG) } else { Ok(value) }
    }

    fn step_by_step(&mut self, all: &[js::Statement], after: Option<&Tree>, span: Span) -> Res<Tree> {
        const FORM: &str = "a function in another one can only have `const`, `if` with a `return` in it, and `return value;` at the end";
        let Some((first, rest)) = all.split_first() else {
            return match after {
                Some(after) => Ok(after.clone()),
                None => err(Span::new(span.end, span.end), "not every way through this function returns a value"),
            };
        };
        let block = |lower: &mut Self, s: &js::Statement, after: Option<&Tree>| match s {
            js::Statement::BlockStatement(b) => lower.steps(&b.body, after, b.span),
            s => lower.steps(std::slice::from_ref(s), after, s.span()),
        };
        match first {
            js::Statement::ReturnStatement(r) if rest.is_empty() => match &r.argument {
                Some(e) => {
                    self.expected = self.gives.clone();
                    let value = self.tree(e, None);
                    self.expected = None;
                    value
                }
                None => Ok(Tree::Absent(Absent::Undefined, r.span)),
            },
            js::Statement::IfStatement(i) if rest.is_empty() || !leaves(first) => {
                let test = self.test(&i.test)?;
                // Nothing here changes a variable, so what follows can be read first.
                // Its names are not known before it, though.
                let names = self.scopes.last().expect("just opened").clone();
                let next = match leaves(first) {
                    true => None,
                    false => Some(self.step_by_step(rest, after, span)?),
                };
                *self.scopes.last_mut().expect("just opened") = names;
                let a = block(self, &i.consequent, next.as_ref())?;
                let b = match (&i.alternate, next) {
                    (Some(s), next) => block(self, s, next.as_ref())?,
                    (None, next) => next.expect("without `else`, it can go on"),
                };
                self.relies.set(true);
                either(&test, a, b, i.span, !self.constants.patched)
            }
            js::Statement::VariableDeclaration(v) if v.kind == js::VariableDeclarationKind::Const => {
                let mut computed = vec![];
                for d in &v.declarations {
                    let (js::BindingPattern::BindingIdentifier(id), Some(init)) = (&d.id, &d.init) else { return err(d.span, FORM) };
                    if matches!(init.bare(), js::Expression::ArrowFunctionExpression(_)) {
                        return err(d.span, FORM);
                    }
                    let mut value = self.tree(init, None)?;
                    if let Some(t) = &d.type_annotation {
                        let Tree::One(e) = &mut value else { return err(d.span, "leave out the type here") };
                        let ty = ty(&t.type_annotation, self.types)?;
                        self.want(e, ty)?;
                    }
                    let mut size = 0;
                    value.each(&mut |e| e.walk(&mut |_| size += 1));
                    if size > MOST_COPIED {
                        return err(d.span, TOO_LONG);
                    }
                    value.failing(&mut computed);
                    let bound = bound_of(value, init.span())?;
                    self.can_bind(id.name.as_str(), id.span)?;
                    self.scopes.last_mut().expect("just opened").insert(id.name.to_string(), Some(bound));
                }
                let value = self.step_by_step(rest, after, span)?;
                all_computed(computed, value, v.span)
            }
            s => err(s.span(), FORM),
        }
    }

    /// The function in this one that is called, if it is one.
    fn local_callee(&self, c: &js::CallExpression) -> Res<Option<Rc<Local>>> {
        let Some(name) = callee(c) else { return Ok(None) };
        // Not an error yet if it is too early to use it.
        match self.scopes.iter().rev().find_map(|s| s.get(name)) {
            Some(Some(Bound::Local(f))) if c.optional || c.type_arguments.is_some() => {
                err(c.span, format!("this form of call is not supported for `{}`", f.name))
            }
            Some(Some(Bound::Local(f))) => Ok(Some(f.clone())),
            _ => Ok(None),
        }
    }

    /// What a function in this one gives for these arguments. With `part`, somebody
    /// may only read a part of it.
    fn call_local(&mut self, f: &Local, c: &js::CallExpression, part: bool) -> Res<Tree> {
        if c.arguments.len() != f.params.len() {
            return err(c.span, format!("`{}` takes {} arguments", f.name, f.params.len()));
        }
        let mut args = vec![];
        for (a, ty) in c.arguments.iter().zip(&f.params) {
            let a = argument(a)?;
            match ty {
                Type::Plain(ty) => args.push(self.typed(a, *ty)?),
                ty => {
                    self.expected = Some(ty.clone());
                    let given = self.tree(a, None)?;
                    self.expected = None;
                    self.fit(ty, given, &path(a).unwrap_or_default(), a.span(), &mut args)?;
                }
            }
        }
        self.put_in(f, args, c.span, part)
    }

    fn put_in(&mut self, f: &Local, args: Vec<Expr>, span: Span, part: bool) -> Res<Tree> {
        self.more_copies(f.copies, span)?;
        let end = Span::new(span.end, span.end);
        let (mut asks, mut calls, mut size) = (false, false, 0);
        let sizes: HashMap<VarId, usize> = f.vars.iter().copied().zip(args.iter().map(|a| {
            let mut n = 0;
            a.walk(&mut |e| {
                n += 1;
                asks |= e.kind.goes_through().is_some();
            });
            n
        })).collect();
        f.value.each(&mut |e| e.walk(&mut |e| {
            calls |= matches!(e.kind, Kind::Call(..));
            size += match e.kind {
                Kind::Var(v) => sizes.get(&v).copied().unwrap_or(1),
                _ => 1,
            };
        }));
        if size > MOST_COPIED {
            return err(span, TOO_LONG);
        }
        if calls && self.in_contract {
            return err(span, "function calls inside contracts are not supported yet");
        }
        if f.asks && self.for_item {
            return err(span, format!("`{}` looks through a list, so it cannot be called for each item of one", f.name));
        }
        if f.asks && asks {
            return err(span, format!("`{}` looks through a list, and so does what it is given; put that into a `const` of the function around it", f.name));
        }
        let given: HashMap<VarId, Expr> = f.vars.iter().copied().zip(args.iter().cloned()).collect();
        // Every copy looks through lists with places of its own.
        let mut places = HashMap::new();
        let mut count = 0;
        let value = f.value.clone().change(&mut |mut e| {
            mark(&mut e, &mut || {
                count += 1;
                let new = self.marks.len() as u32;
                let id = *self.marks.entry((span, count)).or_insert(new);
                self.computed.push((Failing::Mark(id), span));
                id
            });
            found::put_in(&mut e, &given, &mut places, &mut |v| {
                let (name, ty) = (self.vars[v].name.clone(), self.vars[v].ty);
                self.variable(name, ty, false)
            });
            e
        });
        let mut wrong = false;
        if self.for_item {
            value.each(&mut |e| e.walk(&mut |e| {
                if let Kind::Item(_, _, i) | Kind::Upto(_, i) = &e.kind {
                    i.walk(&mut |e| wrong |= matches!(e.kind, Kind::At(..)));
                }
            }));
        }
        if wrong {
            return err(span, "a place that depends on the item is not supported in a condition about all items");
        }
        // Arguments are computed even if nothing uses them, and all fields even if
        // only one is read.
        let mut computed = vec![];
        args.into_iter().for_each(|a| Tree::One(a).failing(&mut computed));
        if part && !matches!(value, Tree::One(_)) {
            value.failing(&mut computed);
        }
        all_computed(computed, value, end)
    }

    /// `let x: int;` is `undefined` until something is stored. Whoever reads it
    /// before has to be stopped, so it is a value that may be missing.
    fn declare_empty(&mut self, d: &js::VariableDeclarator, out: &mut Vec<Stmt>) -> Res<()> {
        let (js::BindingPattern::BindingIdentifier(id), Some(t)) = (&d.id, &d.type_annotation) else {
            return err(d.span, "the variable needs an initial value, or a type");
        };
        let ty = match self.types.resolve(&t.type_annotation) {
            Type::Unsupported(why) => return err(d.span, why),
            ty @ Type::Maybe(Absent::Undefined, _) => ty,
            Type::Maybe(Absent::Null, _) => return err(d.span, "the variable needs an initial value, such as `null`"),
            ty if has_list(&ty) => return err(d.span, "the variable needs an initial value"),
            ty => Type::Maybe(Absent::Undefined, Box::new(ty)),
        };
        let mut values = vec![];
        let Type::Maybe(_, inside) = &ty else { unreachable!("just made") };
        absent(inside, d.span, &mut values);
        let vars = self.bind_object(id.name.as_str(), &ty, id.span)?;
        self.changing.push((id.name.to_string(), vars.clone(), ty));
        out.extend(vars.into_iter().zip(values).map(|(v, e)| Stmt::Set(v, e)));
        Ok(())
    }

    fn expr_stmt(&mut self, e: &js::Expression, out: &mut Vec<Stmt>) -> Res<()> {
        match e {
            js::Expression::CallExpression(c) if callee(c) == Some("assert") => {
                self.imported(&c.callee)?;
                let [a] = c.arguments.as_slice() else {
                    return err(c.span, "`assert` takes one condition");
                };
                self.in_contract = true;
                let a = self.test(argument(a)?)?;
                self.in_contract = false;
                out.push(Stmt::Assert(a));
            }
            js::Expression::CallExpression(_) if push_call(e).is_some() => {
                let (name, c) = push_call(e).expect("just seen");
                self.push(name, c, out)?;
            }
            js::Expression::CallExpression(c) if matches!(reorders(c), Some((js::Expression::Identifier(_), true))) => {
                let Some((js::Expression::Identifier(id), _)) = reorders(c) else { unreachable!("just seen") };
                self.reorder(id.name.as_str(), c, out)?;
            }
            js::Expression::CallExpression(c) if matches!(self.on_list(c)?, Some(("forEach", ..))) => {
                let (_, list, _) = self.on_list(c)?.expect("just seen");
                out.push(self.for_each(&list, c)?);
            }
            js::Expression::CallExpression(c) if matches!(callee(c), Some("requires" | "throws" | "ensures" | "draft")) => {
                return err(c.span, "`requires`, `throws`, `ensures` and `draft` must come first in the function");
            }
            js::Expression::CallExpression(c)
                if matches!(callee(c), Some("invariant" | "decreases")) =>
            {
                return err(c.span, "`invariant` and `decreases` must come first in a loop body");
            }
            js::Expression::AssignmentExpression(a) => {
                if !a.operator.is_logical() {
                    self.unnamed_lists(&a.right, out)?;
                }
                let js::AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else {
                    return err(a.span, if a.left.is_member_expression() { READ_ONLY } else { "only local variables can be assigned" });
                };
                if let Some((vars, ty)) = self.object_to_change(id)? {
                    if a.operator == AssignmentOperator::LogicalNullish
                        && let Some(Bound::Maybe(_, there, _)) = self.lookup(id.name.as_str(), id.span)?
                    {
                        let Tree::One(there) = self.copy(&there, id.span) else { unreachable!("a single value") };
                        let missing = Expr { kind: Kind::Not(Box::new(there)), ty: Ty::Bool, span: id.span };
                        let mut then = vec![];
                        self.assign_object(&vars, &ty, &a.right, &mut then)?;
                        out.push(Stmt::If(missing, then, None, a.span));
                        return Ok(());
                    }
                    if a.operator == AssignmentOperator::Assign {
                        return self.assign_object(&vars, &ty, &a.right, out);
                    }
                }
                let (var, lhs) = self.changes(id)?;
                if a.operator == AssignmentOperator::Addition && lhs.ty == ANY_TEXT {
                    let rhs = self.expr(&a.right)?;
                    let e = self.concat(lhs, rhs, a.span)?;
                    out.push(Stmt::Set(var, e));
                    return Ok(());
                }
                let rhs = self.typed(&a.right, self.vars[var].ty)?;
                let op = match a.operator {
                    AssignmentOperator::Assign => {
                        out.push(Stmt::Set(var, rhs));
                        return Ok(());
                    }
                    AssignmentOperator::BitwiseAnd
                    | AssignmentOperator::BitwiseOR
                    | AssignmentOperator::BitwiseXOR
                    | AssignmentOperator::ShiftLeft
                    | AssignmentOperator::ShiftRight
                    | AssignmentOperator::ShiftRightZeroFill => None,
                    AssignmentOperator::Addition => Some(Arith::Add),
                    AssignmentOperator::Subtraction => Some(Arith::Sub),
                    AssignmentOperator::Multiplication => Some(Arith::Mul),
                    AssignmentOperator::Remainder => None,
                    _ => return err(a.span, "this assignment operator is not supported"),
                };
                self.want(&rhs, Ty::Int)?;
                self.want(&lhs, Ty::Int)?;
                let lhs = Box::new(lhs);
                let kind = match op {
                    Some(op) => Kind::Arith(op, lhs, Box::new(rhs)),
                    None => match a.operator {
                        AssignmentOperator::BitwiseAnd => Kind::Bits(ast::Bits::And, lhs, Box::new(rhs)),
                        AssignmentOperator::BitwiseOR => Kind::Bits(ast::Bits::Or, lhs, Box::new(rhs)),
                        AssignmentOperator::BitwiseXOR => Kind::Bits(ast::Bits::Xor, lhs, Box::new(rhs)),
                        AssignmentOperator::ShiftLeft => Kind::Bits(ast::Bits::Left, lhs, Box::new(rhs)),
                        AssignmentOperator::ShiftRight => Kind::Bits(ast::Bits::Right, lhs, Box::new(rhs)),
                        AssignmentOperator::ShiftRightZeroFill => Kind::Bits(ast::Bits::Unsigned, lhs, Box::new(rhs)),
                        _ => Kind::Div(Div::Rem, lhs, Box::new(rhs)),
                    },
                };
                out.push(Stmt::Set(var, Expr { kind, ty: Ty::Int, span: a.span }));
            }
            js::Expression::UpdateExpression(u) => {
                let js::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument else {
                    return err(u.span, if u.argument.is_member_expression() { READ_ONLY } else { "only local variables can be incremented" });
                };
                let (var, lhs) = self.changes(id)?;
                self.want(&lhs, Ty::Int)?;
                let op = match u.operator {
                    UpdateOperator::Increment => Arith::Add,
                    UpdateOperator::Decrement => Arith::Sub,
                };
                // Zero-width span: repair has no literal here to edit.
                let at = Span::new(u.span.end, u.span.end);
                let one = Expr { kind: Kind::Int(1), ty: Ty::Int, span: at };
                let kind = Kind::Arith(op, Box::new(lhs), Box::new(one));
                out.push(Stmt::Set(var, Expr { kind, ty: Ty::Int, span: u.span }));
            }
            _ => return err(e.span(), "this expression is not supported as a statement"),
        }
        Ok(())
    }

    fn object_to_change(&self, id: &js::IdentifierReference) -> Res<Option<(Vec<VarId>, Type)>> {
        let Some(bound @ (Bound::Object(_) | Bound::Maybe(..))) = self.lookup(id.name.as_str(), id.span)? else { return Ok(None) };
        let mut vars = vec![];
        all_vars(&bound, &mut vars);
        Ok(self.changing.iter().find(|c| c.1 == vars).map(|c| (vars, c.2.clone())))
    }

    fn assign_object(&mut self, vars: &[VarId], ty: &Type, e: &js::Expression, out: &mut Vec<Stmt>) -> Res<()> {
        if let js::Expression::ConditionalExpression(c) = e.bare() {
            let test = self.test(&c.test)?;
            let (mut a, mut b) = (vec![], vec![]);
            self.assign_object(vars, ty, &c.consequent, &mut a)?;
            self.assign_object(vars, ty, &c.alternate, &mut b)?;
            out.push(Stmt::If(test, a, Some(b), c.span));
            return Ok(());
        }
        self.expected = Some(ty.clone());
        let tree = self.tree(e, Some(&mut *out))?;
        self.expected = None;
        if let Tree::Unsupported(why) = tree {
            return err(e.span(), why);
        }
        let mut values = vec![];
        self.fit(ty, tree, "", e.span(), &mut values)?;
        self.set_all(vars, values, out);
        Ok(())
    }

    /// All at once, as in `best = { a: best.b, b: best.a }`: what reads a variable
    /// that is stored before is computed first.
    fn set_all(&mut self, vars: &[VarId], values: Vec<Expr>, out: &mut Vec<Stmt>) {
        let mut sets = vec![];
        for (n, (&v, value)) in vars.iter().zip(values).enumerate() {
            let mut late = false;
            value.walk(&mut |e| late |= matches!(e.kind, Kind::Var(w) if vars[..n].contains(&w)));
            if !late {
                sets.push(Stmt::Set(v, value));
                continue;
            }
            // Zero-width span: there is no expression here to edit.
            let (ty, span) = (value.ty, Span::new(value.span.end, value.span.end));
            let first = self.variable(" value".into(), ty, false);
            out.push(Stmt::Set(first, value));
            sets.push(Stmt::Set(v, Expr { kind: Kind::Var(first), ty, span }));
        }
        out.extend(sets);
    }

    /// The variable that `x += 1` stores, and what it reads. A value that may be
    /// missing has to be there, and then still is.
    fn changes(&self, id: &js::IdentifierReference) -> Res<(VarId, Expr)> {
        if let Some((vars, _)) = self.object_to_change(id)?
            && let [there, value] = vars[..]
            && let Some(Bound::Maybe(_, _, inside)) = self.lookup(id.name.as_str(), id.span)?
            && matches!(*inside, Bound::Var(_))
        {
            let read = |v: VarId| Expr { kind: Kind::Var(v), ty: self.vars[v].ty, span: id.span };
            return Ok((value, needs(read(there), read(value), id.span)));
        }
        let var = self.assignable(id)?;
        Ok((var, Expr { kind: Kind::Var(var), ty: self.vars[var].ty, span: id.span }))
    }

    fn assignable(&self, id: &js::IdentifierReference) -> Res<VarId> {
        match self.lookup(id.name.as_str(), id.span)? {
            Some(Bound::Var(v)) if self.mutable[v] => Ok(v),
            Some(b) if holds_list(&b) => err(id.span, format!("`{}` cannot be reassigned, because it is or has a list", id.name)),
            Some(_) => err(id.span, format!("`{}` cannot be reassigned (parameter or `const`)", id.name)),
            None => err(id.span, format!("`{}` is not a local variable", id.name)),
        }
    }

    fn imported(&self, callee: &js::Expression) -> Res<()> {
        match callee {
            js::Expression::Identifier(id) if !self.imports.contains(id.name.as_str()) => {
                err(id.span, format!("`{}` is not imported from proofonce", id.name))
            }
            _ => Ok(()),
        }
    }

    fn want(&self, e: &Expr, ty: Ty) -> Res<()> {
        if e.ty.fits(ty) {
            return Ok(());
        }
        err(e.span, match (ty, e.ty) {
            (Ty::Int, _) => "expected `int` here",
            (Ty::Bool, _) if matches!(e.kind, Kind::Needs(..)) => {
                "this can be missing, but also `0` or an empty text; compare it with `undefined` or `null`"
            }
            (Ty::Bool, _) => "expected `boolean` here",
            (Ty::Text(_), Ty::Text(_)) => {
                "this may be a text that is not allowed here; give the variable or parameter a type with fewer texts"
            }
            (Ty::Text(_), _) => "expected a text here",
            (Ty::Column(_), _) => unreachable!("never asked for"),
        })
    }

    /// Whether `===` makes sense. Any two texts can be compared.
    fn comparable(&self, a: &Expr, b: &Expr) -> Res<()> {
        self.want(b, if matches!(a.ty, Ty::Text(_)) { ANY_TEXT } else { a.ty })
    }

    fn typed(&mut self, e: &js::Expression, ty: Ty) -> Res<Expr> {
        let e = self.expr(e)?;
        self.want(&e, ty)?;
        Ok(e)
    }

    /// A condition, which only asks whether something counts as true. An object
    /// does if it is there.
    fn test(&mut self, e: &js::Expression) -> Res<Expr> {
        let span = e.span();
        match e.bare() {
            js::Expression::LogicalExpression(l) if l.operator != LogicalOperator::Coalesce => {
                let (a, b) = (Box::new(self.test(&l.left)?), Box::new(self.test(&l.right)?));
                let kind = if l.operator == LogicalOperator::And { Kind::And(a, b) } else { Kind::Or(a, b) };
                Ok(Expr { kind, ty: Ty::Bool, span })
            }
            js::Expression::Identifier(_)
            | js::Expression::StaticMemberExpression(_)
            | js::Expression::ComputedMemberExpression(_)
            | js::Expression::CallExpression(_)
            | js::Expression::ChainExpression(_) => {
                match self.optional(e)? {
                    Some(Optional::Maybe(_, there, None)) => {
                        if let Some(Bound::Maybe(_, _, value)) = self.place(e)?
                            && !is_object(&value)
                        {
                            return err(span, "by its type this can also be `0` or an empty text, which count as `false`; compare it with `undefined` or `null`");
                        }
                        Ok(Expr { span, ..there })
                    }
                    // What is missing counts as `false`.
                    Some(Optional::Maybe(_, there, Some(value))) => {
                        let value = self.counts(value)?;
                        Ok(Expr { kind: Kind::And(Box::new(there), Box::new(value)), ty: Ty::Bool, span })
                    }
                    _ => {
                        let e = self.expr(e)?;
                        self.counts(e)
                    }
                }
            }
            _ => {
                let e = self.expr(e)?;
                self.counts(e)
            }
        }
    }

    /// Whether a value counts as true: `0` and an empty text do not.
    fn counts(&self, e: Expr) -> Res<Expr> {
        let span = e.span;
        let nothing = match e.ty {
            Ty::Bool => return Ok(e),
            Ty::Int => Kind::Int(0),
            Ty::Text(_) => match self.types.text("") {
                Some(i) => Kind::Text(i, "".into()),
                None => return err(span, types::TOO_MANY_TEXTS),
            },
            Ty::Column(_) => unreachable!("never a value"),
        };
        let nothing = Expr { ty: literal(&nothing), kind: nothing, span: Span::new(span.end, span.end) };
        Ok(Expr { kind: Kind::Cmp(Cmp::Ne, Box::new(e), Box::new(nothing)), ty: Ty::Bool, span })
    }

    /// `a || b` and `a && b` where the result is one of the two values.
    fn one_of(&mut self, l: &js::LogicalExpression) -> Res<Expr> {
        let (there, value) = match self.optional(&l.left)? {
            Some(Optional::Maybe(_, there, Some(value))) => (Some(there), value),
            _ => (None, self.expr(&l.left)?),
        };
        let or = l.operator == LogicalOperator::Or;
        if there.is_none() && value.ty == Ty::Bool {
            let (a, b) = (Box::new(value), self.boxed(&l.right, Ty::Bool)?);
            return Ok(Expr { kind: if or { Kind::Or(a, b) } else { Kind::And(a, b) }, ty: Ty::Bool, span: l.span });
        }
        if !or && there.is_some() {
            return err(l.left.span(), "the result can be missing here; use `?:`");
        }
        let counts = self.counts(value.clone())?;
        let test = match there {
            Some(there) => Expr { kind: Kind::And(Box::new(there), Box::new(counts)), ty: Ty::Bool, span: l.left.span() },
            None => counts,
        };
        let other = self.expr(&l.right)?;
        let Some(ty) = value.ty.or(other.ty) else { return self.want(&other, value.ty).map(|()| other) };
        let (a, b) = if or { (value, other) } else { (other, value) };
        Ok(Expr { kind: Kind::Ite(Box::new(test), Box::new(a), Box::new(b)), ty, span: l.span })
    }

    fn boxed(&mut self, e: &js::Expression, ty: Ty) -> Res<Box<Expr>> {
        self.typed(e, ty).map(Box::new)
    }

    fn expr(&mut self, e: &js::Expression) -> Res<Expr> {
        let e = self.any_expr(e)?;
        self.computed.extend(can_fail(&e.kind).map(|what| (what, e.span)));
        Ok(e)
    }

    /// A field that only some types of a union have, which has to be there.
    fn of_union(&self, b: &Bound, span: Span) -> Res<Expr> {
        match self.copy(b, span) {
            Tree::Maybe(_, there, value) => match *value {
                Tree::One(value) => Ok(needs(there, value, span)),
                Tree::Unsupported(why) => err(span, why),
                _ => err(span, "an object cannot be used here; use its fields"),
            },
            _ => unreachable!("asked before"),
        }
    }

    fn any_expr(&mut self, e: &js::Expression) -> Res<Expr> {
        let span = e.span();
        let int = |kind| Ok(Expr { kind, ty: Ty::Int, span });
        let boolean = |kind| Ok(Expr { kind, ty: Ty::Bool, span });
        match e {
            js::Expression::ParenthesizedExpression(p) => self.expr(&p.expression),
            e if !std::ptr::eq(e, e.bare()) => self.expr(e.bare()),
            js::Expression::TSNonNullExpression(_) if of_place(e).is_some() => self.expr(of_place(e).expect("just seen")),
            js::Expression::TSNonNullExpression(n) => match self.optional(&n.expression)? {
                Some(Optional::Maybe(_, there, Some(value))) => Ok(needs(there, value, span)),
                Some(Optional::Maybe(..)) => err(span, "an object cannot be used here; use its fields"),
                _ => err(span, "`!` is only supported for something that may be missing"),
            },
            js::Expression::NullLiteral(_) => err(span, "`null` can only be compared, or passed on where the type allows it"),
            js::Expression::Identifier(id) if id.name == "undefined" => {
                err(span, "`undefined` can only be compared, or passed on where the type allows it")
            }
            js::Expression::Identifier(_) | js::Expression::StaticMemberExpression(_) if self.table(e)?.is_some() => {
                self.entry(e)
            }
            js::Expression::ComputedMemberExpression(m) if !m.optional && self.text(&m.object).is_some() => {
                let whole = self.text(&m.object).expect("just seen");
                let place = self.expr(&m.expression)?;
                self.letter(Outside::Fails, whole, place, span)
            }
            js::Expression::ComputedMemberExpression(_) => match self.place(e)? {
                Some(b @ (Bound::Item(..) | Bound::Var(_) | Bound::At(..) | Bound::Value(_))) => match self.copy(&b, span) {
                    Tree::One(e) => Ok(Expr { span, ..e }),
                    _ => unreachable!("a single value"),
                },
                Some(Bound::Unsupported(why)) => err(span, why),
                Some(b @ Bound::Maybe(..)) if of_union(&b) => self.of_union(&b, span),
                Some(Bound::Maybe(..)) => match self.optional(e)? {
                    Some(Optional::Maybe(_, there, Some(value))) => Ok(needs(there, value, span)),
                    _ => err(span, "an object cannot be used here; use its fields"),
                },
                Some(_) => err(span, "an object cannot be used here; use its fields"),
                None => self.entry(e),
            },
            js::Expression::BooleanLiteral(b) => boolean(Kind::Bool(b.value)),
            js::Expression::StringLiteral(s) if s.lone_surrogates => err(span, HALF),
            js::Expression::StringLiteral(s) => match text(s, self.types) {
                Some(kind) => Ok(Expr { ty: literal(&kind), kind, span }),
                None => err(span, types::TOO_MANY_TEXTS),
            },
            js::Expression::NumericLiteral(n) => {
                if n.value.fract() != 0.0 || n.value.abs() > MAX_SAFE as f64 {
                    return err(
                        span,
                        format!("only whole numbers in the safe range are supported, not {}", n.value),
                    );
                }
                int(Kind::Int(n.value as i64))
            }
            js::Expression::StaticMemberExpression(_)
                if self.field_of_call(e).is_some_and(|(c, _)| self.gives_object(c).is_some_and(|i| is_plain(&self.sigs[i].ret))) =>
            {
                let (c, path) = self.field_of_call(e).expect("just seen");
                let (i, args) = self.arguments(c)?;
                let mut all = vec![];
                values(&self.sigs[i].ret, "", &mut all);
                match all.iter().position(|f| f.0 == path) {
                    Some(n) => Ok(Expr { kind: Kind::Call(i, args, n), ty: all[n].1, span }),
                    None => err(span, format!("the result has no plain field `{path}`")),
                }
            }
            js::Expression::StaticMemberExpression(m)
                if m.property.name == "length"
                    && matches!(m.object.bare(), js::Expression::CallExpression(c)
                        if matches!(self.on_list(c)?, Some(("filter", ..)))) =>
            {
                let js::Expression::CallExpression(c) = m.object.bare() else {
                    unreachable!("just seen")
                };
                let (_, list, upto) = self.on_list(c)?.expect("just seen");
                if m.optional {
                    return err(span, "this expression is outside the verified subset");
                }
                let (length, upto, place, holds) = self.about_items(&list, upto, c)?;
                int(Kind::Count(length, upto, place, holds))
            }
            js::Expression::Identifier(_)
            | js::Expression::StaticMemberExpression(_)
            | js::Expression::ChainExpression(_) => match (self.place(e)?, e) {
                (Some(b @ (Bound::At(..) | Bound::Item(..) | Bound::Value(_))), _) => match self.copy(&b, span) {
                    // It is computed where it was written, in `map(...)`.
                    Tree::One(e) if matches!(b, Bound::Value(_)) && e.span.start < e.span.end => Ok(e),
                    Tree::One(e) => Ok(Expr { span, ..e }),
                    _ => unreachable!("a single value"),
                },
                (Some(b @ Bound::Maybe(..)), _) if of_union(&b) => self.of_union(&b, span),
                (Some(Bound::Maybe(..)), _) => match self.optional(e)? {
                    Some(Optional::Maybe(_, there, Some(value))) => Ok(needs(there, value, span)),
                    _ => err(span, "an object cannot be used here; use its fields"),
                },
                (Some(Bound::List(..)), _) => err(span, LIST),
                (Some(Bound::Table(_)), _) => err(span, TABLE),
                (Some(Bound::Local(_)), _) => err(span, FUNCTION),
                (Some(Bound::Var(v)), _) => Ok(Expr { kind: Kind::Var(v), ty: self.vars[v].ty, span }),
                (Some(Bound::Object(_)), _) => {
                    err(span, "an object cannot be used here; use its fields")
                }
                (Some(Bound::Unsupported(why)), _) => err(span, why),
                (None, js::Expression::Identifier(id)) => match self.constants.plain.get(id.name.as_str()) {
                    Some(Some(kind)) => Ok(Expr { kind: kind.clone(), ty: literal(kind), span }),
                    Some(None) => err(
                        span,
                        format!("`{}` can only be used here if it is a `const` with a whole number, a boolean or a text, such as `24 * 60`", id.name),
                    ),
                    None if self.unusable.contains_key(id.name.as_str()) => {
                        err(span, format!("`{}` cannot be used: {}", id.name, self.unusable[id.name.as_str()]))
                    }
                    None => err(
                        span,
                        format!("`{}` is not a parameter or local of this function, or a constant of this file", id.name),
                    ),
                },
                (None, js::Expression::StaticMemberExpression(m))
                    if m.property.name == "length" && !m.optional && self.expr(&m.object).is_ok_and(|e| matches!(e.ty, Ty::Text(_))) =>
                {
                    let text = self.expr(&m.object)?;
                    self.length(text, span)
                }
                _ => {
                    // `f(x).a`, where the reason is about `f`.
                    if let Some(c) = first_call(e)
                        && callee(c).is_some_and(|name| !self.index.contains_key(name))
                    {
                        self.arguments(c)?;
                    }
                    err(span, "this expression is outside the verified subset")
                }
            },
            js::Expression::UnaryExpression(u) => match u.operator {
                UnaryOperator::UnaryNegation => {
                    let a = self.typed(&u.argument, Ty::Int)?;
                    match a.kind {
                        Kind::Int(n) => int(Kind::Int(-n)),
                        _ => int(Kind::Neg(Box::new(a))),
                    }
                }
                UnaryOperator::LogicalNot => boolean(Kind::Not(Box::new(self.test(&u.argument)?))),
                UnaryOperator::BitwiseNot => {
                    let a = self.typed(&u.argument, Ty::Int)?;
                    match a.kind {
                        Kind::Int(n) => int(Kind::Int(ast::Bits::Xor.of(n.into(), -1))),
                        _ => {
                            let all = Expr { kind: Kind::Int(-1), ty: Ty::Int, span: Span::new(span.end, span.end) };
                            int(Kind::Bits(ast::Bits::Xor, Box::new(a), Box::new(all)))
                        }
                    }
                }
                _ => err(span, "this unary operator is not supported"),
            },
            js::Expression::LogicalExpression(l) if l.operator == LogicalOperator::Coalesce => {
                let Some(Optional::Maybe(_, there, Some(value))) = self.optional(&l.left)? else {
                    self.expr(&l.left)?;
                    return err(l.left.span(), "`??` is only supported after a name or field that may be missing");
                };
                let other = self.expr(&l.right)?;
                let Some(ty) = value.ty.or(other.ty) else { return self.want(&other, value.ty).map(|()| other) };
                Ok(Expr { ty, kind: Kind::Ite(Box::new(there), Box::new(value), Box::new(other)), span })
            }
            js::Expression::LogicalExpression(l) => self.one_of(l),
            js::Expression::ConditionalExpression(c) => {
                let test = Box::new(self.test(&c.test)?);
                let a = self.expr(&c.consequent)?;
                let b = self.expr(&c.alternate)?;
                let Some(ty) = a.ty.or(b.ty) else { return self.want(&b, a.ty).map(|()| b) };
                Ok(Expr { ty, kind: Kind::Ite(test, Box::new(a), Box::new(b)), span })
            }
            js::Expression::BinaryExpression(b) => self.binary(b),
            js::Expression::TemplateLiteral(t) => self.template(t),
            js::Expression::CallExpression(c) => self.call(c),
            _ => err(span, "this expression is outside the verified subset"),
        }
    }

    /// `["a", "b"]`, if only constants are in it.
    fn written_table(&self, e: &js::Expression) -> Option<Rc<Table>> {
        // Verified code cannot change it, and cannot give it away.
        let mut known = self.constants.clone();
        self.scopes.iter().flat_map(|s| s.keys()).for_each(|name| known.remove(name));
        if known.patched {
            return None;
        }
        let table = Table::new(e, false, false, &|e| constant(e, &known, self.types));
        let table = table.filter(|t| t.is_known() && !t.has_set()).map(Rc::new);
        if table.is_some() {
            self.relies.set(true);
        }
        table
    }

    /// The constant table that `e` is, or is a part of.
    fn table(&self, e: &js::Expression) -> Res<Option<Rc<Table>>> {
        let mut at = e.bare();
        while let Some(m) = at.as_member_expression() {
            at = m.object().bare();
        }
        if let js::Expression::ArrayExpression(_) | js::Expression::ObjectExpression(_) = at {
            return Ok(self.written_table(at));
        }
        let js::Expression::Identifier(id) = at else { return Ok(None) };
        let name = id.name.as_str();
        match self.lookup(name, id.span)? {
            Some(Bound::Table(t)) => {
                self.relies.set(true);
                Ok(Some(t))
            }
            Some(_) => Ok(None),
            None => match self.constants.tables.get(name) {
                Some(Ok(t)) => {
                    self.relies.set(true);
                    Ok(Some(t.clone()))
                }
                Some(Err(why)) => err(id.span, format!("`{name}` cannot be used: {why}")),
                None => Ok(None),
            },
        }
    }

    /// `T.a`, `T[k]`, `T[k].a`: a value of a table, or of an object that has a name.
    fn entry(&mut self, e: &js::Expression) -> Res<Expr> {
        let span = e.span();
        let end = Span::new(span.end, span.end);
        let (key, mut rows) = self.rows(e)?;
        let Some(key) = key else {
            let only = rows.pop().expect("one row without a key").1;
            return Ok(Expr { span, ..self.leaf(only, span)? });
        };
        let mut all = vec![];
        for (text, row) in rows {
            let kind = self.key_literal(&key, text, span)?;
            let value = self.leaf(row, span)?;
            all.push((Expr { ty: literal(&kind), kind, span: end }, Expr { span: end, ..value }));
        }
        let Some(first) = all.first().map(|r| r.1.ty) else { return err(span, "there is no such entry") };
        let Some(ty) = all.iter().try_fold(first, |ty, r| ty.or(r.1.ty)) else {
            return err(span, "the entries that this can give have different types");
        };
        let last = Box::new(all.pop().expect("not empty").1);
        Ok(Expr { kind: Kind::Pick(Box::new(key), all, last), ty, span })
    }

    /// One of the values that a key can have.
    fn key_literal(&self, key: &Expr, text: Rc<str>, span: Span) -> Res<Kind> {
        match key.ty {
            Ty::Int => Ok(Kind::Int(text.parse().expect("a place in a list"))),
            _ => literal_of(&Node::Text(text), self.types).or_else(|why| err(span, why)),
        }
    }

    fn leaf(&self, row: Row, span: Span) -> Res<Expr> {
        match row {
            Row::Node(node) => {
                let kind = literal_of(&node, self.types).or_else(|why| err(span, why))?;
                Ok(Expr { ty: literal(&kind), kind, span })
            }
            Row::Bound(Bound::Var(v)) => Ok(Expr { kind: Kind::Var(v), ty: self.vars[v].ty, span }),
            Row::Bound(Bound::Unsupported(why)) => err(span, why),
            Row::Bound(Bound::List(..)) => err(span, LIST),
            Row::Bound(Bound::Keyed(..)) => err(span, KEYED),
            Row::Bound(Bound::Local(_)) => err(span, FUNCTION),
            Row::Bound(Bound::Maybe(..)) => err(span, "a value that may be missing cannot be looked up with a key yet"),
            Row::Bound(b @ (Bound::At(..) | Bound::Item(..) | Bound::Value(_) | Bound::Is(..))) => match self.copy(&b, span) {
                Tree::One(e) => Ok(Expr { span, ..e }),
                _ => unreachable!("a single value"),
            },
            Row::Bound(Bound::Table(t)) => self.leaf(Row::Node(t.node.clone()), span),
            Row::Bound(Bound::Object(_)) => err(span, "this gives an object; use one of its fields"),
        }
    }

    /// Everything that `e` can be: one row for each text that the key can have.
    fn rows(&mut self, e: &js::Expression) -> Res<(Option<Expr>, Vec<(Rc<str>, Row)>)> {
        let e = e.bare();
        let span = e.span();
        let (object, step) = match e {
            js::Expression::StaticMemberExpression(m) if !m.optional => {
                (&m.object, Step::Entry(m.property.name.to_string()))
            }
            js::Expression::ComputedMemberExpression(m) if !m.optional => {
                (&m.object, table::index(m.expression.bare()))
            }
            js::Expression::Identifier(_) | js::Expression::ArrayExpression(_) | js::Expression::ObjectExpression(_) => {
                let row = match (self.table(e)?, self.place(e)?) {
                    (Some(t), _) => Row::Node(t.node.clone()),
                    (None, Some(b)) => Row::Bound(b),
                    (None, None) => return self.expr(e).and_then(|e| err(e.span, "only objects have fields")),
                };
                return Ok((None, vec![("".into(), row)]));
            }
            _ => return err(span, "this expression is outside the verified subset"),
        };
        let (key, rows) = self.rows(object)?;
        if let Step::Entry(name) = step {
            let rows = rows.into_iter().map(|(k, row)| Ok((k, self.step(&row, &name, span)?))).collect::<Res<_>>()?;
            return Ok((key, rows));
        }
        let js::Expression::ComputedMemberExpression(m) = e else { unreachable!("the only step without a name") };
        if key.is_some() {
            return err(span, "only one key can be a variable here");
        }
        let of = rows.into_iter().next().expect("one row without a key").1;
        let key = self.expr(&m.expression)?;
        if let (Ty::Int, Row::Node(Node::List(all))) = (key.ty, &of) {
            if all.is_empty() {
                return err(span, "there is nothing in this list");
            }
            // The place is proved to be in the list.
            let key = Expr { kind: Kind::Place(Box::new(key), Entries::First(all.len() as i64)), ty: Ty::Int, span };
            self.computed.extend(can_fail(&key.kind).map(|what| (what, key.span)));
            return Ok((Some(key), all.iter().enumerate().map(|(i, n)| (i.to_string().into(), Row::Node(n.clone()))).collect()));
        }
        if let (Ty::Int, Row::Node(Node::Object(all))) = (key.ty, &of) {
            let is_place = |name: &str| name.parse::<i64>().is_ok_and(|n| n.to_string() == name && (-MAX_SAFE..=MAX_SAFE).contains(&n));
            let all: Vec<_> = all.iter().filter(|e| is_place(&e.0)).collect();
            if all.is_empty() {
                return err(span, "this object has no entries with a whole number as their name");
            }
            // The number is proved to be one of the names.
            let names = all.iter().map(|e| e.0.parse().expect("just seen")).collect();
            let key = Expr { kind: Kind::Place(Box::new(key), Entries::These(names)), ty: Ty::Int, span };
            self.computed.extend(can_fail(&key.kind).map(|what| (what, key.span)));
            return Ok((Some(key), all.into_iter().map(|(name, n)| (name.as_str().into(), Row::Node(n.clone()))).collect()));
        }
        let Ty::Text(_) = key.ty else {
            return err(key.span, "a number as a key has to be a literal here");
        };
        if key.ty == ANY_TEXT {
            return err(key.span, "this can be any `string`; give it a type with the texts that are keys here, such as `\"a\" | \"b\"`");
        }
        let texts: Vec<Rc<str>> = key.ty.members().into_iter().map(|i| self.types.known(i)).collect();
        let rows = texts
            .into_iter()
            .map(|t| {
                let row = self.step(&of, &t, span)?;
                Ok((t, row))
            })
            .collect::<Res<_>>()?;
        Ok((Some(key), rows))
    }

    fn step(&self, of: &Row, name: &str, span: Span) -> Res<Row> {
        match of {
            Row::Bound(Bound::Table(t)) => self.step(&Row::Node(t.node.clone()), name, span),
            Row::Bound(b) => self.field(b, name, span).map(Row::Bound),
            Row::Node(node @ (Node::Object(_) | Node::List(_))) => match node.entry(name) {
                Some(n) => Ok(Row::Node(n)),
                None => err(span, format!("there is no `{name}` here")),
            },
            Row::Node(Node::Unknown) => err(span, literal_of(&Node::Unknown, self.types).expect_err("not a value")),
            Row::Node(Node::Text(s)) if name == "length" => Ok(Row::Node(Node::Int(length_of(&s)))),
            Row::Node(node @ Node::Set(_)) => err(span, literal_of(node, self.types).expect_err("not a value")),
            Row::Node(_) => err(span, "only objects have fields"),
        }
    }

    /// `LIST.some(x => ...)` and `LIST.every(x => ...)`: the condition is written out
    /// for each item, and only computed until the answer is known.
    fn each_known(&mut self, list: &js::Expression, some: bool, c: &js::CallExpression) -> Res<Expr> {
        const FORM: &str = "a function such as `item => item === x`, written in place, is supported here";
        let (key, lists) = self.lists(list, false)?;
        self.unpatched(c.span)?;
        let [f] = c.arguments.as_slice() else { return err(c.span, FORM) };
        let js::Expression::ArrowFunctionExpression(f) = argument(f)?.bare() else { return err(c.span, FORM) };
        let (names, body) = match (f.params.items.as_slice(), value_of(f)) {
            (names @ ([_] | [_, _]), Some(body)) if !f.r#async && f.type_parameters.is_none() && f.params.rest.is_none() => (names, body),
            _ => return err(f.span, FORM),
        };
        if lists.iter().any(|l| l.1.len() > 64) {
            return err(c.span, "a constant list with more than 64 items cannot be looked through here");
        }
        let copies = self.more_copies(lists.iter().map(|l| l.1.len()).sum::<usize>().max(1), c.span)?;
        let before = std::mem::replace(&mut self.copies, copies);
        let out: Res<Vec<_>> = lists.into_iter().map(|(text, all)| Ok((text, self.written_out(&all, some, names, body, c.span)?))).collect();
        self.copies = before;
        self.of_key(key, out?, c.span)
    }

    /// The constant list that this is, or one for each text that the key can have.
    #[allow(clippy::type_complexity)]
    fn lists(&mut self, list: &js::Expression, set: bool) -> Res<(Option<Expr>, Vec<(Rc<str>, Rc<[Node]>)>)> {
        let (key, rows) = self.rows(list)?;
        let lists: Option<Vec<_>> = rows.into_iter().map(|(text, row)| match row {
            Row::Node(Node::List(all)) if !set => Some((text, all)),
            Row::Node(Node::Set(all)) if set => Some((text, all)),
            _ => None,
        }).collect();
        match lists.filter(|l| !l.is_empty()) {
            Some(lists) => {
                self.sets.set(self.sets.get() || set);
                Ok((key, lists))
            }
            None => err(list.span(), if set { "only a constant `new Set([...])` can be asked with `has`" } else { "only a constant list can be searched" }),
        }
    }

    /// The answer for the list that the key leads to.
    fn of_key(&self, key: Option<Expr>, mut all: Vec<(Rc<str>, Expr)>, span: Span) -> Res<Expr> {
        let end = Span::new(span.end, span.end);
        let last = all.pop().expect("at least one list").1;
        let Some(key) = key else { return Ok(Expr { span, ..last }) };
        let ty = last.ty;
        let rows = all.into_iter().map(|(text, e)| {
            let kind = self.key_literal(&key, text, span)?;
            Ok((Expr { ty: literal(&kind), kind, span: end }, Expr { span: end, ..e }))
        }).collect::<Res<_>>()?;
        Ok(Expr { kind: Kind::Pick(Box::new(key), rows, Box::new(Expr { span: end, ..last })), ty, span })
    }

    /// How many there are if each of those so far is written out this often.
    fn more_copies(&mut self, times: usize, span: Span) -> Res<usize> {
        let copies = self.copies * times;
        if copies > MAX_COPIES {
            return err(span, format!("constant lists in each other cannot be looked through here if that makes more than {MAX_COPIES} combinations"));
        }
        self.most_copies = self.most_copies.max(copies);
        Ok(copies)
    }

    fn written_out(&mut self, all: &[Node], some: bool, names: &[js::FormalParameter], body: &js::Expression, span: Span) -> Res<Expr> {
        const FORM: &str = "only plain names without a default value are supported here";
        let end = Span::new(span.end, span.end);
        let mut tests = vec![];
        for (i, node) in all.iter().enumerate() {
            // Names may hide others that are further out.
            self.scopes.push(Scope::new());
            let mut scope = Scope::new();
            for (p, n) in names.iter().zip(0..) {
                let id = match &p.pattern {
                    js::BindingPattern::BindingIdentifier(id) if p.initializer.is_none() => id,
                    _ => {
                        self.scopes.pop();
                        return err(p.span, FORM);
                    }
                };
                if let Err(e) = self.can_bind(id.name.as_str(), id.span) {
                    self.scopes.pop();
                    return Err(e);
                }
                let node = if n == 0 { node.clone() } else { Node::Int(i as i64) };
                scope.insert(id.name.to_string(), Some(Bound::Table(Rc::new(Table::of(node)))));
            }
            *self.scopes.last_mut().expect("just added") = scope;
            let test = self.test(body);
            self.scopes.pop();
            tests.push(test?);
        }
        let last = tests.pop().unwrap_or(Expr { kind: Kind::Bool(!some), ty: Ty::Bool, span: end });
        let all = tests.into_iter().rev().fold(last, |rest, test| {
            let kind = if some { Kind::Or(Box::new(test), Box::new(rest)) } else { Kind::And(Box::new(test), Box::new(rest)) };
            Expr { kind, ty: Ty::Bool, span: end }
        });
        Ok(Expr { span, ..all })
    }

    /// `LIST.indexOf(x)` and `LIST.includes(x)`.
    fn search(&mut self, list: &js::Expression, name: &str, c: &js::CallExpression) -> Res<Expr> {
        let place = match name {
            "indexOf" => true,
            "includes" | "has" => false,
            "some" | "every" => return self.each_known(list, name == "some", c),
            _ => return err(c.span, "of a constant list only `indexOf`, `includes`, `some` and `every` can be called"),
        };
        let (key, lists) = self.lists(list, name == "has")?;
        let [x] = c.arguments.as_slice() else { return err(c.span, format!("`{name}` takes one value here")) };
        let x = Box::new(self.expr(argument(x)?)?);
        if key.is_some() {
            let (mut size, mut calls) = (0, false);
            x.walk(&mut |e| {
                size += 1;
                calls |= matches!(e.kind, Kind::Call(..)) || e.kind.goes_through().is_some();
            });
            // It is written out for each list.
            if calls || size > 16 {
                return err(x.span, "give this a name first: `const x = ...;`");
            }
        }
        let end = Span::new(c.span.end, c.span.end);
        let (ty, last) = if place { (Ty::Int, Kind::Int(-1)) } else { (Ty::Bool, Kind::Bool(false)) };
        let mut found = vec![];
        for (text, all) in lists {
            let mut rows = vec![];
            for (i, item) in all.iter().enumerate() {
                let kind = literal_of(item, self.types).or_else(|why| err(list.span(), why))?;
                let item = Expr { ty: literal(&kind), kind, span: end };
                self.comparable(&item, &x)?;
                let found = if place { Kind::Int(i as i64) } else { Kind::Bool(true) };
                rows.push((item, Expr { kind: found, ty, span: end }));
            }
            let last = Box::new(Expr { kind: last.clone(), ty, span: end });
            found.push((text, Expr { kind: Kind::Pick(x.clone(), rows, last), ty, span: end }));
        }
        self.of_key(key, found, c.span)
    }

    /// What `${...}` makes of a value.
    fn in_text(&self, e: Expr) -> Res<Expr> {
        let end = Span::new(e.span.end, e.span.end);
        match (&e.kind, e.ty) {
            (_, Ty::Text(_)) => Ok(e),
            (Kind::Int(n), _) => {
                let Some(i) = self.types.text(&n.to_string()) else { return err(e.span, types::TOO_MANY_TEXTS) };
                Ok(Expr { kind: Kind::Text(i, self.types.known(i)), ty: Ty::Text(1 << i), span: end })
            }
            // `DAYS[i]`: then it is one of these texts.
            (Kind::Pick(key, rows, last), Ty::Int)
                if rows.len() < 20 && rows.iter().map(|r| &r.1).chain([&**last]).all(|v| matches!(v.kind, Kind::Int(_))) =>
            {
                let rows = rows.iter().map(|(k, v)| Ok((k.clone(), self.in_text(v.clone())?))).collect::<Res<Vec<_>>>()?;
                let last = self.in_text((**last).clone())?;
                Ok(Expr { span: e.span, ty: ANY_TEXT, kind: Kind::Pick(key.clone(), rows, Box::new(last)) })
            }
            (_, Ty::Int) => Ok(Expr { span: e.span, ty: ANY_TEXT, kind: Kind::Digits(Box::new(e)) }),
            (_, Ty::Bool) => {
                let [yes, no] = ["true", "false"].map(|s| self.types.text(s));
                let (Some(yes), Some(no)) = (yes, no) else { return err(e.span, types::TOO_MANY_TEXTS) };
                let text = |i| Box::new(Expr { kind: Kind::Text(i, self.types.known(i)), ty: Ty::Text(1 << i), span: end });
                Ok(Expr { span: e.span, ty: Ty::Text(1 << yes | 1 << no), kind: Kind::Ite(Box::new(e), text(yes), text(no)) })
            }
            _ => err(e.span, "this cannot be put into a text here"),
        }
    }

    /// The value of this if it is a text.
    fn text(&mut self, e: &js::Expression) -> Option<Expr> {
        self.expr(e).ok().filter(|e| matches!(e.ty, Ty::Text(_)))
    }

    /// `text[i]` and `text.charAt(i)`
    fn letter(&mut self, outside: Outside, whole: Expr, place: Expr, span: Span) -> Res<Expr> {
        self.want(&place, Ty::Int)?;
        // Others are never empty.
        if self.types.text("").is_none() {
            return err(span, types::TOO_MANY_TEXTS);
        }
        Ok(Expr { kind: Kind::Letter(outside, Box::new(whole), Box::new(place)), ty: ANY_TEXT, span })
    }

    /// `text.slice(from, to)`, and `text.substring(from, to)`, which takes 0 for places
    /// below it, and the smaller place first.
    fn slice(&mut self, whole: Expr, substring: bool, c: &js::CallExpression) -> Res<Expr> {
        // Others are never empty.
        if self.types.text("").is_none() {
            return err(c.span, types::TOO_MANY_TEXTS);
        }
        let mut places = vec![];
        for a in &c.arguments {
            places.push(self.typed(argument(a)?, Ty::Int)?);
        }
        let int = |kind| Expr { kind, ty: Ty::Int, span: c.span };
        let zero = || int(Kind::Int(0));
        let mut places = places.into_iter();
        let (from, to) = (places.next().unwrap_or_else(zero), places.next());
        let (from, to) = match (substring, to) {
            (false, to) => (from, to),
            (true, None) => (int(Kind::Max(vec![zero(), from])), None),
            (true, Some(to)) => {
                let (low, high) = (int(Kind::Min(vec![from.clone(), to.clone()])), int(Kind::Max(vec![zero(), from, to])));
                (int(Kind::Max(vec![zero(), low])), Some(high))
            }
        };
        Ok(Expr { kind: Kind::Slice(Box::new(whole), Box::new(from), to.map(Box::new)), ty: ANY_TEXT, span: c.span })
    }

    /// Nobody may have replaced what makes texts and numbers of values.
    fn converting(&self, span: Span) -> Res<()> {
        self.converts.set(true);
        self.relies.set(true);
        if self.constants.globals || self.constants.patched {
            return err(span, "this file may replace a part of `String`, `Number` or `Object`, so they cannot be used here");
        }
        Ok(())
    }

    /// The same for `toString`.
    fn by_method(&self, name: &str, span: Span) -> Res<()> {
        self.methods.set(true);
        self.converting(span)?;
        if self.constants.given {
            return err(span, format!("this file may replace the methods of `String` or `Number`, so `{name}` cannot be used here{}", if name == "toString" { "; write `String(...)` instead" } else { "" }));
        }
        Ok(())
    }

    /// `String(n)`
    fn whole_text(&self, e: Expr, span: Span) -> Res<Expr> {
        // Others are never empty.
        if self.types.text("").is_none() {
            return err(span, types::TOO_MANY_TEXTS);
        }
        // To TypeScript it can be any text.
        Ok(Expr { ty: ANY_TEXT, ..self.in_text(e)? })
    }

    /// `a + b` where at least one is a text, which makes a text of the other.
    fn concat(&self, a: Expr, b: Expr, span: Span) -> Res<Expr> {
        let (a, b) = (self.in_text(a)?, self.in_text(b)?);
        // Others are never empty.
        if self.types.text("").is_none() {
            return err(span, types::TOO_MANY_TEXTS);
        }
        if let (Kind::Text(i, _), Kind::Text(j, _)) = (&a.kind, &b.kind) {
            let both = format!("{}{}", self.types.known(*i), self.types.known(*j));
            let Some(i) = self.types.text(&both) else { return err(span, types::TOO_MANY_TEXTS) };
            return Ok(Expr { kind: Kind::Text(i, both.into()), ty: Ty::Text(1 << i), span: Span::new(span.end, span.end) });
        }
        Ok(Expr { kind: Kind::Concat(Box::new(a), Box::new(b)), ty: ANY_TEXT, span })
    }

    /// A part of a text. `m < 10 ? "0" + m : m` can be a text or a number.
    fn part(&mut self, e: &js::Expression) -> Res<Expr> {
        let js::Expression::ConditionalExpression(c) = e.bare() else { return self.expr(e) };
        let (test, a, b) = (self.test(&c.test)?, self.part(&c.consequent)?, self.part(&c.alternate)?);
        let (a, b) = match (a.ty, b.ty) {
            (Ty::Text(_), Ty::Int) => (a, self.in_text(b)?),
            (Ty::Int, Ty::Text(_)) => (self.in_text(a)?, b),
            _ => return self.expr(e),
        };
        let ty = match (a.ty, b.ty) {
            (Ty::Text(x), Ty::Text(y)) => Ty::Text(x | y),
            _ => unreachable!("both are texts now"),
        };
        Ok(Expr { kind: Kind::Ite(Box::new(test), Box::new(a), Box::new(b)), ty, span: e.span() })
    }

    /// `item-${n}`
    fn template(&mut self, t: &js::TemplateLiteral) -> Res<Expr> {
        let mut all: Option<Expr> = None;
        for (n, part) in t.quasis.iter().enumerate() {
            let cooked = part.value.cooked.as_ref().filter(|_| !part.lone_surrogates);
            let Some(cooked) = cooked else { return err(part.span, HALF) };
            let mut next = vec![];
            if !cooked.is_empty() || n == 0 {
                let Some(i) = self.types.text(cooked) else { return err(part.span, types::TOO_MANY_TEXTS) };
                next.push(Expr { kind: Kind::Text(i, self.types.known(i)), ty: Ty::Text(1 << i), span: Span::new(part.span.end, part.span.end) });
            }
            if let Some(e) = t.expressions.get(n) {
                next.push(self.part(e)?);
            }
            for e in next {
                all = Some(match all {
                    // Nothing is before it.
                    Some(Expr { kind: Kind::Text(i, _), .. }) if matches!(e.ty, Ty::Text(_)) && self.types.known(i).is_empty() => e,
                    Some(before) => self.concat(before, e, t.span)?,
                    None => e,
                });
            }
        }
        let all = all.expect("at least one part");
        // What else has no other part keeps its place, which says where it fails.
        Ok(if let Kind::Text(..) = all.kind { Expr { span: t.span, ..all } } else { all })
    }

    fn binary(&mut self, b: &js::BinaryExpression) -> Res<Expr> {
        use BinaryOperator as Op;
        let arith = match b.operator {
            Op::Addition => Some(Arith::Add),
            Op::Subtraction => Some(Arith::Sub),
            Op::Multiplication => Some(Arith::Mul),
            _ => None,
        };
        let cmp = match b.operator {
            Op::StrictEquality => Some(Cmp::Eq),
            Op::StrictInequality => Some(Cmp::Ne),
            Op::LessThan => Some(Cmp::Lt),
            Op::LessEqualThan => Some(Cmp::Le),
            Op::GreaterThan => Some(Cmp::Gt),
            Op::GreaterEqualThan => Some(Cmp::Ge),
            _ => None,
        };
        if let Some(op) = arith {
            let mut one = |e| if op == Arith::Add { self.part(e) } else { self.expr(e) };
            let (x, y) = (one(&b.left)?, one(&b.right)?);
            if op == Arith::Add && [x.ty, y.ty].iter().any(|t| matches!(t, Ty::Text(_))) {
                return self.concat(x, y, b.span);
            }
            self.want(&x, Ty::Int)?;
            self.want(&y, Ty::Int)?;
            let kind = Kind::Arith(op, Box::new(x), Box::new(y));
            return Ok(Expr { kind, ty: Ty::Int, span: b.span });
        }
        if b.operator == Op::Remainder {
            let kind = Kind::Div(Div::Rem, self.boxed(&b.left, Ty::Int)?, self.boxed(&b.right, Ty::Int)?);
            return Ok(Expr { kind, ty: Ty::Int, span: b.span });
        }
        let loose = matches!(b.operator, Op::Equality | Op::Inequality);
        if loose || matches!(cmp, Some(Cmp::Eq | Cmp::Ne)) {
            let equal = matches!(b.operator, Op::Equality | Op::StrictEquality);
            if let Some(e) = self.presence(b, loose, equal)? {
                return Ok(e);
            }
        }
        if let Some(op) = cmp {
            let l = self.expr(&b.left)?;
            if !matches!(op, Cmp::Eq | Cmp::Ne) {
                self.want(&l, Ty::Int)?;
            }
            let r = self.expr(&b.right)?;
            self.comparable(&l, &r)?;
            return Ok(Expr { kind: Kind::Cmp(op, Box::new(l), Box::new(r)), ty: Ty::Bool, span: b.span });
        }
        if let Some(op) = bits(b.operator) {
            let (x, y) = (self.typed(&b.left, Ty::Int)?, self.typed(&b.right, Ty::Int)?);
            let kind = match (&x.kind, &y.kind) {
                (Kind::Int(x), Kind::Int(y)) => Kind::Int(op.of((*x).into(), (*y).into())),
                _ => Kind::Bits(op, Box::new(x), Box::new(y)),
            };
            return Ok(Expr { kind, ty: Ty::Int, span: b.span });
        }
        err(
            b.span,
            match b.operator {
                Op::Division => "`/` may give a fraction; use `idiv(a, b)` or `Math.floor(a / b)`",
                Op::Equality => "use `===` instead of `==`",
                Op::Inequality => "use `!==` instead of `!=`",
                _ => "this operator is outside the verified subset",
            },
        )
    }

    fn call(&mut self, c: &js::CallExpression) -> Res<Expr> {
        if let Some(f) = self.local_callee(c)? {
            return match self.call_local(&f, c, true)? {
                Tree::One(e) => Ok(e),
                Tree::Maybe(_, there, value) if matches!(*value, Tree::One(_)) => {
                    let Tree::One(value) = *value else { unreachable!("just seen") };
                    Ok(needs(there, value, c.span))
                }
                _ => err(c.span, NAME_IT),
            };
        }
        if c.optional || c.type_arguments.is_some() {
            return err(c.span, "this form of call is not supported");
        }
        if let js::Expression::StaticMemberExpression(m) = &c.callee {
            if let js::Expression::Identifier(o) = &m.object
                && o.name == "Math"
                && !m.optional
            {
                return self.math(m.property.name.as_str(), c);
            }
            if let Some((name, keys, _)) = self.keyed(c)? {
                let end = Span::new(c.span.end, c.span.end);
                if name == "get" {
                    return match self.optional_call(c)? {
                        Some(Optional::Maybe(_, there, Some(value))) => Ok(needs(there, value, c.span)),
                        _ => err(c.span, "an object cannot be used here; use its fields"),
                    };
                }
                let Bound::List(length, _) = &keys else { unreachable!("made as a list") };
                let upto = Expr { kind: Kind::Var(*length), ty: Ty::Int, span: end };
                let first = self.first("includes", &keys, upto, c)?;
                return Ok(Expr { span: c.span, ..if self.for_item { first } else { found_at(&first, end) } });
            }
            if let Some((name, list, upto)) = self.on_list(c)? {
                let negated = match name {
                    "reduce" => return self.reduce(&list, upto, c),
                    "join" => return self.glue(&list, &upto, c),
                    "every" => false,
                    "some" => true,
                    "findIndex" | "indexOf" => return self.first(name, &list, upto, c),
                    "includes" => {
                        let end = Span::new(c.span.end, c.span.end);
                        let first = self.first(name, &list, upto, c)?;
                        if self.for_item {
                            return Ok(Expr { span: c.span, ..first });
                        }
                        return Ok(Expr { span: c.span, ..found_at(&first, end) });
                    }
                    "find" | "at" => match self.optional_call(c)? {
                        Some(Optional::Maybe(_, there, Some(value))) => return Ok(needs(there, value, c.span)),
                        _ => return err(c.span, "an object cannot be used here; use its fields"),
                    },
                    _ => return err(c.span, LIST),
                };
                let (length, upto, place, mut holds) = self.about_items(&list, upto, c)?;
                let boolean = |kind| Expr { kind, ty: Ty::Bool, span: c.span };
                if negated {
                    let end = Span::new(holds.span.end, holds.span.end);
                    holds = Box::new(Expr { kind: Kind::Not(holds), ty: Ty::Bool, span: end });
                }
                let every = Kind::Every(length, upto, place, holds);
                return Ok(match negated {
                    false => boolean(every),
                    true => {
                        let end = Span::new(c.span.end, c.span.end);
                        boolean(Kind::Not(Box::new(Expr { kind: every, ty: Ty::Bool, span: end })))
                    }
                });
            }
            if let Some(at) = Where::ALL.into_iter().find(|w| w.method() == m.property.name)
                && !m.optional
                && let Ok(whole) = self.expr(&m.object)
                && let Ty::Text(_) = whole.ty
            {
                self.by_method(at.method(), c.span)?;
                let [part] = c.arguments.as_slice() else {
                    return err(c.span, format!("`{}` of a text takes one text here", at.method()));
                };
                let part = self.expr(argument(part)?)?;
                self.want(&part, ANY_TEXT)?;
                // Others are never empty.
                if self.types.text("").is_none() {
                    return err(c.span, types::TOO_MANY_TEXTS);
                }
                if let (Kind::Text(i, _), Kind::Text(j, _)) = (&whole.kind, &part.kind) {
                    return Ok(Expr { kind: Kind::Bool(at.holds(&self.types.known(*i), &self.types.known(*j))), ty: Ty::Bool, span: c.span });
                }
                return Ok(Expr { kind: Kind::Within(at, Box::new(whole), Box::new(part)), ty: Ty::Bool, span: c.span });
            }
            if let Some(how) = Change::ALL.into_iter().find(|w| w.method() == m.property.name)
                && !m.optional
                && c.arguments.is_empty()
                && let Some(e) = self.text(&m.object)
            {
                self.by_method(how.method(), c.span)?;
                // Others are never empty.
                if self.types.text("").is_none() {
                    return err(c.span, types::TOO_MANY_TEXTS);
                }
                return Ok(Expr { kind: Kind::Changed(how, Box::new(e)), ty: ANY_TEXT, span: c.span });
            }
            if let Some(at) = [("padStart", Where::Start), ("padEnd", Where::End)].iter().find(|w| w.0 == m.property.name).map(|w| w.1)
                && !m.optional
                && let [length, fill @ ..] = c.arguments.as_slice()
                && fill.len() < 2
                && let Some(whole) = self.text(&m.object)
            {
                self.by_method(m.property.name.as_str(), c.span)?;
                let length = self.expr(argument(length)?)?;
                self.want(&length, Ty::Int)?;
                let fill = match fill.first() {
                    None => self.types.text(" ").map(|i| (i, " ".into())),
                    Some(f) => match self.expr(argument(f)?)?.kind {
                        Kind::Text(i, t) if t.is_ascii() && !t.is_empty() => Some((i, t)),
                        _ => return err(f.span(), "what fills the text has to be written here, in plain letters, digits and signs, such as `\"0\"`"),
                    },
                };
                // Others are never empty.
                let (Some(fill), Some(_)) = (fill, self.types.text("")) else { return err(c.span, types::TOO_MANY_TEXTS) };
                return Ok(Expr { kind: Kind::Pad(at, Box::new(whole), Box::new(length), fill), ty: ANY_TEXT, span: c.span });
            }
            if m.property.name == "charAt"
                && !m.optional
                && let [place] = c.arguments.as_slice()
                && let Some(whole) = self.text(&m.object)
            {
                self.by_method("charAt", c.span)?;
                let place = self.expr(argument(place)?)?;
                return self.letter(Outside::Empty, whole, place, c.span);
            }
            if m.property.name == "repeat"
                && !m.optional
                && let [times] = c.arguments.as_slice()
                && let Some(whole) = self.text(&m.object)
            {
                self.by_method("repeat", c.span)?;
                // Others are never empty.
                if self.types.text("").is_none() {
                    return err(c.span, types::TOO_MANY_TEXTS);
                }
                let times = self.boxed(argument(times)?, Ty::Int)?;
                return Ok(Expr { kind: Kind::Repeat(Box::new(whole), times), ty: ANY_TEXT, span: c.span });
            }
            if let name @ ("replace" | "replaceAll") = m.property.name.as_str()
                && !m.optional
                && let [old, new] = c.arguments.as_slice()
                && let Some(whole) = self.text(&m.object)
            {
                self.by_method(name, c.span)?;
                let mut both = vec![];
                for a in [old, new] {
                    let a = argument(a)?;
                    match self.expr(a) {
                        // `$&` and the like mean something there.
                        Ok(Expr { kind: Kind::Text(i, t), .. }) if !t.contains('$') => both.push((i, t)),
                        _ => return err(a.span(), format!("`{name}` is only supported with two texts that are written here, without `$`")),
                    }
                }
                let (Some(new), Some(old)) = (both.pop(), both.pop()) else { unreachable!("two of them") };
                if old.1.is_empty() {
                    return err(c.span, "replacing the empty text is not supported");
                }
                if self.types.text("").is_none() {
                    return err(c.span, types::TOO_MANY_TEXTS);
                }
                return Ok(Expr { kind: Kind::Swap(name == "replaceAll", Box::new(whole), old, new), ty: ANY_TEXT, span: c.span });
            }
            if m.property.name == "indexOf"
                && !m.optional
                && let [part] = c.arguments.as_slice()
                && let Some(whole) = self.text(&m.object)
            {
                self.by_method("indexOf", c.span)?;
                // Others are never empty.
                if self.types.text("").is_none() {
                    return err(c.span, types::TOO_MANY_TEXTS);
                }
                let part = self.typed(argument(part)?, ANY_TEXT)?;
                return Ok(Expr { kind: Kind::IndexOf(Box::new(whole), Box::new(part)), ty: Ty::Int, span: c.span });
            }
            if let name @ ("slice" | "substring") = m.property.name.as_str()
                && !m.optional
                && c.arguments.len() < 3
                && let Some(whole) = self.text(&m.object)
            {
                self.by_method(name, c.span)?;
                return self.slice(whole, name == "substring", c);
            }
            if m.property.name == "toString" && c.arguments.is_empty() && !m.optional && (self.table(&m.object)?.is_none() || self.expr(&m.object).is_ok()) {
                self.by_method("toString", c.span)?;
                let e = self.expr(&m.object)?;
                return self.whole_text(e, c.span);
            }
            if self.table(&m.object)?.is_some() && !m.optional {
                return self.search(&m.object, m.property.name.as_str(), c);
            }
            let split = |e: &js::Expression| matches!(e.bare(), js::Expression::CallExpression(c) if splits(c).is_some());
            if splits(c).is_some() || split(&m.object) {
                return err(c.span, "give the new list a name first: `const parts = text.split(...)`");
            }
            return err(c.span, "this method is not supported here");
        }
        let Some(name) = callee(c) else { return err(c.span, "this form of call is not supported") };
        if let ("String" | "Number", [a]) = (name, c.arguments.as_slice())
            && !self.skipped.iter().any(|s| s == name)
        {
            self.converting(c.span)?;
            let e = self.expr(argument(a)?)?;
            let end = Span::new(c.span.end, c.span.end);
            return match (name, e.ty) {
                ("String", _) => self.whole_text(e, c.span),
                ("Number", Ty::Int) => Ok(e),
                ("Number", Ty::Bool) => {
                    let int = |n| Box::new(Expr { kind: Kind::Int(n), ty: Ty::Int, span: end });
                    Ok(Expr { kind: Kind::Ite(Box::new(e), int(1), int(0)), ty: Ty::Int, span: c.span })
                }
                _ => err(c.span, "a text cannot be made a number here"),
            };
        }
        match name {
            "idiv" => {
                self.imported(&c.callee)?;
                let [a, b] = c.arguments.as_slice() else { return err(c.span, "`idiv` takes two values") };
                let kind = Kind::Div(
                    Div::Trunc,
                    self.boxed(argument(a)?, Ty::Int)?,
                    self.boxed(argument(b)?, Ty::Int)?,
                );
                Ok(Expr { kind, ty: Ty::Int, span: c.span })
            }
            "isInt" => {
                self.imported(&c.callee)?;
                Ok(Expr { kind: Kind::IsInt(self.ints(c)?), ty: Ty::Bool, span: c.span })
            }
            _ => {
                let (i, args) = self.arguments(c)?;
                match self.sigs[i].ret {
                    Type::Plain(ty) => Ok(Expr { kind: Kind::Call(i, args, 0), ty, span: c.span }),
                    _ => match self.optional_call(c)? {
                        Some(Optional::Maybe(_, there, Some(value))) => Ok(needs(there, value, c.span)),
                        _ => err(c.span, NAME_IT),
                    },
                }
            }
        }
    }

    /// The contracted function that is called, and a value for all it takes.
    fn arguments(&mut self, c: &js::CallExpression) -> Res<(usize, Vec<Expr>)> {
        if c.optional || c.type_arguments.is_some() {
            return err(c.span, "this form of call is not supported");
        }
        let Some(name) = callee(c) else { return err(c.span, "this form of call is not supported") };
        if self.lookup(name, c.span)?.is_some() {
            return err(c.span, format!("`{name}` is not a function"));
        }
        {
            {
                let Some(&i) = self.index.get(name) else {
                    return err(
                        c.span,
                        if let Some(why) = self.unusable.get(name) {
                            format!("`{name}` cannot be called: {why}")
                        } else if self.skipped.iter().any(|s| s == name) {
                            format!("`{name}` has no contract; give it `requires`/`ensures` to call it here")
                        } else {
                            format!("`{name}` is not a contracted function in this file")
                        },
                    );
                };
                if self.in_contract {
                    return err(c.span, "function calls inside contracts are not supported yet");
                }
                let sigs = self.sigs;
                let sig = &sigs[i];
                if self.for_item && sig.params.iter().any(|p| has_list(&p.0)) {
                    return err(c.span, "a function that takes a list cannot be called for each item of a list yet");
                }
                let most = sig.params.len();
                let needed = |p: &(Type, Option<Kind>)| p.1.is_none() && !matches!(p.0, Type::Maybe(Absent::Undefined, _));
                let least = sig.params.iter().rposition(needed).map_or(0, |i| i + 1);
                if !(least..=most).contains(&c.arguments.len()) {
                    let count = if least == most { most.to_string() } else { format!("{least} to {most}") };
                    return err(c.span, format!("`{name}` takes {count} arguments"));
                }
                let mut args = vec![];
                for (a, (ty, default)) in c.arguments.iter().zip(&sig.params) {
                    let a = argument(a)?;
                    match ty {
                        Type::Plain(ty) if default.is_some() => {
                            let default = default.clone().expect("just asked");
                            let a = self.given_or_default(a, *ty, default)?;
                            args.push(a);
                        }
                        Type::Plain(ty) => args.push(self.typed(a, *ty)?),
                        ty => {
                            self.expected = Some(ty.clone());
                            let given = self.tree(a, None)?;
                            self.expected = None;
                            let text = path(a).unwrap_or_default();
                            self.pass(ty, given, &text, a.span(), &mut args)?;
                            let given = self.given.drain(..).map(|(n, span, why)| (i, n, span, why));
                            self.unsure.extend(given);
                        }
                    }
                }
                for (ty, default) in &sig.params[c.arguments.len()..] {
                    // Zero-width span: the value is not written here.
                    let span = Span::new(c.span.end, c.span.end);
                    match (default.clone(), ty) {
                        (Some(kind), _) => args.push(Expr { ty: literal(&kind), kind, span }),
                        (None, Type::Maybe(_, ty)) => absent(ty, span, &mut args),
                        (None, _) => unreachable!("counted above"),
                    }
                }
                self.computed.push((Failing::Call(i), c.span));
                Ok((i, args))
            }
        }
    }

    /// An argument for a parameter with a default value, which takes the place of
    /// `undefined`.
    fn given_or_default(&mut self, e: &js::Expression, ty: Ty, default: Kind) -> Res<Expr> {
        let span = e.span();
        let mut inner = e.bare();
        while let js::Expression::TSNonNullExpression(n) = inner {
            inner = n.expression.bare();
        }
        if matches!(inner, js::Expression::Identifier(_) | js::Expression::StaticMemberExpression(_) | js::Expression::ComputedMemberExpression(_) | js::Expression::ChainExpression(_)) {
            if let Some(Bound::Maybe(Absent::Undefined, there, value)) = self.place(inner)?
                && let (Tree::One(there), Tree::One(value)) = (self.copy(&there, span), self.copy(&value, span))
            {
                self.want(&value, ty)?;
                let default = Expr { ty: literal(&default), kind: default, span };
                return Ok(Expr { kind: Kind::Ite(Box::new(there), Box::new(value), Box::new(default)), ty, span });
            }
            return self.typed(e, ty);
        }
        let value = self.typed(e, ty)?;
        fn may_be_missing(e: &Expr) -> bool {
            match &e.kind {
                Kind::Needs(..) => true,
                Kind::Ite(_, a, b) => may_be_missing(a) || may_be_missing(b),
                _ => false,
            }
        }
        if may_be_missing(&value) {
            return err(span, "this may be `undefined`, and the parameter has a default value for that; name it first with `const`, or use `??`");
        }
        Ok(value)
    }

    fn ints(&mut self, c: &js::CallExpression) -> Res<Vec<Expr>> {
        let mut all = vec![];
        for a in &c.arguments {
            // `Math.max(...[a, b])`
            if let js::Argument::SpreadElement(s) = a
                && let js::Expression::ArrayExpression(list) = s.argument.bare()
            {
                self.unpatched(s.span)?;
                for e in &list.elements {
                    let Some(e) = e.as_expression() else { return err(e.span(), "only plain values are supported here") };
                    all.push(self.typed(e, Ty::Int)?);
                }
                continue;
            }
            if matches!(a, js::Argument::SpreadElement(_)) {
                return err(a.span(), "a long list has too many values for one call; use `list.reduce((most, x) => Math.max(most, x), start)`");
            }
            all.push(self.typed(argument(a)?, Ty::Int)?);
        }
        Ok(all)
    }

    /// `VAT` for `const VAT = 0.2`
    fn constant_fraction(&self, id: &js::IdentifierReference) -> Option<&ast::Real> {
        let free = matches!(self.lookup(id.name.as_str(), id.span), Ok(None));
        self.constants.fractions.get(id.name.as_str()).filter(|_| free)
    }

    /// Whether this can be a fraction: `a / b`, `0.2`, and sums and products of these.
    fn is_real(&self, e: &js::Expression) -> bool {
        use BinaryOperator as Op;
        match e.bare() {
            js::Expression::NumericLiteral(n) => n.value.fract() != 0.0,
            js::Expression::Identifier(id) => self.constant_fraction(id).is_some(),
            js::Expression::UnaryExpression(u) => u.operator == UnaryOperator::UnaryNegation && self.is_real(&u.argument),
            js::Expression::BinaryExpression(b) => match b.operator {
                Op::Division => true,
                Op::Addition | Op::Subtraction | Op::Multiplication => self.is_real(&b.left) || self.is_real(&b.right),
                _ => false,
            },
            _ => false,
        }
    }

    /// What is computed with fractions before it is rounded.
    fn real(&mut self, e: &js::Expression, whole: &mut Vec<Expr>) -> Res<ast::Real> {
        use ast::{Calc, Real};
        let e = e.bare();
        if !self.is_real(e) {
            whole.push(self.typed(e, Ty::Int)?);
            return Ok(Real::Whole(whole.len() - 1));
        }
        match e {
            js::Expression::Identifier(id) => Ok(self.constant_fraction(id).expect("just seen").clone()),
            js::Expression::NumericLiteral(n) => fraction(n).ok_or(()).or_else(|()| err(n.span, "a fraction has to be written with at most 12 digits here, such as `0.2`")),
            js::Expression::BinaryExpression(b) => {
                let op = match b.operator {
                    BinaryOperator::Addition => Calc::Add,
                    BinaryOperator::Subtraction => Calc::Sub,
                    BinaryOperator::Multiplication => Calc::Mul,
                    _ => Calc::Div,
                };
                let left = self.real(&b.left, whole)?;
                let right = self.real(&b.right, whole)?;
                // How far a difference is off says little about what is divided by it.
                fn has_sum(r: &Real) -> bool {
                    matches!(r, Real::Step(op, a, b) if matches!(op, Calc::Add | Calc::Sub) || has_sum(a) || has_sum(b))
                }
                if op == Calc::Div && has_sum(&right) {
                    return err(b.right.span(), "a sum with fractions cannot be what is divided by here");
                }
                Ok(Real::Step(op, Box::new(left), Box::new(right)))
            }
            js::Expression::UnaryExpression(u) => Ok(match self.real(&u.argument, whole)? {
                Real::Number(n, top, bottom) => Real::Number(-n, -top, bottom),
                other => Real::Step(Calc::Mul, Box::new(other), Box::new(Real::Number(-1.0, -1, 1))),
            }),
            _ => unreachable!("asked before"),
        }
    }

    fn math(&mut self, name: &str, c: &js::CallExpression) -> Res<Expr> {
        let kind = match name {
            "min" | "max" => {
                let v = self.ints(c)?;
                if v.is_empty() {
                    return err(c.span, "at least one value is required");
                }
                if name == "min" { Kind::Min(v) } else { Kind::Max(v) }
            }
            "abs" => {
                let [a] = c.arguments.as_slice() else { return err(c.span, "exactly one value is required") };
                Kind::Abs(self.boxed(argument(a)?, Ty::Int)?)
            }
            "trunc" | "floor" | "ceil" | "round" => {
                // `/` is only exact enough directly under a rounding call: for safe
                // integers the double quotient never crosses an integer boundary, and
                // for dividends up to 2^52 it never gets to a half either.
                let [a] = c.arguments.as_slice() else { return err(c.span, "exactly one value is required") };
                let op = match name {
                    "trunc" => Div::Trunc,
                    "floor" => Div::Floor,
                    "round" => Div::Round,
                    _ => Div::Ceil,
                };
                let a = argument(a)?.bare();
                match a {
                    js::Expression::BinaryExpression(b) if b.operator == BinaryOperator::Division && !self.is_real(&b.left) && !self.is_real(&b.right) => {
                        Kind::Div(op, self.boxed(&b.left, Ty::Int)?, self.boxed(&b.right, Ty::Int)?)
                    }
                    a if self.is_real(a) => {
                        let mut whole = vec![];
                        let real = self.real(a, &mut whole)?;
                        if real.steps() > ast::MOST_STEPS {
                            return err(c.span, "too much is computed with fractions here; round a part of it first");
                        }
                        Kind::Real(op, Rc::new(real), whole)
                    }
                    // It is whole already.
                    a => return self.typed(a, Ty::Int),
                }
            }
            "sign" => {
                let [a] = c.arguments.as_slice() else { return err(c.span, "exactly one value is required") };
                let a = self.typed(argument(a)?, Ty::Int)?;
                let end = Span::new(c.span.end, c.span.end);
                let int = |kind| Box::new(Expr { kind, ty: Ty::Int, span: end });
                let is = |op| Box::new(Expr { kind: Kind::Cmp(op, Box::new(a.clone()), int(Kind::Int(0))), ty: Ty::Bool, span: end });
                let or_zero = int(Kind::Ite(is(Cmp::Lt), int(Kind::Int(-1)), int(Kind::Int(0))));
                Kind::Ite(is(Cmp::Gt), int(Kind::Int(1)), or_zero)
            }
            _ => return err(c.span, format!("`Math.{name}` is not supported")),
        };
        Ok(Expr { kind, ty: Ty::Int, span: c.span })
    }
}

/// `0.2` or `-0.2`
fn constant_part(e: &js::Expression) -> Option<ast::Real> {
    match e.get_inner_expression() {
        js::Expression::NumericLiteral(n) if n.value.fract() != 0.0 => fraction(n),
        js::Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => match constant_part(&u.argument)? {
            ast::Real::Number(n, top, bottom) => Some(ast::Real::Number(-n, -top, bottom)),
            _ => None,
        },
        _ => None,
    }
}

/// `0.2` as 2 of 10.
fn fraction(n: &js::NumericLiteral) -> Option<ast::Real> {
    let raw = n.raw.as_ref()?.as_str();
    let (whole, part) = raw.split_once('.')?;
    let digits = format!("{whole}{part}");
    if digits.len() > 12 || part.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let (mut top, mut bottom) = (digits.parse::<i64>().ok()?, 10i64.pow(part.len() as u32));
    for by in [2, 5] {
        while top % by == 0 && bottom % by == 0 {
            (top, bottom) = (top / by, bottom / by);
        }
    }
    Some(ast::Real::Number(n.value, top, bottom))
}

/// Whether nothing after this statement in its list can run.
fn leaves(s: &js::Statement) -> bool {
    match s {
        js::Statement::ReturnStatement(_)
        | js::Statement::ThrowStatement(_)
        | js::Statement::ContinueStatement(_) => true,
        js::Statement::BlockStatement(b) => b.body.last().is_some_and(leaves),
        js::Statement::IfStatement(i) => leaves(&i.consequent) && i.alternate.as_ref().is_some_and(leaves),
        _ => false,
    }
}

const ITEMS: &str = "only the form `list.every(item => condition)` is supported here";
const SUMS: &str = "only sums such as `list.reduce((sum, item) => sum + item.price, 0)` are supported here; write other kinds as `for (const item of list) { ... }`";
const SET_OF: &str = "of `new Set(list)`, only `has` is supported here yet, and it cannot be passed on";
const KEYED: &str = "of a `Map` or `Set` that is given, only `get`, `has` and `size` are supported here, and it cannot be passed on yet";
const SLICE: &str = "only `list.slice(0, n)`, followed by `every`, `some`, `find`, `includes`, `reduce` or `filter(...).length`, is supported here";
const LIST: &str = "a list can only be used with `every`, `some`, `find`, `findIndex`, `indexOf`, `includes`, `reduce`, `filter(...).length` and `length` here, or passed on to a contracted function";
/// More than that takes the solver too long.
const MAX_COPIES: usize = 128;
const TABLE: &str = "this list can only be used as `LIST.indexOf(x)`, `LIST.includes(x)`, `LIST.some(...)`, `LIST.every(...)`, `LIST.length` or `LIST[0]`";
const PATCHED: &str = "this file may replace a part of `Object` or `Array`; they can only be used here to call their methods, and `eval` not at all";
/// Longer expressions are not copied into each part of a value that may be missing.
const MOST_COPIED: usize = 2000;
const CHANGES: &str = "this changes the list itself; use `toSorted(...)` or `toReversed()`, or make a copy first: `[...list].sort(...)`";
const HALF: &str = "a text with half of a character, such as `\"\\ud83d\"`, is not supported";
const NAME_LIST: &str = "give the new list a name first: `const rows = list.map(...)`";
const NAME_IT: &str = "this gives an object; put it into a `const` first, or use one of its fields";

fn unknown(path: &str) -> String {
    format!("the type of this object does not mention `{path}`, so what is in there is not known; add the field to that type, or write `{{ ... }}` here")
}

/// The type without optional fields that the value may have without its own type
/// saying so. They can be there, but not be used.
fn known(ty: Type, given: &Tree, path: &str) -> Type {
    if let Type::Maybe(a, inner) = ty {
        let given = match given {
            Tree::Maybe(_, _, value) => value,
            given => given,
        };
        return Type::Maybe(a, Box::new(known(*inner, given, path)));
    }
    let (Type::Object(fields), Tree::Fields(all, _, exact)) = (&ty, given) else { return ty };
    let one = |(f, t): &(String, Type)| {
        let path = if path.is_empty() { f.clone() } else { format!("{path}.{f}") };
        let t = match (all.iter().find(|g| g.0 == *f), t) {
            (Some((_, Tree::Unsupported(why))), Type::Maybe(..)) => Type::Unsupported(why.clone()),
            (Some(g), _) => known(t.clone(), &g.1, &path),
            (None, Type::Maybe(..)) if !exact => Type::Unsupported(unknown(&path)),
            (None, _) => t.clone(),
        };
        (f.clone(), t)
    };
    Type::Object(fields.iter().map(one).collect())
}

/// A value that is missing, in the order of [`Lower::parameter`]. What stands for
/// the value itself does not matter.
fn absent(ty: &Type, span: Span, out: &mut Vec<Expr>) {
    let end = Span::new(span.end, span.end);
    out.push(Expr { kind: Kind::Bool(false), ty: Ty::Bool, span: end });
    anything(ty, end, out);
}

fn anything(ty: &Type, end: Span, out: &mut Vec<Expr>) {
    let ty = match ty {
        Type::Plain(ty) => *ty,
        Type::Object(all) => return all.iter().for_each(|f| anything(&f.1, end, out)),
        Type::Maybe(_, ty) => return absent(ty, end, out),
        Type::Only(_, ty) => return anything(ty, end, out),
        Type::Flag(_) | Type::Digits(..) => unreachable!("never in a type that is resolved"),
        Type::List(_) | Type::Keyed(..) => unreachable!("refused with the type"),
        Type::Unsupported(_) => return,
    };
    let kind = match ty {
        Ty::Bool => Kind::Bool(false),
        Ty::Text(set) => Kind::Text(set.trailing_zeros() as usize, "".into()),
        Ty::Int | Ty::Column(_) => Kind::Int(0),
    };
    out.push(Expr { kind, ty, span: end });
}

pub(crate) fn same(a: &Type, b: &Type) -> bool {
    match (a, b) {
        (Type::Only(s, x), Type::Only(t, y)) => s == t && same(x, y),
        (Type::Maybe(a, x), Type::Maybe(b, y)) => a == b && same(x, y),
        (Type::Plain(a), Type::Plain(b)) => a == b,
        (Type::Object(a), Type::Object(b)) => {
            a.len() == b.len()
                && a.iter().all(|(f, t)| b.iter().any(|(g, u)| f == g && same(t, u)))
        }
        (Type::List(a), Type::List(b)) => same(a, b),
        (Type::Keyed(a, x), Type::Keyed(b, y)) => a == b && same(x, y),
        (Type::Unsupported(a), Type::Unsupported(b)) => a == b,
        _ => false,
    }
}

const TOO_LONG: &str = "this is too long to be put in where it is used; make it a contracted function of its own";
const INNER: &str = "a function in another one has to be a plain `const f = (x: int) => value` or `function f(x: int) { return value; }`";
const FUNCTION: &str = "a function in another one can only be called, or given to a method of a list by its name";
const LABEL: &str = "labels are not supported";
const READ_ONLY: &str = "fields cannot be changed: the same object may have another name";

/// The call in `f(x).a.b`.
fn first_call<'e, 'a>(e: &'e js::Expression<'a>) -> Option<&'e js::CallExpression<'a>> {
    match e.bare() {
        js::Expression::StaticMemberExpression(m) => first_call(&m.object),
        js::Expression::CallExpression(c) => Some(c),
        _ => None,
    }
}

/// The text of a name or field, such as `a.b.c`.
fn path(e: &js::Expression) -> Option<String> {
    match e.bare() {
        js::Expression::Identifier(id) => Some(id.name.to_string()),
        js::Expression::StaticMemberExpression(m) => Some(format!("{}.{}", path(&m.object)?, m.property.name)),
        _ => None,
    }
}

/// The same, also with `!` after what may be missing.
fn key_path(e: &js::Expression) -> Option<String> {
    match e.bare() {
        js::Expression::TSNonNullExpression(e) => key_path(&e.expression),
        js::Expression::StaticMemberExpression(m) if !m.optional => Some(format!("{}.{}", key_path(&m.object)?, m.property.name)),
        e => path(e),
    }
}

const DECREASES: &str = "`decreases(() => ...)`: a number that shrinks until the loop ends";

/// A loop body with its annotations taken out.
struct LoopBody {
    invariants: Vec<Expr>,
    decreases: Option<Expr>,
    body: Vec<Stmt>,
    annotations_end: Option<u32>,
    bare: Option<Span>,
}

/// A loop variable that moves by one towards a bound the loop does not change.
struct Counter {
    var: VarId,
    /// How the condition compares the variable (on the left) with the bound.
    op: Cmp,
    bound: Expr,
}

impl Counter {
    /// The values the variable can have when the condition is evaluated: from
    /// its start up to the first value that ends the loop. It may start beyond
    /// that value, and then never moves.
    fn range(&self, start: VarId, span: Span) -> [Expr; 2] {
        let int = |kind| Box::new(Expr { kind, ty: Ty::Int, span });
        let cmp = |op, a, b| Expr { kind: Kind::Cmp(op, a, b), ty: Ty::Bool, span };
        let i = || int(Kind::Var(self.var));
        let start = || int(Kind::Var(start));
        let bound = Box::new(self.bound.clone());
        let last = match self.op {
            Cmp::Le => int(Kind::Arith(Arith::Add, bound, int(Kind::Int(1)))),
            Cmp::Ge => int(Kind::Arith(Arith::Sub, bound, int(Kind::Int(1)))),
            _ => bound,
        };
        let (from, to) =
            if matches!(self.op, Cmp::Lt | Cmp::Le) { (Cmp::Ge, Cmp::Le) } else { (Cmp::Le, Cmp::Ge) };
        let within = Kind::Or(
            Box::new(cmp(to, i(), last)),
            Box::new(cmp(Cmp::Eq, i(), start())),
        );
        [cmp(from, i(), start()), Expr { kind: within, ty: Ty::Bool, span }]
    }

    /// The distance to the bound.
    fn measure(&self, span: Span) -> Expr {
        let i = Box::new(Expr { kind: Kind::Var(self.var), ty: Ty::Int, span });
        let bound = Box::new(self.bound.clone());
        let (a, b) = if matches!(self.op, Cmp::Lt | Cmp::Le) { (bound, i) } else { (i, bound) };
        Expr { kind: Kind::Arith(Arith::Sub, a, b), ty: Ty::Int, span }
    }
}

fn argument<'b, 'a>(a: &'b js::Argument<'a>) -> Res<&'b js::Expression<'a>> {
    match a.as_expression() {
        Some(e) => Ok(e),
        None => err(a.span(), "spread is not supported"),
    }
}

fn callee<'b>(c: &'b js::CallExpression) -> Option<&'b str> {
    match &c.callee {
        js::Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

/// The call in a statement like `requires(...);`, if it is to one of `names`.
fn annotation<'b, 'a>(
    s: &'b js::Statement<'a>,
    names: &[&str],
) -> Option<(&'b str, &'b js::CallExpression<'a>)> {
    let js::Statement::ExpressionStatement(e) = s else { return None };
    let js::Expression::CallExpression(c) = &e.expression else { return None };
    let name = callee(c)?;
    names.contains(&name).then_some((name, c))
}
