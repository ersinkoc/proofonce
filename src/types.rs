//! Types as far as verified code can use them, in the file that is verified and
//! in the files that it imports them from.
//!
//! Whatever cannot be followed becomes [`Type::Unsupported`]. That is only a
//! problem for a function that uses it.

use crate::ast::{ANY_TEXT, Absent, Keyed, MAX_TEXTS, Ty};
use crate::front;
use crate::table::Node;
use oxc_allocator::Allocator;
use oxc_ast::ast as js;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::SourceType;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;

/// A type with everything it refers to looked up.
#[derive(Clone, Debug)]
pub(crate) enum Type {
    Plain(Ty),
    /// Every field once, whether or not its type is supported.
    Object(Vec<(String, Type)>),
    List(Box<Type>),
    /// A `Map` or `Set` that is only read. It is a list of the keys, or of objects with
    /// a key and a value.
    Keyed(Keyed, Box<Type>),
    /// It can be `undefined` or `null` instead.
    Maybe(Absent, Box<Type>),
    /// A field that only some of the types in a union have: only there if the field
    /// that tells them apart has one of these values.
    Only(Tag, Box<Type>),
    /// `true` or `false` as a type. Only the fields of a union are ever looked at
    /// for this, see [`Types::resolve`].
    Flag(bool),
    /// Whole numbers as a type, such as `1 | 2`, and whether a value has to be one of
    /// them. For an `enum` it does not. Like flags, these are only seen by those who
    /// ask for them, see [`Types::numbers`].
    Digits(Vec<i64>, bool),
    /// Values of this type can be around, but not be used. The text says why.
    Unsupported(String),
}

/// The field that tells the types in a union apart, and some of its values: texts by
/// their places, or `1` for `false` and `2` for `true`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Tag {
    pub(crate) field: String,
    pub(crate) set: u128,
}

fn unsupported(why: impl Into<String>) -> Type {
    Type::Unsupported(why.into())
}

pub(crate) const FRACTIONAL: &str = "`number` may be fractional; use `int` for";
pub(crate) const SUPPORTED: &str = "supported types: `int`, `boolean`, `string`, texts such as `\"a\" | \"b\"`, object types, and lists of these";
pub(crate) const TOO_MANY_TEXTS: &str = "more than 127 different texts in one file, with those of the functions it calls, are not supported";
const GENERIC: &str = "generic types are not supported";
const TOO_LARGE: &str = "a type of this size is not supported";
/// Fields and names of types that are looked at for one parameter. More would
/// only slow everything down.
const MAX_SIZE: usize = 300;
/// The same for files that are looked at to find one name.
const MAX_STEPS: usize = 100;

/// A type as it is written.
#[derive(Clone, Debug)]
enum Shape {
    Bool,
    Number,
    String,
    Text(Rc<str>),
    Union(Vec<Shape>),
    Absent(Absent),
    Name(String),
    Readonly(Box<Shape>),
    Object(Vec<(String, Shape)>),
    List(Box<Shape>),
    /// `true` or `false`
    Flag(bool),
    /// `7`
    Digit(i64),
    /// `Color.Red`
    Member(String, String),
    /// `[int, string]`
    Tuple(Vec<Shape>),
    /// The same, written with this name.
    ListOf(&'static str, Box<Shape>),
    /// What a field with `?` has: `undefined`, or this.
    Optional(Box<[Shape; 2]>),
    /// `Record<K, T>`, `Partial<T>` and others that make an object type.
    Made(&'static str, Vec<Shape>),
    Unsupported(String),
}

pub(crate) const BOTH: &str = "a value that can be `null` and also `undefined` is not supported yet";

pub(crate) fn maybe_list(a: Absent) -> String {
    format!("a list, or an object with one, that can be `{}` is not supported yet", a.text())
}

impl Shape {
    /// `number`, or `number` that may be missing.
    fn is_number(&self) -> bool {
        match self {
            Shape::Number => true,
            Shape::Optional(s) => s[1].is_number(),
            Shape::Union(all) => {
                let mut rest = all.iter().filter(|s| !matches!(s, Shape::Absent(_)));
                matches!((rest.next(), rest.next()), (Some(s), None) if s.is_number())
            }
            _ => false,
        }
    }

    fn new(t: &js::TSType) -> Shape {
        let no = |why: &str| Shape::Unsupported(why.into());
        match t {
            js::TSType::TSBooleanKeyword(_) => Shape::Bool,
            js::TSType::TSNumberKeyword(_) => Shape::Number,
            js::TSType::TSStringKeyword(_) => Shape::String,
            js::TSType::TSUndefinedKeyword(_) => Shape::Absent(Absent::Undefined),
            js::TSType::TSNullKeyword(_) => Shape::Absent(Absent::Null),
            js::TSType::TSLiteralType(l) => match &l.literal {
                js::TSLiteral::BooleanLiteral(b) => Shape::Flag(b.value),
                js::TSLiteral::NumericLiteral(n) => digit(n.value),
                js::TSLiteral::UnaryExpression(u) if u.operator == js::UnaryOperator::UnaryNegation => match &u.argument {
                    js::Expression::NumericLiteral(n) => digit(-n.value),
                    _ => no(SUPPORTED),
                },
                js::TSLiteral::StringLiteral(s) if !s.lone_surrogates => Shape::Text(s.value.as_str().into()),
                _ => no(SUPPORTED),
            },
            js::TSType::TSUnionType(u) => Shape::Union(u.types.iter().map(Shape::new).collect()),
            js::TSType::TSParenthesizedType(p) => Shape::new(&p.type_annotation),
            js::TSType::TSArrayType(a) => Shape::List(Box::new(Shape::new(&a.element_type))),
            js::TSType::TSTupleType(t) if !t.element_types.is_empty() => {
                let one = |e: &js::TSTupleElement| match e {
                    js::TSTupleElement::TSNamedTupleMember(m) if !m.optional => m.element_type.as_ts_type().map(Shape::new),
                    e => e.as_ts_type().map(Shape::new),
                };
                match t.element_types.iter().map(one).collect::<Option<_>>() {
                    Some(all) => Shape::Tuple(all),
                    None => no("a tuple can only have a fixed number of items here, without `?` and `...`"),
                }
            }
            // Items are never written to anyway.
            js::TSType::TSTypeOperatorType(o) if o.operator == js::TSTypeOperatorOperator::Readonly => {
                Shape::new(&o.type_annotation)
            }
            js::TSType::TSTypeLiteral(l) => Shape::Object(fields(&l.members)),
            js::TSType::TSTypeReference(r) => match (&r.type_name, &r.type_arguments) {
                (js::TSTypeName::IdentifierReference(id), None) => Shape::Name(id.name.to_string()),
                (js::TSTypeName::IdentifierReference(id), Some(args)) if id.name == "Readonly" => {
                    match args.params.as_slice() {
                        [t] => Shape::Readonly(Box::new(Shape::new(t))),
                        _ => no(SUPPORTED),
                    }
                }
                (js::TSTypeName::IdentifierReference(id), Some(args))
                    if ["Array", "ReadonlyArray"].contains(&id.name.as_str()) =>
                {
                    let name = if id.name == "Array" { "Array" } else { "ReadonlyArray" };
                    match args.params.as_slice() {
                        [t] => Shape::ListOf(name, Box::new(Shape::new(t))),
                        _ => no(SUPPORTED),
                    }
                }
                (js::TSTypeName::IdentifierReference(id), Some(args)) if MAKERS.iter().any(|m| m.0 == id.name) => {
                    let m = MAKERS.iter().find(|m| m.0 == id.name).expect("just seen");
                    match args.params.len() == m.1 {
                        true => Shape::Made(m.0, args.params.iter().map(Shape::new).collect()),
                        false => no(SUPPORTED),
                    }
                }
                (_, Some(_)) => no(GENERIC),
                (js::TSTypeName::QualifiedName(q), None) => match &q.left {
                    js::TSTypeName::IdentifierReference(id) => Shape::Member(id.name.to_string(), q.right.name.to_string()),
                    _ => no("names such as `a.b.c` are not supported for types"),
                },
                _ => no("names such as `a.b` are not supported for types"),
            },
            _ => no(SUPPORTED),
        }
    }
}

/// The names of an `enum`, each with a [`Shape::Digit`] or [`Shape::Text`] if the
/// value is written there.
fn members(e: &js::TSEnumDeclaration) -> Vec<(String, Shape)> {
    let mut next = Some(0.0);
    let mut out: Vec<(String, Shape)> = vec![];
    for m in &e.body.members {
        let shape = match &m.initializer {
            None => next.map(digit),
            // With `"B" as any`, TypeScript would make a way back for texts too.
            Some(e) => match e.without_parentheses() {
                js::Expression::StringLiteral(s) if !s.lone_surrogates => Some(Shape::Text(s.value.as_str().into())),
                e => member_value(e, &out).map(digit),
            },
        };
        let shape = shape.unwrap_or_else(|| Shape::Unsupported(VALUES.into()));
        next = if let Shape::Digit(n) = &shape { Some(*n as f64 + 1.0) } else { None };
        out.push((m.id.static_name().to_string(), shape));
    }
    out
}

/// `4`, `-1`, `1 << 2` and `Read | Write`, where the names are further up.
fn member_value(e: &js::Expression, known: &[(String, Shape)]) -> Option<f64> {
    use js::{BinaryOperator as Op, UnaryOperator};
    match e.without_parentheses() {
        js::Expression::NumericLiteral(n) => Some(n.value),
        js::Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => Some(-member_value(&u.argument, known)?),
        js::Expression::UnaryExpression(u) if u.operator == UnaryOperator::BitwiseNot => {
            let n = member_value(&u.argument, known).filter(|n| n.fract() == 0.0 && *n >= i32::MIN as f64 && *n <= i32::MAX as f64)?;
            Some(!(n as i32) as f64)
        }
        js::Expression::Identifier(id) => match known.iter().find(|m| m.0 == id.name.as_str())?.1 {
            Shape::Digit(n) => Some(n as f64),
            _ => None,
        },
        js::Expression::BinaryExpression(b) => {
            // Bit operators work on 32 bits.
            let bits = |e| member_value(e, known).filter(|n| n.fract() == 0.0 && *n >= i32::MIN as f64 && *n <= i32::MAX as f64).map(|n| n as i32);
            let (x, y) = (bits(&b.left)?, bits(&b.right)?);
            match b.operator {
                Op::ShiftLeft if (0..32).contains(&y) => Some((x << y) as f64),
                Op::BitwiseOR => Some((x | y) as f64),
                Op::BitwiseAnd => Some((x & y) as f64),
                Op::BitwiseXOR => Some((x ^ y) as f64),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The first name in an `enum` with a value that is not supported.
pub(crate) fn unknown_member(e: &js::TSEnumDeclaration) -> Option<String> {
    let bad = members(e).into_iter().find(|m| matches!(m.1, Shape::Unsupported(_)))?;
    Some(format!("{VALUES}; that is not so for `{}`", bad.0))
}

/// An `enum` as the object that it is when the code runs: numbers lead back to
/// their names there.
pub(crate) fn enum_table(e: &js::TSEnumDeclaration) -> Node {
    let all = members(e);
    let mut out: Vec<(String, Node)> = vec![];
    for (name, s) in &all {
        let (value, back) = match s {
            // A `const enum` is not there when the code runs.
            Shape::Digit(n) => (Node::Int(*n), Some(n.to_string()).filter(|_| !e.r#const)),
            Shape::Text(s) => (Node::Text(s.clone()), None),
            _ => return Node::Unknown,
        };
        // Names like numbers, and others that would meet something that is there.
        if name.parse::<f64>().is_ok() || name == "__proto__" || all.iter().filter(|o| o.0 == *name).count() > 1 {
            return Node::Unknown;
        }
        out.push((name.clone(), value));
        if let Some(back) = back {
            let name = Node::Text(name.as_str().into());
            match out.iter_mut().find(|o| o.0 == back) {
                Some(old) => old.1 = name,
                None => out.push((back, name)),
            }
        }
    }
    // JavaScript gives places in lists first, the smallest one before the others.
    out.sort_by_key(|(name, _)| name.parse::<u32>().ok().filter(|&n| n < u32::MAX).map_or(u64::MAX, u64::from));
    Node::Object(out.into())
}

const VALUES: &str = "the values of an `enum` have to be written there, as whole numbers such as `4` or `1 << 2`, or as texts";

fn digit(n: f64) -> Shape {
    match n.fract() == 0.0 && n.abs() <= crate::ast::MAX_SAFE as f64 {
        true => Shape::Digit(n as i64),
        false => Shape::Unsupported(format!("only whole numbers in the safe range are supported, not {n}")),
    }
}

fn fields(members: &[js::TSSignature]) -> Vec<(String, Shape)> {
    let mut out: Vec<(String, Shape)> = vec![];
    for m in members {
        let no = |why: &str| Shape::Unsupported(why.into());
        let (key, computed, shape) = match m {
            js::TSSignature::TSPropertySignature(p) => {
                let shape = match &p.type_annotation {
                    Some(t) if p.optional => {
                        Shape::Optional(Box::new([Shape::Absent(Absent::Undefined), Shape::new(&t.type_annotation)]))
                    }
                    Some(t) => Shape::new(&t.type_annotation),
                    None => no("the field has no type"),
                };
                (&p.key, p.computed, shape)
            }
            js::TSSignature::TSMethodSignature(m) => {
                (&m.key, m.computed, no("methods and accessors of objects are not supported"))
            }
            // Reading a field that only these allow finds nothing.
            _ => continue,
        };
        let Some(name) = key.static_name().filter(|_| !computed) else { continue };
        let earlier = out.iter().position(|f| f.0 == name);
        let shape = match &*name {
            n if named_field(n).is_some() => named_field(n).expect("just seen"),
            // Two declarations of one name are overloads or a mistake.
            _ if earlier.is_some() => no("the field is declared twice"),
            _ => shape,
        };
        match earlier {
            Some(i) => out[i].1 = shape,
            None => out.push((name.to_string(), shape)),
        }
    }
    out
}

/// Why a field cannot have this name.
fn named_field(name: &str) -> Option<Shape> {
    let no = |why: String| Some(Shape::Unsupported(why));
    match name {
        // `{ __proto__: 5 }` does not make a field with the value 5.
        "__proto__" => no("a field called `__proto__` is not supported".into()),
        // Every object has these, also if nobody gave them to it.
        n if INHERITED.contains(&n) => no(format!("a field called `{n}` is not supported, because every object has one")),
        // Conditions are written as `object.field`.
        n if !plain_name(n) => no(format!("`{n}` is not a plain name, which is not supported")),
        _ => None,
    }
}

/// Types of TypeScript that make an object type, and how much they take.
const MAKERS: [(&str, usize); 9] = [("Map", 2), ("ReadonlyMap", 2), ("Set", 1), ("ReadonlySet", 1), ("Record", 2), ("Partial", 1), ("Required", 1), ("Pick", 2), ("Omit", 2)];

const INHERITED: [&str; 11] = [
    "constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable", "toLocaleString", "toString", "valueOf",
    "__defineGetter__", "__defineSetter__", "__lookupGetter__", "__lookupSetter__",
];

/// Whether `object.name` can be written. What counts as a letter beyond ASCII
/// is for the parser to say.
fn plain_name(name: &str) -> bool {
    let alloc = Allocator::default();
    let read = || Parser::new(&alloc, alloc.alloc_str(&format!("o.{name}")), SourceType::ts()).parse();
    !name.is_empty()
        && name.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '$'))
        && !name.starts_with(|c: char| c.is_ascii_digit())
        && (name.is_ascii() || matches!(read(), r if !r.panicked && r.errors.is_empty()))
}

/// What a name stands for in a file.
#[derive(Clone, Debug)]
enum Declared {
    Interface { extends: Vec<Shape>, own: Vec<(String, Shape)> },
    Alias(Shape),
    /// The names of an `enum` with their values.
    Enum(Vec<(String, Shape)>),
    Import { from: String, name: String },
    Unsupported(&'static str),
}

const NOT_PLAIN: &str = "is not a plain object type";
const FORM: &str = "is imported in a way that is not supported yet; use `import type { Name } from`";

/// The types of one file.
#[derive(Debug)]
pub(crate) struct Module {
    /// As it is reached from the file that is verified.
    pub(crate) path: PathBuf,
    pub(crate) text: Rc<str>,
    /// Functions and variables at the top of the file, and whether it is a function.
    pub(crate) values: HashMap<String, bool>,
    declared: HashMap<String, Vec<Declared>>,
    /// Exported names: the file they come from, if another, and the name there.
    exports: HashMap<String, (Option<String>, String)>,
    /// `export * from`.
    stars: Vec<String>,
    /// What classes compute whenever it is read. `...` does not copy that.
    getters: HashSet<String>,
}

#[derive(Default)]
struct Getters(HashSet<String>);

impl<'a> Visit<'a> for Getters {
    fn visit_method_definition(&mut self, it: &js::MethodDefinition<'a>) {
        if it.kind == js::MethodDefinitionKind::Get && !it.r#static {
            self.0.extend(it.key.static_name().map(|n| n.to_string()));
        }
        walk::walk_method_definition(self, it);
    }

    fn visit_accessor_property(&mut self, it: &js::AccessorProperty<'a>) {
        self.0.extend(it.key.static_name().map(|n| n.to_string()));
        walk::walk_accessor_property(self, it);
    }
}

impl Module {
    pub(crate) fn has_getter(&self, name: &str) -> bool {
        self.getters.contains(name)
    }

    pub(crate) fn new(program: &js::Program, path: PathBuf, text: &str) -> Module {
        let mut m = Module {
            path,
            text: text.into(),
            values: HashMap::new(),
            declared: HashMap::new(),
            exports: HashMap::new(),
            stars: vec![],
            getters: {
                let mut all = Getters::default();
                all.visit_program(program);
                all.0
            },
        };
        for s in &program.body {
            match s {
                js::Statement::ImportDeclaration(d) => {
                    for s in d.specifiers.iter().flatten() {
                        let declared = match s {
                            js::ImportDeclarationSpecifier::ImportSpecifier(s) => Declared::Import {
                                from: d.source.value.to_string(),
                                name: s.imported.name().to_string(),
                            },
                            _ => Declared::Unsupported(FORM),
                        };
                        m.declare(s.local(), declared);
                    }
                }
                js::Statement::ExportNamedDeclaration(d) => {
                    if let Some(name) = d.declaration.as_ref().and_then(|d| m.declaration(d)) {
                        m.exports.insert(name.clone(), (None, name));
                    }
                    for name in d.declaration.as_ref().map(|d| m.value(d)).unwrap_or_default() {
                        m.exports.insert(name.clone(), (None, name));
                    }
                    let from = d.source.as_ref().map(|s| s.value.to_string());
                    for s in &d.specifiers {
                        m.exports.insert(s.exported.name().to_string(), (from.clone(), s.local.name().to_string()));
                    }
                }
                js::Statement::ExportAllDeclaration(d) if d.exported.is_none() => {
                    m.stars.push(d.source.value.to_string());
                }
                js::Statement::ExportDefaultDeclaration(d) => match &d.declaration {
                    js::ExportDefaultDeclarationKind::TSInterfaceDeclaration(i) => m.interface(i),
                    js::ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                        if let Some(id) = &c.id {
                            m.declare(id, Declared::Unsupported(NOT_PLAIN));
                        }
                    }
                    _ => {}
                },
                s => {
                    if let Some(d) = s.as_declaration() {
                        m.declaration(d);
                        m.value(d);
                    }
                }
            }
        }
        m
    }

    fn declare(&mut self, id: &js::BindingIdentifier, d: Declared) {
        self.declared.entry(id.name.to_string()).or_default().push(d);
    }

    /// Notes functions and variables, and returns their names.
    fn value(&mut self, d: &js::Declaration) -> Vec<String> {
        let found: Vec<(String, bool)> = match d {
            js::Declaration::FunctionDeclaration(f) => {
                f.id.iter().map(|id| (id.name.to_string(), true)).collect()
            }
            js::Declaration::VariableDeclaration(v) => v
                .declarations
                .iter()
                .flat_map(|d| {
                    let function = matches!(d.init, Some(js::Expression::ArrowFunctionExpression(_)));
                    d.id.get_binding_identifiers().into_iter().map(move |id| (id.name.to_string(), function))
                })
                .collect(),
            js::Declaration::TSEnumDeclaration(e) => vec![(e.id.name.to_string(), false)],
            _ => vec![],
        };
        self.values.extend(found.iter().cloned());
        found.into_iter().map(|f| f.0).collect()
    }

    /// Returns the name if this declares a type.
    fn declaration(&mut self, d: &js::Declaration) -> Option<String> {
        let id = match d {
            js::Declaration::TSInterfaceDeclaration(i) => {
                self.interface(i);
                return Some(i.id.name.to_string());
            }
            js::Declaration::TSTypeAliasDeclaration(t) => {
                let d = match &t.type_parameters {
                    Some(_) => Declared::Alias(Shape::Unsupported(GENERIC.into())),
                    None => Declared::Alias(Shape::new(&t.type_annotation)),
                };
                self.declare(&t.id, d);
                return Some(t.id.name.to_string());
            }
            js::Declaration::TSEnumDeclaration(e) => {
                self.declare(&e.id, Declared::Enum(members(e)));
                return Some(e.id.name.to_string());
            }
            js::Declaration::ClassDeclaration(c) => c.id.as_ref()?,
            js::Declaration::TSImportEqualsDeclaration(i) => &i.id,
            _ => return None,
        };
        self.declare(id, Declared::Unsupported(NOT_PLAIN));
        Some(id.name.to_string())
    }

    fn interface(&mut self, i: &js::TSInterfaceDeclaration) {
        let extends = i.extends.iter().map(|e| match (&e.expression, &e.type_arguments) {
            (js::Expression::Identifier(id), None) => Shape::Name(id.name.to_string()),
            _ => Shape::Unsupported("this form of `extends` is not supported".into()),
        });
        let d = match &i.type_parameters {
            Some(_) => Declared::Alias(Shape::Unsupported(GENERIC.into())),
            None => Declared::Interface { extends: extends.collect(), own: fields(&i.body.body) },
        };
        self.declare(&i.id, d);
    }

    pub(crate) fn name(&self) -> String {
        shown(&self.path)
    }
}

/// A path the way it is written in an import.
pub fn shown(path: &Path) -> String {
    path.display().to_string().replace('\\', "/")
}

/// Where the verified file is, and what is known about the files around it. All
/// copies share this, so that a file is read once and stays the same.
#[derive(Clone, Default)]
pub struct Files(Option<Rc<Place>>);

impl Files {
    /// The files that were read so far, in a fixed order.
    pub(crate) fn loaded(&self) -> Vec<Rc<Module>> {
        let Some(place) = &self.0 else { return vec![] };
        let mut all: Vec<_> = place.seen.borrow().modules.values().flatten().cloned().collect();
        all.sort_by(|a, b| a.path.cmp(&b.path));
        all
    }

    /// Whether a class in a file that was read has such a getter.
    pub(crate) fn has_getter(&self, name: &str) -> bool {
        let Some(place) = &self.0 else { return false };
        place.seen.borrow().modules.values().flatten().any(|m| m.getters.contains(name))
    }
}

struct Place {
    main: PathBuf,
    /// What stands in for files on the disk, by real path.
    texts: HashMap<PathBuf, String>,
    seen: RefCell<Seen>,
}

#[derive(Clone, Default)]
struct Seen {
    modules: HashMap<PathBuf, Result<Rc<Module>, String>>,
    /// Canonical path of each loaded module, so different spellings share one `Rc<Module>`.
    by_real: HashMap<PathBuf, PathBuf>,
    found: HashMap<(PathBuf, String), Result<PathBuf, String>>,
    libraries: HashMap<(PathBuf, String, bool), Result<(), String>>,
}

impl fmt::Debug for Files {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "Files({:?})", self.0.as_ref().map(|p| &p.main))
    }
}

/// Two spellings of one file have the same real path.
pub fn real(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or(path.to_path_buf())
}

impl Files {
    pub fn around(main: &Path) -> Files {
        let main = main.to_path_buf();
        Files(Some(Rc::new(Place { main, texts: HashMap::new(), seen: RefCell::default() })))
    }

    /// The same files, with other texts for some of them, by real path.
    pub fn replacing(&self, texts: impl IntoIterator<Item = (PathBuf, String)>) -> Files {
        let Some(place) = &self.0 else { return Files::default() };
        let mut all = place.texts.clone();
        let mut seen = place.seen.borrow().clone();
        for (path, text) in texts {
            if let Some(old) = seen.by_real.remove(&path) {
                seen.modules.remove(&old);
            }
            seen.modules.retain(|p, _| real(p) != path);
            all.insert(path, text);
        }
        Files(Some(Rc::new(Place { main: place.main.clone(), texts: all, seen: RefCell::new(seen) })))
    }

    pub(crate) fn main(&self) -> PathBuf {
        self.0.as_ref().map(|p| p.main.clone()).unwrap_or_default()
    }

    /// Files that types were taken from so far.
    pub fn used(&self) -> Vec<PathBuf> {
        let Some(place) = &self.0 else { return vec![] };
        let seen = place.seen.borrow();
        let mut out: Vec<_> = seen.modules.iter().filter(|m| m.1.is_ok()).map(|m| m.0.clone()).collect();
        out.sort();
        out
    }

    fn load(&self, path: &Path, root: &Rc<Module>) -> Result<Rc<Module>, String> {
        let place = self.0.as_ref().expect("a file was found");
        let canonical = real(path);
        if canonical == real(&place.main) {
            return Ok(root.clone());
        }
        if let Some(m) = place.seen.borrow().modules.get(path) {
            return m.clone();
        }
        if let Some(m) = {
            let seen = place.seen.borrow();
            seen.by_real.get(&canonical).and_then(|first| seen.modules.get(first).cloned())
        } {
            return m;
        }
        let text = match place.texts.get(&canonical) {
            Some(t) => Ok(t.clone()),
            None => std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {e}", shown(path))),
        };
        let module = text.and_then(|text| {
            let alloc = Allocator::default();
            let ret = Parser::new(&alloc, &text, SourceType::from_path(path).unwrap_or(SourceType::ts())).parse();
            if ret.panicked || !ret.errors.is_empty() {
                return Err(format!("{} has a syntax error", shown(path)));
            }
            Ok(Rc::new(Module::new(&ret.program, path.to_path_buf(), &text)))
        });
        let mut seen = place.seen.borrow_mut();
        seen.by_real.insert(canonical, path.to_path_buf());
        seen.modules.insert(path.to_path_buf(), module.clone());
        module
    }

    /// The file that `tsc` reads for this import.
    fn find(&self, by: &Path, from: &str) -> Result<PathBuf, String> {
        let Some(place) = &self.0 else {
            return Err("other files cannot be looked up here".into());
        };
        let key = (by.to_path_buf(), from.to_string());
        if let Some(found) = place.seen.borrow().found.get(&key) {
            return found.clone();
        }
        let found = locate(&by.parent().unwrap_or(Path::new("")).join(from), from);
        place.seen.borrow_mut().found.insert(key, found.clone());
        found
    }

    /// Whether `from` is the library when imported by this file.
    fn library(&self, by: &Path, from: &str, throws: bool) -> Result<(), String> {
        let Some(place) = &self.0 else { return Err("the library cannot be checked here".into()) };
        let key = (by.to_path_buf(), from.to_string(), throws);
        if let Some(ok) = place.seen.borrow().libraries.get(&key) {
            return ok.clone();
        }
        let ok = front::check_library(by, from, throws).map_err(|e| format!("{}: {e}", shown(by)));
        place.seen.borrow_mut().libraries.insert(key, ok.clone());
        ok
    }
}

/// The real path of what the file at `by` imports, if it is in this project.
pub(crate) fn module(by: &Path, from: &str) -> Option<PathBuf> {
    if !from.starts_with('.') {
        return None;
    }
    locate(&by.parent()?.join(from), from).ok().map(|p| real(&p))
}

fn locate(path: &Path, from: &str) -> Result<PathBuf, String> {
    let path = &tidy(path);
    let with = |stem: &str, ends: &[&str]| {
        ends.iter().map(|e| PathBuf::from(format!("{stem}{e}"))).find(|p| p.is_file())
    };
    let text = path.to_str().ok_or("this path is not supported")?;
    let folder = from.ends_with('/') || matches!(from.rsplit('/').next(), Some("." | ".."));
    let ends = |all: &[&str]| all.iter().find_map(|e| text.strip_suffix(e));
    let found = if folder || ends(&[".d.mts", ".d.cts"]).is_some() {
        None
    } else if let Some(stem) = ends(&[".js", ".d.ts"]) {
        // A source file goes before its declarations, even if they are named.
        with(stem, &[".ts", ".tsx", ".d.ts"])
    } else if ends(&[".ts", ".tsx", ".mts", ".cts"]).is_some() {
        with(text, &[""])
    } else if let Some(stem) = ends(&[".jsx"]) {
        with(stem, &[".tsx", ".ts", ".d.ts"])
    } else if let Some(stem) = ends(&[".mjs"]) {
        with(stem, &[".mts", ".d.mts"])
    } else if let Some(stem) = ends(&[".cjs"]) {
        with(stem, &[".cts", ".d.cts"])
    } else {
        with(text, &[".ts", ".tsx", ".d.ts"])
    };
    if let Some(found) = found {
        return Ok(found);
    }
    if path.join("package.json").exists() {
        return Err(format!("`{from}` is a folder with a `package.json`, which is not supported"));
    }
    with(text, &["/index.ts", "/index.tsx", "/index.d.ts"])
        .map(|p| tidy(&p))
        .ok_or_else(|| format!("`{from}` was not found, or is not TypeScript"))
}

/// Whether this is a file that only declares what is in another.
fn described(path: &str) -> bool {
    [".d.ts", ".d.mts", ".d.cts"].iter().any(|e| path.ends_with(e))
}

/// Whether Node takes the same file. It reads paths as URLs, and starts from the
/// real place of the importing file.
fn runs(by: &Path, from: &str, found: &Path) -> Result<(), String> {
    if !from.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '.' | '/' | '@' | '+' | '$')) {
        return Err(format!("import it by a plain path, not `{from}`"));
    }
    let there = real(by).parent().map(|d| locate(&d.join(from), from));
    match there {
        Some(Ok(p)) if real(&p) == real(found) => Ok(()),
        _ => Err(format!("`{from}` leads to another file, because {} is reached through a link", shown(by))),
    }
}

/// Without `.` and, where possible, `..`.
pub(crate) fn tidy(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in path.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir if matches!(out.components().next_back(), Some(Component::Normal(_))) => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    out
}

/// How `by` imports `file`, if both are written from the same folder.
pub(crate) fn import_path(by: &Path, file: &Path) -> Option<String> {
    let (by, file) = (tidy(by), tidy(file));
    let from: Vec<_> = by.parent()?.components().collect();
    let to: Vec<_> = file.components().collect();
    let same = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    // Above a common folder there are only `..`, which have no names.
    if from[same..].iter().any(|c| !matches!(c, Component::Normal(_))) {
        return None;
    }
    let up = if from.len() == same { "./".to_string() } else { "../".repeat(from.len() - same) };
    let down: Vec<_> = to[same..].iter().map(|c| c.as_os_str().to_str()).collect::<Option<_>>()?;
    Some(up + &down.join("/"))
}

/// Where a name comes from in the end.
enum Origin {
    Declared(Rc<Module>, String),
    /// It is `int` from the library, imported by this file.
    Library(Rc<Module>, String),
}

enum Lost {
    /// The file does not export the name.
    Missing(String),
    Other(String),
}

impl Lost {
    fn why(self) -> String {
        match self {
            Lost::Missing(why) | Lost::Other(why) => why,
        }
    }
}

/// Every text that is mentioned, shared by all files that are looked at together.
pub(crate) type Texts = Rc<RefCell<Vec<Rc<str>>>>;

/// Looks up the types that a file with contracts uses.
pub(crate) struct Types {
    files: Files,
    /// The file that is verified.
    root: Rc<Module>,
    /// The file whose types these are: the same one, or one that it imports from.
    main: Rc<Module>,
    /// Whether that file imports `int` from the library.
    int: bool,
    texts: Texts,
}

/// Names being resolved, to notice types that contain themselves.
type Open = Vec<(*const Module, String)>;

impl Types {
    pub(crate) fn new(files: &Files, root: &Rc<Module>, main: &Rc<Module>, int: bool, texts: &Texts) -> Types {
        Types { files: files.clone(), root: root.clone(), main: main.clone(), int, texts: texts.clone() }
    }

    /// Where the value `name` that is imported from `from` is declared.
    pub(crate) fn value(&self, from: &str, name: &str) -> Result<(Rc<Module>, String), String> {
        match self.find(&self.main, from, name, true, &mut vec![]).map_err(Lost::why)? {
            Origin::Declared(m, name) => Ok((m, name)),
            Origin::Library(..) => Err("it is not a function or a constant".into()),
        }
    }

    /// Whether the file imports the real library with this path.
    pub(crate) fn library(&self, from: &str, throws: bool) -> Result<(), String> {
        self.files.library(&self.main.path, from, throws)
    }

    /// The text at a place.
    pub(crate) fn known(&self, place: usize) -> Rc<str> {
        self.texts.borrow()[place].clone()
    }

    /// The place of a text among those of the program; `None` if there are too many.
    pub(crate) fn text(&self, s: &str) -> Option<usize> {
        let mut texts = self.texts.borrow_mut();
        if let Some(i) = texts.iter().position(|t| **t == *s) {
            return Some(i);
        }
        texts.push(s.into());
        // All of them together must not look like any text.
        if texts.len() >= MAX_TEXTS {
            texts.pop();
            return None;
        }
        Some(texts.len() - 1)
    }

    pub(crate) fn resolve(&self, t: &js::TSType) -> Type {
        fn plain(ty: Type) -> Type {
            let inside = |ty: Box<Type>| Box::new(plain(*ty));
            match ty {
                Type::Flag(_) => Type::Plain(Ty::Bool),
                Type::Digits(..) => Type::Plain(Ty::Int),
                Type::Object(all) => Type::Object(all.into_iter().map(|(n, t)| (n, plain(t))).collect()),
                Type::List(ty) => Type::List(inside(ty)),
                Type::Keyed(of, ty) => Type::Keyed(of, inside(ty)),
                Type::Maybe(a, ty) => Type::Maybe(a, inside(ty)),
                Type::Only(tag, ty) => Type::Only(tag, inside(ty)),
                ty => ty,
            }
        }
        plain(self.within(&Shape::new(t), &self.main, &mut vec![], &mut MAX_SIZE.clone()))
    }

    /// Where values of this type can only be some whole numbers: the names of the
    /// fields that lead there, and the numbers.
    pub(crate) fn numbers(&self, t: &js::TSType) -> Vec<(Vec<String>, Vec<i64>)> {
        self.numbered(t).into_iter().filter(|n| n.2 && !n.0.iter().any(|p| p == "!")).map(|n| (n.0, n.1)).collect()
    }

    /// How many times whole numbers are named in there, also in lists and unions.
    pub(crate) fn sure(&self, t: &js::TSType) -> usize {
        fn go(ty: &Type) -> usize {
            match ty {
                Type::Digits(_, sure) => *sure as usize,
                Type::Object(fields) => fields.iter().map(|f| go(&f.1)).sum(),
                Type::List(ty) | Type::Keyed(_, ty) | Type::Maybe(_, ty) | Type::Only(_, ty) => go(ty),
                _ => 0,
            }
        }
        go(&self.within(&Shape::new(t), &self.main, &mut vec![], &mut MAX_SIZE.clone()))
    }

    /// The same, also where TypeScript only expects these numbers, and for values that
    /// may be missing, which are called `!`.
    pub(crate) fn numbered(&self, t: &js::TSType) -> Vec<(Vec<String>, Vec<i64>, bool)> {
        fn go(ty: &Type, path: &mut Vec<String>, out: &mut Vec<(Vec<String>, Vec<i64>, bool)>) {
            let mut inside = |name: &str, ty| {
                path.push(name.into());
                go(ty, path, out);
                path.pop();
            };
            match ty {
                Type::Digits(all, sure) => out.push((path.clone(), all.clone(), *sure)),
                Type::Object(fields) if !is_union(fields) => fields.iter().for_each(|(name, ty)| inside(name, ty)),
                Type::Maybe(_, ty) => inside("!", ty),
                _ => {}
            }
        }
        let mut out = vec![];
        go(&self.within(&Shape::new(t), &self.main, &mut vec![], &mut MAX_SIZE.clone()), &mut vec![], &mut out);
        out
    }

    /// `left` is what remains of [`MAX_SIZE`].
    fn within(&self, s: &Shape, m: &Rc<Module>, open: &mut Open, left: &mut usize) -> Type {
        match s {
            Shape::Bool => Type::Plain(Ty::Bool),
            Shape::Flag(b) => Type::Flag(*b),
            Shape::Digit(n) => Type::Digits(vec![*n], true),
            Shape::Member(name, member) => self.member(name, member, m),
            Shape::Number => unsupported(format!("{FRACTIONAL} verified code{}", self.place(m))),
            Shape::String => Type::Plain(ANY_TEXT),
            Shape::Text(s) => match self.text(s) {
                Some(i) => Type::Plain(Ty::Text(1 << i)),
                None => unsupported(TOO_MANY_TEXTS),
            },
            Shape::Union(_) | Shape::Optional(_) => {
                let all: &[Shape] = match s {
                    Shape::Union(all) => all,
                    Shape::Optional(all) => &all[..],
                    _ => unreachable!("just seen"),
                };
                let (mut absent, mut value) = (None, None);
                let mut objects = vec![];
                for s in all {
                    if !spend(left) {
                        return unsupported(TOO_LARGE);
                    }
                    let (missing, ty) = match s {
                        Shape::Absent(a) => (Some(*a), None),
                        s => match self.within(s, m, open, left) {
                            Type::Unsupported(why) => return unsupported(why),
                            Type::Maybe(a, ty) => (Some(a), Some(*ty)),
                            ty => (None, Some(ty)),
                        },
                    };
                    match (absent, missing) {
                        (Some(a), Some(b)) if a != b => return unsupported(BOTH),
                        _ => absent = absent.or(missing),
                    }
                    value = match (value, ty) {
                        (a, None) => a,
                        // Put together at the end, when all are known.
                        (None, Some(Type::Object(fields))) if !is_tuple(&fields) => {
                            objects.push(fields.clone());
                            Some(Type::Object(fields))
                        }
                        (Some(Type::Object(a)), Some(Type::Object(b))) if !is_tuple(&a) && !is_tuple(&b) => {
                            objects.push(b);
                            Some(Type::Object(a))
                        }
                        (Some(Type::Digits(mut a, sure)), Some(Type::Digits(b, too))) => {
                            a.extend(b);
                            a.sort_unstable();
                            a.dedup();
                            Some(Type::Digits(a, sure && too))
                        }
                        // `int | 5` can be any of them.
                        (Some(Type::Digits(..)), Some(Type::Plain(Ty::Int))) | (Some(Type::Plain(Ty::Int)), Some(Type::Digits(..))) => {
                            Some(Type::Plain(Ty::Int))
                        }
                        // `Color.Red | Color.Blue`
                        (Some(Type::Plain(Ty::Int)), Some(Type::Plain(Ty::Int))) => Some(Type::Plain(Ty::Int)),
                        (Some(Type::Flag(a)), Some(Type::Flag(b))) if a == b => Some(Type::Flag(a)),
                        (Some(Type::Flag(_) | Type::Plain(Ty::Bool)), Some(Type::Flag(_) | Type::Plain(Ty::Bool))) => {
                            Some(Type::Plain(Ty::Bool))
                        }
                        (None, b) => b,
                        (Some(Type::Plain(a @ Ty::Text(_))), Some(Type::Plain(b @ Ty::Text(_)))) => {
                            Some(Type::Plain(a.or(b).expect("both are texts")))
                        }
                        _ => return unsupported(SUPPORTED),
                    };
                }
                if objects.len() > 1 {
                    value = Some(union(objects));
                }
                match (absent, value) {
                    (_, Some(ty @ Type::Unsupported(_))) => ty,
                    (None, Some(ty)) => ty,
                    (Some(a), Some(ty)) if has_list(&ty) => unsupported(maybe_list(a)),
                    (Some(a), Some(ty)) => Type::Maybe(a, Box::new(ty)),
                    (_, None) => unsupported(SUPPORTED),
                }
            }
            Shape::Name(name) => self.named(name, m, open, left),
            // Fields are never written to anyway.
            Shape::Readonly(s) if !m.declared.contains_key("Readonly") => self.within(s, m, open, left),
            Shape::Readonly(_) => unsupported(GENERIC),
            Shape::Object(own) => self.object(vec![], own, m, open, left),
            Shape::Made(name, _) if m.declared.contains_key(*name) => unsupported(GENERIC),
            Shape::Made(name, of) => self.made(name, of, m, open, left),
            // Like an object with the fields `0`, `1` and so on, which no other type has.
            Shape::Tuple(all) => {
                let own: Vec<_> = all.iter().enumerate().map(|(i, s)| (i.to_string(), s.clone())).collect();
                self.object(vec![], &own, m, open, left)
            }
            Shape::ListOf(name, _) if m.declared.contains_key(*name) => unsupported(GENERIC),
            Shape::List(s) | Shape::ListOf(_, s) => {
                if !spend(left) {
                    return unsupported(TOO_LARGE);
                }
                match self.within(s, m, open, left) {
                    Type::Unsupported(why) => unsupported(why),
                    Type::Maybe(..) => unsupported("lists with items that may be missing are not supported yet"),
                    item if has_list(&item) => unsupported("lists in lists are not supported yet"),
                    item => Type::List(Box::new(item)),
                }
            }
            Shape::Absent(_) => unsupported(SUPPORTED),
            Shape::Unsupported(why) => unsupported(why.clone()),
        }
    }

    /// The fields of an object type as they are written, if that is in this file and
    /// takes nothing from others.
    fn written<'s>(&self, s: &'s Shape, m: &'s Module) -> Option<&'s [(String, Shape)]> {
        let mut s = s;
        // Names that lead back to themselves were refused before.
        for _ in 0..MAX_STEPS {
            let Shape::Name(name) = s else { break };
            match m.declared.get(name)?.as_slice() {
                [Declared::Alias(next)] => s = next,
                [Declared::Interface { extends, own }] if extends.is_empty() => return Some(own),
                _ => return None,
            }
        }
        if let Shape::Object(own) = s { Some(own) } else { None }
    }

    fn made(&self, name: &str, of: &[Shape], m: &Rc<Module>, open: &mut Open, left: &mut usize) -> Type {
        let keys = |s: &Shape, open: &mut Open, left: &mut usize| match self.within(s, m, open, left) {
            Type::Plain(ty @ Ty::Text(_)) if ty != ANY_TEXT => Ok(ty.members().into_iter().map(|i| self.known(i)).collect::<Vec<_>>()),
            Type::Unsupported(why) => Err(why),
            _ => Err(format!("the keys of `{name}` have to be known texts here, such as `\"a\" | \"b\"`")),
        };
        if let "Map" | "ReadonlyMap" | "Set" | "ReadonlySet" = name {
            let mut all = vec![];
            for s in of {
                match self.within(s, m, open, left) {
                    Type::Unsupported(why) => return unsupported(why),
                    ty => all.push(ty),
                }
            }
            let key = all.remove(0);
            if !matches!(key, Type::Plain(_) | Type::Flag(_) | Type::Digits(..)) {
                return unsupported(format!("the keys of a `{name}` have to be `int`, `boolean` or texts here; objects are only found as the same object"));
            }
            return match all.pop() {
                None => Type::Keyed(Keyed::Set, Box::new(key)),
                Some(Type::Maybe(..)) => unsupported("a `Map` with values that may be missing is not supported: `get` would not tell them from keys that are not there"),
                Some(value) if has_list(&value) => unsupported("lists, maps and sets in a `Map` are not supported yet"),
                Some(value) => Type::Keyed(Keyed::Map, Box::new(Type::Object(vec![("key".into(), key), ("value".into(), value)]))),
            };
        }
        if name == "Record" {
            let keys = match keys(&of[0], open, left) {
                Ok(keys) => keys,
                Err(why) => return unsupported(why),
            };
            if keys.iter().any(|k| k.starts_with(|c: char| c.is_ascii_digit())) {
                return unsupported("numbers as the keys of `Record` are not supported");
            }
            let own: Vec<_> = keys.iter().map(|k| (k.to_string(), named_field(k).unwrap_or_else(|| of[1].clone()))).collect();
            return self.object(vec![], &own, m, open, left);
        }
        let mut fields = match self.within(&of[0], m, open, left) {
            Type::Object(fields) if !is_tuple(&fields) && !is_union(&fields) => fields,
            Type::Unsupported(why) => return unsupported(why),
            _ => return unsupported(format!("`{name}` is only supported for object types")),
        };
        match name {
            "Pick" | "Omit" => match keys(&of[1], open, left) {
                Ok(keys) => fields.retain(|f| keys.iter().any(|k| **k == *f.0) == (name == "Pick")),
                Err(why) => return unsupported(why),
            },
            // Only `?` is taken away: `a: int | undefined` stays as it is.
            "Required" => {
                let own = self.written(&of[0], m);
                for (name, ty) in &mut fields {
                    let Type::Maybe(Absent::Undefined, inner) = &ty else { continue };
                    let shape = own.and_then(|own| own.iter().find(|f| f.0 == *name)).map(|f| &f.1);
                    *ty = match shape {
                        // Whatever is not known for sure is refused, also when it is too large.
                        Some(Shape::Optional(s)) if matches!(self.within(&s[1], m, open, left), Type::Plain(_) | Type::Object(_) | Type::List(_) | Type::Flag(_) | Type::Digits(..)) => {
                            (**inner).clone()
                        }
                        Some(Shape::Optional(_)) | None => unsupported("whether `Required` changes this field is not known here; write out the type"),
                        Some(_) => continue,
                    };
                }
            }
            _ => fields.iter_mut().for_each(|f| {
                f.1 = match std::mem::replace(&mut f.1, Type::Unsupported(String::new())) {
                    ty @ (Type::Maybe(Absent::Undefined, _) | Type::Unsupported(_)) => ty,
                    Type::Maybe(Absent::Null, _) => unsupported(BOTH),
                    ty if has_list(&ty) => unsupported(maybe_list(Absent::Undefined)),
                    ty => Type::Maybe(Absent::Undefined, Box::new(ty)),
                }
            }),
        }
        Type::Object(fields)
    }

    /// Says which file is meant, if it is not the verified one.
    fn place(&self, m: &Rc<Module>) -> String {
        if Rc::ptr_eq(m, &self.main) { String::new() } else { format!(" in {}", m.name()) }
    }

    fn named(&self, name: &str, m: &Rc<Module>, open: &mut Open, left: &mut usize) -> Type {
        let main = Rc::ptr_eq(m, &self.main);
        if main && name == "int" {
            return match self.int {
                true => Type::Plain(Ty::Int),
                false => unsupported("`int` is not imported: `import { type int } from \"proofonce\"`"),
            };
        }
        let here = if main { "this file".to_string() } else { m.name() };
        if !spend(left) {
            return unsupported(TOO_LARGE);
        }
        let one = match m.declared.get(name).map(Vec::as_slice) {
            None => return unsupported(format!("`{name}` is not declared in {here}; {SUPPORTED}")),
            Some([one]) => one,
            Some(_) => return unsupported(format!("`{name}` is declared more than once, which is not supported")),
        };
        let id = (Rc::as_ptr(m), name.to_string());
        if open.contains(&id) {
            return unsupported(format!("`{name}` contains itself, which is not supported"));
        }
        open.push(id);
        let out = match one {
            Declared::Unsupported(why) => unsupported(format!("`{name}` {why}")),
            Declared::Alias(s) => self.within(s, m, open, left),
            // TypeScript lets every number be one of these, so nothing is known about it.
            Declared::Enum(all) if !all.is_empty() && all.iter().all(|v| matches!(v.1, Shape::Digit(_))) => {
                Type::Digits(all.iter().filter_map(|v| if let Shape::Digit(n) = v.1 { Some(n) } else { None }).collect(), false)
            }
            Declared::Enum(all) if !all.is_empty() && all.iter().all(|v| matches!(v.1, Shape::Text(_))) => {
                self.within(&Shape::Union(all.iter().map(|v| v.1.clone()).collect()), m, open, left)
            }
            Declared::Enum(_) => unsupported(VALUES),
            Declared::Interface { extends, own } => self.interface(extends, own, m, open, left),
            Declared::Import { from, name: there } => match self.find(m, from, there, false, &mut vec![]) {
                Ok(Origin::Declared(m, name)) => self.named(&name, &m, open, left),
                Ok(Origin::Library(by, from)) => match self.files.library(&by.path, &from, false) {
                    Ok(()) => Type::Plain(Ty::Int),
                    Err(why) => unsupported(why),
                },
                Err(why) => unsupported(format!("`{name}`: {}", why.why())),
            },
        };
        open.pop();
        out
    }

    /// The type `Color.Red`.
    fn member(&self, name: &str, member: &str, m: &Rc<Module>) -> Type {
        match m.declared.get(name).map(Vec::as_slice) {
            Some([Declared::Enum(all)]) => match all.iter().find(|v| v.0 == member).map(|v| &v.1) {
                Some(Shape::Digit(n)) => Type::Digits(vec![*n], false),
                Some(Shape::Text(s)) => match self.text(s) {
                    Some(i) => Type::Plain(Ty::Text(1 << i)),
                    None => unsupported(TOO_MANY_TEXTS),
                },
                Some(_) => unsupported(VALUES),
                None => unsupported(format!("`{name}` has no `{member}`")),
            },
            Some([Declared::Import { from, name: there }]) => match self.find(m, from, there, false, &mut vec![]) {
                Ok(Origin::Declared(m, name)) => self.member(&name, member, &m),
                Ok(_) => unsupported(SUPPORTED),
                Err(why) => unsupported(format!("`{name}`: {}", why.why())),
            },
            _ => unsupported("names such as `a.b` are only supported for an `enum`"),
        }
    }

    /// Follows an import or a re-export to the file with the declaration. A value
    /// needs more care than a type: the file has to be the one that Node runs.
    fn find(
        &self,
        by: &Rc<Module>,
        from: &str,
        name: &str,
        value: bool,
        seen: &mut Vec<(*const Module, String)>,
    ) -> Result<Origin, Lost> {
        if front::is_library(from) {
            return match name {
                // The only type in there.
                "int" => Ok(Origin::Library(by.clone(), from.to_string())),
                _ => Err(Lost::Missing(format!("proofonce does not export a type `{name}`"))),
            };
        }
        if !front::is_relative(from) {
            return Err(Lost::Other(format!("imports from packages or path aliases, such as `{from}`, are not supported yet")));
        }
        let path = self.files.find(&by.path, from).map_err(Lost::Other)?;
        if value {
            runs(&by.path, from, &path).map_err(Lost::Other)?;
            if path.to_str().is_none_or(described) {
                let file = shown(&path);
                return Err(Lost::Other(format!("{file} only describes it; what runs cannot be checked")));
            }
        }
        let m = self.files.load(&path, &self.root).map_err(Lost::Other)?;
        let missing = || Lost::Missing(format!("{} does not export `{name}`", m.name()));
        if name == "default" {
            return Err(Lost::Other("default exports are not supported yet".into()));
        }
        // `export *` can lead back to a file, which adds nothing.
        let step = (Rc::as_ptr(&m), name.to_string());
        if seen.contains(&step) {
            return Err(missing());
        }
        if seen.len() == MAX_STEPS {
            return Err(Lost::Other("it is re-exported through too many files".into()));
        }
        seen.push(step);
        match m.exports.get(name) {
            Some((Some(from), name)) => return self.find(&m, from, name, value, seen),
            Some((None, local)) => {
                return match m.declared.get(local).map(Vec::as_slice) {
                    Some([Declared::Import { from, name }]) => self.find(&m, from, name, value, seen),
                    _ => Ok(Origin::Declared(m.clone(), local.clone())),
                };
            }
            None => {}
        }
        let mut found: Option<Origin> = None;
        for from in &m.stars {
            match self.find(&m, from, name, value, seen) {
                Ok(_) if found.is_some() => {
                    return Err(Lost::Other(format!("{} exports `{name}` from more than one file", m.name())));
                }
                Ok(o) => found = Some(o),
                Err(Lost::Missing(_)) => {}
                // It could be in there as well.
                Err(other) => return Err(other),
            }
        }
        found.ok_or_else(missing)
    }

    fn interface(
        &self,
        extends: &[Shape],
        own: &[(String, Shape)],
        m: &Rc<Module>,
        open: &mut Open,
        left: &mut usize,
    ) -> Type {
        let mut inherited: Vec<(String, Type)> = vec![];
        for base in extends {
            match self.within(base, m, open, left) {
                Type::Object(fields) if !is_union(&fields) => {
                    let names: HashSet<String> = fields.iter().map(|f| f.0.clone()).collect();
                    inherited.retain(|g| !names.contains(&g.0));
                    inherited.extend(fields);
                }
                Type::Unsupported(why) => return Type::Unsupported(why),
                _ => return unsupported("this form of `extends` is not supported"),
            }
        }
        self.object(inherited, own, m, open, left)
    }

    /// Adds these fields to `out`, in place of inherited ones.
    fn object(
        &self,
        mut out: Vec<(String, Type)>,
        own: &[(String, Shape)],
        m: &Rc<Module>,
        open: &mut Open,
        left: &mut usize,
    ) -> Type {
        for (name, shape) in own {
            if !spend(left) {
                return unsupported(TOO_LARGE);
            }
            let ty = match shape {
                shape if shape.is_number() => unsupported(format!("{FRACTIONAL} the field `{name}`{}", self.place(m))),
                shape => self.within(shape, m, open, left),
            };
            out.retain(|f| f.0 != *name);
            out.push((name.clone(), ty));
        }
        Type::Object(out)
    }
}

/// One type for all of these: the fields that only some have say when they are there.
fn union(all: Vec<Vec<(String, Type)>>) -> Type {
    const APART: &str = "object types in a union need a field that tells them apart, such as `kind: \"a\"` in one and `kind: \"b\"` in the other";
    // Texts and flags cannot be mixed: their numbers mean something else.
    let set = |ty: &Type| match ty {
        Type::Plain(ty @ Ty::Text(set)) if *ty != ANY_TEXT => Some((true, *set)),
        Type::Flag(b) => Some((false, if *b { 2 } else { 1 })),
        _ => None,
    };
    let of = |fields: &[(String, Type)], name: &str| fields.iter().find(|f| f.0 == name).and_then(|f| set(&f.1));
    let tag = all[0].iter().map(|f| &f.0).find(|name| {
        let mut seen: Option<(bool, u128)> = None;
        all.iter().all(|fields| match (of(fields, name), seen) {
            (Some(x), None) => {
                seen = Some(x);
                true
            }
            (Some(x), Some(s)) if x.0 == s.0 && x.1 & s.1 == 0 => {
                seen = Some((x.0, x.1 | s.1));
                true
            }
            _ => false,
        })
    });
    let Some(tag) = tag.cloned() else { return unsupported(APART) };
    let mut names: Vec<&String> = vec![];
    for (name, _) in all.iter().flatten() {
        if !names.contains(&name) {
            names.push(name);
        }
    }
    let one = |name: &String| {
        let (mut ty, mut there, mut everywhere): (Option<Type>, u128, bool) = (None, 0, true);
        for fields in &all {
            let Some((_, t)) = fields.iter().find(|f| f.0 == *name) else {
                everywhere = false;
                continue;
            };
            // A union in this one, which says already when the field is there.
            let (set, t) = match t {
                Type::Only(inner, ty) if inner.field == tag => (inner.set, &**ty),
                Type::Only(..) => return unsupported(format!("`{name}` is only there for some values of another field, which is not supported in a union yet")),
                t => (of(fields, &tag).expect("just seen").1, t),
            };
            everywhere &= set == of(fields, &tag).expect("just seen").1;
            there |= set;
            ty = Some(match (ty, t) {
                (None, t) => t.clone(),
                (Some(ty @ Type::Unsupported(_)), _) => ty,
                (_, ty @ Type::Unsupported(_)) => ty.clone(),
                (Some(Type::Plain(a)), Type::Plain(b)) if a.or(*b).is_some() => Type::Plain(a.or(*b).expect("just seen")),
                (Some(Type::Flag(_) | Type::Plain(Ty::Bool)), Type::Flag(_) | Type::Plain(Ty::Bool)) => Type::Plain(Ty::Bool),
                (Some(Type::Digits(..) | Type::Plain(Ty::Int)), Type::Digits(..) | Type::Plain(Ty::Int)) => Type::Plain(Ty::Int),
                (Some(a), b) if front::same(&a, b) => a,
                _ => unsupported(format!("`{name}` has different types in this union")),
            });
        }
        match ty.expect("it is in one of them") {
            ty if everywhere => ty,
            ty @ Type::Unsupported(_) => ty,
            Type::Maybe(..) => unsupported(format!("`{name}` is only in some of the types of a union, and can be missing there as well, which is not supported yet")),
            ty if has_list(&ty) => unsupported(format!("`{name}` is a list, or has one, and is only in some of the types of a union, which is not supported yet")),
            ty => Type::Only(Tag { field: tag.clone(), set: there }, Box::new(ty)),
        }
    };
    Type::Object(names.into_iter().map(|n| (n.clone(), one(n))).collect())
}

pub(crate) fn is_union(fields: &[(String, Type)]) -> bool {
    fields.iter().any(|f| matches!(f.1, Type::Only(..)))
}

/// Whether an object with these fields is a tuple.
pub(crate) fn is_tuple<T>(fields: &[(String, T)]) -> bool {
    fields.first().is_some_and(|f| f.0.starts_with(|c: char| c.is_ascii_digit()))
}

pub(crate) fn has_list(t: &Type) -> bool {
    match t {
        Type::List(_) | Type::Keyed(..) => true,
        Type::Object(fields) => fields.iter().any(|f| has_list(&f.1)),
        Type::Maybe(_, ty) | Type::Only(_, ty) => has_list(ty),
        _ => false,
    }
}

fn spend(left: &mut usize) -> bool {
    let some = *left > 0;
    *left -= some as usize;
    some
}
