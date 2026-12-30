//! What is not the same as before in the files of a project, and which functions use it.
//! Nothing is compared by what it does here, only by what is written.

use crate::types::{self, tidy};
use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::{Parser, ParserReturn};
use oxc_span::{ContentEq, GetSpan, SourceType, Span};
use oxc_syntax::scope::ScopeFlags;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// A file as it is now.
pub struct Source {
    /// From the root of the file system, so that imports can be followed.
    pub path: PathBuf,
    pub text: String,
    /// Whether it only tests the others.
    pub test: bool,
    pub before: Before,
}

pub enum Before {
    /// It did not change.
    Same,
    /// There was no such file.
    New,
    /// Its path and text at that time.
    Was(PathBuf, String),
}

/// A name in a file, by the place of that file.
pub type Name = (usize, String);

pub struct Project {
    pub files: Vec<Source>,
    /// `None` if the file has a syntax error.
    outlines: Vec<Option<Outline>>,
    stems: Stems,
    /// Files that are found now where another one was found before.
    pub swapped: HashSet<usize>,
    /// Who uses a name.
    users: HashMap<Name, Vec<Name>>,
}

/// What is written in another way in one file.
#[derive(Debug, Default, PartialEq)]
pub struct Changed {
    /// Functions that both versions have, in their order, and parts of classes, as in
    /// `Cart.add`.
    pub functions: Vec<String>,
    /// Classes of which every part that changed is named in `functions`, `gone` or `added`.
    pub classes: Vec<String>,
    /// Constants, classes, enums and imports. Types are left out: they do nothing when the
    /// code runs.
    pub others: Vec<String>,
    pub gone: Vec<String>,
    pub added: Vec<String>,
    /// Names that lead somewhere else than before, or were not there: new imports, and
    /// what is exported under a name.
    pub leading: Vec<String>,
    /// Whether code changed that is run when the file is loaded.
    pub outside: bool,
}

impl Changed {
    /// All names that may stand for something else now.
    pub fn names(&self) -> impl Iterator<Item = String> {
        [&self.functions, &self.classes, &self.others, &self.gone, &self.added, &self.leading].into_iter().flatten().cloned()
    }
}

#[derive(Default)]
pub(crate) struct Outline {
    declared: Vec<Declared>,
    /// By the name in this file.
    pub imports: HashMap<String, (String, Taken)>,
    exports: HashMap<String, Export>,
    stars: Vec<String>,
    /// Names that get a new field in such code, as in `Config.strict = true`.
    pub set: HashSet<String>,
    /// What such code calls, and what each function changes outside of itself.
    pub called: HashSet<String>,
    pub effects: HashMap<String, HashSet<String>>,
    /// Names in code that is run when the file is loaded.
    pub loose: HashSet<String>,
}

struct Declared {
    name: String,
    function: bool,
    /// Whether it is only a type.
    erased: bool,
    uses: HashSet<String>,
}

#[derive(Clone, PartialEq)]
pub(crate) enum Taken {
    Name(String),
    All,
}

#[derive(PartialEq)]
enum Export {
    Own(String),
    From(String, Taken),
}

#[derive(Clone, Copy)]
pub(crate) struct Wrapped<'a, 'b> {
    pub function: &'b Expression<'a>,
    /// The type of what it is given, if it is written with `forwardRef` or `memo`.
    pub props: Option<&'b TSType<'a>>,
    /// Whether it is given a `ref` of its own.
    pub forwards: bool,
}

/// The component in `forwardRef(...)` or `memo(...)`. With a second argument, `memo` does
/// more than that.
fn wrapped<'a, 'b>(e: &'b Expression<'a>, imports: &HashMap<String, (String, Taken)>) -> Option<Wrapped<'a, 'b>> {
    let Expression::CallExpression(c) = e.get_inner_expression() else { return None };
    let from = |name: &str| imports.get(name).filter(|i| i.0 == "react").map(|i| &i.1);
    let called = match &c.callee {
        Expression::Identifier(id) => match from(&id.name)? {
            Taken::Name(name) => name.as_str(),
            _ => return None,
        },
        Expression::StaticMemberExpression(m) => match &m.object {
            Expression::Identifier(id) if from(&id.name).is_some_and(|t| *t == Taken::All || *t == Taken::Name("default".into())) => m.property.name.as_str(),
            _ => return None,
        },
        _ => return None,
    };
    let forwards = called == "forwardRef";
    if !forwards && called != "memo" {
        return None;
    }
    let [one] = &c.arguments[..] else { return None };
    let props = c.type_arguments.as_ref().and_then(|t| t.params.get(forwards as usize));
    let one = one.as_expression()?;
    match one.get_inner_expression() {
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => Some(Wrapped { function: one.get_inner_expression(), props, forwards }),
        _ if !forwards => wrapped(one, imports).map(|w| Wrapped { props: w.props.or(props), ..w }),
        _ => None,
    }
}

/// Something with a name, as it is written.
pub(crate) enum Piece<'a, 'b> {
    Function(&'b Function<'a>),
    Variable(&'b VariableDeclarator<'a>),
    /// A component in `forwardRef(...)` or `memo(...)` of React.
    Component(&'b VariableDeclarator<'a>, Wrapped<'a, 'b>),
    Class(&'b Class<'a>),
    Other(&'b Declaration<'a>),
    Value(&'b ExportDefaultDeclarationKind<'a>),
    /// A statement that may change the value of a variable.
    Loose(&'b Statement<'a>),
}

impl<'a> Piece<'a, '_> {
    fn same(&self, other: &Piece) -> bool {
        match (self, other) {
            (Piece::Function(a), Piece::Function(b)) => a.content_eq(b),
            (Piece::Variable(a), Piece::Variable(b)) | (Piece::Component(a, _), Piece::Component(b, _)) => a.kind.is_var() == b.kind.is_var() && a.id.content_eq(&b.id) && a.type_annotation.content_eq(&b.type_annotation) && a.init.content_eq(&b.init),
            (Piece::Class(a), Piece::Class(b)) => a.content_eq(b),
            (Piece::Other(a), Piece::Other(b)) => a.content_eq(b),
            (Piece::Value(a), Piece::Value(b)) => a.content_eq(b),
            (Piece::Loose(a), Piece::Loose(b)) => a.content_eq(b),
            _ => false,
        }
    }

    /// Every name that it uses from outside, and where.
    pub fn used(&self) -> Outer {
        let mut o = Outer::default();
        match self {
            Piece::Function(f) => {
                o.own = f.id.as_ref().map(|id| id.span.start);
                o.visit_function(f, ScopeFlags::Function);
            }
            Piece::Variable(v) | Piece::Component(v, _) => o.visit_variable_declarator(v),
            Piece::Class(c) => o.visit_class(c),
            Piece::Other(d) => o.visit_declaration(d),
            Piece::Value(d) => o.visit_export_default_declaration_kind(d),
            Piece::Loose(s) => o.visit_statement(s),
        }
        o
    }

    /// What it changes, and what it calls.
    pub fn touches(&self) -> Touches {
        let mut t = Touches::default();
        match self {
            Piece::Function(f) => t.visit_function(f, ScopeFlags::Function),
            Piece::Variable(v) | Piece::Component(v, _) => t.visit_variable_declarator(v),
            Piece::Class(c) => t.visit_class(c),
            Piece::Loose(s) => t.visit_statement(s),
            _ => {}
        }
        t
    }

    pub fn span(&self) -> Span {
        match self {
            Piece::Function(f) => f.span,
            Piece::Variable(v) | Piece::Component(v, _) => v.span,
            Piece::Class(c) => c.span,
            Piece::Other(d) => d.span(),
            Piece::Value(d) => d.span(),
            Piece::Loose(s) => s.span(),
        }
    }

    pub fn erased(&self) -> bool {
        matches!(self, Piece::Other(Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_)))
    }

    pub fn function(&self) -> bool {
        fn value(e: &Expression) -> bool {
            match e {
                Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => true,
                Expression::ParenthesizedExpression(e) => value(&e.expression),
                Expression::TSAsExpression(e) => value(&e.expression),
                Expression::TSSatisfiesExpression(e) => value(&e.expression),
                _ => false,
            }
        }
        match self {
            Piece::Function(_) | Piece::Component(..) => true,
            Piece::Variable(v) => v.init.as_ref().is_some_and(value),
            Piece::Value(ExportDefaultDeclarationKind::ArrowFunctionExpression(_) | ExportDefaultDeclarationKind::FunctionDeclaration(_)) => true,
            _ => false,
        }
    }
}

/// Finds the names that something uses and does not declare itself.
#[derive(Default)]
pub(crate) struct Outer {
    pub names: HashSet<String>,
    /// Where these names stand, and where its own name does.
    pub at: HashSet<u32>,
    own: Option<u32>,
    /// From the outside in: what is declared there, what is used there, and whether it is
    /// a function.
    scopes: Vec<(HashSet<String>, Vec<(String, u32)>, bool)>,
}

impl Outer {
    fn bind(&mut self, name: &str) {
        if let Some(s) = self.scopes.last_mut() {
            s.0.insert(name.to_string());
        }
    }

    fn open(&mut self, function: bool) {
        self.scopes.push((HashSet::new(), vec![], function));
    }

    /// What a scope does not declare is looked for around it. That it may be declared
    /// further down is known only now.
    fn close(&mut self) {
        let Some((declared, used, _)) = self.scopes.pop() else { return };
        for (name, at) in used.into_iter().filter(|u| !declared.contains(&u.0)) {
            match self.scopes.last_mut() {
                Some(s) => s.1.push((name, at)),
                None => {
                    self.names.insert(name);
                    self.at.insert(at);
                }
            }
        }
    }
}

impl<'a> Visit<'a> for Outer {
    fn enter_scope(&mut self, flags: ScopeFlags, _: &std::cell::Cell<Option<oxc_syntax::scope::ScopeId>>) {
        self.open(flags.is_function() || flags.is_class_static_block());
    }

    fn leave_scope(&mut self) {
        self.close();
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        match self.scopes.last_mut() {
            Some(s) => s.1.push((id.name.to_string(), id.span.start)),
            None => {
                self.names.insert(id.name.to_string());
                self.at.insert(id.span.start);
            }
        }
    }

    fn visit_binding_identifier(&mut self, id: &BindingIdentifier<'a>) {
        // What the piece is called is known outside of it.
        if self.scopes.is_empty() || self.own == Some(id.span.start) {
            self.at.insert(id.span.start);
        } else {
            self.bind(&id.name);
        }
    }

    // What a parameter is by default does not know the variables of the body.
    fn visit_function_body(&mut self, b: &FunctionBody<'a>) {
        self.open(true);
        walk::walk_function_body(self, b);
        self.close();
    }

    fn visit_variable_declaration(&mut self, d: &VariableDeclaration<'a>) {
        // `var` belongs to the whole function.
        if d.kind.is_var()
            && let Some(at) = self.scopes.iter().rposition(|s| s.2)
        {
            let names = d.declarations.iter().flat_map(|d| d.id.get_binding_identifiers()).map(|id| id.name.to_string());
            self.scopes[at].0.extend(names);
        }
        walk::walk_variable_declaration(self, d);
    }

    fn visit_function(&mut self, f: &Function<'a>, flags: ScopeFlags) {
        if let (FunctionType::FunctionDeclaration, Some(id)) = (f.r#type, &f.id)
            && self.own != Some(id.span.start)
        {
            self.bind(&id.name);
        }
        walk::walk_function(self, f, flags | ScopeFlags::Function);
    }

    fn visit_class(&mut self, c: &Class<'a>) {
        // The name of an expression is only known inside.
        let inside = c.r#type == ClassType::ClassExpression && c.id.is_some();
        if inside {
            self.open(false);
        }
        walk::walk_class(self, c);
        if inside {
            self.close();
        }
    }

    // Types do nothing when the code runs.
    fn visit_ts_type(&mut self, _: &TSType<'a>) {}
    fn visit_ts_type_parameter_instantiation(&mut self, _: &TSTypeParameterInstantiation<'a>) {}
    fn visit_ts_type_parameter_declaration(&mut self, _: &TSTypeParameterDeclaration<'a>) {}
    fn visit_ts_class_implements(&mut self, _: &TSClassImplements<'a>) {}
    fn visit_ts_type_alias_declaration(&mut self, _: &TSTypeAliasDeclaration<'a>) {}
    fn visit_ts_interface_declaration(&mut self, _: &TSInterfaceDeclaration<'a>) {}
}

/// Names of what some code changes: variables that get another value, and objects that get
/// something new, as in `names.set(1, "a")` or `Config.strict = true`.
#[derive(Default)]
pub(crate) struct Touches {
    pub sure: HashSet<String>,
    /// Asked to do something that is not known, as in `t.next()`.
    pub asked: HashSet<String>,
    /// Handed on to a function.
    pub maybe: HashSet<String>,
    /// The same for something in it, as `t.a` in `f(t.a)`.
    pub parts: HashSet<String>,
    /// What is called, or given to something like `forEach`.
    pub calls: HashSet<String>,
    /// What gets something new, also variables of a function, and its parameters.
    into: HashSet<String>,
    given: HashSet<String>,
    /// Variables that stand for something else, as `items` in `const { items } = Pool`.
    alias: HashMap<String, String>,
    /// The classes around, and whether `this` is the class itself.
    classes: Vec<String>,
    of_class: bool,
}

/// The first name of `a.b[c].d`, also through calls, and how many steps there are.
fn root<'e>(e: &'e Expression) -> Option<(&'e str, u32)> {
    let more = |r: Option<(&'e str, u32)>| r.map(|(n, steps)| (n, steps + 1));
    match e {
        Expression::Identifier(id) => Some((&id.name, 0)),
        Expression::ThisExpression(_) => Some(("this", 0)),
        Expression::ParenthesizedExpression(e) => root(&e.expression),
        Expression::TSAsExpression(e) => root(&e.expression),
        Expression::TSSatisfiesExpression(e) => root(&e.expression),
        Expression::TSNonNullExpression(e) => root(&e.expression),
        Expression::CallExpression(c) => root(&c.callee),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(c) => root(&c.callee),
            ChainElement::TSNonNullExpression(e) => root(&e.expression),
            e => e.as_member_expression().and_then(|m| more(root(m.object()))),
        },
        e => e.as_member_expression().and_then(|m| more(root(m.object()))),
    }
}

/// Whether a call gives something new, so that changing that changes nothing else.
fn is_fresh(e: &Expression) -> bool {
    const FRESH: [&str; 14] = ["map", "filter", "slice", "concat", "flat", "flatMap", "split", "join", "toString", "trim", "replace", "toSorted", "toReversed", "with"];
    let Expression::CallExpression(c) = e.get_inner_expression() else { return false };
    matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if FRESH.contains(&m.property.name.as_str()))
}

impl Touches {
    /// Whether something that is given to a function may be changed by it.
    pub fn given_is_changed(&self) -> bool {
        self.into.iter().any(|n| self.given.contains(n))
    }

    fn touch(&mut self, e: &Expression) {
        match root(e) {
            Some(("this", _)) if self.of_class => self.sure.extend(self.classes.last().cloned()),
            Some((name, _)) => {
                let mut name = name.to_string();
                for _ in 0..8 {
                    self.sure.insert(name.clone());
                    self.into.insert(name.clone());
                    match self.alias.get(&name) {
                        Some(of) if *of == "this" && self.of_class => return self.sure.extend(self.classes.last().cloned()),
                        Some(of) => name = of.clone(),
                        None => return,
                    }
                }
            }
            None => {}
        }
    }

    fn hand_on(&mut self, all: &[Argument]) {
        for (name, steps) in all.iter().filter_map(|a| a.as_expression().and_then(root)) {
            let of = self.alias.get(name).cloned();
            if steps == 0 { &mut self.maybe } else { &mut self.parts }.extend([name.to_string()].into_iter().chain(of));
        }
    }

    fn stands_for(&mut self, id: &BindingPattern, e: &Expression) {
        if let Some((from, _)) = root(e).filter(|_| !is_fresh(e)) {
            let from = from.to_string();
            self.alias.extend(id.get_binding_identifiers().iter().map(|id| (id.name.to_string(), from.clone())).filter(|(a, b)| a != b));
        }
    }
}

impl<'a> Visit<'a> for Touches {
    fn visit_simple_assignment_target(&mut self, t: &SimpleAssignmentTarget<'a>) {
        match t {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => _ = self.sure.insert(id.name.to_string()),
            t => {
                if let Some(m) = t.as_member_expression() {
                    self.touch(m.object());
                }
            }
        }
        walk::walk_simple_assignment_target(self, t);
    }

    fn visit_assignment_target_property_identifier(&mut self, p: &AssignmentTargetPropertyIdentifier<'a>) {
        self.sure.insert(p.binding.name.to_string());
        walk::walk_assignment_target_property_identifier(self, p);
    }

    fn visit_unary_expression(&mut self, u: &UnaryExpression<'a>) {
        if u.operator == UnaryOperator::Delete
            && let Some(m) = u.argument.as_member_expression()
        {
            self.touch(m.object());
        }
        walk::walk_unary_expression(self, u);
    }

    fn visit_variable_declarator(&mut self, v: &VariableDeclarator<'a>) {
        if let Some(e) = &v.init {
            self.stands_for(&v.id, e);
        }
        walk::walk_variable_declarator(self, v);
    }

    fn visit_for_of_statement(&mut self, f: &ForOfStatement<'a>) {
        if let ForStatementLeft::VariableDeclaration(d) = &f.left {
            d.declarations.iter().for_each(|d| self.stands_for(&d.id, &f.right));
        }
        walk::walk_for_of_statement(self, f);
    }

    fn visit_formal_parameters(&mut self, p: &FormalParameters<'a>) {
        let all = p.items.iter().map(|p| &p.pattern).chain(p.rest.iter().map(|r| &r.rest.argument));
        self.given.extend(all.flat_map(|p| p.get_binding_identifiers()).map(|id| id.name.to_string()));
        walk::walk_formal_parameters(self, p);
    }

    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        const CHANGE: [&str; 13] = ["set", "add", "delete", "clear", "push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin"];
        const READ: [&str; 41] = [
            "format", "formatToParts",
            "get", "has", "keys", "values", "entries", "forEach", "map", "filter", "some", "every", "find", "findIndex", "findLast", "findLastIndex", "includes", "indexOf", "lastIndexOf", "join", "slice", "concat", "at", "reduce", "reduceRight", "flat",
            "flatMap", "toString", "charAt", "charCodeAt", "startsWith", "endsWith", "split", "trim", "toUpperCase", "toLowerCase", "replace", "replaceAll", "test", "padStart", "toFixed",
        ];
        const PURE: [&str; 9] = ["Object", "Array", "String", "Number", "Boolean", "Math", "JSON", "Symbol", "BigInt"];
        let first = c.arguments.first().and_then(|a| a.as_expression());
        let mut pure = matches!(&c.callee, Expression::Identifier(id) if PURE.contains(&id.name.as_str()));
        if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() {
            let (method, from) = (m.property.name.as_str(), root(&m.object));
            if let Some((name, steps)) = from {
                if name == "Object" && (["assign", "setPrototypeOf"].contains(&method) || method.starts_with("defineP")) {
                    first.into_iter().for_each(|e| self.touch(e));
                }
                // Also `Object.prototype.hasOwnProperty.call(t, k)`.
                pure = PURE.contains(&name);
                if CHANGE.contains(&method) {
                    self.touch(&m.object);
                } else if !READ.contains(&method) && !pure {
                    if steps == 0 { &mut self.asked } else { &mut self.parts }.insert(name.into());
                }
            }
        }
        self.calls.extend(root(&c.callee).map(|r| r.0.to_string()));
        if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if READ.contains(&m.property.name.as_str())) {
            self.calls.extend(c.arguments.iter().filter_map(|a| a.as_expression().and_then(root)).map(|r| r.0.to_string()));
        }
        if !pure {
            self.hand_on(&c.arguments);
        }
        walk::walk_call_expression(self, c);
    }

    fn visit_new_expression(&mut self, n: &NewExpression<'a>) {
        self.calls.extend(root(&n.callee).map(|r| r.0.to_string()));
        if !matches!(&n.callee, Expression::Identifier(id) if ["Map", "Set", "Date", "Error", "Array"].contains(&id.name.as_str())) {
            self.hand_on(&n.arguments);
        }
        walk::walk_new_expression(self, n);
    }

    fn visit_class(&mut self, c: &Class<'a>) {
        self.classes.push(c.id.as_ref().map_or_else(String::new, |id| id.name.to_string()));
        walk::walk_class(self, c);
        self.classes.pop();
    }

    fn visit_method_definition(&mut self, m: &MethodDefinition<'a>) {
        let before = std::mem::replace(&mut self.of_class, m.r#static);
        walk::walk_method_definition(self, m);
        self.of_class = before;
    }
}

/// Whether this only says what a component is called, as in `Card.displayName = "Card"`.
fn says_the_name(s: &Statement) -> bool {
    let Statement::ExpressionStatement(s) = s else { return false };
    let Expression::AssignmentExpression(a) = &s.expression else { return false };
    matches!(a.left.as_member_expression(), Some(MemberExpression::StaticMemberExpression(m)) if m.property.name == "displayName" && m.object.is_identifier_reference())
}

/// The class, if there is nothing else of that name.
fn class<'a, 'b>(all: &[Piece<'a, 'b>]) -> Option<&'b Class<'a>> {
    match all {
        [Piece::Class(c)] => Some(c),
        _ => None,
    }
}

/// What a part of a class is called, if that is written there, and if it belongs to the
/// class itself. `None` for what has no name, as a `static` block, and for a name that looks
/// like one of `label`.
pub(crate) fn part(e: &ClassElement) -> Option<(String, bool)> {
    let (key, own) = match e {
        ClassElement::MethodDefinition(m) => (&m.key, m.r#static),
        ClassElement::PropertyDefinition(p) => (&p.key, p.r#static),
        _ => return None,
    };
    match key {
        PropertyKey::PrivateIdentifier(id) => Some((format!("#{}", id.name), own)),
        // The name is printed, so it must not say anything to a terminal.
        key => key.static_name().map(|n| (n.to_string(), own)).filter(|n| crate::trial::harmless(&n.0) == n.0 && !n.0.starts_with(STATIC)),
    }
}

/// Stands before the name of a part of the class itself if objects have one of that name too.
const STATIC: &str = "static ";

pub(crate) fn label(name: &str, own: bool, twice: bool) -> String {
    format!("{}{name}", if own && twice { STATIC } else { "" })
}

/// Which part of this class is called so: its name, and whether it belongs to the class itself.
pub(crate) fn meant(c: &Class, label: &str) -> (String, bool) {
    if let Some(name) = label.strip_prefix(STATIC) {
        return (name.into(), true);
    }
    let has = |own| c.body.body.iter().filter_map(part).any(|p| p.0 == label && p.1 == own);
    (label.into(), !has(false) && has(true))
}

/// Everything in this class that is called so, as a getter and its setter.
pub(crate) fn those<'a, 'b>(c: &'b Class<'a>, label: &str) -> Vec<&'b ClassElement<'a>> {
    let key = meant(c, label);
    c.body.body.iter().filter(|e| part(e).is_some_and(|p| p == key)).collect()
}

/// The function that is written as the value of a field.
pub(crate) fn field_function<'a, 'b>(p: &'b PropertyDefinition<'a>) -> Option<&'b Expression<'a>> {
    p.value.as_ref().map(|e| e.get_inner_expression()).filter(|e| matches!(e, Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)))
}

impl Changed {
    /// Notes the parts of a class that are not the same. Gives whether that is all.
    fn parts(&mut self, name: &str, was: &Class, now: &Class) -> bool {
        type Parts<'a, 'b> = Vec<((String, bool), Vec<&'b ClassElement<'a>>)>;
        fn parts<'a, 'b>(c: &'b Class<'a>) -> (Parts<'a, 'b>, Vec<&'b ClassElement<'a>>) {
            let (mut out, mut rest): (Parts, Vec<_>) = (vec![], vec![]);
            for e in &c.body.body {
                match part(e) {
                    Some(key) => match out.iter_mut().find(|p| p.0 == key) {
                        Some(p) => p.1.push(e),
                        None => out.push((key, vec![e])),
                    },
                    None => rest.push(e),
                }
            }
            (out, rest)
        }
        let function = |all: &[&ClassElement]| all.iter().all(|e| match e {
            ClassElement::PropertyDefinition(p) => field_function(p).is_some(),
            _ => true,
        });
        // The type of a field does nothing when the code runs.
        let same = |a: &ClassElement, b: &ClassElement| match (a, b) {
            (ClassElement::PropertyDefinition(x), ClassElement::PropertyDefinition(y)) => x.value.content_eq(&y.value) && x.decorators.content_eq(&y.decorators) && x.declare == y.declare,
            _ => a.content_eq(b),
        };
        let ((a, more), (b, others)) = (parts(was), parts(now));
        let mut all = was.super_class.content_eq(&now.super_class) && was.decorators.content_eq(&now.decorators) && more.len() == others.len() && more.iter().zip(&others).all(|(a, b)| a.content_eq(b));
        // Something of the class itself and of its objects may have one name.
        let twice = |k: &(String, bool)| [&a, &b].iter().any(|p| p.iter().any(|p| p.0.0 == k.0 && p.0.1 != k.1));
        // These do something without being called, and others may be there already.
        let quiet = |k: &(String, bool)| was.super_class.is_none() && now.super_class.is_none() && !["constructor", "toString", "toJSON", "valueOf", "toLocaleString"].contains(&k.0.as_str());
        for (key, now) in &b {
            let full = format!("{name}.{}", label(&key.0, key.1, twice(key)));
            match a.iter().find(|p| p.0 == *key).map(|p| &p.1) {
                Some(was) if was.len() == now.len() && was.iter().zip(now).all(|(a, b)| same(a, b)) => {}
                Some(was) if function(was) == function(now) => {
                    // `f = () => ...` belongs to each object, and can be taken out of it.
                    all &= was.iter().zip(now).all(|(a, b)| matches!(a, ClassElement::PropertyDefinition(_)) == matches!(b, ClassElement::PropertyDefinition(_)));
                    self.functions.push(full);
                }
                None if function(now) => {
                    all &= quiet(key);
                    self.added.push(full);
                }
                // As a getter that is a field now. That also changes how an object is made.
                Some(was) if function(was) != function(now) => {
                    all = false;
                    self.functions.push(full);
                }
                _ => all = false,
            }
        }
        for (key, was) in a.iter().filter(|p| !b.iter().any(|q| q.0 == p.0)) {
            match function(was) {
                true => {
                    all &= quiet(key);
                    self.gone.push(format!("{name}.{}", label(&key.0, key.1, twice(key))));
                }
                false => all = false,
            }
        }
        // Fields get their values in the order in which they are written, also functions.
        let field = |all: &[&ClassElement]| all.iter().any(|e| matches!(e, ClassElement::PropertyDefinition(_)));
        let order = |p: &Parts, other: &Parts| p.iter().filter(|p| field(&p.1) && other.iter().any(|o| o.0 == p.0)).map(|p| p.0.clone()).collect::<Vec<_>>();
        all && order(&a, &b) == order(&b, &a)
    }
}

/// All pieces of a file, those with one name together.
pub(crate) struct Pieces<'a, 'b> {
    pub named: Vec<(String, Vec<Piece<'a, 'b>>)>,
    loose: Vec<&'b Statement<'a>>,
    pub outline: Outline,
}

impl<'a, 'b> Pieces<'a, 'b> {
    pub fn of(program: &'b Program<'a>) -> Self {
        let mut p = Pieces { named: vec![], loose: vec![], outline: Outline::default() };
        program.body.iter().for_each(|s| p.statement(s));
        for x in p.named.iter_mut().flat_map(|n| &mut n.1) {
            if let Piece::Variable(v) = x
                && let Some(w) = v.init.as_ref().filter(|_| matches!(v.id, BindingPattern::BindingIdentifier(_))).and_then(|e| wrapped(e, &p.outline.imports))
            {
                *x = Piece::Component(v, w);
            }
        }
        // What a function or a class changes outside, also through others of this file.
        let mut effects: HashMap<String, (HashSet<String>, HashSet<String>)> = HashMap::new();
        for (name, all) in p.named.iter().filter(|n| n.1.iter().any(|x| x.function() || matches!(x, Piece::Class(_)))) {
            let of = effects.entry(name.clone()).or_default();
            for x in all {
                let (t, used) = (x.touches(), x.used().names);
                of.0.extend(t.sure.into_iter().filter(|n| used.contains(n) || n == name));
                of.1.extend(t.calls.into_iter().filter(|n| used.contains(n)));
            }
        }
        let reach = |from: &HashSet<String>| {
            let (mut changed, mut called, mut next) = (HashSet::new(), HashSet::new(), from.iter().collect::<Vec<_>>());
            while let Some(n) = next.pop() {
                if called.insert(n.clone())
                    && let Some((own, more)) = effects.get(n)
                {
                    changed.extend(own.iter().cloned());
                    next.extend(more);
                }
            }
            (changed, called)
        };
        for name in effects.keys() {
            p.outline.effects.insert(name.clone(), reach(&HashSet::from([name.clone()])).0);
        }
        for s in std::mem::take(&mut p.loose) {
            if says_the_name(s) {
                p.loose.push(s);
                continue;
            }
            let uses = Piece::Loose(s).used().names;
            let mut touches = Piece::Loose(s).touches();
            // As in `init()`, which gives `ready` its value.
            let (changed, called) = reach(&touches.calls);
            p.outline.called.extend(called);
            touches.sure.extend(changed.iter().cloned());
            // As in `sizes.large = 3`. A function stays the same if it is called here.
            let data = |all: &[Piece]| all.iter().any(|x| matches!(x, Piece::Variable(_)) && !x.function());
            for (_, all) in p.named.iter_mut().filter(|(name, all)| uses.contains(name) && data(all) || (uses.contains(name) || changed.contains(name)) && touches.sure.contains(name)) {
                all.push(Piece::Loose(s));
            }
            p.outline.set.extend(touches.sure.iter().filter(|n| uses.contains(*n) || changed.contains(*n)).cloned());
            p.outline.loose.extend(uses);
            p.loose.push(s);
        }
        for (name, all) in &p.named {
            let uses = all.iter().flat_map(|x| x.used().names).collect();
            let erased = all.iter().all(|x| x.erased());
            p.outline.declared.push(Declared { name: name.clone(), function: all.iter().any(|x| x.function()), erased, uses });
        }
        p
    }

    fn add(&mut self, name: &str, piece: Piece<'a, 'b>) {
        match self.named.iter_mut().find(|n| n.0 == name) {
            Some(n) => n.1.push(piece),
            None => self.named.push((name.into(), vec![piece])),
        }
    }

    /// Returns the names that are declared.
    fn declaration(&mut self, d: &'b Declaration<'a>) -> Vec<String> {
        let name = match d {
            Declaration::VariableDeclaration(v) => {
                let mut all = vec![];
                for d in &v.declarations {
                    for id in d.id.get_binding_identifiers() {
                        self.add(&id.name, Piece::Variable(d));
                        all.push(id.name.to_string());
                    }
                }
                return all;
            }
            Declaration::FunctionDeclaration(f) => {
                let Some(id) = &f.id else { return vec![] };
                self.add(&id.name, Piece::Function(f));
                &id.name
            }
            Declaration::ClassDeclaration(c) => {
                let Some(id) = &c.id else { return vec![] };
                self.add(&id.name, Piece::Class(c));
                &id.name
            }
            Declaration::TSTypeAliasDeclaration(t) => &t.id.name,
            Declaration::TSInterfaceDeclaration(t) => &t.id.name,
            Declaration::TSEnumDeclaration(t) => &t.id.name,
            Declaration::TSImportEqualsDeclaration(t) => &t.id.name,
            Declaration::TSModuleDeclaration(t) => match &t.id {
                TSModuleDeclarationName::Identifier(id) => &id.name,
                TSModuleDeclarationName::StringLiteral(_) => return vec![],
            },
            _ => return vec![],
        };
        if !matches!(d, Declaration::FunctionDeclaration(_) | Declaration::ClassDeclaration(_)) {
            self.add(name, Piece::Other(d));
        }
        vec![name.to_string()]
    }

    fn statement(&mut self, s: &'b Statement<'a>) {
        let own = |name: &str| Export::Own(name.into());
        match s {
            Statement::ImportDeclaration(i) if i.specifiers.as_ref().is_some_and(|s| !s.is_empty()) => {
                for s in i.specifiers.iter().flatten() {
                    let taken = match s {
                        ImportDeclarationSpecifier::ImportSpecifier(s) => Taken::Name(s.imported.name().to_string()),
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(_) => Taken::Name("default".into()),
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => Taken::All,
                    };
                    self.outline.imports.insert(s.name().to_string(), (i.source.value.to_string(), taken));
                }
            }
            Statement::ExportNamedDeclaration(d) => {
                for name in d.declaration.as_ref().map(|d| self.declaration(d)).unwrap_or_default() {
                    self.outline.exports.insert(name.clone(), own(&name));
                }
                for s in &d.specifiers {
                    let local = s.local.name().to_string();
                    let export = match &d.source {
                        Some(from) => Export::From(from.value.to_string(), Taken::Name(local)),
                        None => Export::Own(local),
                    };
                    self.outline.exports.insert(s.exported.name().to_string(), export);
                }
            }
            Statement::ExportAllDeclaration(d) => match &d.exported {
                Some(name) => {
                    self.outline.exports.insert(name.name().to_string(), Export::From(d.source.value.to_string(), Taken::All));
                }
                None => self.outline.stars.push(d.source.value.to_string()),
            },
            Statement::ExportDefaultDeclaration(d) => {
                let (name, piece) = match &d.declaration {
                    ExportDefaultDeclarationKind::Identifier(id) => {
                        self.outline.exports.insert("default".into(), own(&id.name));
                        return;
                    }
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => (f.id.as_ref(), Piece::Function(f)),
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => (c.id.as_ref(), Piece::Class(c)),
                    kind => (None, Piece::Value(kind)),
                };
                let name = name.map_or("default", |id| id.name.as_str());
                self.add(name, piece);
                self.outline.exports.insert("default".into(), own(name));
            }
            s => match s.as_declaration() {
                Some(d) => {
                    self.declaration(d);
                }
                None => self.loose.push(s),
            },
        }
    }
}

fn parsed<'a>(alloc: &'a Allocator, text: &'a str, path: &Path) -> Option<ParserReturn<'a>> {
    let ret = Parser::new(alloc, text, SourceType::from_path(path).unwrap_or(SourceType::ts())).parse();
    (!ret.panicked && ret.errors.is_empty()).then_some(ret)
}

/// Without the ending, so that `./a`, `./a.js` and `a.ts` are one place.
fn stem(path: &Path) -> String {
    let text = types::shown(&tidy(path));
    let text = [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"].iter().find_map(|e| text.strip_suffix(e)).unwrap_or(&text);
    text.strip_suffix("/index").unwrap_or(text).into()
}

/// All files by their paths without endings.
pub(crate) struct Stems(HashMap<String, usize>);

impl Stems {
    pub fn new<'p>(paths: impl Iterator<Item = (usize, &'p Path)>) -> Stems {
        let mut all = HashMap::new();
        for (i, path) in paths {
            // `a.ts` goes before `a/index.ts`.
            let folder = path.file_stem().is_some_and(|s| s == "index");
            match folder {
                true => _ = all.entry(stem(path)).or_insert(i),
                false => _ = all.insert(stem(path), i),
            }
        }
        Stems(all)
    }

    /// The file that is imported. `@/` and `~/` are taken for the folder of the project
    /// or its `src`, if there is only one such file.
    pub fn find(&self, by: &Path, from: &str) -> Option<usize> {
        let dir = by.parent()?;
        if from.starts_with('.') {
            return self.0.get(&stem(&dir.join(from))).copied();
        }
        let rest = from.strip_prefix("@/").or_else(|| from.strip_prefix("~/"))?;
        let found: HashSet<usize> = dir.ancestors().flat_map(|d| [d.join("src").join(rest), d.join(rest)]).filter_map(|p| self.0.get(&stem(&p)).copied()).collect();
        found.iter().next().copied().filter(|_| found.len() == 1)
    }
}

/// Where a name that a file exports is declared, over all files that pass it on, which
/// are noted in `through`.
pub(crate) fn follow<'o>(at: usize, taken: &Taken, outline: &dyn Fn(usize) -> Option<&'o Outline>, place: &dyn Fn(usize, &str) -> Option<usize>, through: &mut HashSet<Name>) -> Vec<Name> {
    let Some(o) = outline(at) else { return vec![] };
    let name = match taken {
        Taken::Name(name) => Some(name),
        Taken::All => None,
    };
    if !through.insert((at, exported(name))) {
        return vec![];
    }
    let mut out = vec![];
    for (_, e) in o.exports.iter().filter(|e| name.is_none_or(|n| n == e.0)) {
        let (from, taken) = match e {
            Export::Own(own) => match o.imports.get(own) {
                Some((from, taken)) => (from, taken),
                None => {
                    out.push((at, own.clone()));
                    continue;
                }
            },
            Export::From(from, taken) => (from, taken),
        };
        if let Some(next) = place(at, from) {
            out.extend(follow(next, taken, outline, place, through));
        }
    }
    if out.is_empty() || name.is_none() {
        // Whatever is passed on as a whole may have the name some day.
        through.insert((at, exported(None)));
        for next in o.stars.iter().filter_map(|from| place(at, from)) {
            out.extend(follow(next, taken, outline, place, through));
        }
    }
    out
}

/// How a name that is exported is called among the names of a file.
fn exported(name: Option<&String>) -> String {
    format!("export {}", name.map_or("*", |n| n))
}

impl Project {
    /// `gone` are files that are not there any more.
    pub fn new(files: Vec<Source>, gone: &[PathBuf]) -> Project {
        let outlines: Vec<_> = files
            .iter()
            .map(|f| {
                let alloc = Allocator::default();
                parsed(&alloc, &f.text, &f.path).map(|ret| Pieces::of(&ret.program).outline)
            })
            .collect();
        let stems = Stems::new(files.iter().enumerate().map(|(i, f)| (i, f.path.as_path())));
        let old: Vec<Option<&Path>> = files
            .iter()
            .map(|f| match &f.before {
                Before::Same => Some(f.path.as_path()),
                Before::Was(path, _) => Some(path.as_path()),
                Before::New => None,
            })
            .chain(gone.iter().map(|p| Some(p.as_path())))
            .collect();
        let before = Stems::new(old.iter().enumerate().filter_map(|(i, p)| Some((i, (*p)?))));
        // A file that only moved is another one here as well, if one is there already.
        let swapped = stems.0.iter().filter(|(stem, i)| before.0.get(*stem).is_some_and(|was| was != *i)).map(|s| *s.1).collect();
        let mut p = Project { files, outlines, stems, swapped, users: HashMap::new() };
        let mut users: HashMap<Name, Vec<Name>> = HashMap::new();
        for (i, o) in p.outlines.iter().enumerate().filter_map(|(i, o)| Some((i, o.as_ref()?))) {
            for d in o.declared.iter().filter(|d| !d.erased) {
                for name in &d.uses {
                    if o.imports.contains_key(name) || o.declared.iter().any(|d| d.name == *name && !d.erased) {
                        users.entry((i, name.clone())).or_default().push((i, d.name.clone()));
                    }
                }
            }
            for (name, (from, taken)) in &o.imports {
                let Some(at) = p.place(i, from) else { continue };
                let mut through = HashSet::new();
                let targets = follow(at, taken, &|i| p.outlines[i].as_ref(), &|by, from| p.place(by, from), &mut through);
                for target in targets.into_iter().chain(through) {
                    users.entry(target).or_default().push((i, name.clone()));
                }
            }
        }
        p.users = users;
        p
    }

    fn place(&self, by: usize, from: &str) -> Option<usize> {
        self.stems.find(&self.files[by].path, from)
    }

    /// What changed in a file that both versions have, or which of them has a syntax
    /// error: `true` for the newer one.
    pub fn changed(&self, i: usize) -> Result<Changed, bool> {
        let f = &self.files[i];
        let Before::Was(old_path, old) = &f.before else { return Ok(Changed::default()) };
        let (first, second) = (Allocator::default(), Allocator::default());
        let b = parsed(&second, &f.text, &f.path).ok_or(true)?;
        let a = parsed(&first, old, old_path).ok_or(false)?;
        let (a, b) = (Pieces::of(&a.program), Pieces::of(&b.program));
        let mut out = Changed::default();
        for ((name, now), d) in b.named.iter().zip(&b.outline.declared) {
            let was = a.named.iter().position(|n| n.0 == *name);
            let function = d.function && was.is_none_or(|n| a.outline.declared[n].function);
            match was.map(|n| &a.named[n].1) {
                Some(was) if was.len() == now.len() && was.iter().zip(now).all(|(a, b)| a.same(b)) => {}
                Some(_) if function => out.functions.push(name.clone()),
                None if function => out.added.push(name.clone()),
                _ if d.erased => {}
                Some(was) => match (class(was), class(now)) {
                    (Some(x), Some(y)) => {
                        if out.parts(name, x, y) { &mut out.classes } else { &mut out.others }.push(name.clone());
                    }
                    _ => out.others.push(name.clone()),
                },
                _ => out.others.push(name.clone()),
            }
        }
        for d in a.outline.declared.iter().filter(|d| !d.erased && !b.named.iter().any(|n| n.0 == d.name)) {
            if d.function { &mut out.gone } else { &mut out.others }.push(d.name.clone());
        }
        let mut imports: Vec<_> = b.outline.imports.iter().filter(|(name, now)| !a.outline.imports.get(*name).is_some_and(|was| self.moved(i, old_path, was, now))).map(|i| i.0.clone()).collect();
        imports.sort();
        out.others.extend(imports.iter().filter(|n| a.outline.imports.contains_key(*n) || a.named.iter().any(|a| a.0 == **n)).cloned());
        out.leading = imports.iter().filter(|n| !out.others.contains(n)).cloned().collect();
        let (was, now) = (&a.outline, &b.outline);
        let same = |x: Option<&Export>, y: Option<&Export>| match (x, y) {
            (Some(Export::From(a, x)), Some(Export::From(b, y))) => self.moved(i, old_path, &(a.clone(), x.clone()), &(b.clone(), y.clone())),
            (x, y) => x == y,
        };
        let names: BTreeSet<&String> = was.exports.keys().chain(now.exports.keys()).collect();
        for n in names.into_iter().filter(|n| !same(was.exports.get(*n), now.exports.get(*n))) {
            // A new one concerns nobody yet, and what was removed with its function is said there.
            let expected = match (was.exports.get(n), now.exports.get(n)) {
                (Some(Export::Own(own)), None) => out.gone.contains(own) || out.others.contains(own),
                (was, _) => was.is_none(),
            };
            if expected { &mut out.leading } else { &mut out.others }.push(exported(Some(n)));
        }
        let all = Taken::All;
        if was.stars.len() != now.stars.len() || was.stars.iter().zip(&now.stars).any(|(a, b)| !self.moved(i, old_path, &(a.clone(), all.clone()), &(b.clone(), all.clone()))) {
            out.others.push(exported(None));
        }
        out.outside = a.loose.len() != b.loose.len() || a.loose.iter().zip(&b.loose).any(|(a, b)| !a.content_eq(b));
        // What is run when the file is loaded may do something else in another order.
        let order = |p: &Pieces, other: &Pieces| -> Vec<String> {
            let mut all: Vec<(u32, String)> = p.loose.iter().enumerate().map(|(n, s)| (s.span().start, format!("{n}"))).collect();
            let run = |x: &Piece| matches!(x, Piece::Class(_)) || (matches!(x, Piece::Variable(_)) && !x.function());
            all.extend(p.named.iter().filter(|(name, x)| x.iter().any(run) && other.named.iter().any(|o| o.0 == *name && o.1.iter().any(run))).map(|(name, x)| (x[0].span().start, name.clone())));
            all.sort();
            all.into_iter().map(|x| x.1).collect()
        };
        if !out.outside && order(&a, &b) != order(&b, &a) {
            out.outside = true;
            let made = |x: &Piece| matches!(x, Piece::Variable(v) if !x.function() && !v.init.as_ref().is_none_or(|e| e.is_literal()));
            out.leading.extend(b.named.iter().filter(|n| n.1.iter().any(made)).map(|n| n.0.clone()));
        }
        Ok(out)
    }

    /// Whether an import still leads to the same file, which may have another name now.
    fn moved(&self, by: usize, old_by: &Path, was: &(String, Taken), now: &(String, Taken)) -> bool {
        if was.1 != now.1 {
            return false;
        }
        let Some(at) = self.place(by, &now.0) else { return was.0 == now.0 };
        if !was.0.starts_with('.') {
            return was.0 == now.0;
        }
        let before = match &self.files[at].before {
            Before::Was(path, _) => path,
            _ => &self.files[at].path,
        };
        stem(&old_by.parent().unwrap_or(Path::new("")).join(&was.0)) == stem(before)
    }

    /// Whether something that this file imports may be another file than before.
    pub fn unsure(&self, i: usize) -> bool {
        !self.swapped.is_empty() && self.outlines[i].as_ref().is_none_or(|o| !o.imports.is_empty())
    }

    /// Everything in a file that something else can lead to.
    pub fn names(&self, i: usize) -> Vec<Name> {
        let Some(o) = &self.outlines[i] else { return vec![] };
        let exports = o.exports.keys().map(|n| exported(Some(n))).chain([exported(None)]);
        o.declared.iter().map(|d| d.name.clone()).chain(exports).map(|n| (i, n)).collect()
    }

    /// Names that are imported from one of these files, which are no TypeScript.
    pub fn taken_from(&self, others: &[PathBuf]) -> Vec<Name> {
        let others: HashSet<String> = others.iter().map(|p| stem(p)).collect();
        let mut out = vec![];
        for (i, o) in self.outlines.iter().enumerate().filter_map(|(i, o)| Some((i, o.as_ref()?))) {
            let dir = self.files[i].path.parent().unwrap_or(Path::new(""));
            let hit = |from: &str| from.starts_with('.') && self.place(i, from).is_none() && others.contains(&stem(&dir.join(from)));
            out.extend(o.imports.iter().filter(|(_, (from, _))| hit(from)).map(|(name, _)| (i, name.clone())));
        }
        out
    }

    pub fn is_function(&self, name: &Name) -> bool {
        self.outlines[name.0].iter().flat_map(|o| &o.declared).any(|d| d.function && d.name == name.1)
    }

    /// All functions that use one of these, also through others, but not through those
    /// in `stop`. The first ones are only among them if they use another one.
    pub fn users(&self, of: &[Name], stop: &HashSet<Name>) -> BTreeSet<Name> {
        let mut seen = self.all_users(of, stop);
        seen.retain(|n| self.is_function(n));
        seen
    }

    /// What did not change itself, and only uses what is `fine`: that is as good as before.
    /// `roots` changed, `touched` may do something else because of them, and `other` does.
    pub fn kept(&self, touched: &HashSet<Name>, roots: &HashSet<Name>, fine: &HashSet<Name>, other: &HashSet<Name>) -> HashSet<Name> {
        let mut good: HashSet<Name> = touched.iter().filter(|n| !roots.contains(*n) && !other.contains(*n)).cloned().collect();
        let mut odd: Vec<Name> = touched.iter().filter(|n| !good.contains(*n) && !fine.contains(*n)).cloned().collect();
        while let Some(n) = odd.pop() {
            for user in self.users.get(&n).into_iter().flatten() {
                if good.remove(user) && !fine.contains(user) {
                    odd.push(user.clone());
                }
            }
        }
        good
    }

    /// Also constants and the like.
    pub fn all_users(&self, of: &[Name], stop: &HashSet<Name>) -> BTreeSet<Name> {
        let mut seen: BTreeSet<Name> = BTreeSet::new();
        let mut next: Vec<&Name> = of.iter().collect();
        while let Some(name) = next.pop() {
            for user in self.users.get(name).into_iter().flatten() {
                if !stop.contains(user) && seen.insert(user.clone()) {
                    next.push(user);
                }
            }
        }
        seen
    }
}
