//! Signs in the files of a project that a number is not always whole.
//!
//! `add --int` rests on the word of the user, who may not know every call. This
//! follows values from where a fraction arises, such as `a / b`, through
//! variables, fields, parameters and results, also into functions of other
//! files that were named. It goes by names, so it can see a fraction where there
//! is none. It does not follow elements of arrays and calls of methods.

use crate::ast::MAX_SAFE;
use crate::types;
use oxc_allocator::Allocator;
use oxc_ast::ast as js;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator, UnaryOperator};
use oxc_syntax::scope::ScopeFlags;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// A fraction that ends up somewhere.
#[derive(Clone, Debug)]
pub struct Trace {
    /// The number, or the expression in backticks.
    pub value: String,
    /// The file it is in, as it is shown.
    pub file: String,
}

impl Trace {
    pub fn certainty(&self) -> &'static str {
        if self.value.starts_with('`') { "which may not be whole" } else { "which is not whole" }
    }
}

/// Where values go. Variables belong to an outermost function, or to the file.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Var(String, u32),
    Field(String),
    /// The n-th argument of calls to a function of this file.
    Argument(String, usize),
    Result(String),
    /// The same for a function that this file imports, by its name there.
    Imported(String, usize),
    ImportedResult(String),
    /// Another value that a file exports, such as a constant.
    ImportedValue(String),
    /// A type alias that a value is written with.
    Alias(String),
}

/// What is known about some files. Functions go by their exported names.
#[derive(Clone, Debug, Default)]
pub struct Traces {
    seen: BTreeMap<Node, Trace>,
    /// Functions that were looked at, so that their results are known.
    functions: HashSet<Origin>,
    /// The real path of the file that these are for, to see what it imports.
    pub at: Option<PathBuf>,
}

/// The file that something is imported from, and its name there.
type Origin = (PathBuf, String);

const THIS: &str = "this file";

/// Every file can have a default export, so that name needs the file with it.
/// If that is not known, it stands for any of them.
fn name_in(module: Option<&Path>, name: &str) -> String {
    match module {
        Some(path) if name == "default" => format!("default of {}", path.display()),
        _ => name.to_string(),
    }
}

impl Traces {
    /// A fraction that this function is called with.
    pub fn of_call(&self, name: &str) -> Option<&Trace> {
        self.seen.iter().find(|(n, _)| matches!(n, Node::Argument(f, _) if f == name)).map(|a| a.1)
    }

    pub fn of_field(&self, name: &str) -> Option<&Trace> {
        self.seen.get(&Node::Field(name.to_string()))
    }

    pub(crate) fn of_alias(&self, name: &str) -> bool {
        self.seen.contains_key(&Node::Alias(name.to_string()))
    }

    /// The traces of all these files together, for use in any of them. Each is
    /// given with the name it is shown by.
    pub fn of_project(files: &[(String, Rc<Facts>)]) -> Traces {
        type Files = Vec<(String, Rc<Facts>)>;
        thread_local! {
            /// Every file of a project asks the same question.
            static LAST: RefCell<(Files, Traces)> = RefCell::default();
        }
        let same = |last: &Files| {
            last.len() == files.len() && last.iter().zip(files).all(|(a, b)| a.0 == b.0 && Rc::ptr_eq(&a.1, &b.1))
        };
        if let Some(known) = LAST.with_borrow(|l| same(&l.0).then(|| l.1.clone())) {
            return known;
        }
        let all = Traces::together(files);
        LAST.set((files.to_vec(), all.clone()));
        all
    }

    fn together(files: &[(String, Rc<Facts>)]) -> Traces {
        let mut all = Traces::default();
        for (_, f) in files {
            let known = f.exports.iter().filter(|e| f.bodies.contains(&e.1));
            all.functions.extend(known.filter_map(|e| Some((f.path.clone()?, e.0.clone()))));
        }
        // A fraction can go through one file into the next.
        loop {
            let before = all.seen.len();
            for (name, f) in files {
                for (node, trace) in f.solve(&all).seen {
                    let nodes = match node {
                        Node::Field(_)
                        | Node::Alias(_)
                        | Node::Imported(..)
                        | Node::ImportedResult(_)
                        | Node::ImportedValue(_) => vec![node],
                        Node::Var(local, FILE) => {
                            f.exported_as(&local).map(|n| Node::ImportedValue(n.clone())).collect()
                        }
                        Node::Result(local) => {
                            f.exported_as(&local).map(|n| Node::ImportedResult(n.clone())).collect()
                        }
                        _ => continue,
                    };
                    for node in nodes {
                        let file = if trace.file == THIS { name.clone() } else { trace.file.clone() };
                        all.seen.entry(node).or_insert(Trace { file, value: trace.value.clone() });
                    }
                }
            }
            if all.seen.len() == before {
                return all;
            }
        }
    }

    /// Calls the file with this name `this file`.
    pub fn seen_from(mut self, name: &str) -> Traces {
        self.seen.values_mut().filter(|t| t.file == name).for_each(|t| t.file = THIS.into());
        self
    }
}

/// How values move in one file.
#[derive(Debug, Default)]
pub struct Facts {
    path: Option<PathBuf>,
    flows: Vec<Flow>,
    /// What is imported, by its name here.
    imports: HashMap<String, String>,
    /// Functions of the file whose body is there.
    bodies: HashSet<String>,
    /// Exported names and what they are called in the file.
    exports: Vec<(String, String)>,
    /// Names that are handed on from another file, and their names there.
    passed_on: Vec<(String, String)>,
}

impl Facts {
    /// Works for any kind of file, also one that cannot be verified. `path` has
    /// to be the real one.
    pub fn of_file(path: &Path, src: &str) -> Result<Rc<Facts>, String> {
        thread_local! {
            /// With many files named, each of them is asked for once per file.
            static SEEN: RefCell<HashMap<PathBuf, (String, Rc<Facts>)>> = RefCell::default();
        }
        let seen = SEEN.with_borrow(|s| s.get(path).filter(|(text, _)| text == src).map(|(_, f)| f.clone()));
        if let Some(facts) = seen {
            return Ok(facts);
        }
        let alloc = Allocator::default();
        let kind = SourceType::from_path(path).map_err(|e| e.to_string())?;
        let ret = Parser::new(&alloc, src, kind).parse();
        if ret.panicked || !ret.errors.is_empty() {
            return Err("it has a syntax error".into());
        }
        let facts = Rc::new(Facts::new(&ret.program, src, Some(path)));
        SEEN.with_borrow_mut(|s| s.insert(path.to_path_buf(), (src.to_string(), facts.clone())));
        Ok(facts)
    }

    pub(crate) fn new(program: &js::Program, src: &str, path: Option<&Path>) -> Facts {
        let mut find = Find { src, path, ..Find::default() };
        find.visit_program(program);
        let place = |n: &Node| find.place(n);
        let flows = find.flows.iter().map(|f| Flow {
            to: place(&f.to),
            from: f.from.iter().map(place).collect(),
            otherwise: f.otherwise.iter().map(|(name, from)| (name.clone(), from.iter().map(place).collect())).collect(),
            ..f.clone()
        });
        let flows = flows.collect();
        let imports: HashMap<_, _> = find.imports.iter().map(|(local, i)| (local.clone(), i.name.clone())).collect();
        // What is imported and exported again is the same as `export from`.
        let (again, exports): (Vec<_>, Vec<_>) = find.exports.into_iter().partition(|e| imports.contains_key(&e.1));
        let mut passed_on = find.passed_on;
        passed_on.extend(again.into_iter().map(|(exported, local)| (exported, imports[&local].clone())));
        Facts { path: path.map(Path::to_path_buf), flows, imports, bodies: find.bodies, exports, passed_on }
    }

    fn exported_as(&self, local: &str) -> impl Iterator<Item = &String> {
        self.exports.iter().filter(move |e| e.1 == local).map(|e| &e.0)
    }

    /// Those of this file, together with what is known from others.
    pub(crate) fn solve(&self, others: &Traces) -> Traces {
        let mut seen: BTreeMap<Node, Trace> = BTreeMap::new();
        for (node, trace) in &others.seen {
            let here = match node {
                Node::Imported(name, i) => {
                    let locals = self.exports.iter().filter(|e| e.0 == *name).map(|e| Node::Argument(e.1.clone(), *i));
                    let further = self.passed_on.iter().filter(|e| e.0 == *name).map(|e| Node::Imported(e.1.clone(), *i));
                    locals.chain(further).collect()
                }
                Node::ImportedResult(name) => {
                    let further = self.passed_on.iter().filter(|e| e.1 == *name);
                    further.map(|e| Node::ImportedResult(e.0.clone())).chain([node.clone()]).collect()
                }
                Node::ImportedValue(name) => {
                    let locals = self.imports.iter().filter(|e| e.1 == name).map(|e| Node::Var(e.0.clone(), FILE));
                    let further = self.passed_on.iter().filter(|e| e.1 == *name);
                    let further = further.map(|e| Node::ImportedValue(e.0.clone()));
                    locals.chain(further).chain([node.clone()]).collect()
                }
                Node::Field(_) | Node::Alias(_) => vec![node.clone()],
                _ => vec![],
            };
            for node in here {
                seen.entry(node).or_insert(trace.clone());
            }
        }
        loop {
            let before = seen.len();
            for f in &self.flows {
                let unknown = f.otherwise.iter().filter(|(f, _)| !f.as_ref().is_some_and(|f| others.functions.contains(f)));
                let mut from = f.from.iter().chain(unknown.flat_map(|(_, from)| from));
                if !seen.contains_key(&f.to) && (f.fraction || from.any(|n| *n == Node::Field(FRACTION.into()) || seen.contains_key(n))) {
                    seen.insert(f.to.clone(), Trace { value: f.value.clone(), file: THIS.into() });
                }
            }
            if seen.len() == before {
                break;
            }
        }
        Traces { seen, functions: others.functions.clone(), at: None }
    }
}

/// Stands for a fraction in a list of nodes. No field has such a name.
const FRACTION: &str = " ";

/// `to` gets a value that is a fraction by itself, or if one of `from` is.
#[derive(Clone, Debug)]
struct Flow {
    to: Node,
    from: Vec<Node>,
    /// Arguments of imported functions. They count if the function is not known.
    otherwise: Vec<(Option<Origin>, Vec<Node>)>,
    fraction: bool,
    value: String,
}

/// What a value depends on.
#[derive(Default)]
struct Sources {
    nodes: Vec<Node>,
    otherwise: Vec<(Option<Origin>, Vec<Node>)>,
}

#[derive(Clone)]
struct Import {
    module: Option<PathBuf>,
    name: String,
}

impl Import {
    fn new(module: Option<PathBuf>, name: &str) -> Import {
        Import { name: name_in(module.as_deref(), name), module }
    }
}

/// The name that a default export without one gets here.
const DEFAULT: &str = " default";

#[derive(Default)]
struct Find<'s> {
    src: &'s str,
    path: Option<&'s Path>,
    flows: Vec<Flow>,
    /// What is imported by its name here, and namespaces with their file.
    imports: HashMap<String, Import>,
    spaces: HashMap<String, Option<PathBuf>>,
    bodies: HashSet<String>,
    exports: Vec<(String, String)>,
    passed_on: Vec<(String, String)>,
    declared: HashSet<(String, u32)>,
    /// Numeric constants assigned to variables so compound updates can detect overflow.
    const_vals: HashMap<(String, u32), f64>,
    /// The outermost function, and how deep functions are nested.
    owner: u32,
    depth: usize,
    /// Names of the functions being visited.
    names: Vec<Option<String>>,
    /// The name that the next function gets.
    next: Option<String>,
    class: Option<String>,
}

const FILE: u32 = u32::MAX;

impl Find<'_> {
    fn here(&self) -> u32 {
        if self.depth == 0 { FILE } else { self.owner }
    }

    /// A name that the function does not declare belongs to the file.
    fn place(&self, n: &Node) -> Node {
        match n {
            Node::Var(name, owner) if !self.declared.contains(&(name.clone(), *owner)) => {
                Node::Var(name.clone(), FILE)
            }
            n => n.clone(),
        }
    }

    /// Whether this is a fraction by itself. Collects what else it depends on.
    fn fraction(&self, e: &js::Expression, from: &mut Sources) -> bool {
        use js::Expression as E;
        if let Some(n) = number(e) {
            return !is_whole(n);
        }
        // Not `any`: all sides have to be looked at.
        let mut all = |list: &[&E]| list.iter().fold(false, |yes, e| self.fraction(e, from) | yes);
        match e.get_inner_expression() {
            E::NumericLiteral(n) => !is_whole(n.value),
            E::UnaryExpression(u) => {
                matches!(u.operator, UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus)
                    && match u.argument.get_inner_expression() {
                        E::StringLiteral(s) => non_int_text(&s.value),
                        E::TemplateLiteral(t) if t.expressions.is_empty() => {
                            t.quasis.first().and_then(|q| q.value.cooked.as_deref()).is_some_and(non_int_text)
                        }
                        E::ArrayExpression(a) => bad_array_number(a),
                        E::ObjectExpression(_) => true,
                        e if is_undef(e) => true,
                        _ => all(&[&u.argument]),
                    }
            }
            E::BinaryExpression(b) => match b.operator {
                BinaryOperator::Division => true,
                // `2 ** n` can be a half.
                BinaryOperator::Exponential => !number(&b.right).is_some_and(|n| n >= 0.0 && n.fract() == 0.0) || all(&[&b.left]),
                BinaryOperator::Remainder => match number(&b.right) {
                    Some(0.0) => true,
                    _ => all(&[&b.left, &b.right]),
                },
                BinaryOperator::Addition
                | BinaryOperator::Subtraction
                | BinaryOperator::Multiplication => {
                    let bad_operand = |e: &E| match e.get_inner_expression() {
                        e if is_undef(e) => true,
                        E::ObjectExpression(_) if b.operator != BinaryOperator::Addition => true,
                        E::StringLiteral(s) if b.operator != BinaryOperator::Addition => non_int_text(&s.value),
                        _ => false,
                    };
                    if bad_operand(&b.left) || bad_operand(&b.right) {
                        true
                    } else {
                        all(&[&b.left, &b.right])
                    }
                }
                _ => false,
            },
            E::ConditionalExpression(c) => all(&[&c.consequent, &c.alternate]),
            // A tuple with a fraction in it.
            E::ArrayExpression(a) => a.elements.iter().filter_map(|e| e.as_expression()).fold(false, |yes, e| all(&[e]) | yes),
            E::LogicalExpression(l) => all(&[&l.left, &l.right]),
            E::SequenceExpression(s) => s.expressions.last().is_some_and(|e| all(&[e])),
            E::AssignmentExpression(a) => all(&[&a.right]),
            E::AwaitExpression(a) => all(&[&a.argument]),
            E::Identifier(id) if matches!(id.name.as_str(), "NaN" | "Infinity") => true,
            E::Identifier(id) => {
                from.nodes.push(Node::Var(id.name.to_string(), self.here()));
                false
            }
            E::StaticMemberExpression(m) if is_named(&m.object, "Math") => {
                CONSTANTS.contains(&m.property.name.as_str())
            }
            E::StaticMemberExpression(m) if is_named(&m.object, "Number") => {
                NON_WHOLE_NUMBERS.contains(&m.property.name.as_str())
            }
            E::StaticMemberExpression(m) if is_global(&m.object) && matches!(m.property.name.as_str(), "NaN" | "Infinity") => true,
            e @ (E::StaticMemberExpression(_) | E::ComputedMemberExpression(_)) => {
                e.as_member_expression().is_some_and(|m| self.member(m, from))
            }
            E::CallExpression(c) => self.called(c, from),
            E::ChainExpression(c) => match &c.expression {
                js::ChainElement::CallExpression(c) => self.called(c, from),
                js::ChainElement::TSNonNullExpression(e) => all(&[&e.expression]),
                c => c.as_member_expression().is_some_and(|m| self.member(m, from)),
            },
            _ => false,
        }
    }

    /// Reading `o.x`, where `o` can also be a namespace.
    fn member(&self, m: &js::MemberExpression, from: &mut Sources) -> bool {
        if let js::MemberExpression::ComputedMemberExpression(c) = m
            && let Some(n) = number(&c.expression)
        {
            from.nodes.push(Node::Field(n.to_string()));
        }
        if let Some(name) = m.static_property_name() {
            if let Some(import) = self.in_space(m.object(), name) {
                from.nodes.push(Node::ImportedValue(import.name));
            }
            from.nodes.push(Node::Field(name.to_string()));
        }
        false
    }

    /// What `space.name` is, if `space` is a namespace.
    fn in_space(&self, space: &js::Expression, name: &str) -> Option<Import> {
        let js::Expression::Identifier(id) = space else { return None };
        self.spaces.get(id.name.as_str()).map(|module| Import::new(module.clone(), name))
    }

    /// The imported function that this calls.
    fn imported(&self, callee: &js::Expression) -> Option<Import> {
        match callee {
            js::Expression::Identifier(id) => self.imports.get(id.name.as_str()).cloned(),
            e => e.as_member_expression().and_then(|m| self.in_space(m.object(), m.static_property_name()?)),
        }
    }

    /// The same as `fraction` for the result of a call.
    fn called(&self, c: &js::CallExpression, from: &mut Sources) -> bool {
        use js::Expression as E;
        let args = |from: &mut Sources| {
            let args = c.arguments.iter().filter_map(|a| a.as_expression());
            args.fold(false, |yes, e| self.fraction(e, from) | yes)
        };
        let callee = called_function(&c.callee);
        if let Some(import) = self.imported(callee) {
            from.nodes.push(Node::ImportedResult(import.name.clone()));
            // Most give back a fraction if they get one.
            let mut inner = Sources::default();
            if args(&mut inner) {
                inner.nodes.push(Node::Field(FRACTION.into()));
            }
            from.otherwise.append(&mut inner.otherwise);
            from.otherwise.push((import.module.map(|m| (m, import.name)), inner.nodes));
            return false;
        }
        match callee {
            E::StaticMemberExpression(m) if is_named(&m.object, "Math") => match m.property.name.as_str() {
                "floor" | "ceil" | "trunc" | "round" | "sign" => {
                    c.arguments.iter().filter_map(|a| a.as_expression()).any(is_non_safe)
                }
                "imul" | "clz32" => false,
                "min" | "max" | "abs" => {
                    let bad = c.arguments.iter().filter_map(|a| a.as_expression()).any(|e| match e.get_inner_expression() {
                        E::ObjectExpression(_) => true,
                        E::StringLiteral(s) => non_int_text(&s.value),
                        e => is_undef(e),
                    });
                    (c.arguments.is_empty() && m.property.name != "abs") || bad || args(from)
                }
                _ => true,
            },
            E::StaticMemberExpression(m) if is_global(&m.object) && m.property.name == "Number" => {
                self.bad_number_call(c, from)
            }
            E::StaticMemberExpression(m)
                if (is_named(&m.object, "Number") || is_global(&m.object)) && m.property.name == "parseInt" =>
            {
                bad_parse_int(c)
            }
            E::StaticMemberExpression(m) if is_named(&m.object, "Date") && m.property.name == "parse" => true,
            E::StaticMemberExpression(m) if m.property.name == "charCodeAt" => {
                match (
                    m.object.get_inner_expression(),
                    c.arguments.first().and_then(|a| a.as_expression()).and_then(number),
                ) {
                    (E::StringLiteral(s), Some(i)) => {
                        i.fract() != 0.0 || i < 0.0 || i as usize >= s.value.encode_utf16().count()
                    }
                    (E::StringLiteral(s), None) => s.value.is_empty(),
                    _ => true,
                }
            }
            E::StaticMemberExpression(m)
                if m.property.name == "getTime"
                    && matches!(m.object.get_inner_expression(), E::NewExpression(n) if is_named(&n.callee, "Date")) =>
            {
                true
            }
            E::StaticMemberExpression(m) => {
                m.property.name == "parseFloat" || is_named(&m.object, "performance") && m.property.name == "now"
            }
            E::Identifier(id) if id.name == "parseFloat" => true,
            E::Identifier(id) if id.name == "parseInt" => bad_parse_int(c),
            E::Identifier(id) if id.name == "Number" => self.bad_number_call(c, from),
            E::Identifier(id) => {
                from.nodes.push(Node::Result(id.name.to_string()));
                false
            }
            _ => false,
        }
    }

    fn bad_number_call(&self, c: &js::CallExpression, from: &mut Sources) -> bool {
        use js::Expression as E;
        let bad = c.arguments.iter().filter_map(|a| a.as_expression()).any(|e| match e.get_inner_expression() {
            E::StringLiteral(s) => non_int_text(&s.value),
            E::ArrayExpression(a) => bad_array_number(a),
            E::ObjectExpression(_) => true,
            e => is_undef(e),
        });
        let any_arg = c
            .arguments
            .iter()
            .filter_map(|a| a.as_expression())
            .fold(false, |yes, e| self.fraction(e, from) | yes);
        any_arg || bad
    }

    fn flow(&mut self, to: Node, value: &js::Expression) {
        let mut from = Sources::default();
        let fraction = self.fraction(value, &mut from);
        self.add(to, from, fraction, value);
    }

    fn add(&mut self, to: Node, from: Sources, fraction: bool, value: &js::Expression) {
        if fraction || !from.nodes.is_empty() {
            let value = match literal(value) {
                Some(n) => n.to_string(),
                None => format!("`{}`", short(self.src, value.span())),
            };
            self.flows.push(Flow { to, from: from.nodes, otherwise: from.otherwise, fraction, value });
        }
    }

    /// The value of one node goes to another.
    fn link(&mut self, to: Node, from: Node, span: Span) {
        let value = format!("`{}`", short(self.src, span));
        self.flows.push(Flow { to, from: vec![from], otherwise: vec![], fraction: false, value });
    }

    fn declare(&mut self, name: &str) -> Node {
        self.declared.insert((name.to_string(), self.here()));
        Node::Var(name.to_string(), self.here())
    }

    /// Names taken out of an object get the values of its fields.
    fn take_apart(&mut self, p: &js::BindingPattern) {
        match p {
            js::BindingPattern::ObjectPattern(o) => {
                for f in &o.properties {
                    let inner = match &f.value {
                        js::BindingPattern::AssignmentPattern(a) => {
                            if let js::BindingPattern::BindingIdentifier(id) = &a.left {
                                let to = self.declare(id.name.as_str());
                                self.flow(to, &a.right);
                            }
                            &a.left
                        }
                        v => v,
                    };
                    match (inner, f.key.static_name()) {
                        (js::BindingPattern::BindingIdentifier(id), Some(key)) => {
                            let to = self.declare(id.name.as_str());
                            self.link(to, Node::Field(key.to_string()), id.span);
                        }
                        (inner, _) => self.take_apart(inner),
                    }
                }
            }
            js::BindingPattern::ArrayPattern(a) => {
                for (i, p) in a.elements.iter().enumerate() {
                    match p {
                        Some(js::BindingPattern::BindingIdentifier(id)) => {
                            let to = self.declare(id.name.as_str());
                            self.link(to, Node::Field(i.to_string()), id.span);
                        }
                        Some(p) => self.take_apart(p),
                        None => {}
                    }
                }
            }
            p => p.get_binding_identifiers().iter().for_each(|id| {
                self.declare(id.name.as_str());
            }),
        }
    }

    fn written_with(&mut self, t: Option<&js::TSTypeAnnotation>, from: Node, span: Span) {
        if let Some(name) = alias(t) {
            self.link(Node::Alias(name), from, span);
        }
    }

    fn enter(&mut self, start: u32, body: bool) {
        let name = self.next.take();
        if self.depth == 0 {
            self.owner = start;
            self.bodies.extend(name.clone().filter(|_| body));
        }
        self.depth += 1;
        self.names.push(name);
    }

    fn leave(&mut self) {
        self.names.pop();
        self.depth -= 1;
    }

    fn parameters(&mut self, params: &js::FormalParameters) {
        let name = self.names.last().cloned().flatten();
        for (i, p) in params.items.iter().enumerate() {
            if let js::BindingPattern::BindingIdentifier(id) = &p.pattern {
                let to = self.declare(id.name.as_str());
                if let Some(name) = &name {
                    self.link(to.clone(), Node::Argument(name.clone(), i), p.span);
                }
                if let Some(value) = &p.initializer {
                    self.flow(to.clone(), value);
                }
                self.written_with(p.type_annotation.as_deref(), to, p.span);
            } else {
                self.take_apart(&p.pattern);
            }
        }
    }

    /// The arguments of `f(...)`, `module.f(...)` and `new C(...)`.
    fn call(&mut self, callee: &js::Expression, arguments: &[js::Argument]) {
        let callee = called_function(callee);
        // `f.call(self, ...)`
        if let js::Expression::StaticMemberExpression(m) = callee
            && ["call", "bind"].contains(&m.property.name.as_str())
            && let Some(rest) = arguments.get(1..)
            && matches!(m.object.get_inner_expression(), js::Expression::Identifier(id) if !self.spaces.contains_key(id.name.as_str()))
        {
            return self.call(&m.object, rest);
        }
        for (i, a) in arguments.iter().enumerate() {
            let to = match (self.imported(callee), callee) {
                (Some(import), _) => Node::Imported(import.name, i),
                (None, js::Expression::Identifier(id)) => Node::Argument(id.name.to_string(), i),
                _ => return,
            };
            if let Some(value) = a.as_expression() {
                self.flow(to, value);
            }
        }
    }

    fn export(&mut self, exported: &str, local: &str) {
        for name in self.exported_names(exported) {
            self.exports.push((name, local.to_string()));
        }
    }

    /// Those that files can import it by.
    fn exported_names(&self, name: &str) -> Vec<String> {
        let mut out = vec![name_in(self.path, name), name.to_string()];
        out.dedup();
        out
    }

    fn module(&self, from: &str) -> Option<PathBuf> {
        types::module(self.path?, from)
    }

    fn result(&mut self, value: &js::Expression) {
        if let Some(Some(name)) = self.names.last() {
            self.flow(Node::Result(name.clone()), value);
        }
    }
}

/// `Math` constants, none of which is whole.
pub(crate) const CONSTANTS: [&str; 8] = ["E", "LN10", "LN2", "LOG10E", "LOG2E", "PI", "SQRT1_2", "SQRT2"];
/// `Number` properties that are not safe integers.
const NON_WHOLE_NUMBERS: [&str; 6] = [
    "NaN",
    "POSITIVE_INFINITY",
    "NEGATIVE_INFINITY",
    "EPSILON",
    "MAX_VALUE",
    "MIN_VALUE",
];

/// Whether converting this text to a number yields a non-safe integer.
fn non_int_text(s: &str) -> bool {
    !is_whole(of_text(s))
}

fn is_global(e: &js::Expression) -> bool {
    matches!(e, js::Expression::Identifier(id) if ["globalThis", "window", "self", "global"].contains(&id.name.as_str()))
}

fn is_undef(e: &js::Expression) -> bool {
    match e.get_inner_expression() {
        js::Expression::Identifier(id) => id.name == "undefined",
        js::Expression::UnaryExpression(u) => u.operator == UnaryOperator::Void,
        _ => false,
    }
}

/// Explicitly non-safe-integer argument (not general `a / b`, which `Math.floor` makes whole).
fn is_non_safe(e: &js::Expression) -> bool {
    match e.get_inner_expression() {
        js::Expression::NumericLiteral(n) => n.value.abs() > MAX_SAFE as f64,
        js::Expression::Identifier(id) => matches!(id.name.as_str(), "NaN" | "Infinity" | "undefined"),
        js::Expression::StringLiteral(s) => non_int_text(&s.value),
        js::Expression::ObjectExpression(_) => true,
        js::Expression::ArrayExpression(a) => bad_array_number(a),
        js::Expression::StaticMemberExpression(m) => {
            is_named(&m.object, "Number") && NON_WHOLE_NUMBERS.contains(&m.property.name.as_str())
                || is_global(&m.object) && matches!(m.property.name.as_str(), "NaN" | "Infinity")
        }
        js::Expression::UnaryExpression(u) => {
            u.operator == UnaryOperator::Void
                || matches!(u.operator, UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus)
                    && is_non_safe(&u.argument)
        }
        js::Expression::BinaryExpression(b) if b.operator == BinaryOperator::Division => {
            number(&b.right) == Some(0.0) || is_non_safe(&b.left) || is_non_safe(&b.right)
        }
        _ => false,
    }
}

/// Whether `Number([...])` / `+[...]` yields a non-safe integer (`[]` -> 0, `[42]` -> 42).
fn bad_array_number(a: &js::ArrayExpression) -> bool {
    match a.elements.as_slice() {
        [] => false,
        [single] => match single.as_expression() {
            Some(e) => match e.get_inner_expression() {
                js::Expression::NumericLiteral(n) => !is_whole(n.value),
                js::Expression::StringLiteral(s) => non_int_text(&s.value),
                _ => true,
            },
            None => false,
        },
        _ => true,
    }
}

fn bad_parse_int(c: &js::CallExpression) -> bool {
    let base = match c.arguments.get(1).map(|a| a.as_expression().and_then(number)) {
        None => 10,
        Some(Some(n)) if n.fract() == 0.0 && (2.0..=36.0).contains(&n) => n as u32,
        // Which digits count is only known when the code runs.
        Some(_) => return true,
    };
    matches!(
        c.arguments.first().and_then(|a| a.as_expression()).map(js::Expression::get_inner_expression),
        // It reads as far as there are digits: `parseInt("12px")` is 12.
        Some(js::Expression::StringLiteral(s)) if {
            let text = s.value.trim();
            let text = text.strip_prefix(['+', '-']).unwrap_or(text);
            let digits = text.chars().map_while(|c| c.to_digit(base));
            let n = digits.fold(None, |n, d| Some(n.unwrap_or(0.0) * f64::from(base) + f64::from(d)));
            n.is_none_or(|n| n > MAX_SAFE as f64)
        }
    )
}

/// `(f)(x)`, `f!(x)` and `(0, f)(x)` call `f`.
fn called_function<'a, 'b>(e: &'b js::Expression<'a>) -> &'b js::Expression<'a> {
    match e.get_inner_expression() {
        js::Expression::SequenceExpression(s) => s.expressions.last().map_or(e, called_function),
        e => e,
    }
}

fn is_named(e: &js::Expression, name: &str) -> bool {
    matches!(e, js::Expression::Identifier(id) if id.name == name)
}

fn is_function(e: &js::Expression) -> bool {
    matches!(e, js::Expression::ArrowFunctionExpression(_) | js::Expression::FunctionExpression(_))
}

/// The value of a number literal, with or without a sign.
fn literal(e: &js::Expression) -> Option<f64> {
    match e.get_inner_expression() {
        js::Expression::NumericLiteral(n) => Some(n.value),
        js::Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => literal(&u.argument).map(|n| -n),
        js::Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => literal(&u.argument),
        _ => None,
    }
}

/// The value of an expression that is always the same number, as JavaScript
/// computes it.
fn number(e: &js::Expression) -> Option<f64> {
    use js::Expression as E;
    match e.get_inner_expression() {
        E::NumericLiteral(n) => Some(n.value),
        E::Identifier(id) => match id.name.as_str() {
            "NaN" => Some(f64::NAN),
            "Infinity" => Some(f64::INFINITY),
            _ => None,
        },
        E::UnaryExpression(u) => match u.operator {
            UnaryOperator::UnaryNegation => converted(&u.argument).map(|n| -n),
            UnaryOperator::UnaryPlus => converted(&u.argument),
            _ => None,
        },
        E::BinaryExpression(b) => {
            let (x, y) = (number(&b.left)?, number(&b.right)?);
            Some(match b.operator {
                BinaryOperator::Addition => x + y,
                BinaryOperator::Subtraction => x - y,
                BinaryOperator::Multiplication => x * y,
                BinaryOperator::Division => x / y,
                BinaryOperator::Remainder => x % y,
                BinaryOperator::Exponential => x.powf(y),
                _ => return None,
            })
        }
        E::StaticMemberExpression(m) if is_named(&m.object, "Number") => Some(match m.property.name.as_str() {
            "MAX_SAFE_INTEGER" => MAX_SAFE as f64,
            "MIN_SAFE_INTEGER" => -(MAX_SAFE as f64),
            "MAX_VALUE" => f64::MAX,
            "NaN" => f64::NAN,
            _ => return None,
        }),
        E::CallExpression(c) => {
            let all = || c.arguments.iter().map(|a| a.as_expression().and_then(number)).collect::<Option<Vec<_>>>();
            match &c.callee {
                E::Identifier(id) if id.name == "Number" => match c.arguments.as_slice() {
                    [] => Some(0.0),
                    [a, ..] => converted(a.as_expression()?),
                },
                E::StaticMemberExpression(m) if is_named(&m.object, "Math") => {
                    let all = all()?;
                    let first = all.first().copied().unwrap_or(f64::NAN);
                    let nan = all.iter().any(|n| n.is_nan());
                    Some(match m.property.name.as_str() {
                        "floor" => first.floor(),
                        "ceil" => first.ceil(),
                        "trunc" => first.trunc(),
                        // Halves go up, also below zero.
                        "round" if first.fract() == 0.0 => first,
                        "round" => (first + 0.5).floor(),
                        "abs" => first.abs(),
                        "max" | "min" if nan => f64::NAN,
                        "max" => all.into_iter().fold(f64::NEG_INFINITY, f64::max),
                        "min" => all.into_iter().fold(f64::INFINITY, f64::min),
                        "pow" => first.powf(all.get(1).copied().unwrap_or(f64::NAN)),
                        "sqrt" => first.sqrt(),
                        _ => return None,
                    })
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The same after JavaScript made a number of it.
fn converted(e: &js::Expression) -> Option<f64> {
    match e.get_inner_expression() {
        js::Expression::StringLiteral(s) => Some(of_text(&s.value)),
        js::Expression::TemplateLiteral(t) if t.expressions.is_empty() => Some(of_text(t.quasis.first()?.value.cooked.as_deref()?)),
        js::Expression::BooleanLiteral(b) => Some(f64::from(u8::from(b.value))),
        js::Expression::NullLiteral(_) => Some(0.0),
        _ => number(e),
    }
}

/// `Number(text)`
fn of_text(s: &str) -> f64 {
    let t = s.trim_matches(|c: char| c == '\u{feff}' || c.is_whitespace() && c != '\u{85}');
    for (start, base) in [("0x", 16), ("0o", 8), ("0b", 2)] {
        if t.get(..2).is_some_and(|p| p.eq_ignore_ascii_case(start)) {
            return u64::from_str_radix(&t[2..], base).ok().filter(|_| !t[2..].starts_with('+')).map_or(f64::NAN, |n| n as f64);
        }
    }
    match t.trim_start_matches(['+', '-']) {
        "" if t.is_empty() => 0.0,
        n if n.chars().all(|c| c.is_ascii_digit() || matches!(c, '.' | 'e' | 'E' | '+' | '-')) => t.parse().unwrap_or(f64::NAN),
        // Also "Infinity".
        _ => f64::NAN,
    }
}

/// Whether `int` can hold it.
fn is_whole(n: f64) -> bool {
    n.is_finite() && n.fract() == 0.0 && n.abs() <= MAX_SAFE as f64
}

fn alias(t: Option<&js::TSTypeAnnotation>) -> Option<String> {
    match &t?.type_annotation {
        js::TSType::TSTypeReference(r) => match &r.type_name {
            js::TSTypeName::IdentifierReference(id) => Some(id.name.to_string()),
            _ => None,
        },
        _ => None,
    }
}

/// One line of source, cut off if it is long.
fn short(src: &str, span: Span) -> String {
    let text = src[span.start as usize..span.end as usize].split_whitespace().collect::<Vec<_>>().join(" ");
    let text = text.replace('`', "'");
    if text.chars().count() <= 40 { text } else { text.chars().take(37).collect::<String>() + "..." }
}

impl<'a> Visit<'a> for Find<'_> {
    fn visit_import_declaration(&mut self, it: &js::ImportDeclaration<'a>) {
        let module = self.module(it.source.value.as_str());
        for s in it.specifiers.iter().flatten() {
            let (local, name) = match s {
                js::ImportDeclarationSpecifier::ImportSpecifier(s) => (&s.local, s.imported.name()),
                js::ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => (&s.local, "default".into()),
                js::ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                    self.spaces.insert(s.local.name.to_string(), module.clone());
                    continue;
                }
            };
            self.imports.insert(local.name.to_string(), Import::new(module.clone(), &name));
        }
    }

    fn visit_export_named_declaration(&mut self, it: &js::ExportNamedDeclaration<'a>) {
        let module = it.source.as_ref().and_then(|s| self.module(s.value.as_str()));
        for s in &it.specifiers {
            let (exported, local) = (s.exported.name(), s.local.name());
            if it.source.is_some() {
                let there = name_in(module.as_deref(), &local);
                let names = self.exported_names(&exported);
                self.passed_on.extend(names.into_iter().map(|n| (n, there.clone())));
            } else {
                self.export(&exported, &local);
            }
        }
        let mut names = vec![];
        match &it.declaration {
            Some(js::Declaration::VariableDeclaration(v)) => {
                names.extend(v.declarations.iter().flat_map(|d| d.id.get_binding_identifiers()));
            }
            Some(js::Declaration::FunctionDeclaration(f)) => names.extend(&f.id),
            Some(js::Declaration::ClassDeclaration(c)) => names.extend(&c.id),
            _ => {}
        }
        for id in names {
            self.export(&id.name, &id.name);
        }
        walk::walk_export_named_declaration(self, it);
    }

    fn visit_export_default_declaration(&mut self, it: &js::ExportDefaultDeclaration<'a>) {
        use js::ExportDefaultDeclarationKind as Kind;
        let value = it.declaration.as_expression().map(|e| e.get_inner_expression());
        let id = match (&it.declaration, value) {
            (Kind::FunctionDeclaration(f), _) => f.id.as_ref().map(|id| id.name.as_str()),
            (Kind::ClassDeclaration(c), _) => c.id.as_ref().map(|id| id.name.as_str()),
            (_, Some(js::Expression::Identifier(id))) => Some(id.name.as_str()),
            _ => None,
        };
        self.export("default", id.unwrap_or(DEFAULT));
        if id.is_none() {
            match value {
                None => self.next = Some(DEFAULT.into()),
                Some(e) if is_function(e) => self.next = Some(DEFAULT.into()),
                Some(e) => {
                    let to = self.declare(DEFAULT);
                    self.flow(to, e);
                }
            }
        }
        walk::walk_export_default_declaration(self, it);
        self.next = None;
    }

    fn visit_function(&mut self, it: &js::Function<'a>, flags: ScopeFlags) {
        if let Some(id) = &it.id {
            self.next = Some(id.name.to_string());
        }
        self.enter(it.span.start, it.body.is_some());
        self.parameters(&it.params);
        walk::walk_function(self, it, flags);
        self.leave();
    }

    fn visit_arrow_function_expression(&mut self, it: &js::ArrowFunctionExpression<'a>) {
        self.enter(it.span.start, true);
        self.parameters(&it.params);
        if it.expression
            && let [js::Statement::ExpressionStatement(e)] = it.body.statements.as_slice()
        {
            self.result(&e.expression);
        }
        walk::walk_arrow_function_expression(self, it);
        self.leave();
    }

    fn visit_return_statement(&mut self, it: &js::ReturnStatement<'a>) {
        if let Some(e) = &it.argument {
            self.result(e);
        }
        walk::walk_return_statement(self, it);
    }

    fn visit_variable_declarator(&mut self, it: &js::VariableDeclarator<'a>) {
        if let js::BindingPattern::BindingIdentifier(id) = &it.id {
            let to = self.declare(id.name.as_str());
            if let Some(value) = &it.init {
                if let Some(v) = number(value) {
                    self.const_vals.insert((id.name.to_string(), self.here()), v);
                }
                self.flow(to.clone(), value);
                // `const g = f;`
                if let js::Expression::Identifier(f) = value.get_inner_expression() {
                    for i in 0..8 {
                        let given = Node::Argument(id.name.to_string(), i);
                        match self.imports.get(f.name.as_str()).cloned() {
                            Some(import) => self.link(Node::Imported(import.name, i), given, it.span),
                            None => self.link(Node::Argument(f.name.to_string(), i), given, it.span),
                        }
                    }
                    self.link(Node::Result(id.name.to_string()), Node::Result(f.name.to_string()), it.span);
                }
                self.next = is_function(value).then(|| id.name.to_string());
            }
            self.written_with(it.type_annotation.as_deref(), to, it.span);
        } else {
            self.take_apart(&it.id);
        }
        walk::walk_variable_declarator(self, it);
        self.next = None;
    }

    fn visit_update_expression(&mut self, it: &js::UpdateExpression<'a>) {
        if let js::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &it.argument {
            let key = (id.name.to_string(), self.here());
            if let Some(a) = self.const_vals.get(&key).copied() {
                let next = match it.operator {
                    oxc_syntax::operator::UpdateOperator::Increment => a + 1.0,
                    oxc_syntax::operator::UpdateOperator::Decrement => a - 1.0,
                };
                self.const_vals.insert(key.clone(), next);
                if !is_whole(next) {
                    self.flows.push(Flow {
                        to: Node::Var(key.0, key.1),
                        from: vec![],
                        otherwise: vec![],
                        fraction: true,
                        value: format!("`{}`", short(self.src, it.span)),
                    });
                }
            }
        }
        walk::walk_update_expression(self, it);
    }

    fn visit_assignment_expression(&mut self, it: &js::AssignmentExpression<'a>) {
        let to = match &it.left {
            js::AssignmentTarget::AssignmentTargetIdentifier(id) => {
                Some(Node::Var(id.name.to_string(), self.here()))
            }
            left => left
                .as_member_expression()
                .and_then(|m| m.static_property_name())
                .map(|name| Node::Field(name.to_string())),
        };
        if let Some(to) = to {
            let mut from = Sources::default();
            let mut overflow = false;
            if let Node::Var(ref name, scope) = to {
                let key = (name.clone(), scope);
                match (it.operator, self.const_vals.get(&key).copied(), number(&it.right)) {
                    (AssignmentOperator::Assign, _, Some(b)) => {
                        self.const_vals.insert(key, b);
                    }
                    (AssignmentOperator::Assign, _, None) => {
                        self.const_vals.remove(&key);
                    }
                    (op, Some(a), Some(b))
                        if matches!(
                            op,
                            AssignmentOperator::Addition
                                | AssignmentOperator::Subtraction
                                | AssignmentOperator::Multiplication
                                | AssignmentOperator::Exponential
                        ) =>
                    {
                        let next = match op {
                            AssignmentOperator::Addition => a + b,
                            AssignmentOperator::Subtraction => a - b,
                            AssignmentOperator::Multiplication => a * b,
                            AssignmentOperator::Exponential => a.powf(b),
                            _ => unreachable!(),
                        };
                        overflow = !is_whole(next);
                        self.const_vals.insert(key, next);
                    }
                    _ => {
                        self.const_vals.remove(&key);
                    }
                }
            }
            let fraction = overflow || match it.operator {
                AssignmentOperator::Division => true,
                AssignmentOperator::Exponential => !number(&it.right).is_some_and(|n| n >= 0.0 && n.fract() == 0.0),
                AssignmentOperator::Remainder => match number(&it.right) {
                    Some(0.0) => true,
                    _ => self.fraction(&it.right, &mut from),
                },
                AssignmentOperator::Assign
                | AssignmentOperator::Addition
                | AssignmentOperator::Subtraction
                | AssignmentOperator::Multiplication
                | AssignmentOperator::LogicalOr
                | AssignmentOperator::LogicalAnd
                | AssignmentOperator::LogicalNullish => self.fraction(&it.right, &mut from),
                _ => false,
            };
            self.add(to, from, fraction, &it.right);
        }
        walk::walk_assignment_expression(self, it);
    }

    fn visit_object_property(&mut self, it: &js::ObjectProperty<'a>) {
        if let Some(name) = it.key.static_name() {
            self.flow(Node::Field(name.to_string()), &it.value);
        }
        walk::walk_object_property(self, it);
    }

    /// Items of a tuple are fields with a number.
    fn visit_array_expression(&mut self, it: &js::ArrayExpression<'a>) {
        for (i, e) in it.elements.iter().enumerate() {
            if let Some(e) = e.as_expression() {
                self.flow(Node::Field(i.to_string()), e);
            }
        }
        walk::walk_array_expression(self, it);
    }

    fn visit_property_definition(&mut self, it: &js::PropertyDefinition<'a>) {
        if let (Some(name), Some(value)) = (it.key.static_name(), &it.value) {
            self.flow(Node::Field(name.to_string()), value);
        }
        walk::walk_property_definition(self, it);
    }

    fn visit_ts_enum_member(&mut self, it: &js::TSEnumMember<'a>) {
        if let Some(value) = &it.initializer {
            self.flow(Node::Field(it.id.static_name().to_string()), value);
        }
        walk::walk_ts_enum_member(self, it);
    }

    fn visit_jsx_attribute(&mut self, it: &js::JSXAttribute<'a>) {
        if let (js::JSXAttributeName::Identifier(name), Some(js::JSXAttributeValue::ExpressionContainer(e))) =
            (&it.name, &it.value)
            && let Some(value) = e.expression.as_expression()
        {
            self.flow(Node::Field(name.name.to_string()), value);
        }
        walk::walk_jsx_attribute(self, it);
    }

    fn visit_call_expression(&mut self, it: &js::CallExpression<'a>) {
        self.call(&it.callee, &it.arguments);
        walk::walk_call_expression(self, it);
    }

    fn visit_new_expression(&mut self, it: &js::NewExpression<'a>) {
        self.call(&it.callee, &it.arguments);
        walk::walk_new_expression(self, it);
    }

    fn visit_class(&mut self, it: &js::Class<'a>) {
        let name = it.id.as_ref().map(|id| id.name.to_string()).or(self.next.take());
        let outer = std::mem::replace(&mut self.class, name);
        walk::walk_class(self, it);
        self.class = outer;
    }

    fn visit_method_definition(&mut self, it: &js::MethodDefinition<'a>) {
        if it.kind == js::MethodDefinitionKind::Constructor {
            self.next = self.class.clone();
        }
        walk::walk_method_definition(self, it);
        self.next = None;
    }
}
