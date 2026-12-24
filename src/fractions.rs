//! Signs in a file that a number is not always whole.
//!
//! `add --int` rests on the word of the user, who may not know every call. This
//! follows values from where a fraction arises, such as `a / b`, through
//! variables, fields, parameters and results. It goes by names, does not look
//! into other files, and errs on the side of seeing a fraction.

use oxc_allocator::Allocator;
use oxc_ast::ast as js;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator, UnaryOperator};
use oxc_syntax::scope::ScopeFlags;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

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
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Node {
    Var(String, u32),
    Field(String),
    /// The n-th argument of calls to a function.
    Argument(String, usize),
    /// The same for a function that this file imports.
    Imported(String, usize),
    Result(String),
    /// A type alias that a value is written with.
    Alias(String),
}

#[derive(Clone, Debug, Default)]
pub struct Traces(Vec<(Node, Trace)>);

const THIS: &str = "this file";

impl Traces {
    /// Looks for them in any kind of file, also one that cannot be verified.
    pub fn of_file(path: &Path, src: &str) -> Result<Traces, String> {
        thread_local! {
            /// With many files named, each of them is asked for once per file.
            static SEEN: RefCell<HashMap<PathBuf, (String, Traces)>> = RefCell::default();
        }
        let seen = SEEN.with_borrow(|s| s.get(path).filter(|(text, _)| text == src).map(|(_, t)| t.clone()));
        if let Some(traces) = seen {
            return Ok(traces);
        }
        let traces = Traces::look(path, src)?;
        SEEN.with_borrow_mut(|s| s.insert(path.to_path_buf(), (src.to_string(), traces.clone())));
        Ok(traces)
    }

    fn look(path: &Path, src: &str) -> Result<Traces, String> {
        let alloc = Allocator::default();
        let kind = SourceType::from_path(path).map_err(|e| e.to_string())?;
        let ret = Parser::new(&alloc, src, kind).parse();
        if ret.panicked || !ret.errors.is_empty() {
            return Err("it has a syntax error".into());
        }
        Ok(Traces::find(&ret.program, src, &Traces::default()))
    }

    /// Those of this file, together with what is known from others.
    pub(crate) fn find(program: &js::Program, src: &str, others: &Traces) -> Traces {
        let mut find = Find { src, ..Find::default() };
        find.visit_program(program);
        let mut seen: HashMap<Node, Trace> = HashMap::new();
        for (node, trace) in &others.0 {
            let here = match node {
                Node::Field(_) | Node::Alias(_) => node.clone(),
                Node::Imported(name, i) => Node::Argument(name.clone(), *i),
                _ => continue,
            };
            seen.entry(here).or_insert(trace.clone());
        }
        let flows: Vec<Flow> = find
            .flows
            .iter()
            .map(|f| Flow {
                to: find.place(&f.to),
                from: f.from.iter().map(|n| find.place(n)).collect(),
                ..f.clone()
            })
            .collect();
        loop {
            let before = seen.len();
            for f in &flows {
                if !seen.contains_key(&f.to) && (f.fraction || f.from.iter().any(|n| seen.contains_key(n))) {
                    seen.insert(f.to.clone(), Trace { value: f.value.clone(), file: THIS.into() });
                }
            }
            if seen.len() == before {
                break;
            }
        }
        let mut out: Vec<_> = seen.into_iter().collect();
        out.sort_by_key(|(n, _)| format!("{n:?}"));
        Traces(out)
    }

    /// Adds traces from the file that is shown as `file`.
    pub fn extend(&mut self, other: Traces, file: &str) {
        self.0.extend(other.0.into_iter().map(|(n, t)| {
            let file = if t.file == THIS { file.to_string() } else { t.file };
            (n, Trace { file, ..t })
        }));
    }

    /// A fraction that this function is called with. Calls from other files only
    /// count if it is exported.
    pub fn of_call(&self, name: &str, exported: bool) -> Option<&Trace> {
        let hit = |(n, t): &&(Node, Trace)| {
            matches!(n, Node::Argument(f, _) if f == name) && (exported || t.file == THIS)
        };
        self.0.iter().find(hit).map(|t| &t.1)
    }

    pub fn of_field(&self, name: &str) -> Option<&Trace> {
        self.0.iter().find(|(n, _)| matches!(n, Node::Field(f) if f == name)).map(|t| &t.1)
    }

    pub(crate) fn of_alias(&self, name: &str) -> bool {
        self.0.iter().any(|(n, _)| matches!(n, Node::Alias(a) if a == name))
    }
}

/// `to` gets a value that is a fraction by itself, or if one of `from` is.
#[derive(Clone)]
struct Flow {
    to: Node,
    from: Vec<Node>,
    fraction: bool,
    value: String,
}

#[derive(Default)]
struct Find<'s> {
    src: &'s str,
    flows: Vec<Flow>,
    /// Imported functions by their name here, and namespaces.
    imports: HashMap<String, String>,
    spaces: HashSet<String>,
    declared: HashSet<(String, u32)>,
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
    fn fraction(&self, e: &js::Expression, from: &mut Vec<Node>) -> bool {
        use js::Expression as E;
        // Not `any`: all sides have to be looked at.
        let mut all = |list: &[&E]| list.iter().fold(false, |yes, e| self.fraction(e, from) | yes);
        match e.get_inner_expression() {
            E::NumericLiteral(n) => n.value.fract() != 0.0,
            E::UnaryExpression(u) => {
                matches!(u.operator, UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus) && all(&[&u.argument])
            }
            E::BinaryExpression(b) => match b.operator {
                BinaryOperator::Division => match (number(&b.left), number(&b.right)) {
                    (Some(a), Some(b)) => (a / b).fract() != 0.0,
                    _ => true,
                },
                BinaryOperator::Addition
                | BinaryOperator::Subtraction
                | BinaryOperator::Multiplication
                | BinaryOperator::Remainder
                | BinaryOperator::Exponential => all(&[&b.left, &b.right]),
                _ => false,
            },
            E::ConditionalExpression(c) => all(&[&c.consequent, &c.alternate]),
            E::LogicalExpression(l) => all(&[&l.left, &l.right]),
            E::SequenceExpression(s) => s.expressions.last().is_some_and(|e| all(&[e])),
            E::AssignmentExpression(a) => all(&[&a.right]),
            E::AwaitExpression(a) => all(&[&a.argument]),
            E::Identifier(id) => {
                from.push(Node::Var(id.name.to_string(), self.here()));
                false
            }
            E::StaticMemberExpression(m) if is_named(&m.object, "Math") => {
                CONSTANTS.contains(&m.property.name.as_str())
            }
            e @ (E::StaticMemberExpression(_) | E::ComputedMemberExpression(_)) => {
                if let Some(name) = e.as_member_expression().and_then(|m| m.static_property_name()) {
                    from.push(Node::Field(name.to_string()));
                }
                false
            }
            E::CallExpression(c) => {
                let args: Vec<&E> = c.arguments.iter().filter_map(|a| a.as_expression()).collect();
                match &c.callee {
                    E::StaticMemberExpression(m) if is_named(&m.object, "Math") => match m.property.name.as_str() {
                        "floor" | "ceil" | "trunc" | "round" | "sign" | "imul" | "clz32" => false,
                        "min" | "max" | "abs" => all(&args),
                        _ => true,
                    },
                    E::StaticMemberExpression(m) => {
                        matches!(m.property.name.as_str(), "parseFloat")
                            || is_named(&m.object, "performance") && m.property.name == "now"
                    }
                    E::Identifier(id) if id.name == "parseFloat" => true,
                    // What an imported function does is not known here. Most give
                    // back a fraction for one, unless they are there to round.
                    E::Identifier(id) if self.imports.contains_key(id.name.as_str()) => {
                        let name = id.name.to_lowercase();
                        !["round", "floor", "ceil", "trunc", "idiv", "toint"].iter().any(|r| name.contains(r))
                            && all(&args)
                    }
                    E::Identifier(id) => {
                        from.push(Node::Result(id.name.to_string()));
                        false
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn flow(&mut self, to: Node, value: &js::Expression) {
        let mut from = vec![];
        let fraction = self.fraction(value, &mut from);
        self.add(to, from, fraction, value);
    }

    fn add(&mut self, to: Node, from: Vec<Node>, fraction: bool, value: &js::Expression) {
        if fraction || !from.is_empty() {
            let value = match number(value) {
                Some(n) => n.to_string(),
                None => format!("`{}`", short(self.src, value.span())),
            };
            self.flows.push(Flow { to, from, fraction, value });
        }
    }

    /// The value of one node goes to another.
    fn link(&mut self, to: Node, from: Node, span: Span) {
        let value = format!("`{}`", short(self.src, span));
        self.flows.push(Flow { to, from: vec![from], fraction: false, value });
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

    fn enter(&mut self, start: u32) {
        if self.depth == 0 {
            self.owner = start;
        }
        self.depth += 1;
        let name = self.next.take();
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
        for (i, a) in arguments.iter().enumerate() {
            let to = match callee {
                js::Expression::Identifier(id) => match self.imports.get(id.name.as_str()) {
                    Some(name) => Node::Imported(name.clone(), i),
                    None => Node::Argument(id.name.to_string(), i),
                },
                js::Expression::StaticMemberExpression(m) => match &m.object {
                    js::Expression::Identifier(o) if self.spaces.contains(o.name.as_str()) => {
                        Node::Imported(m.property.name.to_string(), i)
                    }
                    _ => return,
                },
                _ => return,
            };
            if let Some(value) = a.as_expression() {
                self.flow(to, value);
            }
        }
    }

    fn result(&mut self, value: &js::Expression) {
        if let Some(Some(name)) = self.names.last() {
            self.flow(Node::Result(name.clone()), value);
        }
    }
}

/// `Math` constants, none of which is whole.
pub(crate) const CONSTANTS: [&str; 8] = ["E", "LN10", "LN2", "LOG10E", "LOG2E", "PI", "SQRT1_2", "SQRT2"];

fn is_named(e: &js::Expression, name: &str) -> bool {
    matches!(e, js::Expression::Identifier(id) if id.name == name)
}

/// The value of a number literal, with or without a sign.
fn number(e: &js::Expression) -> Option<f64> {
    match e.get_inner_expression() {
        js::Expression::NumericLiteral(n) => Some(n.value),
        js::Expression::UnaryExpression(u) => match u.operator {
            UnaryOperator::UnaryNegation => number(&u.argument).map(|n| -n),
            UnaryOperator::UnaryPlus => number(&u.argument),
            _ => None,
        },
        _ => None,
    }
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
        for s in it.specifiers.iter().flatten() {
            match s {
                js::ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    self.imports.insert(s.local.name.to_string(), s.imported.name().to_string());
                }
                js::ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                    self.spaces.insert(s.local.name.to_string());
                }
                js::ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                    self.imports.insert(s.local.name.to_string(), s.local.name.to_string());
                }
            }
        }
    }

    fn visit_function(&mut self, it: &js::Function<'a>, flags: ScopeFlags) {
        if let Some(id) = &it.id {
            self.next = Some(id.name.to_string());
        }
        self.enter(it.span.start);
        self.parameters(&it.params);
        walk::walk_function(self, it, flags);
        self.leave();
    }

    fn visit_arrow_function_expression(&mut self, it: &js::ArrowFunctionExpression<'a>) {
        self.enter(it.span.start);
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
                self.flow(to.clone(), value);
                self.next = matches!(value, js::Expression::ArrowFunctionExpression(_) | js::Expression::FunctionExpression(_))
                    .then(|| id.name.to_string());
            }
            self.written_with(it.type_annotation.as_deref(), to, it.span);
        } else {
            self.take_apart(&it.id);
        }
        walk::walk_variable_declarator(self, it);
        self.next = None;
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
            let mut from = vec![];
            let fraction = match it.operator {
                AssignmentOperator::Division => true,
                AssignmentOperator::Assign
                | AssignmentOperator::Addition
                | AssignmentOperator::Subtraction
                | AssignmentOperator::Multiplication
                | AssignmentOperator::Remainder
                | AssignmentOperator::Exponential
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

    fn visit_property_definition(&mut self, it: &js::PropertyDefinition<'a>) {
        if let (Some(name), Some(value)) = (it.key.static_name(), &it.value) {
            self.flow(Node::Field(name.to_string()), value);
        }
        walk::walk_property_definition(self, it);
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
        let name = it.id.as_ref().map(|id| id.name.to_string());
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
