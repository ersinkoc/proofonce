//! Finds calculations and rules in large functions that could be functions of their
//! own, with a contract. It only suggests: nothing is changed.

use crate::add::{self, Options};
use crate::front;
use crate::smt::Smt;
use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use oxc_syntax::scope::ScopeFlags;
use std::collections::{BTreeMap, HashSet};
use std::path::Path;

pub struct Part {
    /// Where it is.
    pub span: Span,
    /// The function that it is in, if that has a name.
    pub inside: Option<String>,
    /// The function that it could be, with the contract that `add` writes.
    pub function: String,
    /// What would be there instead.
    pub call: String,
    /// Whether it has numbers, which are taken for whole ones.
    pub whole: bool,
}

/// The parts in the order of the file, or why it cannot be read.
pub fn split(src: &str, path: &Path, smt: &mut Smt) -> Result<Vec<Part>, String> {
    let alloc = Allocator::default();
    let ret = Parser::new(&alloc, src, SourceType::from_path(path).unwrap_or(SourceType::ts())).parse();
    if ret.panicked || !ret.errors.is_empty() {
        return Err(ret.errors.first().map_or("it cannot be read".into(), |e| format!("syntax error: {e}")));
    }
    let mut find = Find { src, names: HashSet::new(), fixed: BTreeMap::new(), hosts: vec![], target: None, found: vec![] };
    // What works as a whole needs no parts.
    let whole: Vec<String> = add::opened(src, path)
        .map(|o| o.names.into_iter().filter(|n| !o.skipped.iter().any(|s| s.0 == *n)).collect())
        .unwrap_or_default();
    for s in &ret.program.body {
        find.constants(s);
    }
    Names(&mut find.names).visit_program(&ret.program);
    find.visit_program(&ret.program);
    let mut out = vec![];
    let mut seen = HashSet::new();
    for f in std::mem::take(&mut find.found) {
        if f.host.as_ref().is_some_and(|h| whole.contains(h)) || !seen.insert(find.text(f.span)) {
            continue;
        }
        out.extend(find.part(f, smt));
    }
    Ok(out)
}

/// Every name in the file, so that a new one is new.
struct Names<'n>(&'n mut HashSet<String>);

impl<'a> Visit<'a> for Names<'_> {
    fn visit_binding_identifier(&mut self, it: &BindingIdentifier<'a>) {
        self.0.insert(it.name.to_string());
    }

    fn visit_identifier_reference(&mut self, it: &IdentifierReference<'a>) {
        self.0.insert(it.name.to_string());
    }
}

struct Find<'s> {
    src: &'s str,
    names: HashSet<String>,
    /// Constants of the file with fixed values, and how they are written.
    fixed: BTreeMap<String, String>,
    hosts: Vec<Option<String>>,
    /// The variable or field that gets the value which comes next.
    target: Option<String>,
    found: Vec<Found>,
}

struct Found {
    span: Span,
    host: Option<String>,
    target: Option<String>,
    look: Look,
}

/// What is known about a name from how it is used.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Use {
    Number,
    Truth,
    Text,
    Unknown,
}

#[derive(Default)]
struct Look {
    /// Names and fields as they are written, in the order in which they come.
    uses: Vec<(String, Use, Span)>,
    /// Something in there cannot be taken out, or not be proved.
    bad: bool,
    compares: usize,
    math: usize,
    joins: usize,
    /// `%`, a division by a name, or `min` and `max` of something that is computed.
    sharp: bool,
    /// Whether the whole of it is `true` or `false`.
    truth: bool,
    /// What was tested before the part that is being looked at.
    tested: Vec<String>,
}

fn fixed(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::NumericLiteral(_) | Expression::StringLiteral(_) | Expression::BooleanLiteral(_) => true,
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::UnaryNegation && fixed(&u.argument),
        Expression::BinaryExpression(b) => matches!(b.operator, BinaryOperator::Multiplication | BinaryOperator::Addition | BinaryOperator::Subtraction) && fixed(&b.left) && fixed(&b.right),
        Expression::ObjectExpression(o) => o.properties.iter().all(|p| matches!(p, ObjectPropertyKind::ObjectProperty(p) if !p.computed && !p.method && fixed(&p.value))),
        _ => false,
    }
}

/// `a.b.c`, or `this.a`, or a name.
fn is_path(e: &Expression) -> bool {
    match e {
        Expression::Identifier(_) => true,
        Expression::StaticMemberExpression(m) => !m.optional && (matches!(m.object, Expression::ThisExpression(_)) || is_path(&m.object)),
        _ => false,
    }
}

impl Look {
    fn squeezed(src: &str, span: Span) -> String {
        src[span.start as usize..span.end as usize].split_whitespace().collect()
    }

    fn tests(src: &str, e: &Expression, out: &mut Vec<String>) {
        match e.get_inner_expression() {
            e if is_path(e) => out.push(Self::squeezed(src, e.span())),
            Expression::LogicalExpression(l) => {
                Self::tests(src, &l.left, out);
                Self::tests(src, &l.right, out);
            }
            Expression::BinaryExpression(b) => {
                Self::tests(src, &b.left, out);
                Self::tests(src, &b.right, out);
            }
            Expression::UnaryExpression(u) => Self::tests(src, &u.argument, out),
            _ => {}
        }
    }

    /// Looks at what only runs after a test.
    fn after(&mut self, src: &str, test: &Expression, look: impl FnOnce(&mut Self)) {
        let before = self.tested.len();
        let mut all = vec![];
        Self::tests(src, test, &mut all);
        self.tested.extend(all);
        look(self);
        self.tested.truncate(before);
    }

    fn go(&mut self, src: &str, e: &Expression, want: Use, rounded: bool) {
        use BinaryOperator::*;
        match e {
            Expression::NumericLiteral(n) => self.bad |= n.value.fract() != 0.0,
            Expression::BooleanLiteral(_) => {}
            Expression::StringLiteral(_) => self.bad |= want != Use::Text,
            e if is_path(e) => {
                let name = Self::squeezed(src, e.span());
                // `a.b` would be read before `a` is tested.
                self.bad |= name == "undefined" || self.tested.iter().any(|t| name.starts_with(&format!("{t}.")));
                self.uses.push((name, want, e.span()));
            }
            Expression::ParenthesizedExpression(p) => self.go(src, &p.expression, want, rounded),
            Expression::UnaryExpression(u) => match u.operator {
                UnaryOperator::LogicalNot => self.go(src, &u.argument, Use::Truth, false),
                UnaryOperator::UnaryNegation => self.go(src, &u.argument, Use::Number, false),
                _ => self.bad = true,
            },
            Expression::BinaryExpression(b) => {
                let both = |s: &mut Self, u| {
                    s.go(src, &b.left, u, false);
                    s.go(src, &b.right, u, false);
                };
                let number = |e: &Expression| {
                    matches!(e.get_inner_expression(), Expression::NumericLiteral(_) | Expression::CallExpression(_))
                        || matches!(e.get_inner_expression(), Expression::BinaryExpression(b) if matches!(b.operator, Subtraction | Multiplication | Division | Remainder))
                };
                let text = |e: &Expression| matches!(e.get_inner_expression(), Expression::StringLiteral(_));
                match b.operator {
                    Division | Remainder | Subtraction | Multiplication => {
                        self.math += 1;
                        self.bad |= b.operator == Division && !rounded;
                        let by_name = !matches!(b.right.get_inner_expression(), Expression::NumericLiteral(_));
                        self.sharp |= b.operator == Remainder || b.operator == Division && by_name;
                        both(self, Use::Number);
                    }
                    Addition => {
                        self.math += 1;
                        both(self, if want == Use::Number || number(&b.left) || number(&b.right) { Use::Number } else { Use::Unknown });
                    }
                    LessThan | LessEqualThan | GreaterThan | GreaterEqualThan => {
                        self.compares += 1;
                        both(self, Use::Number);
                    }
                    StrictEquality | StrictInequality => {
                        self.compares += 1;
                        both(self, if number(&b.left) || number(&b.right) { Use::Number } else if text(&b.left) || text(&b.right) { Use::Text } else { Use::Unknown });
                    }
                    _ => self.bad = true,
                }
            }
            Expression::LogicalExpression(l) => {
                self.joins += 1;
                self.bad |= l.operator == LogicalOperator::Coalesce || !matches!(want, Use::Truth | Use::Unknown);
                self.go(src, &l.left, Use::Truth, false);
                self.after(src, &l.left, |s| s.go(src, &l.right, Use::Truth, false));
            }
            Expression::ConditionalExpression(c) => {
                self.joins += 1;
                self.go(src, &c.test, Use::Truth, false);
                self.after(src, &c.test, |s| {
                    s.go(src, &c.consequent, want, rounded);
                    s.go(src, &c.alternate, want, rounded);
                });
            }
            Expression::CallExpression(c) => {
                let Expression::StaticMemberExpression(m) = &c.callee else { return self.bad = true };
                let math = matches!(&m.object, Expression::Identifier(i) if i.name == "Math") && !c.optional && !m.optional;
                let (rounds, limits) = match m.property.name.as_str() {
                    "floor" | "ceil" | "round" | "trunc" => (true, false),
                    "min" | "max" => (false, true),
                    "abs" => (false, false),
                    _ => return self.bad = true,
                };
                self.bad |= !math;
                let before = self.math;
                for a in &c.arguments {
                    match a.as_expression() {
                        Some(a) => self.go(src, a, Use::Number, rounds),
                        None => self.bad = true,
                    }
                }
                self.sharp |= limits && self.math > before;
                self.math += 1;
            }
            _ => self.bad = true,
        }
    }

    /// Whether somebody would want to say something about it.
    fn worth(&self) -> bool {
        let truths = self.uses.iter().filter(|u| u.1 == Use::Truth).count();
        self.sharp && self.math + self.compares >= 2 || self.compares >= 2 && self.joins >= 1 && self.compares + self.math + truths >= 3
    }

    /// Places and colours on a screen are rarely whole, and nobody proves them.
    fn drawn(&self) -> bool {
        const WORDS: [&str; 24] = [
            "x", "y", "z", "r", "g", "b", "h", "s", "l", "v", "dx", "dy", "PI", "angle", "radius", "left", "right", "top", "bottom", "scale", "zoom", "ratio", "percentage", "fps",
        ];
        self.uses.iter().any(|u| {
            let last = u.0.rsplit('.').next().expect("one at least");
            let small = last.to_lowercase();
            WORDS.contains(&last) || ["width", "height", "offset", "scroll", "client", "alpha", "hue", "saturation", "brightness", "lightness", "color", "opacity"].iter().any(|w| small.contains(w))
        })
    }
}

impl<'s> Find<'s> {
    fn text(&self, span: Span) -> &'s str {
        &self.src[span.start as usize..span.end as usize]
    }

    fn constants(&mut self, s: &Statement) {
        let d = match s {
            Statement::VariableDeclaration(d) => d,
            Statement::ExportNamedDeclaration(e) => match &e.declaration {
                Some(Declaration::VariableDeclaration(d)) => d,
                _ => return,
            },
            _ => return,
        };
        for v in d.declarations.iter().filter(|_| d.kind == VariableDeclarationKind::Const) {
            if let (BindingPattern::BindingIdentifier(id), Some(init)) = (&v.id, &v.init)
                && fixed(init)
            {
                self.fixed.insert(id.name.to_string(), format!("const {} = {};\n", id.name, self.text(init.get_inner_expression().span())));
            }
        }
    }

    fn inside(&mut self, name: Option<String>, look: impl FnOnce(&mut Self)) {
        let target = self.target.take();
        self.hosts.push(name.or(target).or_else(|| self.hosts.last().cloned().flatten()));
        look(self);
        self.hosts.pop();
    }

    fn part(&mut self, f: Found, smt: &mut Smt) -> Option<Part> {
        let (mut params, mut consts): (Vec<(String, String, Use)>, BTreeMap<&str, &str>) = (vec![], BTreeMap::new());
        let mut edits = vec![];
        for (name, used, span) in &f.look.uses {
            let root = name.split('.').next().expect("one at least");
            if let Some((root, text)) = self.fixed.get_key_value(root) {
                consts.insert(root, text);
                continue;
            }
            let n = match params.iter().position(|p| p.0 == *name) {
                Some(n) => n,
                None => {
                    params.push((name.clone(), String::new(), Use::Unknown));
                    params.len() - 1
                }
            };
            match (params[n].2, *used) {
                (_, Use::Unknown) => {}
                (Use::Unknown, u) => params[n].2 = u,
                (a, b) if a == b => {}
                _ => return None,
            }
            edits.push((n, *span));
        }
        if params.is_empty() || params.len() > 6 || params.iter().any(|p| p.2 == Use::Unknown) {
            return None;
        }
        let mut taken: HashSet<String> = consts.keys().map(|k| k.to_string()).collect();
        for p in &mut params {
            let steps: Vec<&str> = p.0.split('.').filter(|s| *s != "this").collect();
            let last = steps[steps.len() - 1];
            // `items.length` is `itemsLength`, and so is a name that is there already.
            let long = |n: usize| {
                let from = steps.len().saturating_sub(n);
                steps[from..].iter().enumerate().map(|(i, s)| if i == 0 { s.trim_start_matches('_').to_string() } else { capital(s.trim_start_matches('_')) }).collect::<String>()
            };
            let mut name = if last == "length" { long(2) } else { long(1) };
            for n in 2.. {
                if !name.is_empty() && !taken.contains(&name) && !RESERVED.contains(&name.as_str()) {
                    break;
                }
                name = if n <= steps.len() { long(n) } else { format!("value{n}") };
            }
            taken.insert(name.clone());
            p.1 = name;
        }
        let mut body = self.text(f.span).to_string();
        for (n, span) in edits.iter().rev() {
            let at = (span.start - f.span.start) as usize..(span.end - f.span.start) as usize;
            body.replace_range(at, &params[*n].1);
        }
        // Lines after the first one keep their distance to each other.
        let body = body.lines().map(str::trim).collect::<Vec<_>>().join(" ");
        let truth = f.look.truth;
        let base = f.target.as_deref().or(f.host.as_deref()).filter(|n| *n != "constructor").unwrap_or(if truth { "rule" } else { "value" });
        let base = capital(base.trim_start_matches('_'));
        let first = format!("{}{base}", if truth { "check" } else { "compute" });
        let name = (1..).map(|n| if n == 1 { first.clone() } else { format!("{first}{n}") }).find(|n| !self.names.contains(n) && !taken.contains(n))?;
        let ty = |u| match u {
            Use::Number => "number",
            Use::Truth => "boolean",
            _ => "string",
        };
        let list = params.iter().map(|p| format!("{}: {}", p.1, ty(p.2))).collect::<Vec<_>>().join(", ");
        let result = if truth { "boolean" } else { "number" };
        let source = format!("{}export function {name}({list}): {result} {{\n  return {body};\n}}\n", consts.values().copied().collect::<String>());
        // The one that knows what it takes to prove something.
        let added = add::add(&source, Options { int: true, ..Options::default() }, smt).ok()?;
        if added.done.is_empty() {
            return None;
        }
        let outline = front::outline(&added.source).ok()?;
        let made = outline.functions.iter().find(|g| g.name == name)?;
        let function = added.source[made.span.start as usize..made.span.end as usize].to_string();
        self.names.insert(name.clone());
        let args = params.iter().map(|p| p.0.as_str()).collect::<Vec<_>>().join(", ");
        Some(Part { span: f.span, inside: f.host, function, call: format!("{name}({args})"), whole: params.iter().any(|p| p.2 == Use::Number) })
    }
}

const RESERVED: [&str; 14] = ["default", "in", "new", "delete", "class", "function", "return", "switch", "case", "this", "int", "requires", "ensures", "draft"];

fn capital(s: &str) -> String {
    let mut c = s.chars();
    c.next().map_or(String::new(), |f| f.to_uppercase().chain(c).collect())
}

/// Whether the value of this is `true` or `false`.
fn is_truth(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::BooleanLiteral(_) | Expression::LogicalExpression(_) => true,
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::LogicalNot,
        Expression::BinaryExpression(b) => b.operator.is_compare() || b.operator.is_equality(),
        Expression::ConditionalExpression(c) => is_truth(&c.consequent),
        _ => false,
    }
}

impl<'a> Visit<'a> for Find<'_> {
    fn visit_function(&mut self, f: &Function<'a>, flags: ScopeFlags) {
        let name = f.id.as_ref().map(|i| i.name.to_string());
        self.inside(name, |s| walk::walk_function(s, f, flags));
    }

    fn visit_arrow_function_expression(&mut self, f: &ArrowFunctionExpression<'a>) {
        self.inside(None, |s| walk::walk_arrow_function_expression(s, f));
    }

    fn visit_method_definition(&mut self, m: &MethodDefinition<'a>) {
        self.target = m.key.static_name().map(|n| n.trim_start_matches('#').to_string());
        walk::walk_method_definition(self, m);
        self.target = None;
    }

    fn visit_property_definition(&mut self, m: &PropertyDefinition<'a>) {
        self.target = m.key.static_name().map(|n| n.trim_start_matches('#').to_string());
        walk::walk_property_definition(self, m);
        self.target = None;
    }

    fn visit_variable_declarator(&mut self, v: &VariableDeclarator<'a>) {
        if let BindingPattern::BindingIdentifier(id) = &v.id {
            self.target = Some(id.name.to_string());
        }
        walk::walk_variable_declarator(self, v);
        self.target = None;
    }

    fn visit_assignment_expression(&mut self, a: &AssignmentExpression<'a>) {
        self.target = match &a.left {
            AssignmentTarget::AssignmentTargetIdentifier(i) => Some(i.name.to_string()),
            AssignmentTarget::StaticMemberExpression(m) => Some(m.property.name.to_string()),
            _ => None,
        };
        self.visit_expression(&a.right);
        self.target = None;
    }

    fn visit_object_property(&mut self, p: &ObjectProperty<'a>) {
        let outside = std::mem::replace(&mut self.target, p.key.static_name().map(|n| n.to_string()));
        walk::walk_object_property(self, p);
        self.target = outside;
    }

    fn visit_expression(&mut self, e: &Expression<'a>) {
        if matches!(e, Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)) {
            return walk::walk_expression(self, e);
        }
        let target = self.target.take();
        if !self.hosts.is_empty() {
            let mut look = Look { truth: is_truth(e), ..Look::default() };
            look.go(self.src, e, if look.truth { Use::Truth } else { Use::Unknown }, false);
            if !look.bad && look.worth() {
                if !look.drawn() {
                    let host = self.hosts.last().cloned().flatten();
                    self.found.push(Found { span: e.get_inner_expression().span(), host, target, look });
                }
                return;
            }
        }
        // What is in an object or a call belongs to it as well.
        if matches!(e, Expression::ObjectExpression(_) | Expression::CallExpression(_) | Expression::ParenthesizedExpression(_)) {
            self.target = target;
        }
        walk::walk_expression(self, e);
        self.target = None;
    }
}
