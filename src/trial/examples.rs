//! Texts and numbers in the tests of a project. Random texts are never a patch or a page,
//! but those that a test gives to a function are.

use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_ast_visit::{Visit, walk};
use oxc_parser::Parser;
use oxc_span::SourceType;
use oxc_syntax::scope::ScopeFlags;
use serde_json::Value;
use std::collections::HashSet;
use std::path::Path;

/// How many texts one function gets, and how many numbers.
const MOST: usize = 100;
/// How long a text may be.
const LONG: usize = 2_000;

/// What stands in one function of a test, without the functions inside of it.
#[derive(Default)]
pub struct Group {
    /// Also those in the functions inside of it.
    names: HashSet<String>,
    /// What is read from something, as `get` in `cache.get("a")`.
    parts: HashSet<String>,
    values: Vec<Value>,
}

/// What the file of a test has, inner functions first.
pub fn of(path: &Path, text: &str) -> Vec<Group> {
    let alloc = Allocator::default();
    let ret = Parser::new(&alloc, text, SourceType::from_path(path).unwrap_or(SourceType::ts())).parse();
    if ret.panicked || !ret.errors.is_empty() {
        return vec![];
    }
    let mut r = Reader { open: vec![Group::default()], done: vec![] };
    r.visit_program(&ret.program);
    r.done.extend(r.open);
    r.done
}

/// What the tests say together with one of these names: the smallest functions first,
/// because there it is most likely meant for it.
///
/// An object of a class is often made in one place and used in another one, so for a
/// `member` all functions of the files count, and those that use it come first.
pub fn about<'g>(names: &[&str], member: Option<&str>, groups: impl Iterator<Item = &'g Group>) -> Vec<Value> {
    let named = |g: &Group| names.iter().any(|n| g.names.contains(*n));
    let mut all: Vec<&Group> = groups.filter(|g| member.is_some() || named(g)).collect();
    all.sort_by_key(|g| (member.is_some_and(|m| !g.parts.contains(m)), g.names.len()));
    some(all.iter().flat_map(|g| g.values.iter().cloned()).collect())
}

/// Each of them once, and not too many. Numbers do not take the place of texts.
pub fn some(all: Vec<Value>) -> Vec<Value> {
    let (mut seen, mut texts, mut numbers) = (HashSet::new(), 0, 0);
    let mut room = |v: &Value| {
        let n = if v.is_string() { &mut texts } else { &mut numbers };
        *n += 1;
        *n <= MOST
    };
    all.into_iter().filter(|v| seen.insert(v.to_string()) && room(v)).collect()
}

struct Reader {
    open: Vec<Group>,
    done: Vec<Group>,
}

impl Reader {
    fn add(&mut self, v: Value) {
        self.open.last_mut().expect("the file itself").values.push(v);
    }

    fn inside(&mut self, look: impl FnOnce(&mut Self)) {
        self.open.push(Group::default());
        look(self);
        let g = self.open.pop().expect("just put there");
        let around = self.open.last_mut().expect("the file itself");
        around.names.extend(g.names.iter().cloned());
        around.parts.extend(g.parts.iter().cloned());
        self.done.push(g);
    }
}

/// A text that is written in the code, maybe in parts.
fn text(e: &Expression) -> Option<String> {
    match e {
        Expression::StringLiteral(s) => Some(s.value.to_string()),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first()?.value.cooked.map(|c| c.to_string()),
        Expression::ParenthesizedExpression(p) => text(&p.expression),
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => Some(text(&b.left)? + &text(&b.right)?),
        Expression::CallExpression(c) => {
            let Expression::StaticMemberExpression(m) = &c.callee else { return None };
            let (Expression::ArrayExpression(a), "join", [by]) = (&m.object, m.property.name.as_str(), &c.arguments[..]) else { return None };
            let parts: Option<Vec<String>> = a.elements.iter().map(|e| text(e.as_expression()?)).collect();
            Some(parts?.join(&text(by.as_expression()?)?))
        }
        _ => None,
    }
}

/// Whether this is `it`, `test.each` and the like, whose first text is only a title.
fn titled(e: &Expression) -> bool {
    match e {
        Expression::Identifier(id) => ["it", "test", "describe"].contains(&id.name.as_str()),
        Expression::StaticMemberExpression(m) => titled(&m.object),
        Expression::CallExpression(c) => titled(&c.callee),
        _ => false,
    }
}

impl<'a> Visit<'a> for Reader {
    fn visit_expression(&mut self, e: &Expression<'a>) {
        if let Some(t) = text(e) {
            if t.len() <= LONG {
                self.add(t.into());
            }
            return;
        }
        walk::walk_expression(self, e);
    }

    fn visit_numeric_literal(&mut self, n: &NumericLiteral<'a>) {
        self.add(super::plain(n.value));
    }

    fn visit_identifier_reference(&mut self, id: &IdentifierReference<'a>) {
        self.open.last_mut().expect("the file itself").names.insert(id.name.to_string());
    }

    fn visit_static_member_expression(&mut self, m: &StaticMemberExpression<'a>) {
        self.open.last_mut().expect("the file itself").parts.insert(m.property.name.to_string());
        walk::walk_static_member_expression(self, m);
    }

    fn visit_call_expression(&mut self, c: &CallExpression<'a>) {
        self.visit_expression(&c.callee);
        let title = titled(&c.callee) && c.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| text(e).is_some());
        c.arguments.iter().skip(title as usize).for_each(|a| self.visit_argument(a));
    }

    fn visit_function(&mut self, f: &Function<'a>, flags: ScopeFlags) {
        self.inside(|r| walk::walk_function(r, f, flags));
    }

    fn visit_arrow_function_expression(&mut self, f: &ArrowFunctionExpression<'a>) {
        self.inside(|r| walk::walk_arrow_function_expression(r, f));
    }
}
