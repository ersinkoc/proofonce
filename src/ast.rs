//! The small language that is actually verified. Everything the front end
//! cannot translate into these types is rejected, never ignored.

pub use oxc_span::Span;

pub const MAX_SAFE: i64 = 9_007_199_254_740_991;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    Int,
    Bool,
}

/// Index into [`Func::vars`].
pub type VarId = usize;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arith {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Cmp {
    /// `a op b` is `b op.flip() a`.
    pub fn flip(self) -> Self {
        match self {
            Cmp::Lt => Cmp::Gt,
            Cmp::Le => Cmp::Ge,
            Cmp::Gt => Cmp::Lt,
            Cmp::Ge => Cmp::Le,
            Cmp::Eq | Cmp::Ne => self,
        }
    }

    pub fn negate(self) -> Self {
        match self {
            Cmp::Eq => Cmp::Ne,
            Cmp::Ne => Cmp::Eq,
            Cmp::Lt => Cmp::Ge,
            Cmp::Le => Cmp::Gt,
            Cmp::Gt => Cmp::Le,
            Cmp::Ge => Cmp::Lt,
        }
    }

    pub fn holds<T: Ord>(self, a: T, b: T) -> bool {
        match self {
            Cmp::Eq => a == b,
            Cmp::Ne => a != b,
            Cmp::Lt => a < b,
            Cmp::Le => a <= b,
            Cmp::Gt => a > b,
            Cmp::Ge => a >= b,
        }
    }

    pub fn text(self) -> &'static str {
        match self {
            Cmp::Eq => "===",
            Cmp::Ne => "!==",
            Cmp::Lt => "<",
            Cmp::Le => "<=",
            Cmp::Gt => ">",
            Cmp::Ge => ">=",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Div {
    Trunc,
    Floor,
    Ceil,
    /// JavaScript `%`: the result takes the sign of the dividend.
    Rem,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: Kind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Kind {
    Int(i64),
    Bool(bool),
    Var(VarId),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Arith(Arith, Box<Expr>, Box<Expr>),
    Div(Div, Box<Expr>, Box<Expr>),
    Cmp(Cmp, Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Ite(Box<Expr>, Box<Expr>, Box<Expr>),
    Min(Vec<Expr>),
    Max(Vec<Expr>),
    Abs(Box<Expr>),
    /// `isInt(...)`: always true for a variable, but a contract can also compute
    /// something that leaves the safe range.
    IsInt(Vec<Expr>),
    /// Call to another contracted function, by index into [`Program::funcs`].
    Call(usize, Vec<Expr>),
}

#[derive(Clone, Debug)]
pub enum Stmt {
    /// Declaration or assignment; every variable is initialised before use.
    Set(VarId, Expr),
    If(Expr, Vec<Stmt>, Option<Vec<Stmt>>, Span),
    Block(Vec<Stmt>),
    Return(Expr),
    Throw(Span),
    Assert(Expr),
    While(Box<While>),
}

#[derive(Clone, Debug)]
pub struct While {
    pub cond: Expr,
    /// Hold whenever the condition is about to be evaluated.
    pub invariants: Vec<Expr>,
    /// Never negative while the loop runs, and smaller after every iteration.
    pub decreases: Expr,
    pub body: Vec<Stmt>,
    /// Byte offset just after the last annotation (or the opening brace).
    pub annotations_end: u32,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Var {
    pub name: String,
    pub ty: Ty,
}

#[derive(Clone, Debug)]
pub struct Ensures {
    /// Written as `draft`: proved, but callers and people should not rely on it.
    pub draft: bool,
    pub result: VarId,
    pub pred: Expr,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub vars: Vec<Var>,
    /// Parameters are never reassigned, so contracts can refer to them freely.
    pub params: Vec<VarId>,
    pub ret: Ty,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Ensures>,
    pub body: Vec<Stmt>,
    pub name_span: Span,
    /// Byte offset just after the last contract line (or the opening brace).
    pub contract_end: u32,
    /// Byte offset of the closing brace.
    pub body_end: u32,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub funcs: Vec<Func>,
    /// Functions without a contract; reported so that nobody assumes otherwise.
    pub skipped: Vec<String>,
    /// Import paths of the runtime library.
    pub runtime: Vec<(String, Span)>,
    /// Names imported from the library, and where that import starts.
    pub import: Option<(Vec<String>, u32)>,
}

/// Everything that can go wrong at a program point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fail {
    DivByZero,
    Overflow,
    /// The n-th `requires` of the callee does not hold.
    CallRequires(usize, usize),
    /// The n-th `ensures` does not hold for the returned value.
    Ensures(usize),
    Assert,
    Throw,
    MissingReturn,
    /// An invariant is false when the loop is reached.
    InvariantInit,
    /// An iteration makes an invariant false.
    InvariantStep,
    DecreasesNegative,
    /// An iteration does not make `decreases` smaller.
    DecreasesStep,
}

impl Expr {
    pub fn children(&self) -> Vec<&Expr> {
        match &self.kind {
            Kind::Int(_) | Kind::Bool(_) | Kind::Var(_) => vec![],
            Kind::Neg(a) | Kind::Not(a) | Kind::Abs(a) => vec![a],
            Kind::Arith(_, a, b)
            | Kind::Div(_, a, b)
            | Kind::Cmp(_, a, b)
            | Kind::And(a, b)
            | Kind::Or(a, b) => vec![a, b],
            Kind::Ite(c, a, b) => vec![c, a, b],
            Kind::Min(v) | Kind::Max(v) | Kind::IsInt(v) | Kind::Call(_, v) => v.iter().collect(),
        }
    }

    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        f(self);
        for c in self.children() {
            c.walk(f);
        }
    }
}

/// Visits every expression that is executed, outermost first. Proof annotations
/// are left out, so that repair cannot weaken them.
pub fn walk_stmts<'a>(stmts: &'a [Stmt], f: &mut dyn FnMut(&'a Expr)) {
    for s in stmts {
        match s {
            Stmt::Set(_, e) | Stmt::Return(e) => e.walk(f),
            Stmt::If(c, t, e, _) => {
                c.walk(f);
                walk_stmts(t, f);
                if let Some(e) = e {
                    walk_stmts(e, f);
                }
            }
            Stmt::Block(b) => walk_stmts(b, f),
            Stmt::While(w) => {
                w.cond.walk(f);
                walk_stmts(&w.body, f);
            }
            Stmt::Throw(_) | Stmt::Assert(_) => {}
        }
    }
}

/// Every variable these statements may change, at any depth.
pub fn assigned(stmts: &[Stmt], out: &mut Vec<VarId>) {
    for s in stmts {
        match s {
            Stmt::Set(v, _) => {
                if !out.contains(v) {
                    out.push(*v);
                }
            }
            Stmt::If(_, t, e, _) => {
                assigned(t, out);
                assigned(e.as_deref().unwrap_or_default(), out);
            }
            Stmt::Block(b) => assigned(b, out),
            Stmt::While(w) => assigned(&w.body, out),
            Stmt::Return(_) | Stmt::Throw(_) | Stmt::Assert(_) => {}
        }
    }
}

impl Func {
    pub fn callees(&self) -> Vec<usize> {
        let mut out = vec![];
        walk_stmts(&self.body, &mut |e| {
            if let Kind::Call(i, _) = e.kind
                && !out.contains(&i)
            {
                out.push(i);
            }
        });
        out
    }
}
