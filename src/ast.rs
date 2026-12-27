//! The small language that is actually verified. Everything the front end
//! cannot translate into these types is rejected, never ignored.

pub use oxc_span::Span;
use std::collections::HashMap;
use std::rc::Rc;

pub const MAX_SAFE: i64 = 9_007_199_254_740_991;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty {
    Int,
    Bool,
    /// A string that is only compared: one of a set of texts, given as bits that
    /// stand for places in [`Program::texts`].
    Text(u128),
    /// One field of all items of a list, or the items themselves.
    Column(Item),
}

/// The type of what is in a [`Ty::Column`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Item {
    Int,
    Bool,
    Text(u128),
}

impl Item {
    pub fn ty(self) -> Ty {
        match self {
            Item::Int => Ty::Int,
            Item::Bool => Ty::Bool,
            Item::Text(set) => Ty::Text(set),
        }
    }
}

/// Any string at all, also one that the program never mentions.
pub const ANY_TEXT: Ty = Ty::Text(u128::MAX);
/// How many different texts a program can mention.
pub const MAX_TEXTS: usize = 128;
/// No engine has longer texts. See [`Program::text_length`].
pub const MAX_TEXT: i64 = 1 << 31;

impl Ty {
    /// Whether every value of this type can be used as an `other`.
    pub fn fits(self, other: Ty) -> bool {
        match (self, other) {
            (Ty::Text(a), Ty::Text(b)) => a & !b == 0,
            (Ty::Column(a), Ty::Column(b)) => a.ty().fits(b.ty()),
            (a, b) => a == b,
        }
    }

    /// The type of a value that has one of two types.
    pub fn or(self, other: Ty) -> Option<Ty> {
        match (self, other) {
            (Ty::Text(a), Ty::Text(b)) => Some(Ty::Text(a | b)),
            (a, b) => (a == b).then_some(a),
        }
    }

    /// The values of a text type that the program mentions.
    pub fn members(self) -> Vec<usize> {
        match self {
            Ty::Text(set) => (0..MAX_TEXTS).filter(|i| set >> i & 1 == 1).collect(),
            Ty::Int | Ty::Bool | Ty::Column(_) => vec![],
        }
    }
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
    /// `Math.round(a / b)`: a half goes up, also below zero.
    Round,
    /// JavaScript `%`: the result takes the sign of the dividend.
    Rem,
}

/// A number that need not be whole, as JavaScript computes it: each step gives the
/// nearest number that it has.
#[derive(Clone, Debug)]
pub enum Real {
    /// One of the whole numbers that belong to it.
    Whole(usize),
    /// `0.2` is 2 of 10. The first is what JavaScript makes of it.
    Number(f64, i64, i64),
    Step(Calc, Box<Real>, Box<Real>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Calc {
    Add,
    Sub,
    Mul,
    Div,
}

/// More steps are not followed.
pub const MOST_STEPS: i64 = 16;

impl Real {
    /// How often something may be rounded in it.
    pub fn steps(&self) -> i64 {
        match self {
            Real::Whole(_) => 0,
            Real::Number(..) => 1,
            Real::Step(_, a, b) => 1 + a.steps() + b.steps(),
        }
    }

    pub fn value(&self, whole: &[f64]) -> f64 {
        match self {
            Real::Whole(i) => whole[*i],
            Real::Number(n, ..) => *n,
            Real::Step(op, a, b) => {
                let (a, b) = (a.value(whole), b.value(whole));
                match op {
                    Calc::Add => a + b,
                    Calc::Sub => a - b,
                    Calc::Mul => a * b,
                    Calc::Div => a / b,
                }
            }
        }
    }

    /// The exact value as a fraction, with some type of numbers `N`. The second one is
    /// the first with all parts taken as positive ones: by how much the steps can be
    /// off depends on it. `zero` gets what is divided by.
    pub fn exact<N: Clone>(&self, whole: &[N], int: &dyn Fn(i64) -> N, op: &mut dyn FnMut(Calc, &N, &N) -> N, abs: &mut dyn FnMut(&N) -> N, zero: &mut dyn FnMut(&N)) -> [N; 3] {
        match self {
            Real::Whole(i) => [whole[*i].clone(), abs(&whole[*i]), int(1)],
            Real::Number(_, n, d) => [int(*n), int(n.abs()), int(*d)],
            Real::Step(step, a, b) => {
                let [n, m, d] = a.exact(whole, int, op, abs, zero);
                let [k, l, e] = b.exact(whole, int, op, abs, zero);
                match step {
                    Calc::Mul => [op(Calc::Mul, &n, &k), op(Calc::Mul, &m, &l), op(Calc::Mul, &d, &e)],
                    Calc::Div => {
                        zero(&k);
                        [op(Calc::Mul, &n, &e), {
                            let e = abs(&e);
                            op(Calc::Mul, &m, &e)
                        }, op(Calc::Mul, &d, &k)]
                    }
                    Calc::Add | Calc::Sub => {
                        let (x, y) = (op(Calc::Mul, &n, &e), op(Calc::Mul, &k, &d));
                        let (d1, e1) = (abs(&d), abs(&e));
                        let (p, q) = (op(Calc::Mul, &m, &e1), op(Calc::Mul, &l, &d1));
                        [op(*step, &x, &y), op(Calc::Add, &p, &q), op(Calc::Mul, &d, &e)]
                    }
                }
            }
        }
    }

    pub fn text(&self, whole: &[String]) -> String {
        match self {
            Real::Whole(i) => whole[*i].clone(),
            Real::Number(n, ..) if *n < 0.0 => format!("({n})"),
            Real::Number(n, ..) => n.to_string(),
            Real::Step(op, a, b) => {
                let op = match op {
                    Calc::Add => "+",
                    Calc::Sub => "-",
                    Calc::Mul => "*",
                    Calc::Div => "/",
                };
                format!("({} {op} {})", a.text(whole), b.text(whole))
            }
        }
    }
}

/// The largest numerator for which the steps cannot pass a whole number or a half that
/// they do not hit exactly: such places are at least 1 / (2 * denominator) away, and
/// each step is off by less than a part of 2^52.
pub fn largest_exact(steps: i64) -> i64 {
    (1 << 50) / steps.max(1)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bits {
    And,
    Or,
    Xor,
    Left,
    Right,
    /// `>>>`, which gives no negative number.
    Unsigned,
}

impl Bits {
    pub fn text(self) -> &'static str {
        match self {
            Bits::And => "&",
            Bits::Or => "|",
            Bits::Xor => "^",
            Bits::Left => "<<",
            Bits::Right => ">>",
            Bits::Unsigned => ">>>",
        }
    }

    /// What JavaScript makes of two whole numbers: only their last 32 bits count.
    pub fn of(self, a: i128, b: i128) -> i64 {
        let (a, b) = (a as i32, b as i32);
        let far = b as u32 & 31;
        match self {
            Bits::And => (a & b).into(),
            Bits::Or => (a | b).into(),
            Bits::Xor => (a ^ b).into(),
            Bits::Left => a.wrapping_shl(far).into(),
            Bits::Right => (a >> far).into(),
            Bits::Unsigned => (a as u32 >> far).into(),
        }
    }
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
    /// A text, and its place in [`Program::texts`].
    Text(usize, Rc<str>),
    Var(VarId),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Arith(Arith, Box<Expr>, Box<Expr>),
    Div(Div, Box<Expr>, Box<Expr>),
    /// `Math.round((a / b) * 100)`: what is computed with fractions, and the whole
    /// numbers in it.
    Real(Div, Rc<Real>, Vec<Expr>),
    /// `a & b` and the like, which JavaScript does with 32 bits.
    Bits(Bits, Box<Expr>, Box<Expr>),
    Cmp(Cmp, Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Ite(Box<Expr>, Box<Expr>, Box<Expr>),
    /// What is beside the first literal that equals the expression, and the last
    /// value if there is none. Nothing beside them can fail.
    Pick(Box<Expr>, Vec<(Expr, Expr)>, Box<Expr>),
    Min(Vec<Expr>),
    Max(Vec<Expr>),
    /// The value in a column at the place that the second variable has.
    At(VarId, VarId),
    /// `list[i].field`: a value in a column of a list, which has to have that many
    /// items.
    Item(VarId, VarId, Box<Expr>),
    /// The number in `list.slice(0, n)`, which has to be a place in the list or its
    /// length.
    Upto(VarId, Box<Expr>),
    /// The place of an entry in a list or object that is written in the source.
    Place(Box<Expr>, Entries),
    /// Whether something holds for every item of a list, which is known by the
    /// variable for its length, that comes before a place. The second variable is
    /// the place of the item, and only used by [`Kind::At`].
    Every(VarId, Box<Expr>, VarId, Box<Expr>),
    /// For how many of those items it holds.
    Count(VarId, Box<Expr>, VarId, Box<Expr>),
    /// The place of the first of those items for which it holds, or -1.
    First(VarId, Box<Expr>, VarId, Box<Expr>),
    Sum(Box<Sum>),
    Abs(Box<Expr>),
    /// `text.length`. The empty text is always in [`Program::texts`] then.
    Length(Box<Expr>),
    /// Two texts, one after the other. The empty text is in [`Program::texts`] too.
    Concat(Box<Expr>, Box<Expr>),
    /// A whole number as a text.
    Digits(Box<Expr>),
    /// Whether the first text has the second one there. The empty text is in
    /// [`Program::texts`] too.
    Within(Where, Box<Expr>, Box<Expr>),
    /// `text.indexOf(part)`: the first place where it is, or -1.
    IndexOf(Box<Expr>, Box<Expr>),
    /// `text.repeat(n)`, which throws for less than 0.
    Repeat(Box<Expr>, Box<Expr>),
    /// `text.replaceAll(old, new)`, or `replace`, which only changes the first one. Both
    /// are written there, with their places in [`Program::texts`], and the old one is
    /// not empty.
    Swap(bool, Box<Expr>, (usize, Rc<str>), (usize, Rc<str>)),
    /// `list.join(", ")`
    Glue(Box<Glue>),
    /// `text.trim()` and the like.
    Changed(Change, Box<Expr>),
    /// `text[i]`, where the place has to be in the text, or `text.charAt(i)`, which
    /// gives `""` outside of it.
    Letter(Outside, Box<Expr>, Box<Expr>),
    /// `text.slice(from, to)`: a place below 0 counts from the end, and one that is
    /// beyond the text is its end.
    Slice(Box<Expr>, Box<Expr>, Option<Box<Expr>>),
    /// `text.padStart(length, fill)`, or `padEnd`. What fills it is written there, in
    /// ASCII, not empty, and has this place in [`Program::texts`].
    Pad(Where, Box<Expr>, Box<Expr>, (usize, Rc<str>)),
    /// `isInt(...)`: always true for a variable, but a contract can also compute
    /// something that leaves the safe range.
    IsInt(Vec<Expr>),
    /// The second value, which is only there if the first one is true.
    Needs(Box<Expr>, Box<Expr>),
    /// Call to another contracted function, by index into [`Program::funcs`], and
    /// which of its [`Func::results`] is used.
    Call(usize, Vec<Expr>, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Where {
    Start,
    End,
    Anywhere,
}

impl Where {
    pub const ALL: [Where; 3] = [Where::Start, Where::End, Where::Anywhere];

    pub fn method(self) -> &'static str {
        match self {
            Where::Start => "startsWith",
            Where::End => "endsWith",
            Where::Anywhere => "includes",
        }
    }

    pub fn holds(self, whole: &str, part: &str) -> bool {
        match self {
            Where::Start => whole.starts_with(part),
            Where::End => whole.ends_with(part),
            Where::Anywhere => whole.contains(part),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Outside {
    Fails,
    Empty,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Change {
    Trim,
    TrimStart,
    TrimEnd,
    Upper,
    Lower,
}

impl Change {
    pub const ALL: [Change; 5] = [Change::Trim, Change::TrimStart, Change::TrimEnd, Change::Upper, Change::Lower];

    pub fn method(self) -> &'static str {
        match self {
            Change::Trim => "trim",
            Change::TrimStart => "trimStart",
            Change::TrimEnd => "trimEnd",
            Change::Upper => "toUpperCase",
            Change::Lower => "toLowerCase",
        }
    }

    pub fn trims(self) -> bool {
        !matches!(self, Change::Upper | Change::Lower)
    }

    /// What JavaScript makes of a text. How letters outside of ASCII change can
    /// depend on the version of Unicode.
    pub fn of(self, text: &str) -> Option<String> {
        // JavaScript takes U+FEFF for a space, and U+0085 not.
        let space = |c: char| c == '\u{feff}' || c.is_whitespace() && c != '\u{85}';
        Some(match self {
            Change::Trim => text.trim_matches(space).into(),
            Change::TrimStart => text.trim_start_matches(space).into(),
            Change::TrimEnd => text.trim_end_matches(space).into(),
            _ if !text.is_ascii() => return None,
            Change::Upper => text.to_ascii_uppercase(),
            Change::Lower => text.to_ascii_lowercase(),
        })
    }
}

/// `text.padStart(length, fill)` or `padEnd`. `fill` has only ASCII.
pub fn padded(at: Where, text: &str, length: usize, fill: &str) -> String {
    let more = length.saturating_sub(length_of(text) as usize);
    let more: String = fill.chars().cycle().take(more).collect();
    if at == Where::Start { more + text } else { text.to_string() + &more }
}

/// `text.slice(from, to)`, if that is a text by itself, without a half of a letter at
/// either end.
pub fn sliced(text: &str, from: i128, to: Option<i128>) -> Option<String> {
    let units: Vec<u16> = text.encode_utf16().collect();
    let length = units.len() as i128;
    let place = |n: i128| if n < 0 { (length + n).max(0) } else { n.min(length) } as usize;
    let (from, to) = (place(from), to.map_or(units.len(), place));
    String::from_utf16(units.get(from..to).unwrap_or_default()).ok()
}

/// `text.replaceAll(old, new)`, or `replace`.
pub fn swapped(all: bool, text: &str, old: &str, new: &str) -> String {
    if all { text.replace(old, new) } else { text.replacen(old, new, 1) }
}

/// `text.indexOf(part)`
pub fn index_of(text: &str, part: &str) -> i64 {
    text.find(part).map_or(-1, |i| length_of(&text[..i]))
}

/// A whole number that is written there.
pub fn place_in_source(e: &Expr) -> Option<i64> {
    match &e.kind {
        Kind::Int(n) => Some(*n),
        Kind::Neg(a) => place_in_source(a).map(|n| -n),
        _ => None,
    }
}

/// `text[i]`, if that is a text by itself and not a half of a letter.
pub fn letter(text: &str, place: i128) -> Option<String> {
    let unit = text.encode_utf16().nth(usize::try_from(place).ok()?)?;
    char::from_u32(unit.into()).map(String::from)
}

/// All texts of a list, with one between them that is written in the source.
#[derive(Clone, Debug)]
pub struct Glue {
    pub list: VarId,
    pub column: VarId,
    /// Stands for the place of an item.
    pub place: VarId,
    pub between: (usize, Rc<str>),
}

/// The sum of something over the items of a list before a place.
#[derive(Clone, Debug)]
pub struct Sum {
    pub list: VarId,
    pub upto: Expr,
    pub place: VarId,
    pub term: Expr,
    /// How the code computes it.
    pub step: Option<Step>,
}

/// `(sum, item) => value` and the value it starts with.
#[derive(Clone, Debug)]
pub struct Step {
    pub sum: VarId,
    pub start: Expr,
    pub value: Expr,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    /// Declaration or assignment; every variable is initialised before use.
    Set(VarId, Expr),
    /// Stores every result of a [`Kind::Call`].
    Call(Vec<VarId>, Expr),
    /// Makes a list from another one.
    Map(Box<Mapped>),
    /// Makes a list from items and parts of other lists, one after the other.
    Join(Box<Joined>),
    If(Expr, Vec<Stmt>, Option<Vec<Stmt>>, Span),
    Block(Vec<Stmt>),
    /// One value for each of [`Func::results`].
    Return(Vec<Expr>, Span),
    Throw(Span),
    Assert(Expr),
    /// Leaves the innermost loop.
    Break(Span),
    /// Goes on with the `update` of the innermost loop.
    Continue(Span),
    While(Box<While>),
}

/// `list.filter(item => ...).map(item => ...)`: a new list, which is never changed.
#[derive(Clone, Debug)]
pub struct Mapped {
    /// The length of the new list and its columns.
    pub new: Vec<VarId>,
    pub list: VarId,
    pub place: VarId,
    /// Which items are taken, if not all.
    pub only: Option<Expr>,
    /// What is in each column for the item at the place.
    pub values: Vec<Expr>,
    /// All of the items, in another order.
    pub by: Option<Order>,
    pub span: Span,
}

/// `[a, ...xs, b]`, `xs.concat(ys)` or `xs.slice(1)`: a new list, which is never
/// changed.
#[derive(Clone, Debug)]
pub struct Joined {
    /// The length of the new list and its columns.
    pub new: Vec<VarId>,
    pub pieces: Vec<Piece>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Piece {
    /// What is in each column. With a condition, it is only there, and computed, if
    /// that holds.
    One(Option<Expr>, Vec<Expr>),
    /// The items of a list from one place up to another one, by its length and the
    /// columns that are taken.
    Part { list: Expr, columns: Vec<Expr>, from: Expr, upto: Expr },
    /// `text.split(",")`, which is never beside others. What is between the items is
    /// written there, and not empty.
    Split(Expr, (usize, Rc<str>)),
}

#[derive(Clone, Debug)]
pub enum Order {
    /// Sorted by this number, and whether the largest comes first.
    By(Expr, bool),
    Reversed,
}

impl Mapped {
    pub fn exprs(&self) -> impl Iterator<Item = &Expr> {
        self.only.iter().chain(&self.values).chain(self.by.iter().filter_map(|b| match b {
            Order::By(key, _) => Some(key),
            Order::Reversed => None,
        }))
    }
}

impl Joined {
    pub fn exprs(&self) -> impl Iterator<Item = &Expr> {
        self.pieces.iter().flat_map(Piece::exprs)
    }
}

impl Piece {
    pub fn exprs(&self) -> Vec<&Expr> {
        match self {
            Piece::One(only, all) => only.iter().chain(all).collect(),
            Piece::Part { list, columns, from, upto } => [list, from, upto].into_iter().chain(columns).collect(),
            Piece::Split(text, _) => vec![text],
        }
    }
}

#[derive(Clone, Debug)]
pub struct While {
    pub cond: Expr,
    /// Hold whenever the condition is about to be evaluated.
    pub invariants: Vec<Expr>,
    /// Never negative while the loop runs, and smaller after every iteration.
    pub decreases: Expr,
    pub body: Vec<Stmt>,
    /// Runs after the body, also when that ends with `continue`.
    pub update: Vec<Stmt>,
    /// Byte offset just after the last annotation (or the opening brace). Without
    /// braces, see `bare`.
    pub annotations_end: Option<u32>,
    /// A body without braces, which need to be written around it first.
    pub bare: Option<Span>,
    pub span: Span,
}

impl While {
    /// Every variable that an iteration may change.
    pub fn changed(&self) -> Vec<VarId> {
        let mut out = vec![];
        assigned(&self.body, &mut out);
        assigned(&self.update, &mut out);
        out
    }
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
    /// One variable for each of [`Func::results`].
    pub result: Vec<VarId>,
    pub pred: Expr,
}

/// The numbers that lead to something.
#[derive(Clone, PartialEq, Debug)]
pub enum Entries {
    /// `0` and the ones after it, that many: a list.
    First(i64),
    /// These, at least one: an object with numbers as names.
    These(Rc<[i64]>),
}

impl Entries {
    pub fn has(&self, n: i64) -> bool {
        match self {
            Entries::First(length) => (0..*length).contains(&n),
            Entries::These(all) => all.contains(&n),
        }
    }
}

/// The variables that stand for a list. It has as many items as `length` says,
/// and [`MAX_LENGTH`] at most.
#[derive(Clone, Debug)]
pub struct List {
    pub length: VarId,
    pub columns: Vec<VarId>,
    /// It stands for a `Map` or a `Set`: its first column has the keys, and no two of
    /// them are the same.
    pub keyed: Option<Keyed>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Keyed {
    Map,
    Set,
}

/// Something that may be missing: whether it is there, and what it is. The names
/// are what the source would say, `(x !== undefined)`, and `x!` or `x!.field`.
#[derive(Clone, Debug)]
pub struct Maybe {
    pub there: VarId,
    /// Everything in it, which can be missing as well.
    pub values: Vec<VarId>,
    /// Whether it is an object.
    pub object: bool,
    pub absent: Absent,
    /// Set for a field that only some types of a union have. Then `there` is the field
    /// that tells them apart, and these are its values: see [`Kinds::has`].
    pub kinds: Option<Kinds>,
}

#[derive(Clone, Debug)]
pub struct Kinds {
    pub set: u128,
    /// Empty if they are `true` or `false`.
    pub texts: Vec<Rc<str>>,
}

impl Kind {
    /// The list that this goes through, item by item. Each new kind that does so has to
    /// be named here.
    pub fn goes_through(&self) -> Option<VarId> {
        match self {
            Kind::Every(l, ..) | Kind::Count(l, ..) | Kind::First(l, ..) => Some(*l),
            Kind::Sum(s) => Some(s.list),
            Kind::Glue(g) => Some(g.list),
            _ => None,
        }
    }
}

impl Kinds {
    /// Texts are places in [`Program::texts`], and booleans 0 or 1.
    pub fn has(&self, value: i128) -> bool {
        (0..128).contains(&value) && self.set >> value & 1 == 1
    }
}

impl Maybe {
    /// `x` in `(x !== undefined)`, as it is called there.
    pub fn path(called: &str) -> &str {
        called.trim_start_matches('(').rsplit_once(" !== ").map_or(called, |x| x.0)
    }
}

/// What is there instead of a missing value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Absent {
    Undefined,
    Null,
    /// Nothing that is known: a field that the type only mentions for other types of
    /// a union. TypeScript allows an object to have it all the same.
    Hidden,
}

impl Absent {
    pub fn text(self) -> &'static str {
        match self {
            Absent::Undefined | Absent::Hidden => "undefined",
            Absent::Null => "null",
        }
    }
}

pub const MAX_LENGTH: i64 = u32::MAX as i64;

#[derive(Debug)]
pub struct Source {
    pub path: String,
    pub text: Rc<str>,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub vars: Vec<Var>,
    /// Parameters are never reassigned, so contracts can refer to them freely.
    /// An object is represented by one variable for each field that has a
    /// supported type, called `object.field`. Fields that have no name in the
    /// function, because `{ a }: T` leaves them out, have a space in theirs.
    pub params: Vec<VarId>,
    /// How to show each of [`Self::params`] in a call: like its name, but with
    /// the field it really is, and `argument 1` for an object without a name.
    pub shown: Vec<String>,
    /// Names of parameters that are objects.
    pub objects: Vec<String>,
    /// The lists among the parameters.
    pub lists: Vec<List>,
    /// The lists in what is returned, by the places of [`Self::results`].
    pub made: Vec<List>,
    /// Everything that may be missing, also in local variables.
    pub maybes: Vec<Maybe>,
    /// Arguments that nothing is known about: the function, the place among its
    /// [`Self::params`], where it is given, and why.
    pub unsure: Vec<(usize, usize, Span, String)>,
    /// Whether it relies on `Object` and `Array` being as they always are.
    pub relies: bool,
    /// Whether it asks a constant `Set`.
    pub sets: bool,
    /// The same for `String` and `Number`.
    pub converts: bool,
    /// The same for `toString`.
    pub methods: bool,
    /// Fields that `...` copies.
    pub copied: Vec<(String, Span)>,
    pub expects: Expects,
    /// What [`Self::params`] are: the place of the parameter in the source, and the
    /// path in there.
    pub takes: Vec<String>,
    /// The default values of the parameters in the source, as text to compare them.
    pub defaults: Vec<Option<String>>,
    /// Invariants that nobody wrote.
    pub found: Vec<crate::found::Found>,
    /// The value that is returned, without a name, or every field of the object
    /// that is, called `field` or `field.inner`.
    pub results: Vec<(String, Ty)>,
    /// What may be missing in there, by the places of [`Self::results`]. The
    /// names are like those of variables, but without one for the result itself.
    pub absent_results: Vec<Maybe>,
    pub requires: Vec<Expr>,
    /// So many of these, the first ones, only repeat what the types of the parameters
    /// say. The others run, and throw.
    pub given: usize,
    /// Whether a type such as `1 | 2` is somewhere among the parameters where it does
    /// not count, as in a list.
    pub loose: bool,
    /// It throws on purpose if one of these holds, and only then.
    pub throws: Vec<Expr>,
    pub ensures: Vec<Ensures>,
    pub body: Vec<Stmt>,
    pub name_span: Span,
    /// The file it is in, unless that is the verified one. Spans are places there.
    pub source: Option<Rc<Source>>,
    /// Byte offset just after the last contract line (or the opening brace).
    pub contract_end: u32,
    /// Byte offset of the closing brace.
    pub body_end: u32,
}

/// The numbers that TypeScript expects, going by types such as `1 | 2` or an `enum`.
/// It refuses `=== 3` for them.
#[derive(Clone, Debug, Default)]
pub struct Expects {
    pub values: Vec<(VarId, Vec<i64>)>,
    /// For the result, and whether other numbers without a fixed value do not fit.
    pub result: Option<(Vec<i64>, bool)>,
}

impl Expects {
    /// The numbers that TypeScript takes this for, if it is not just any.
    fn of(&self, e: &Expr) -> Option<Vec<i64>> {
        match &e.kind {
            Kind::Int(n) => Some(vec![*n]),
            Kind::Var(v) => self.values.iter().find(|x| x.0 == *v).map(|x| x.1.clone()),
            Kind::Needs(_, a) | Kind::Place(a, _) => self.of(a),
            Kind::Ite(_, a, b) => Some([self.of(a)?, self.of(b)?].concat()),
            _ => None,
        }
    }

    /// Whether TypeScript would say that these two are never the same.
    pub fn apart(&self, a: &Expr, b: &Expr) -> bool {
        let plain = |e: &Expr| matches!(e.kind, Kind::Int(_));
        match (self.of(a), self.of(b)) {
            (Some(x), Some(y)) => !(plain(a) && plain(b)) && !x.iter().any(|n| y.contains(n)),
            _ => false,
        }
    }

    /// Whether it would refuse to return this.
    fn wrong(&self, e: &Expr) -> bool {
        let Some((numbers, sure)) = &self.result else { return false };
        match &e.kind {
            Kind::Int(n) => !numbers.contains(n),
            Kind::Ite(_, a, b) => self.wrong(a) || self.wrong(b),
            Kind::Arith(..) | Kind::Div(..) | Kind::Real(..) | Kind::Bits(..) | Kind::Neg(_) | Kind::Abs(_) | Kind::Min(_) | Kind::Max(_) => *sure,
            // A plain `int` fits an `enum`, but not `1 | 2`.
            Kind::Var(_) => match self.of(e) {
                Some(given) => given.iter().any(|n| !numbers.contains(n)),
                None => *sure,
            },
            _ => false,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    /// The functions of the file itself, and after them those of files that it
    /// imports from.
    pub funcs: Vec<Func>,
    /// How many of [`Self::funcs`] are in the file itself.
    pub own: usize,
    /// Every text that the program can compare with. Values are places in here;
    /// all others are strings that it does not mention.
    pub texts: Vec<Rc<str>>,
    /// Functions without a contract; reported so that nobody assumes otherwise.
    pub skipped: Vec<String>,
    /// Import paths of the runtime library.
    pub runtime: Vec<(String, Span)>,
    /// Whether `throws` is imported or used, which older runtimes do not have.
    pub throws: bool,
    /// Where types from other files are looked up.
    pub files: crate::types::Files,
    /// Names imported from the library, and where that import starts.
    pub import: Option<(Vec<String>, u32)>,
    /// Whether another program that this one is compared with has [`Self::measures`].
    pub measured: bool,
}

/// Everything that can go wrong at a program point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fail {
    DivByZero,
    /// There may be no item at this place of a list.
    Place,
    /// The list may be shorter than the part of it that is asked about. JavaScript takes
    /// what there is.
    Upto,
    /// The value may be `undefined` or `null`.
    Missing,
    Overflow,
    /// `repeat` throws for a number below 0.
    Repeat,
    /// The dividend is so large that JavaScript may round to the wrong side.
    Round,
    /// The n-th `requires` of the callee does not hold.
    CallRequires(usize, usize),
    /// The n-th `throws` of the callee may hold.
    CallThrows(usize, usize),
    /// It returns although the n-th `throws` says that it does not.
    NotThrown(usize),
    /// The n-th `ensures` does not hold for the returned value.
    Ensures(usize),
    Assert,
    Throw,
    MissingReturn,
    /// Another version of the function does something else, see [`crate::same`].
    Same,
    /// An invariant is false when the loop is reached.
    InvariantInit,
    /// An iteration makes an invariant false.
    InvariantStep,
    DecreasesNegative,
    /// An iteration does not make `decreases` smaller.
    DecreasesStep,
}

impl Func {
    /// Whether it rounds something that JavaScript computes with fractions.
    pub fn has_real(&self) -> bool {
        let mut found = false;
        let mut look = |e: &Expr| found |= matches!(e.kind, Kind::Real(..));
        walk_stmts(&self.body, &mut look);
        self.requires.iter().chain(self.ensures.iter().map(|e| &e.pred)).for_each(|e| e.walk(&mut look));
        found
    }
}

impl Expr {
    pub fn children(&self) -> Vec<&Expr> {
        match &self.kind {
            Kind::Int(_) | Kind::Bool(_) | Kind::Text(..) | Kind::Var(_) | Kind::At(..) | Kind::Glue(_) => vec![],
            Kind::Every(_, n, _, p) | Kind::Count(_, n, _, p) | Kind::First(_, n, _, p) => vec![n, p],
            Kind::Sum(s) => match &s.step {
                Some(step) => vec![&s.upto, &step.start, &step.value],
                None => vec![&s.upto, &s.term],
            },
            Kind::Neg(a) | Kind::Not(a) | Kind::Abs(a) | Kind::Length(a) | Kind::Digits(a) | Kind::Changed(_, a) | Kind::Swap(_, a, ..) | Kind::Item(_, _, a) | Kind::Upto(_, a) | Kind::Place(a, _) => vec![a],
            Kind::Arith(_, a, b)
            | Kind::Bits(_, a, b)
            | Kind::Concat(a, b)
            | Kind::Within(_, a, b)
            | Kind::IndexOf(a, b)
            | Kind::Repeat(a, b)
            | Kind::Letter(_, a, b)
            | Kind::Pad(_, a, b, _)
            | Kind::Div(_, a, b)
            | Kind::Cmp(_, a, b)
            | Kind::And(a, b)
            | Kind::Or(a, b)
            | Kind::Needs(a, b) => vec![a, b],
            Kind::Slice(a, from, to) => [a, from].into_iter().chain(to).map(|e| &**e).collect(),
            Kind::Ite(c, a, b) => vec![c, a, b],
            Kind::Pick(key, rows, last) => {
                let rows = rows.iter().flat_map(|(k, v)| [k, v]);
                [&**key].into_iter().chain(rows).chain([&**last]).collect()
            }
            Kind::Min(v) | Kind::Max(v) | Kind::IsInt(v) | Kind::Real(_, _, v) | Kind::Call(_, v, _) => v.iter().collect(),
        }
    }

    pub fn children_mut(&mut self) -> Vec<&mut Expr> {
        match &mut self.kind {
            Kind::Int(_) | Kind::Bool(_) | Kind::Text(..) | Kind::Var(_) | Kind::At(..) | Kind::Glue(_) => vec![],
            Kind::Every(_, n, _, p) | Kind::Count(_, n, _, p) | Kind::First(_, n, _, p) => vec![n, p],
            Kind::Sum(s) => {
                let s = &mut **s;
                let mut all = vec![&mut s.upto, &mut s.term];
                if let Some(step) = &mut s.step {
                    all.extend([&mut step.start, &mut step.value]);
                }
                all
            }
            Kind::Neg(a) | Kind::Not(a) | Kind::Abs(a) | Kind::Length(a) | Kind::Digits(a) | Kind::Changed(_, a) | Kind::Swap(_, a, ..) | Kind::Item(_, _, a) | Kind::Upto(_, a) | Kind::Place(a, _) => vec![a],
            Kind::Arith(_, a, b)
            | Kind::Bits(_, a, b)
            | Kind::Concat(a, b)
            | Kind::Within(_, a, b)
            | Kind::IndexOf(a, b)
            | Kind::Repeat(a, b)
            | Kind::Letter(_, a, b)
            | Kind::Pad(_, a, b, _)
            | Kind::Div(_, a, b)
            | Kind::Cmp(_, a, b)
            | Kind::And(a, b)
            | Kind::Or(a, b)
            | Kind::Needs(a, b) => vec![a, b],
            Kind::Slice(a, from, to) => [a, from].into_iter().chain(to).map(|e| &mut **e).collect(),
            Kind::Ite(c, a, b) => vec![c, a, b],
            Kind::Pick(key, rows, last) => {
                let rows = rows.iter_mut().flat_map(|(k, v)| [k, v]);
                [&mut **key].into_iter().chain(rows).chain([&mut **last]).collect()
            }
            Kind::Min(v) | Kind::Max(v) | Kind::IsInt(v) | Kind::Real(_, _, v) | Kind::Call(_, v, _) => v.iter_mut().collect(),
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
            Stmt::Set(_, e) | Stmt::Call(_, e) => e.walk(f),
            Stmt::Map(m) => m.exprs().for_each(|e| e.walk(f)),
            Stmt::Join(j) => j.exprs().for_each(|e| e.walk(f)),
            Stmt::Return(all, _) => all.iter().for_each(|e| e.walk(f)),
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
                walk_stmts(&w.update, f);
            }
            Stmt::Throw(_) | Stmt::Assert(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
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
            Stmt::Call(all, _) => {
                for v in all {
                    if !out.contains(v) {
                        out.push(*v);
                    }
                }
            }
            Stmt::Map(m) => out.extend(&m.new),
            Stmt::Join(j) => out.extend(&j.new),
            Stmt::If(_, t, e, _) => {
                assigned(t, out);
                assigned(e.as_deref().unwrap_or_default(), out);
            }
            Stmt::Block(b) => assigned(b, out),
            Stmt::While(w) => {
                assigned(&w.body, out);
                assigned(&w.update, out);
            }
            Stmt::Return(..) | Stmt::Throw(_) | Stmt::Assert(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

/// Calls `f` on every expression, proof annotations included.
pub(crate) fn each_expr<'a>(stmts: &'a [Stmt], f: &mut dyn FnMut(&'a Expr)) {
    for s in stmts {
        match s {
            Stmt::Set(_, e) | Stmt::Call(_, e) | Stmt::Assert(e) => f(e),
            Stmt::Map(m) => m.exprs().for_each(&mut *f),
            Stmt::Join(j) => j.exprs().for_each(&mut *f),
            Stmt::Return(all, _) => all.iter().for_each(&mut *f),
            Stmt::If(c, t, e, _) => {
                f(c);
                each_expr(t, f);
                each_expr(e.as_deref().unwrap_or_default(), f);
            }
            Stmt::Block(b) => each_expr(b, f),
            Stmt::While(w) => {
                f(&w.cond);
                w.invariants.iter().for_each(&mut *f);
                f(&w.decreases);
                each_expr(&w.body, f);
                each_expr(&w.update, f);
            }
            Stmt::Throw(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

/// Visits every list that is made from another one.
fn mapped(stmts: &[Stmt], f: &mut dyn FnMut(&Mapped)) {
    for s in stmts {
        match s {
            Stmt::Map(m) => f(m),
            Stmt::If(_, a, b, _) => {
                mapped(a, f);
                mapped(b.as_deref().unwrap_or_default(), f);
            }
            Stmt::Block(b) => mapped(b, f),
            Stmt::While(w) => mapped(&w.body, f),
            _ => {}
        }
    }
}

/// Numbers of texts from here on, divided by [`MAX_TEXT`], are for those that the
/// interpreter makes.
pub const MADE_TEXTS: u128 = 1 << 90;

/// As JavaScript counts it.
pub fn length_of(text: &str) -> i64 {
    text.encode_utf16().count() as i64
}

fn letters(text: &str) -> Option<u128> {
    text.bytes().try_fold(0u128, |n, b| n.checked_mul(26)?.checked_add(b.is_ascii_lowercase().then(|| b - b'a')?.into()))
}

impl Program {
    /// A text that is not in [`Program::texts`] is known by a number that says how
    /// long it is, and there is no end of numbers for each length.
    pub fn text_length(&self, text: i128) -> i64 {
        match usize::try_from(text).ok().and_then(|i| self.texts.get(i)) {
            Some(s) => length_of(s),
            None => (text - MAX_TEXTS as i128).rem_euclid(MAX_TEXT as i128) as i64 + 1,
        }
    }

    /// One that the program does not mention, with that length. Different numbers
    /// give different texts; `None` if it is long or there are no more of them.
    pub fn other_text(&self, text: i128) -> Option<String> {
        let length = self.text_length(text);
        let mut which = u128::try_from((text - MAX_TEXTS as i128).div_euclid(MAX_TEXT as i128)).ok()?;
        if length > 60 || which >= MADE_TEXTS {
            return None;
        }
        let mut known = self.known_letters(length as usize);
        known.sort_unstable();
        for k in known {
            which += (k <= which) as u128;
        }
        let mut out = vec![b'a'; length as usize];
        for c in out.iter_mut().rev() {
            *c += (which % 26) as u8;
            which /= 26;
        }
        (which == 0).then(|| String::from_utf8(out).expect("only letters"))
    }

    /// Texts of small letters as numbers with 26 digits.
    fn known_letters(&self, length: usize) -> Vec<u128> {
        self.texts.iter().filter(|t| t.len() == length).filter_map(|t| letters(t)).collect()
    }

    /// The number for a text that [`Self::other_text`] gives this text for.
    pub fn number_of_other(&self, text: &str) -> Option<i128> {
        let n = letters(text).filter(|_| (1..=60).contains(&text.len()))?;
        let known = self.known_letters(text.len());
        let which = n - known.iter().filter(|k| **k < n).count() as u128;
        (!known.contains(&n) && which < MADE_TEXTS).then(|| MAX_TEXTS as i128 + text.len() as i128 - 1 + which as i128 * MAX_TEXT as i128)
    }

    /// Whether the length of a text is asked for anywhere, or texts are made.
    pub fn measures(&self) -> bool {
        let mut found = self.measured || !self.splits().is_empty();
        self.each(&mut |e| found |= matches!(e.kind, Kind::Length(_) | Kind::Concat(..) | Kind::Digits(_) | Kind::Within(..) | Kind::Changed(..) | Kind::IndexOf(..) | Kind::Repeat(..) | Kind::Swap(..) | Kind::Glue(_) | Kind::Letter(..) | Kind::Slice(..) | Kind::Pad(..)));
        found
    }

    /// Whether it is asked what is in a text.
    pub fn looks_into_texts(&self) -> bool {
        let mut found = !self.splits().is_empty();
        self.each(&mut |e| found |= matches!(e.kind, Kind::Within(..) | Kind::IndexOf(..) | Kind::Repeat(..) | Kind::Swap(..) | Kind::Glue(_) | Kind::Letter(..) | Kind::Slice(..) | Kind::Pad(..)));
        found
    }

    pub fn changes_texts(&self) -> bool {
        let mut found = false;
        self.each(&mut |e| found |= matches!(e.kind, Kind::Changed(..)));
        found
    }

    /// Lengths of texts around the places where some are cut, or nothing if none is.
    pub fn cut_lengths(&self) -> Vec<i64> {
        let mut found = vec![];
        self.each(&mut |e| {
            if let Kind::Slice(_, from, to) = &e.kind {
                let near = |e: &Expr| match place_in_source(e) {
                    Some(n) if n.abs() <= 50 => n.abs(),
                    _ => 2,
                };
                let (a, b) = (near(from), to.as_ref().map_or(2, |e| near(e)));
                for n in [a, b, a + b].into_iter().flat_map(|n| n - 1..=n + 1).filter(|n| (1..=60).contains(n)) {
                    if !found.contains(&n) {
                        found.push(n);
                    }
                }
            }
        });
        found
    }

    /// The texts that are looked for in others.
    pub fn parts_asked_for(&self) -> Vec<Rc<str>> {
        let mut found: Vec<Rc<str>> = self.splits();
        self.each(&mut |e| {
            if let Kind::Swap(_, _, (_, t), _) = &e.kind
                && !found.contains(t)
            {
                found.push(t.clone());
            }
            if let Kind::Within(_, _, part) | Kind::IndexOf(_, part) = &e.kind
                && let Kind::Text(_, t) = &part.kind
                && !t.is_empty()
                && !found.contains(t)
            {
                found.push(t.clone());
            }
        });
        found
    }

    /// Every text that is taken apart, with what is between its parts.
    fn splits(&self) -> Vec<Rc<str>> {
        fn go(stmts: &[Stmt], out: &mut Vec<Rc<str>>) {
            for s in stmts {
                match s {
                    Stmt::Join(j) => out.extend(j.pieces.iter().filter_map(|p| match p {
                        Piece::Split(_, (_, t)) => Some(t.clone()),
                        _ => None,
                    })),
                    Stmt::If(_, a, b, _) => {
                        go(a, out);
                        go(b.as_deref().unwrap_or_default(), out);
                    }
                    Stmt::Block(b) => go(b, out),
                    Stmt::While(w) => {
                        go(&w.body, out);
                        go(&w.update, out);
                    }
                    _ => {}
                }
            }
        }
        let mut out = vec![];
        self.funcs.iter().for_each(|f| go(&f.body, &mut out));
        out
    }

    /// Every expression, with those in it.
    fn each(&self, look: &mut dyn FnMut(&Expr)) {
        for f in &self.funcs {
            f.requires.iter().chain(&f.throws).for_each(|e| e.walk(&mut *look));
            f.ensures.iter().for_each(|e| e.pred.walk(&mut *look));
            each_expr(&f.body, &mut |e| e.walk(&mut *look));
        }
    }

    /// The texts that are more than a part of another one, so that what was put
    /// together could be one of them.
    pub fn whole_texts(&self) -> Vec<usize> {
        let (mut all, mut parts) = (vec![0usize; self.texts.len()], vec![0usize; self.texts.len()]);
        // What stands in for a missing value is text 0, also if there are no texts.
        let count = |of: &mut Vec<usize>, i: usize| if let Some(n) = of.get_mut(i) { *n += 1 };
        self.each(&mut |e| match &e.kind {
            Kind::Text(i, _) => count(&mut all, *i),
            Kind::Concat(a, b) => {
                for e in [a, b] {
                    if let Kind::Text(i, _) = e.kind {
                        count(&mut parts, i);
                    }
                }
            }
            Kind::Within(_, _, part) | Kind::IndexOf(_, part) => {
                if let Kind::Text(i, _) = part.kind {
                    count(&mut parts, i);
                }
            }
            _ => {}
        });
        let typed = |i: usize| self.funcs.iter().flat_map(|f| f.vars.iter().map(|v| v.ty).chain(f.results.iter().map(|r| r.1))).any(|ty| match ty {
            Ty::Text(set) | Ty::Column(Item::Text(set)) => set != u128::MAX && set >> i & 1 == 1,
            _ => false,
        });
        (0..self.texts.len()).filter(|&i| all[i] > parts[i] || typed(i)).collect()
    }

    /// The parameters that matter for a function: all plain ones, and the
    /// fields it reads, also when a function it calls does that.
    pub fn relevant_params(&self, index: usize) -> Vec<bool> {
        self.relevance(index, &mut HashMap::new())
    }

    /// `known` keeps functions that are called a lot from being looked at again.
    fn relevance(&self, index: usize, known: &mut HashMap<usize, Vec<bool>>) -> Vec<bool> {
        let f = &self.funcs[index];
        let mut read = vec![false; f.vars.len()];
        let mut note = |e: &Expr| self.reads(e, &mut read, known);
        f.requires.iter().chain(&f.throws).for_each(&mut note);
        f.ensures.iter().for_each(|e| note(&e.pred));
        each_expr(&f.body, &mut note);
        // How long the new list is depends on the old one, whatever is in there.
        mapped(&f.body, &mut |m| read[m.list] = true);
        // One of them alone would not say what the value is.
        for m in &f.maybes {
            read[m.there] |= m.values.iter().any(|&v| read[v] || !f.vars[v].is_field());
            if !m.object && m.kinds.is_none() {
                m.values.iter().for_each(|&v| read[v] |= read[m.there]);
            }
        }
        // An item of a tuple cannot be left out.
        let tuple = |v: VarId| {
            let name = &f.vars[v].name;
            let steps = name.match_indices('.').filter(|(i, _)| name[i + 1..].starts_with(|c: char| c.is_ascii_digit()));
            steps.map(|(i, _)| &name[..i]).collect::<Vec<_>>()
        };
        let needed: Vec<&str> = f.params.iter().filter(|&&p| read[p]).flat_map(|&p| tuple(p)).collect();
        f.params.iter().map(|&p| read[p] || !f.vars[p].is_field() || tuple(p).iter().any(|t| needed.contains(t))).collect()
    }

    fn reads(&self, e: &Expr, read: &mut [bool], known: &mut HashMap<usize, Vec<bool>>) {
        match &e.kind {
            Kind::Var(v) | Kind::At(v, _) => read[*v] = true,
            Kind::Call(i, args, _) => {
                if !known.contains_key(i) {
                    let relevant = self.relevance(*i, known);
                    known.insert(*i, relevant);
                }
                for (n, a) in args.iter().enumerate() {
                    if known[i][n] {
                        self.reads(a, read, known);
                    }
                }
            }
            _ => {
                match &e.kind {
                    Kind::Item(list, column, _) => (read[*list], read[*column]) = (true, true),
                    Kind::Upto(list, _) => read[*list] = true,
                    Kind::Glue(g) => (read[g.list], read[g.column]) = (true, true),
                    _ => {}
                }
                e.children().into_iter().for_each(|c| self.reads(c, read, known));
            }
        }
    }

    /// How the whole numbers among the relevant parameters are written.
    pub fn int_params(&self, index: usize) -> Vec<String> {
        let f = &self.funcs[index];
        let relevant = self.relevant_params(index);
        f.params
            .iter()
            .zip(relevant)
            .filter(|&(&p, relevant)| relevant && f.vars[p].ty == Ty::Int && f.maybe(p).is_none())
            .map(|(&p, _)| in_source(&f.vars[p].name))
            .collect()
    }
}

/// The name of a variable as the source says it: `pair.0` is `pair[0]` there.
pub fn in_source(name: &str) -> String {
    let mut parts = name.split('.');
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let digits = part.chars().take_while(char::is_ascii_digit).count();
        match digits {
            0 => out.extend([".", part]),
            n => out.extend(["[", &part[..n], "]", &part[n..]]),
        }
    }
    out
}

impl Var {
    pub fn is_field(&self) -> bool {
        self.name.contains(['.', ' '])
    }
}

impl Func {
    /// How many parts TypeScript would refuse, as far as that is known. Text that is
    /// written into the source must not add any.
    pub fn misfits(&self) -> usize {
        let mut n = 0;
        let mut look = |e: &Expr| {
            e.walk(&mut |e| {
                if let Kind::Cmp(Cmp::Eq | Cmp::Ne, a, b) = &e.kind {
                    n += self.expects.apart(a, b) as usize;
                }
            })
        };
        self.requires.iter().chain(&self.throws).for_each(&mut look);
        each_expr(&self.body, &mut look);
        fn returned(all: &[Stmt], f: &mut dyn FnMut(&Expr)) {
            for s in all {
                match s {
                    Stmt::Return(v, _) if v.len() == 1 => f(&v[0]),
                    Stmt::If(_, a, b, _) => {
                        returned(a, f);
                        returned(b.as_deref().unwrap_or_default(), f);
                    }
                    Stmt::Block(b) => returned(b, f),
                    Stmt::While(w) => returned(&w.body, f),
                    _ => {}
                }
            }
        }
        returned(&self.body, &mut |e| n += self.expects.wrong(e) as usize);
        for e in &self.ensures {
            let mut with = self.expects.clone();
            if let ([v], Some((numbers, _))) = (e.result.as_slice(), &self.expects.result) {
                with.values.push((*v, numbers.clone()));
            }
            e.pred.walk(&mut |e| {
                if let Kind::Cmp(Cmp::Eq | Cmp::Ne, a, b) = &e.kind {
                    n += with.apart(a, b) as usize;
                }
            });
        }
        n
    }

    /// The innermost thing that this belongs to and that may be missing.
    pub fn maybe(&self, value: VarId) -> Option<&Maybe> {
        self.maybes.iter().find(|m| m.values.contains(&value))
    }

    /// The type of the result, unless it is an object.
    pub fn plain_result(&self) -> Option<Ty> {
        match self.results.as_slice() {
            [(name, ty)] if name.is_empty() => Some(*ty),
            _ => None,
        }
    }

    pub fn callees(&self) -> Vec<usize> {
        let mut out = vec![];
        walk_stmts(&self.body, &mut |e| {
            if let Kind::Call(i, ..) = e.kind
                && !out.contains(&i)
            {
                out.push(i);
            }
        });
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn other_texts_are_different() {
        let texts = ["", "a", "c", "ab", "euro"].map(Rc::from).to_vec();
        let p = Program { texts, ..Default::default() };
        let mut seen = std::collections::HashSet::new();
        for length in 1..4 {
            for which in 0..700 {
                let v = MAX_TEXTS as i128 + length - 1 + which * MAX_TEXT as i128;
                assert_eq!(p.text_length(v), length as i64);
                let Some(s) = p.other_text(v) else {
                    assert!(which >= if length == 1 { 24 } else { 675 }, "{length} {which}");
                    continue;
                };
                assert_eq!(length_of(&s), length as i64);
                assert_eq!(p.number_of_other(&s), Some(v));
                assert!(p.texts.iter().all(|t| **t != *s) && seen.insert(s));
            }
        }
    }
}
