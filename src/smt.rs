//! The only module that talks to Z3, plus the proof cache.

use crate::ast::Ty;
use crate::interp;
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use z3::ast::{Bool, Int};
use z3::{FuncDecl, Params, SatResult, Solver, Sort, Tactic};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    Unsat,
    Sat,
    /// Never treated as a proof, never cached.
    Unknown,
}

/// Deterministic work limit, so that a result does not depend on machine load.
pub const FULL: u32 = 20_000_000;
/// For repair candidates. Few survive being run, so each gets a fair attempt.
pub const CANDIDATE: u32 = 6_000_000;
/// For speculative queries, where giving up early is fine.
pub const QUICK: u32 = 1_000_000;
/// Items of a list that are taken from a solution, if it has that many.
pub const ITEMS: i128 = 1000;
/// Safety net on top of the deterministic limit.
const TIMEOUT_MS: u32 = 10_000;

pub struct Smt {
    /// Hashes of queries known to be decided, prefixed by the answer.
    known: HashSet<String>,
    file: Option<PathBuf>,
    dirty: bool,
    pub hits: usize,
    pub calls: usize,
}

impl Smt {
    /// `file: None` disables the cache.
    pub fn new(file: Option<PathBuf>) -> Self {
        let known = file.as_deref().map(read).unwrap_or_default();
        Smt { known, file, dirty: false, hits: 0, calls: 0 }
    }

    /// The query text determines the answer, so its hash is the whole cache key:
    /// renames and edits to a callee's body keep it, contract changes do not.
    pub fn check(&mut self, query: &str, limit: u32) -> Answer {
        let key = key(query);
        for (tag, answer) in [("unsat", Answer::Unsat), ("sat", Answer::Sat)] {
            if self.known.contains(&format!("{tag} {key}")) {
                self.hits += 1;
                return answer;
            }
        }
        let answer = self.solve(query, limit).0;
        let tag = match answer {
            Answer::Unsat => "unsat",
            Answer::Sat => "sat",
            Answer::Unknown => return answer,
        };
        self.known.insert(format!("{tag} {key}"));
        self.dirty = true;
        answer
    }

    fn solve(&mut self, query: &str, limit: u32) -> (Answer, Solver) {
        self.calls += 1;
        // `Solver::new()` picks a method by itself. For these queries it takes many
        // times longer, and gives up on some of them in one run but not in another.
        let solver = Tactic::new("smt").solver();
        let mut p = Params::new();
        p.set_u32("rlimit", limit);
        p.set_u32("timeout", TIMEOUT_MS);
        p.set_u32("random_seed", 0);
        solver.set_params(&p).expect("Z3 rejected its parameters");
        // A malformed query must never look like a verdict.
        solver.load_smtlib2(query).unwrap_or_else(|e| panic!("bad query: {e:?}\n{query}"));
        let start = std::time::Instant::now();
        let result = solver.check();
        if std::env::var_os("PROOFONCE_TRACE").is_some() {
            eprintln!("[z3] {result:?} {:?} limit {limit}", start.elapsed());
        }
        let answer = match result {
            SatResult::Unsat => Answer::Unsat,
            SatResult::Sat => Answer::Sat,
            SatResult::Unknown => Answer::Unknown,
        };
        (answer, solver)
    }

    /// Parameter values that satisfy the query, small ones if there are any.
    pub fn model(&mut self, query: &str, params: &[(String, Ty)]) -> Option<Vec<i128>> {
        // Each try takes long for a large question.
        let all = [Some(10), Some(100), Some(1000), Some(1_000_000), None];
        for &bound in if query.len() > 100_000 { &all[3..] } else { &all[..] } {
            let mut q = query.to_string();
            if let Some(b) = bound {
                for (name, _) in params.iter().filter(|p| p.1 == Ty::Int) {
                    q += &format!("(assert (and (<= (- {b}) {name}) (<= {name} {b})))\n");
                }
            }
            let (answer, solver) = self.solve(&q, if bound.is_some() { QUICK } else { FULL });
            if answer != Answer::Sat {
                continue;
            }
            let model = solver.get_model()?;
            let value = |t: z3::ast::Dynamic| match t.as_bool() {
                Some(b) => b.as_bool().map(i128::from),
                None => t.as_int()?.as_i64().map(i128::from),
            };
            // The columns of a list come right after its length.
            let mut length = 0;
            let mut of = |(name, ty): &(String, Ty)| match ty {
                Ty::Column(item) => {
                    let sort = if item.ty() == Ty::Bool { Sort::bool() } else { Sort::int() };
                    let f = FuncDecl::new(name.as_str(), &[&Sort::int()], &sort);
                    let at = |i| value(model.eval(&f.apply(&[&Int::from_i64(i)]), true)?);
                    (0..length.clamp(1, ITEMS) as i64).map(at).collect::<Option<Vec<_>>>().map(|all| interp::column(&all))
                }
                Ty::Int | Ty::Text(_) => {
                    length = model.eval(&Int::new_const(name.as_str()), true)?.as_i64()?.into();
                    Some(length)
                }
                Ty::Bool => model
                    .eval(&Bool::new_const(name.as_str()), true)?
                    .as_bool()
                    .map(i128::from),
            };
            return params.iter().map(&mut of).collect();
        }
        None
    }

    pub fn save(&self) -> std::io::Result<()> {
        let Some(file) = self.file.as_ref().filter(|_| self.dirty) else { return Ok(()) };
        if let Some(dir) = file.parent() {
            std::fs::create_dir_all(dir)?;
        }
        // Another run may have added proofs in the meantime.
        let others = read(file);
        let mut lines: Vec<_> = self.known.union(&others).map(String::as_str).collect();
        lines.sort_unstable();
        std::fs::write(file, lines.join("\n") + "\n")
    }
}

fn read(file: &Path) -> HashSet<String> {
    std::fs::read_to_string(file)
        .map(|s| s.lines().map(str::to_string).collect())
        .unwrap_or_default()
}

fn key(query: &str) -> String {
    let mut h = Sha256::new();
    h.update(z3::full_version());
    h.update([0]);
    h.update(query);
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}
