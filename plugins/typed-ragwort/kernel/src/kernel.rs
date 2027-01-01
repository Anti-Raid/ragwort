//! The state of a check.

use std::collections::HashSet;

use crate::evaluate::Depth;
use crate::hash::HashMap;
use crate::module::Module;
use crate::poly::{Poly, SumOf};
use crate::refusal::{Limits, Refusal};
use crate::rule::Rule;
use crate::store::{Context, Store};
use crate::term::TermId;

/// A question about two terms that the kernel remembers the answer to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Question {
    /// Are the terms the same after evaluation?
    Quick { context: Context, left: TermId, right: TermId },
    /// Are the terms equal at the type `ty`?
    Same { context: Context, left: TermId, right: TermId, ty: TermId },
    /// Are the types equal?
    Types { context: Context, left: TermId, right: TermId },
    /// Do the programs do the same, step by step? `ty` is the type of their results, if it is known.
    Programs { context: Context, left: TermId, right: TermId, ty: Option<TermId> },
}

/// Checks terms against the rules of `Ok` in `TypedEquality.lean`.
///
/// The methods are in several files:
/// - `check.rs`: the rules, with one method for each form of judgment.
/// - `compare.rs` and `poly.rs`: when two terms are equal.
/// - `program.rs`: the rules for terms that are never total.
/// - `widen.rs`: when a value fits a wider type, and what untyped code may see.
/// - `declare.rs`: the rules for declarations of data types.
/// - `evaluate.rs`: evaluation of total terms in types.
#[derive(Clone, Debug)]
pub struct Kernel {
    pub store: Store,
    pub(crate) module: Module,
    // The answers of earlier questions. Terms with shared parts could otherwise take exponential time.
    pub(crate) memory: HashMap<Question, bool>,
    pub(crate) sums: HashMap<SumOf, Poly>,
    pub(crate) values: HashMap<(Depth, Context, TermId), TermId>,
    used: HashSet<Rule>,
}

impl Kernel {
    pub fn new(limits: Limits) -> Self {
        Self { store: Store::new(limits), module: Module::default(), memory: HashMap::default(), sums: HashMap::default(), values: HashMap::default(), used: HashSet::new() }
    }

    /// Forgets all answers. Some of them can change when new data types are known.
    pub(crate) fn forget(&mut self) {
        self.memory.clear();
        self.sums.clear();
        self.values.clear();
    }

    /// Notes that a rule is used, and charges one step for it.
    pub(crate) fn rule(&mut self, rule: Rule) -> Result<(), Refusal> {
        self.used.insert(rule);
        self.store.step()
    }

    /// Returns the rules that were used so far. The tests use this to find rules that no test covers.
    pub fn used_rules(&self) -> &HashSet<Rule> {
        &self.used
    }
}
