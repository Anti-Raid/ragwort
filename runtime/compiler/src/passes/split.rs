//! Optional pass (`L2 -> L2`, in place, before `cp0`): splits local multi-clause (`case-lambda`) procedures into
//! single-clause procedures when every reference is a direct call with a matching arity.
//!
//! Each reachable clause gets its own fresh variable, call sites are retargeted to their matching
//! clause, and uncalled clauses are dropped. Subsequent passes (`cp0`, `contify`) can then inline
//! or contify each clause into a loop:
//!
//! ```scheme
//! (letrec ([len (case-lambda
//!                 [(items) (len items 0)]
//!                 [(items count) (if (null? items) count (len (cdr items) (+ count 1)))])])
//!   (len list))
//! ```
//!
//! Procedures that are mutated, escape as values, or receive an unmatched arity remain intact.

use crate::passes::Var;
use crate::passes::hash::HashMap;
use crate::passes::ir::l2::{Bind, Fun, Function, Id, L2, Node};
use crate::passes::ir::{Origins, Supply};
use crate::passes::letrec::MAX_FIX_GROUP;

/// Local multi-clause procedure and its gathered reference/call statistics.
struct Candidate<'id> {
    fun: Fun<'id>,
    refs: usize,
    calls: usize,
    /// Disqualifies splitting when mutated or called with an unmatched arity.
    whole: bool,
    /// Per-clause flag indicating whether at least one call targets that clause.
    used: Vec<bool>,
    /// Fresh `(var, single_clause_fun)` bindings generated for each used clause.
    parts: Vec<(Var, Fun<'id>)>,
}

/// The split candidates of a tree, with the index of each one's variable.
#[derive(Default)]
struct Candidates<'id> {
    list: Vec<Candidate<'id>>,
    index_of: HashMap<Var, usize>,
    /// The `Fix` groups that hold candidates: the number of members and the indexes of the candidates.
    groups: Vec<(usize, Vec<usize>)>,
}

/// Recorded direct call to a [`Candidate`].
struct Call<'id> {
    callee: Id<'id>,
    candidate: usize,
    clause: usize,
}

impl<'id, 'gc> L2<'id, 'gc> {
    /// Splits eligible multi-clause local procedures in `root` in place (see module docs).
    pub(crate) fn split(&mut self, root: Id<'id>, supply: &mut Supply, names: &mut Origins<'gc>) {
        // Fast path: skip the walk when no function has multiple clauses.
        if self.functions().iter().all(|function| self[function.clauses].len() < 2) {
            return;
        }
        let mut candidates = Candidates::default();
        let mut lets = Vec::new();
        for id in self.deep(root) {
            let Node::Let(binds, _) = self[id] else { continue };
            let before = candidates.list.len();
            for &bind in &self[binds] {
                match bind {
                    Bind::Val(var, init) => {
                        if let Node::Lambda(fun) = self[init] {
                            candidates.consider(self, var, fun);
                        }
                    }
                    Bind::Fix(group) => {
                        let first = candidates.list.len();
                        for &(var, fun) in &self[group] {
                            candidates.consider(self, var, fun);
                        }
                        if candidates.list.len() > first {
                            candidates.groups.push((self[group].len(), (first..candidates.list.len()).collect()));
                        }
                    }
                }
            }
            if candidates.list.len() > before {
                lets.push(id);
            }
        }
        if candidates.list.is_empty() {
            return;
        }
        let mut calls = Vec::new();
        for id in self.deep(root) {
            match self[id] {
                Node::Ref(var) => {
                    if let Some(&index) = candidates.index_of.get(&var) {
                        candidates.list[index].refs += 1;
                    }
                }
                Node::Set(var, _) => {
                    if let Some(&index) = candidates.index_of.get(&var) {
                        candidates.list[index].whole = true;
                    }
                }
                Node::App(callee, args) => {
                    let Node::Ref(var) = self[callee] else { continue };
                    let Some(&index) = candidates.index_of.get(&var) else { continue };
                    let candidate = &mut candidates.list[index];
                    match self.clause_taking(candidate.fun, self[args].len()) {
                        Some(clause) => {
                            candidate.calls += 1;
                            candidate.used[clause] = true;
                            calls.push(Call { callee, candidate: index, clause });
                        }
                        None => candidate.whole = true,
                    }
                }
                _ => {}
            }
        }
        let mut split_any = false;
        for candidate in &mut candidates.list {
            if candidate.whole || candidate.calls == 0 || candidate.calls != candidate.refs {
                continue;
            }
            split_any = true;
            let lambda = self[candidate.fun].id;
            let clauses = self[candidate.fun].clauses;
            for (index, &used) in candidate.used.iter().enumerate() {
                if !used {
                    continue;
                }
                let clause = self[clauses][index];
                let id = supply.fresh_lambda();
                names.copy(lambda, id);
                let clauses = self.list([clause]);
                let fun = self.function(Function { id, clauses, join: false });
                candidate.parts.push((supply.fresh_var(), fun));
            }
        }
        if !split_any {
            return;
        }
        candidates.fit_groups();
        for call in calls {
            let candidate = &candidates.list[call.candidate];
            if candidate.parts.is_empty() {
                continue;
            }
            let part = candidate.used[..call.clause].iter().filter(|&&used| used).count();
            self.set(call.callee, Node::Ref(candidate.parts[part].0));
        }
        for at in lets {
            candidates.rebind(self, at);
        }
    }
}

impl<'id> Candidates<'id> {
    /// Registers `var` as a split candidate if `fun` has multiple clauses.
    fn consider(&mut self, tree: &L2<'id, '_>, var: Var, fun: Fun<'id>) {
        let count = tree[tree[fun].clauses].len();
        if count < 2 {
            return;
        }
        self.index_of.insert(var, self.list.len());
        self.list.push(Candidate { fun, refs: 0, calls: 0, whole: false, used: vec![false; count], parts: Vec::new() });
    }

    /// Keeps candidates whole until each `Fix` group has at most [`MAX_FIX_GROUP`] members, which is as many closures as the
    /// emitter can make together.
    fn fit_groups(&mut self) {
        for (members, indexes) in &self.groups {
            let mut size = *members;
            for &index in indexes {
                size += self.list[index].parts.len().saturating_sub(1);
            }
            for &index in indexes {
                if size <= MAX_FIX_GROUP {
                    break;
                }
                let parts = &mut self.list[index].parts;
                size -= parts.len().saturating_sub(1);
                parts.clear();
            }
        }
    }

    /// Replaces each split function binding in `let` node `at` with bindings for its split clauses.
    fn rebind(&self, tree: &mut L2<'id, '_>, at: Id<'id>) {
        let Node::Let(binds, body) = tree[at] else { return };
        let mut changed = false;
        let mut rebuilt = Vec::new();
        for index in 0..tree[binds].len() {
            let bind = tree[binds][index];
            match bind {
                Bind::Val(var, init) => {
                    let Some(candidate) = self.split_of(var) else {
                        rebuilt.push(bind);
                        continue;
                    };
                    changed = true;
                    let current = tree.current();
                    tree.at(tree.site(init));
                    for &(part, fun) in &candidate.parts {
                        let lambda = tree.add(Node::Lambda(fun));
                        rebuilt.push(Bind::Val(part, lambda));
                    }
                    tree.at(current);
                }
                Bind::Fix(group) => {
                    let mut members = Vec::new();
                    let mut split_here = false;
                    for &(var, fun) in &tree[group] {
                        match self.split_of(var) {
                            Some(candidate) => {
                                split_here = true;
                                members.extend_from_slice(&candidate.parts);
                            }
                            None => members.push((var, fun)),
                        }
                    }
                    if split_here {
                        changed = true;
                        rebuilt.push(Bind::Fix(tree.list(members)));
                    } else {
                        rebuilt.push(bind);
                    }
                }
            }
        }
        if changed {
            let binds = tree.list(rebuilt);
            tree.set(at, Node::Let(binds, body));
        }
    }

    /// Returns the candidate of `var` if it was split.
    fn split_of(&self, var: Var) -> Option<&Candidate<'id>> {
        let candidate = &self.list[*self.index_of.get(&var)?];
        if candidate.parts.is_empty() {
            return None;
        }
        Some(candidate)
    }
}
