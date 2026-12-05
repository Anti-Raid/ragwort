//! Pass 3a (`L2 -> L2`, in place): splits a local procedure with several clauses into one procedure per clause.
//!
//! A call runs the first clause that takes its number of arguments. So when every reference to a `let` or `letrec` variable bound to
//! a `case-lambda` is a call, the clause of each call is known. The pass then binds each clause that some call runs to a variable of
//! its own, and points each call at the variable of its clause. Clauses that no call runs are dropped.
//!
//! The later passes see ordinary procedures. cp0 can inline them, and contify turns a clause that calls itself in tail position into
//! a loop. For example, in
//!
//! ```scheme
//! (letrec ([len (case-lambda
//!                 [(items) (len items 0)]
//!                 [(items count) (if (null? items) count (len (cdr items) (+ count 1)))])])
//!   (len list))
//! ```
//!
//! the two clauses become two procedures, and the second one a loop.
//!
//! The procedure stays whole if it is assigned, used as a value, or called with a number of arguments that no clause takes. Such a
//! call fails at run time, as written.

use crate::Var;
use crate::hash::HashMap;
use crate::ir::l2::{Bind, Fun, Function, Id, L2, Node};
use crate::ir::{Origins, Supply};

/// A variable bound to a function with several clauses, and what the pass has learned about its references.
struct Candidate<'id> {
    fun: Fun<'id>,
    refs: usize,
    calls: usize,
    /// Set when the function must stay whole.
    whole: bool,
    /// Whether some call runs each clause.
    used: Vec<bool>,
    /// The variable and function of each used clause, once the function is split.
    parts: Vec<(Var, Fun<'id>)>,
}

/// A call of a candidate: its callee node, the candidate, and the clause the call runs.
struct Call<'id> {
    callee: Id<'id>,
    candidate: usize,
    clause: usize,
}

/// Splits the functions in `root` that can be split. See the module documentation.
pub(crate) fn split<'id, 'gc>(tree: &mut L2<'id, 'gc>, root: Id<'id>, supply: &mut Supply, names: &mut Origins<'gc>) {
    // Most forms have no function with several clauses. Their records say so without a walk of the tree.
    if tree.functions().iter().all(|function| tree[function.clauses].len() < 2) {
        return;
    }
    let mut candidates = Vec::new();
    let mut index_of = HashMap::default();
    let mut lets = Vec::new();
    for id in tree.deep(root) {
        let Node::Let(binds, _) = tree[id] else { continue };
        let before = candidates.len();
        for &bind in &tree[binds] {
            match bind {
                Bind::Val(var, init) => {
                    if let Node::Lambda(fun) = tree[init] {
                        consider(tree, var, fun, &mut candidates, &mut index_of);
                    }
                }
                Bind::Fix(group) => {
                    for &(var, fun) in &tree[group] {
                        consider(tree, var, fun, &mut candidates, &mut index_of);
                    }
                }
            }
        }
        if candidates.len() > before {
            lets.push(id);
        }
    }
    if candidates.is_empty() {
        return;
    }
    let mut calls = Vec::new();
    for id in tree.deep(root) {
        match tree[id] {
            Node::Ref(var) => {
                if let Some(&index) = index_of.get(&var) {
                    candidates[index].refs += 1;
                }
            }
            Node::Set(var, _) => {
                if let Some(&index) = index_of.get(&var) {
                    candidates[index].whole = true;
                }
            }
            Node::App(callee, args) => {
                let Node::Ref(var) = tree[callee] else { continue };
                let Some(&index) = index_of.get(&var) else { continue };
                let candidate = &mut candidates[index];
                match tree.clause_taking(candidate.fun, tree[args].len()) {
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
    for candidate in &mut candidates {
        if candidate.whole || candidate.calls == 0 || candidate.calls != candidate.refs {
            continue;
        }
        split_any = true;
        let lambda = tree[candidate.fun].id;
        let clauses = tree[candidate.fun].clauses;
        for (index, &used) in candidate.used.iter().enumerate() {
            if !used {
                continue;
            }
            let clause = tree[clauses][index];
            let id = supply.fresh_lambda();
            names.copy(lambda, id);
            let clauses = tree.list([clause]);
            let fun = tree.function(Function { id, clauses });
            candidate.parts.push((supply.fresh_var(), fun));
        }
    }
    if !split_any {
        return;
    }
    for call in calls {
        let candidate = &candidates[call.candidate];
        if candidate.parts.is_empty() {
            continue;
        }
        let part = candidate.used[..call.clause].iter().filter(|&&used| used).count();
        tree.set(call.callee, Node::Ref(candidate.parts[part].0));
    }
    for at in lets {
        rebind(tree, at, &candidates, &index_of);
    }
}

/// Makes `var` a candidate if `fun` has several clauses.
fn consider<'id>(tree: &L2<'id, '_>, var: Var, fun: Fun<'id>, candidates: &mut Vec<Candidate<'id>>, index_of: &mut HashMap<Var, usize>) {
    let count = tree[tree[fun].clauses].len();
    if count < 2 {
        return;
    }
    index_of.insert(var, candidates.len());
    candidates.push(Candidate { fun, refs: 0, calls: 0, whole: false, used: vec![false; count], parts: Vec::new() });
}

/// Replaces each binding of a split function in the `let` at `at` with bindings of its parts.
fn rebind<'id>(tree: &mut L2<'id, '_>, at: Id<'id>, candidates: &[Candidate<'id>], index_of: &HashMap<Var, usize>) {
    let Node::Let(binds, body) = tree[at] else { return };
    let mut changed = false;
    let mut rebuilt = Vec::new();
    for index in 0..tree[binds].len() {
        let bind = tree[binds][index];
        match bind {
            Bind::Val(var, init) => {
                let Some(candidate) = split_of(var, candidates, index_of) else {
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
                    match split_of(var, candidates, index_of) {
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
fn split_of<'c, 'id>(var: Var, candidates: &'c [Candidate<'id>], index_of: &HashMap<Var, usize>) -> Option<&'c Candidate<'id>> {
    let candidate = &candidates[*index_of.get(&var)?];
    if candidate.parts.is_empty() {
        return None;
    }
    Some(candidate)
}
