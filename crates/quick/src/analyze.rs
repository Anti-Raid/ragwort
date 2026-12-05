//! What the emitter must know about a form before it writes any code. One walk finds the boxed variables and lists the binding
//! forms and lambdas. A few walks find the joins, and one more finds the free variables of each closure.
//!
//! - A variable that a `Set` assigns lives in a box. So does every variable of a `letrec` that is not a group of lambdas.
//! - A *join* is a lambda bound by a `let` or a `letrec` whose calls all go where the binding form goes. Its body is code of the
//!   function around it, and a call of it is a jump. Loops and the rest of a block after a `break` arrive as joins.
//! - Every other lambda is a closure. Its free variables are its captures, in the order of their first use.
//! - A variable that nothing reads or assigns is *unused*. A `let` evaluates its value for effect, so the value's count is not
//!   checked: `(begin (values) 1)` is fine.

use ragwort_front::CompileError;
use ragwort_front::Var;
use ragwort_front::hash::{HashMap, HashSet};
use ragwort_front::ir::l0::{Fun, Id, L0, Node, Span};

/// What [`analyze`] finds.
pub(crate) struct Analysis<'id> {
    pub(crate) boxed: HashSet<Var>,
    /// The variables that some `Ref` or `Set` names.
    pub(crate) used: HashSet<Var>,
    /// The joins, each with its lambda.
    pub(crate) joins: HashMap<Var, Fun<'id>>,
    /// The free variables of each closure, by the index of its function.
    pub(crate) free: HashMap<u32, Vec<Var>>,
}

/// Analyzes the form at `root`.
pub(crate) fn analyze<'id>(tree: &L0<'id, '_>, root: Id<'id>) -> Result<Analysis<'id>, CompileError> {
    let mut boxed = HashSet::default();
    let mut used = HashSet::default();
    // The bindings of each `let` and `letrec`, and every lambda, in the order of the walk.
    let (mut lets, mut letrecs, mut lambdas) = (Vec::new(), Vec::new(), Vec::new());
    for id in tree.deep(root) {
        match tree[id] {
            Node::Set(var, _) => {
                boxed.insert(var);
                used.insert(var);
            }
            Node::Ref(var) => {
                used.insert(var);
            }
            Node::Let(binds, _) => lets.push(binds),
            Node::Letrec(binds, _) => letrecs.push(binds),
            Node::Lambda(fun) => lambdas.push(fun),
            Node::OptionalLambda(..) | Node::KeywordApp(..) => return Err(CompileError::Unexpanded),
            _ => {}
        }
    }
    // The variables of a `letrec` are all boxed when one of them is. See `is_group`.
    let mut groups = Vec::new();
    for binds in letrecs {
        if is_group(tree, binds, &boxed) {
            groups.push(binds);
        } else {
            boxed.extend(tree[binds].iter().map(|&(var, _)| var));
        }
    }
    let mut joins = candidates(tree, lets.into_iter().chain(groups), &boxed);
    while !joins.is_empty() && demote(tree, root, &mut joins) {}
    let free = free_variables(tree, &lambdas, &joins);
    Ok(Analysis { boxed, used, joins, free })
}

/// Whether the `letrec` with `binds` is a group of closures: every value is a lambda and no variable is assigned. Any other `letrec`
/// binds its variables to `#<void>` and assigns them in order.
pub(crate) fn is_group<'id>(tree: &L0<'id, '_>, binds: Span<'id, (Var, Id<'id>)>, assigned: &HashSet<Var>) -> bool {
    tree[binds].iter().all(|&(var, init)| matches!(tree[init], Node::Lambda(_)) && !assigned.contains(&var))
}

/// Returns the lambdas that could be joins: those bound by a `let` or a group `letrec`, with only required parameters, to a
/// variable that is not boxed. `forms` are the bindings of those forms.
fn candidates<'id>(tree: &L0<'id, '_>, forms: impl Iterator<Item = Span<'id, (Var, Id<'id>)>>, boxed: &HashSet<Var>) -> HashMap<Var, Fun<'id>> {
    let mut joins = HashMap::default();
    for binds in forms {
        for &(var, init) in &tree[binds] {
            if let Node::Lambda(fun) = tree[init]
                && !boxed.contains(&var)
                && let Some(function) = tree.single(fun)
                && function.optional == 0
                && function.rest.is_none()
            {
                joins.insert(var, fun);
            }
        }
    }
    joins
}

/// Walks the form once and removes from `joins` each lambda that has a use other than a call that goes where its binding form
/// goes. Returns whether it removed any. A removed lambda becomes a closure, so the calls in its body go somewhere new, and the
/// caller walks again.
///
/// Each node gets a *token* that names where its value goes. A function body gets a new token, and so does each operand. The arms of
/// an `if` or a `switch`, the body of a `let`, and a guard's handler share the token of the form. A guard's body gets a new token
/// whose parent is the guard's. An `Outside` that leaves `n` guards gives its call the token `n` parents up.
fn demote<'id>(tree: &L0<'id, '_>, root: Id<'id>, joins: &mut HashMap<Var, Fun<'id>>) -> bool {
    struct Tokens {
        parents: Vec<u32>,
    }
    impl Tokens {
        fn fresh(&mut self, parent: u32) -> u32 {
            self.parents.push(parent);
            (self.parents.len() - 1) as u32
        }
    }
    // Token 0 stands for "no parent".
    let mut tokens = Tokens { parents: vec![0] };
    let mut bound: HashMap<Var, u32> = HashMap::default();
    let mut demoted = Vec::new();
    let first = tokens.fresh(0);
    let mut todo = vec![(root, first)];
    while let Some((id, token)) = todo.pop() {
        match tree[id] {
            Node::Quote(_) => {}
            Node::Ref(var) => {
                if joins.contains_key(&var) {
                    demoted.push(var);
                }
            }
            Node::If(test, then, other) => {
                todo.extend([(other, token), (then, token)]);
                todo.push((test, tokens.fresh(0)));
            }
            Node::Switch(index, arms, other) => {
                todo.push((other, token));
                todo.extend(tree[arms].iter().rev().map(|&arm| (arm, token)));
                todo.push((index, tokens.fresh(0)));
            }
            Node::Guard(_, _, body, handler) => {
                todo.push((handler, token));
                todo.push((body, tokens.fresh(token)));
            }
            Node::Outside(guards, call) => {
                let mut outer = token;
                for _ in 0..guards {
                    outer = tokens.parents[outer as usize];
                }
                if outer == 0 {
                    outer = tokens.fresh(0);
                }
                todo.push((call, outer));
            }
            Node::Let(binds, body) | Node::Letrec(binds, body) => {
                todo.push((body, token));
                for &(var, init) in tree[binds].iter().rev() {
                    match joins.get(&var) {
                        Some(&fun) => {
                            bound.insert(var, token);
                            for clause in &tree[tree[fun].clauses] {
                                todo.push((clause.body, token));
                            }
                        }
                        None => todo.push((init, tokens.fresh(0))),
                    }
                }
            }
            Node::Set(_, value) => todo.push((value, tokens.fresh(0))),
            Node::App(callee, args) => {
                if let Node::Ref(var) = tree[callee]
                    && let Some(&fun) = joins.get(&var)
                {
                    if bound.get(&var) != Some(&token) || tree.single(fun).is_none_or(|clause| tree[clause.params].len() != tree[args].len()) {
                        demoted.push(var);
                    }
                } else {
                    todo.push((callee, tokens.fresh(0)));
                }
                for &arg in tree[args].iter().rev() {
                    todo.push((arg, tokens.fresh(0)));
                }
            }
            Node::Lambda(fun) => {
                for clause in &tree[tree[fun].clauses] {
                    todo.push((clause.body, tokens.fresh(0)));
                }
            }
            Node::Intrinsic(_, args) | Node::ApplyIntrinsic(_, args) => {
                for &arg in tree[args].iter().rev() {
                    todo.push((arg, tokens.fresh(0)));
                }
            }
            Node::OptionalLambda(..) | Node::KeywordApp(..) => {}
        }
    }
    let mut changed = false;
    for var in demoted {
        changed |= joins.remove(&var).is_some();
    }
    changed
}

/// Returns the free variables of each closure: each lambda of `lambdas` that is not a join. The variables of a join's body belong to
/// the function that holds the join. `lambdas` are in the order a walk enters them, so each one comes after the lambda that holds it.
fn free_variables<'id>(tree: &L0<'id, '_>, lambdas: &[Fun<'id>], joins: &HashMap<Var, Fun<'id>>) -> HashMap<u32, Vec<Var>> {
    let join_funs: HashSet<u32> = joins.values().map(|fun| fun.index()).collect();
    let mut free: HashMap<u32, Vec<Var>> = HashMap::default();
    for &fun in lambdas.iter().rev() {
        if join_funs.contains(&fun.index()) {
            continue;
        }
        // The clauses share the closure, so its free variables are those of every clause.
        let clauses = &tree[tree[fun].clauses];
        let mut bound: HashSet<Var> = clauses.iter().flat_map(|clause| tree[clause.params].iter().copied().chain(clause.rest)).collect();
        let mut used = Vec::new();
        let mut seen = HashSet::default();
        let mut todo: Vec<Id<'id>> = clauses.iter().map(|clause| clause.body).collect();
        while let Some(id) = todo.pop() {
            match tree[id] {
                Node::Ref(var) | Node::Set(var, _) => {
                    if seen.insert(var) {
                        used.push(var);
                    }
                }
                Node::Let(binds, _) | Node::Letrec(binds, _) => bound.extend(tree[binds].iter().map(|&(var, _)| var)),
                Node::Guard(var, ..) => {
                    bound.insert(var);
                }
                _ => {}
            }
            match tree[id] {
                Node::Lambda(inner) if join_funs.contains(&inner.index()) => {
                    for clause in &tree[tree[inner].clauses] {
                        bound.extend(tree[clause.params].iter().copied());
                        todo.push(clause.body);
                    }
                }
                Node::Lambda(inner) => {
                    for &var in free.get(&inner.index()).into_iter().flatten() {
                        if seen.insert(var) {
                            used.push(var);
                        }
                    }
                }
                _ => {
                    let start = todo.len();
                    tree.children(id, |child| todo.push(child));
                    todo[start..].reverse();
                }
            }
        }
        used.retain(|var| !bound.contains(var));
        free.insert(fun.index(), used);
    }
    free
}
