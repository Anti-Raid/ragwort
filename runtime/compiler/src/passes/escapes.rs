//! Optional pass (`L2 -> L2`, after `cp0`): converts escape-only `call/cc` and `call/ec` calls into local control flow, so no
//! continuation is captured:
//!
//! ```text
//! (call/cc (lambda (k) (begin (if (bad? x) (k #f) (void)) (work x))))
//!     =>   (let ((j (lambda (_) (work x)))) (if (bad? x) #f (j (void))))
//! ```
//!
//! It applies when the lambda takes one plain parameter `k`, and every use of `k` is a call with one argument in a statement or exit
//! position. Such a call may also be in a local lambda that is only called in the same position, such as a loop or a join. Calls of
//! the continuation of an enclosing candidate stay, so the enclosing `call/cc` can be converted too.
//!
//! It runs after cp0 because `for-each` and `map` loops only exist once cp0 has integrated them. The lambda is the request's
//! operand, or a variable bound to it that the request reads once.
//!
//! The rewrite replaces `(k v)` with `v`. A `let` or sequence whose earlier part calls `k` is split: what follows becomes a local
//! join procedure, and a call of it that leaves guards is wrapped in [`Node::Outside`]. Contification turns the joins and the carried
//! lambdas into jumps.
//!
//! An exit in an operand, as in `(+ 1 (k x))`, first gets a statement position: the operand is bound to a variable (see [`L2::name_operands`]).
//!
//! Soundness: no mark, handler or winder can come between the call and its body without a lambda that is not carried, so the
//! continuation is never called after the body returns, or twice.

use ragwort_common_types::gc::Value;

use crate::passes::hash::{HashMap, HashSet};
use crate::passes::ir::Supply;
use crate::passes::ir::l2::{Bind, Clause, Function, Id, L2, Node, Span};
use crate::passes::contify::MAX_PARAMS;
use crate::passes::{Prim, Var};

impl<'id> L2<'id, '_> {
    /// Converts the escape-only calls in the code at `root`. Inner calls are converted first, so an outer call sees their rewritten
    /// bodies.
    pub(crate) fn convert_escapes(&mut self, root: Id<'id>, supply: &mut Supply) {
        // The lambdas bound by a `let` and read once, as candidates for an operand that is a variable.
        let mut reads: HashMap<Var, usize> = HashMap::default();
        let mut bound = HashMap::default();
        let mut assigned = HashSet::default();
        for id in self.deep(root) {
            match self[id] {
                Node::Ref(var) => *reads.entry(var).or_default() += 1,
                Node::Set(var, _) => {
                    *reads.entry(var).or_default() += 1;
                    assigned.insert(var);
                }
                Node::Let(binds, _) => {
                    for &bind in &self[binds] {
                        if let Bind::Val(var, init) = bind
                            && let Node::Lambda(_) = self[init]
                        {
                            bound.insert(var, init);
                        }
                    }
                }
                _ => {}
            }
        }
        let mut blocks = Vec::new();
        let mut escapes = HashSet::default();
        for id in self.deep(root) {
            if let Some((function, lambda)) = self.escaping(id, &reads, &bound) {
                blocks.push((id, function, lambda));
                escapes.insert(self[function.params][0]);
            }
        }
        for &(at, function, lambda) in blocks.iter().rev() {
            let escape = self[function.params][0];
            let exits = Exits { own: escape, outer: &escapes };
            let breaking = exits.breaking(self, function.body);
            self.name_operands(function.body, exits, &breaking, &assigned, supply);
            let Some(carried) = Check::carried(self, exits, function.body, &breaking) else { continue };
            let mut rewrite = Rewrite { tree: &mut *self, supply: &mut *supply, exits, breaking: &breaking, carried: &carried };
            rewrite.run(function.body);
            rewrite.replace(at, function.body);
            // The binding of a lambda read only here is dead now. It must not share the body.
            if lambda != at {
                self.set(lambda, Node::Quote(Value::VOID));
            }
        }
    }
}

/// Escape continuations reachable from the current block.
#[derive(Clone, Copy)]
struct Exits<'e> {
    /// Current block's continuation parameter.
    own: Var,
    /// Continuation parameters of all candidate blocks (including enclosing ones).
    outer: &'e HashSet<Var>,
}

impl Exits<'_> {
    /// Returns `Some(true)` if `id` is a 1-arg call to `self.own`, `Some(false)` for an outer exit, or `None`.
    fn calls<'id>(self, tree: &L2<'id, '_>, id: Id<'id>) -> Option<bool> {
        let Node::App(callee, args) = tree[id] else { return None };
        let Node::Ref(var) = tree[callee] else { return None };
        if tree[args].len() != 1 {
            None
        } else if var == self.own {
            Some(true)
        } else if self.outer.contains(&var) {
            Some(false)
        } else {
            None
        }
    }

    /// Unwraps an exit call from `id`, allowing an enclosing [`Node::Outside`] or a single-argument call to a variable (e.g. `(join (k v))`).
    fn leaves<'id>(self, tree: &L2<'id, '_>, id: Id<'id>) -> Option<Id<'id>> {
        let call = match tree[id] {
            Node::Outside(_, call) => call,
            _ => id,
        };
        if self.calls(tree, call).is_some() {
            return Some(call);
        }
        let Node::App(callee, args) = tree[call] else { return None };
        let (Node::Ref(_), &[arg]) = (tree[callee], &tree[args]) else { return None };
        self.calls(tree, arg).map(|_| arg)
    }
}

impl<'id> L2<'id, '_> {
    /// Returns the clause of the lambda if `id` applies a capturing request to a lambda of one plain parameter, and the lambda's node.
    /// The lambda is the operand, or the binding of a variable that is read only as the operand (`reads` and `bound`).
    fn escaping(&self, id: Id<'id>, reads: &HashMap<Var, usize>, bound: &HashMap<Var, Id<'id>>) -> Option<(Clause<'id>, Id<'id>)> {
        let Node::Intrinsic(Prim::Request(request), args) = self[id] else { return None };
        if !request.captures_continuation() {
            return None;
        }
        let &[arg] = &self[args] else { return None };
        let lambda = match self[arg] {
            Node::Lambda(_) => arg,
            Node::Ref(var) if reads.get(&var) == Some(&1) => *bound.get(&var)?,
            _ => return None,
        };
        let Node::Lambda(fun) = self[lambda] else { return None };
        let function = self.single(fun)?;
        if self[function.params].len() != 1 || function.optional != 0 || function.rest.is_some() {
            return None;
        }
        let lambda = if lambda == arg {
            id
        } else {
            lambda
        };
        Some((function, lambda))
    }
}

impl<'id> L2<'id, '_> {
    /// Binds the operands of each operation and call in `body` to variables, up to the last operand that contains an exit call:
    ///
    /// ```text
    /// (+ (f) (if (bad? x) (k #f) x) (g))   =>   (let ((a (f)) (b (if (bad? x) (k #f) x))) (+ a b (g)))
    /// ```
    ///
    /// The operands keep their order. Constants, lambdas and variables that no code assigns stay where they are, since it does not matter when they are read.
    fn name_operands(&mut self, body: Id<'id>, exits: Exits<'_>, breaking: &HashSet<Id<'id>>, assigned: &HashSet<Var>, supply: &mut Supply) {
        let nodes: Vec<Id<'id>> = self.deep(body).filter(|id| breaking.contains(id)).collect();
        for id in nodes {
            if exits.leaves(self, id).is_some() {
                continue;
            }
            let (callee, args) = match self[id] {
                Node::App(callee, args) => (Some(callee), args),
                Node::Intrinsic(Prim::Request(_), _) | Node::ApplyIntrinsic(Prim::Request(_), _) => continue,
                Node::Intrinsic(_, args) | Node::ApplyIntrinsic(_, args) => (None, args),
                _ => continue,
            };
            let mut operands: Vec<Id<'id>> = callee.into_iter().chain(self[args].iter().copied()).collect();
            let Some(last) = operands.iter().rposition(|&operand| breaking.contains(&operand) && !matches!(self[operand], Node::Lambda(_))) else { continue };
            self.at(self.site(id));
            let mut binds = Vec::new();
            for operand in &mut operands[..=last] {
                let stays = match self[*operand] {
                    Node::Quote(_) | Node::Lambda(_) => true,
                    Node::Ref(var) => !assigned.contains(&var),
                    _ => false,
                };
                if !stays {
                    let var = supply.fresh_var();
                    binds.push(Bind::Val(var, *operand));
                    *operand = self.add(Node::Ref(var));
                }
            }
            let first = usize::from(callee.is_some());
            let args = self.list(operands[first..].iter().copied());
            let node = match self[id] {
                Node::Intrinsic(prim, _) => Node::Intrinsic(prim, args),
                Node::ApplyIntrinsic(prim, _) => Node::ApplyIntrinsic(prim, args),
                _ => Node::App(operands[0], args),
            };
            let operation = self.add(node);
            let binds = self.list(binds);
            self.set(id, Node::Let(binds, operation));
        }
    }
}

impl Exits<'_> {
    /// Returns all nodes in `body` (including nested lambdas) that contain an exit call.
    fn breaking<'id>(self, tree: &L2<'id, '_>, body: Id<'id>) -> HashSet<Id<'id>> {
        let mut parents = HashMap::default();
        let mut calls = Vec::new();
        let mut todo = vec![body];
        while let Some(id) = todo.pop() {
            if self.calls(tree, id).is_some() {
                calls.push(id);
            }
            tree.children(id, |child| {
                parents.insert(child, id);
                todo.push(child);
            });
            tree.bodies(id, |child| {
                parents.insert(child, id);
                todo.push(child);
            });
        }
        let mut marked = HashSet::default();
        for call in calls {
            let mut id = call;
            while marked.insert(id) {
                match parents.get(&id) {
                    Some(&parent) => id = parent,
                    None => break,
                }
            }
        }
        marked
    }
}

/// Control-flow position within the block body.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Spot {
    /// Exit/statement position with continuation ID (`0` returns from the block).
    Statement(u32),
    /// Value position where an exit call is disallowed.
    Value,
    /// Inside a non-carried lambda.
    Lambda,
}

impl Spot {
    /// Transitions to a value-position subexpression, preserving `Spot::Lambda`.
    fn value(self) -> Spot {
        if self == Spot::Lambda {
            Spot::Lambda
        } else {
            Spot::Value
        }
    }
}

/// Local lambda groups carried into the block: first-lambda IDs and bound variables.
struct Carried {
    groups: HashSet<u32>,
    members: HashSet<Var>,
}

/// Verifies escape-only usage of `exits.own` and computes the maximal set of carried lambda groups.
///
/// A `let` of plain-parameter lambdas in statement position is carried if every reference is a call in the same continuation
/// context; groups that violate this are added to `refused` and the scan repeats until fixed point.
struct Check<'t, 'id, 'gc> {
    tree: &'t L2<'id, 'gc>,
    exits: Exits<'t>,
    /// Nodes containing an exit call; `let` initializers in this set split into a new join continuation.
    breaking: &'t HashSet<Id<'id>>,
    /// First-lambda IDs of groups disqualified from carrying.
    refused: HashSet<u32>,
    /// Carried lambda variables mapped to `(group_id, continuation_id)`.
    members: HashMap<Var, (u32, u32)>,
    /// The number of parameters of each carried lambda.
    arities: HashMap<Var, usize>,
    /// Groups disqualified during the current scan pass.
    newly_refused: Vec<u32>,
    /// Groups accepted during the current scan pass.
    groups: HashSet<u32>,
    /// Next continuation ID counter.
    ways: u32,
    /// Maps each guard body's continuation ID to its enclosing guard's continuation ID.
    outer: HashMap<u32, u32>,
    /// Continuation IDs that exit to a synthetic join rather than returning directly.
    joined: HashSet<u32>,
}

impl<'t, 'id, 'gc> Check<'t, 'id, 'gc> {
    /// Returns the carried lambda groups, or `None` if `exits.own` escapes illegally.
    fn carried(tree: &'t L2<'id, 'gc>, exits: Exits<'t>, body: Id<'id>, breaking: &'t HashSet<Id<'id>>) -> Option<Carried> {
        let mut refused = HashSet::default();
        loop {
            let mut check = Check {
                tree,
                exits,
                breaking,
                refused,
                members: HashMap::default(),
                arities: HashMap::default(),
                newly_refused: Vec::new(),
                groups: HashSet::default(),
                ways: 0,
                outer: HashMap::default(),
                joined: HashSet::default(),
            };
            if !check.scan(body) {
                return None;
            }
            if check.newly_refused.is_empty() {
                return Some(Carried { groups: check.groups, members: check.members.into_keys().collect() });
            }
            refused = check.refused;
            refused.extend(check.newly_refused);
        }
    }

    /// Allocates a fresh continuation ID.
    fn fresh(&mut self) -> u32 {
        self.ways += 1;
        self.ways
    }

    /// Returns the group ID of `binds` if eligible for carrying at `spot`.
    fn group(&self, binds: Span<'id, Bind<'id>>, spot: Spot) -> Option<u32> {
        let Spot::Statement(_) = spot else { return None };
        let first = self.tree.first_lambda(binds)?;
        if self.refused.contains(&first) {
            None
        } else {
            Some(first)
        }
    }

    /// Registers `binds` as carried group `group` with continuation `way` and queues its lambda bodies.
    fn carry(&mut self, group: u32, binds: Span<'id, Bind<'id>>, way: u32, todo: &mut Vec<(Id<'id>, Spot)>) {
        self.groups.insert(group);
        for (var, body, params) in self.tree.lambdas(binds) {
            self.members.insert(var, (group, way));
            self.arities.insert(var, params);
            todo.push((body, Spot::Statement(way)));
        }
    }

    /// Marks the carried group containing `var` as refused for the next pass.
    fn refuse(&mut self, var: Var) {
        if let Some(&(group, _)) = self.members.get(&var)
            && !self.newly_refused.contains(&group)
        {
            self.newly_refused.push(group);
        }
    }

    /// Returns `true` if `call` directly invokes a carried lambda member.
    fn is_member_call(&self, call: Id<'id>) -> bool {
        matches!(self.tree[call], Node::App(callee, _) if matches!(self.tree[callee], Node::Ref(var) if self.members.contains_key(&var)))
    }

    /// Returns the `Spot` reached after leaving `count` enclosing guards from continuation `way`.
    fn outside(&self, way: u32, count: u32) -> Spot {
        let mut way = way;
        for _ in 0..count {
            match self.outer.get(&way) {
                Some(&outer) => way = outer,
                None => return Spot::Value,
            }
        }
        Spot::Statement(way)
    }

    /// Returns the spot of an expression whose value is dropped before the code at `spot` goes on: a new join continuation if it
    /// contains an exit call.
    fn effect(&mut self, id: Id<'id>, spot: Spot) -> Spot {
        if matches!(spot, Spot::Statement(_)) && self.breaking.contains(&id) {
            let way = self.fresh();
            self.joined.insert(way);
            Spot::Statement(way)
        } else {
            spot.value()
        }
    }

    /// Scans `body` once, returning `false` if `exits.own` is used illegally.
    fn scan(&mut self, body: Id<'id>) -> bool {
        let tree = self.tree;
        let mut todo = vec![(body, Spot::Statement(0))];
        while let Some((id, spot)) = todo.pop() {
            // Exit call in statement position: `own` returns its argument from the block; outer exits are left intact.
            if let Spot::Statement(_) = spot
                && let Some(call) = self.exits.leaves(tree, id)
            {
                if let Node::App(_, args) = tree[call]
                    && self.exits.calls(tree, call) == Some(true)
                {
                    todo.extend(tree[args].iter().map(|&value| (value, Spot::Statement(0))));
                }
                continue;
            }
            match tree[id] {
                Node::Ref(var) | Node::Set(var, _) if var == self.exits.own => return false,
                Node::Ref(var) => self.refuse(var),
                Node::Set(var, value) => {
                    self.refuse(var);
                    todo.push((value, spot.value()));
                }
                Node::App(callee, args) => match tree[callee] {
                    Node::Ref(var) if var == self.exits.own => return false,
                    Node::Ref(var) if let Some(&(_, way)) = self.members.get(&var) => {
                        // A call with the wrong number of arguments must fail when it runs, so contification keeps the lambda
                        // as a closure.
                        if spot != Spot::Statement(way) || self.arities.get(&var) != Some(&tree[args].len()) {
                            self.refuse(var);
                        }
                        todo.extend(tree[args].iter().map(|&arg| (arg, spot.value())));
                    }
                    _ => {
                        todo.push((callee, spot.value()));
                        todo.extend(tree[args].iter().map(|&arg| (arg, spot.value())));
                    }
                },
                Node::Let(binds, body) if let (Some(group), Spot::Statement(way)) = (self.group(binds, spot), spot) => {
                    self.carry(group, binds, way, &mut todo);
                    todo.push((body, spot));
                }
                Node::Let(binds, body) => {
                    for &bind in &tree[binds] {
                        match bind {
                            Bind::Val(_, init) => {
                                let init_spot = self.effect(init, spot);
                                todo.push((init, init_spot));
                            }
                            Bind::Fix(group) => {
                                for &(_, fun) in &tree[group] {
                                    for clause in &tree[tree[fun].clauses] {
                                        todo.push((clause.body, Spot::Lambda));
                                    }
                                }
                            }
                        }
                    }
                    todo.push((body, spot));
                }
                Node::Seq(first, second) => {
                    let first_spot = self.effect(first, spot);
                    todo.extend([(first, first_spot), (second, spot)]);
                }
                Node::If(test, then, other) => todo.extend([(test, spot.value()), (then, spot), (other, spot)]),
                Node::Switch(index, arms, other) => {
                    todo.push((index, spot.value()));
                    todo.extend(tree[arms].iter().map(|&arm| (arm, spot)));
                    todo.push((other, spot));
                }
                // A carried lambda called inside the guard body runs under the guard, so the body gets its own continuation ID.
                Node::Guard(_, _, body, handler) => {
                    let body_spot = match spot {
                        Spot::Statement(way) => {
                            let inner = self.fresh();
                            self.outer.insert(inner, way);
                            if self.joined.contains(&way) {
                                self.joined.insert(inner);
                            }
                            Spot::Statement(inner)
                        }
                        _ => spot.value(),
                    };
                    todo.extend([(body, body_spot), (handler, spot)]);
                }
                // Calls leaving guards target the continuation outside them; non-member calls cannot stay in a joined continuation.
                Node::Outside(count, call) => {
                    if self.is_member_call(call) {
                        let target = match spot {
                            Spot::Statement(way) => self.outside(way, count),
                            _ => spot.value(),
                        };
                        todo.push((call, target));
                    } else {
                        if matches!(spot, Spot::Statement(way) if self.joined.contains(&way)) {
                            return false;
                        }
                        todo.push((call, spot.value()));
                    }
                }
                Node::Lambda(fun) => {
                    for clause in &tree[tree[fun].clauses] {
                        todo.push((clause.body, Spot::Lambda));
                    }
                }
                _ => tree.children(id, |child| todo.push((child, spot.value()))),
            }
        }
        true
    }
}

impl<'id> L2<'id, '_> {
    /// Returns the first lambda's ID if `binds` binds only lambdas of one clause with plain parameters.
    fn first_lambda(&self, binds: Span<'id, Bind<'id>>) -> Option<u32> {
        let mut first = None;
        let mut params = 0;
        for &bind in &self[binds] {
            let funs = match bind {
                Bind::Val(_, init) => {
                    let Node::Lambda(fun) = self[init] else { return None };
                    vec![fun]
                }
                Bind::Fix(group) => self[group].iter().map(|&(_, fun)| fun).collect(),
            };
            for fun in funs {
                let clause = self.single(fun)?;
                if clause.optional != 0 || clause.rest.is_some() {
                    return None;
                }
                params += self[clause.params].len();
                first = first.or(Some(self[fun].id));
            }
        }
        // Contification leaves a group with more parameters as closures, and an exit cannot leave a closure.
        if params > MAX_PARAMS {
            return None;
        }
        first
    }

    /// Returns the variable, the body and the number of parameters of each lambda that `binds` binds. See [`L2::first_lambda`].
    fn lambdas(&self, binds: Span<'id, Bind<'id>>) -> Vec<(Var, Id<'id>, usize)> {
        let mut found = Vec::new();
        for &bind in &self[binds] {
            match bind {
                Bind::Val(var, init) => {
                    if let Node::Lambda(fun) = self[init] {
                        for clause in &self[self[fun].clauses] {
                            found.push((var, clause.body, self[clause.params].len()));
                        }
                    }
                }
                Bind::Fix(group) => {
                    for &(var, fun) in &self[group] {
                        for clause in &self[self[fun].clauses] {
                            found.push((var, clause.body, self[clause.params].len()));
                        }
                    }
                }
            }
        }
        found
    }
}

/// Destination for a statement's normal result value.
#[derive(Clone, Copy)]
enum Exit {
    /// Return directly as the block's result.
    Return,
    /// Pass to join variable `Var`, bound at guard nesting depth `u32`.
    Call(Var, u32),
}

/// In-place rewriter converting a verified `call/cc` body into a local block (see [module docs](self)).
struct Rewrite<'r, 'id, 'gc> {
    tree: &'r mut L2<'id, 'gc>,
    supply: &'r mut Supply,
    exits: Exits<'r>,
    breaking: &'r HashSet<Id<'id>>,
    carried: &'r Carried,
}

impl<'id, 'gc> Rewrite<'_, 'id, 'gc> {
    /// Rewrites statement positions in `body` top-down in place.
    fn run(&mut self, body: Id<'id>) {
        let mut todo = vec![(body, Exit::Return, 0)];
        while let Some((id, exit, guards)) = todo.pop() {
            if let Some(call) = self.exits.leaves(self.tree, id) {
                // Replace `own` exit calls with their argument; preserve outer exit calls.
                if let Node::App(_, args) = self.tree[call]
                    && self.exits.calls(self.tree, call) == Some(true)
                {
                    let value = self.tree[args][0];
                    self.replace(id, value);
                    todo.push((id, Exit::Return, guards));
                } else if call != id {
                    self.replace(id, call);
                }
                continue;
            }
            match self.tree[id] {
                Node::App(callee, _) if self.is_member(callee) => {}
                Node::Outside(_, call) if matches!(self.tree[call], Node::App(callee, _) if self.is_member(callee)) => {}
                Node::If(_, then, other) => todo.extend([(then, exit, guards), (other, exit, guards)]),
                Node::Switch(_, arms, other) => {
                    todo.extend(self.tree[arms].iter().map(|&arm| (arm, exit, guards)));
                    todo.push((other, exit, guards));
                }
                Node::Guard(_, _, body, handler) => todo.extend([(body, exit, guards + 1), (handler, exit, guards)]),
                Node::Let(binds, body) if self.is_carried(binds) => {
                    for (_, lambda_body, _) in self.tree.lambdas(binds) {
                        todo.push((lambda_body, exit, guards));
                    }
                    todo.push((body, exit, guards));
                }
                Node::Let(binds, body) => {
                    let breaking = self.tree[binds].iter().position(|bind| matches!(bind, Bind::Val(_, init) if self.breaking.contains(init)));
                    match breaking {
                        Some(index) => self.split(id, index, exit, guards, &mut todo),
                        None => todo.push((body, exit, guards)),
                    }
                }
                Node::Seq(first, second) => {
                    if self.breaking.contains(&first) {
                        self.split_seq(id, exit, guards, &mut todo);
                    } else {
                        todo.push((second, exit, guards));
                    }
                }
                _ => self.leave(id, exit, guards),
            }
        }
    }

    fn is_member(&self, callee: Id<'id>) -> bool {
        matches!(self.tree[callee], Node::Ref(var) if self.carried.members.contains(&var))
    }

    fn is_carried(&self, binds: Span<'id, Bind<'id>>) -> bool {
        self.tree.first_lambda(binds).is_some_and(|first| self.carried.groups.contains(&first))
    }

    /// Overwrites node `id` (and its source site) with `from`.
    fn replace(&mut self, id: Id<'id>, from: Id<'id>) {
        let (node, site) = (self.tree[from], self.tree.site(from));
        self.tree.set(id, node);
        self.tree.set_site(id, site);
    }

    /// Returns a `let` that binds join `join` to a lambda of `param` whose body is `rest`, around `init`.
    fn joined(&mut self, param: Var, rest: Id<'id>, init: Id<'id>) -> (Var, Node<'id, 'gc>) {
        let join = self.supply.fresh_var();
        let params = self.tree.list([param]);
        let clauses = self.tree.list([Clause { optional: 0, params, rest: None, body: rest }]);
        let id = self.supply.fresh_lambda();
        let fun = self.tree.function(Function { id, clauses, join: false });
        let code = self.tree.add(Node::Lambda(fun));
        let binds = self.tree.list([Bind::Val(join, code)]);
        (join, Node::Let(binds, init))
    }

    /// Splits `let` node `id` at breaking binding `index`, wrapping the remaining bindings and body in a join lambda.
    fn split(&mut self, id: Id<'id>, index: usize, exit: Exit, guards: u32, todo: &mut Vec<(Id<'id>, Exit, u32)>) {
        let Node::Let(binds, body) = self.tree[id] else { return };
        let binds = self.tree[binds].to_vec();
        let Bind::Val(var, init) = binds[index] else { return };
        self.tree.at(self.tree.site(id));
        let rest = if index + 1 < binds.len() {
            let after = self.tree.list(binds[index + 1..].iter().copied());
            self.tree.add(Node::Let(after, body))
        } else {
            body
        };
        let (join, mut node) = self.joined(var, rest, init);
        if index > 0 {
            let inner = self.tree.add(node);
            let before = self.tree.list(binds[..index].iter().copied());
            node = Node::Let(before, inner);
        }
        self.tree.set(id, node);
        todo.extend([(rest, exit, guards), (init, Exit::Call(join, guards), guards)]);
    }

    /// Splits sequence `id`, whose first part is breaking: the second part becomes a join lambda.
    fn split_seq(&mut self, id: Id<'id>, exit: Exit, guards: u32, todo: &mut Vec<(Id<'id>, Exit, u32)>) {
        let Node::Seq(first, second) = self.tree[id] else { return };
        self.tree.at(self.tree.site(id));
        let ignored = self.supply.fresh_var();
        let (join, node) = self.joined(ignored, second, first);
        self.tree.set(id, node);
        todo.extend([(second, exit, guards), (first, Exit::Call(join, guards), guards)]);
    }

    /// Rewrites terminal expression `id` to pass its value to `exit` (wrapping in `Outside` if leaving guards).
    fn leave(&mut self, id: Id<'id>, exit: Exit, guards: u32) {
        let Exit::Call(join, depth) = exit else { return };
        self.tree.at(self.tree.site(id));
        let moved = self.tree.add(self.tree[id]);
        let callee = self.tree.add(Node::Ref(join));
        let args = self.tree.list([moved]);
        let call = Node::App(callee, args);
        let node = if guards > depth {
            let call = self.tree.add(call);
            Node::Outside(guards - depth, call)
        } else {
            call
        };
        self.tree.set(id, node);
    }
}
