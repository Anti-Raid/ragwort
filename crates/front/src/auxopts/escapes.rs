//! Turns a call of `call/cc`, `call/ec` or `call/1cc` with a lambda into a block, when the lambda uses the continuation only to leave
//! its body with a value. The call then captures nothing, and a call of the continuation is a jump:
//!
//! ```text
//! (call/cc (lambda (k) (let ((_ (if (bad? x) (k #f) (void)))) (work x))))
//!     =>   (let ((j (lambda (_) (work x)))) (if (bad? x) #f (j (void))))
//! ```
//!
//! The lambda must have one plain parameter, the continuation. Its body may call the continuation only with one argument, and only
//! where the call ends a part of the body on the way to the body's value. The body may also call it in the lambdas of a `let` or a
//! `letrec` of lambdas that are themselves only called in such places, each time where the `let` goes on the same way as the call.
//! The loops that `lower` and [`unfold`](super::unfold) make are such lambdas, and so are the joins of `lower`. Those lambdas then run
//! in the frame, as the body of a loop does.
//!
//! A call of a variable whose one argument calls the continuation is the same as that call: reading the variable does nothing, and the
//! continuation does not return. `lower` makes such calls where a statement passes its value to a join.
//!
//! A call of the continuation of a `call/cc` around the lambda, in a place where it ends a part of the body, is left there. It then
//! ends a part of the outer block's body too, so the outer `call/cc` can become a block as well.
//!
//! The body becomes the value of the call:
//!
//! - A call of the continuation becomes its argument.
//! - A `let` whose initial value calls the continuation is split there. The rest of the `let` becomes a join: a local procedure that
//!   the initial value calls where it ends with a value. A call of the join from inside guards that are not around it leaves them:
//!   it is put in an [`Node::Outside`].
//!
//! So every call of the continuation ends up where the body's value is made. The compiler's contification pass turns the joins and the
//! lambdas into code of the frame, and their calls into jumps.
//!
//! The block is the same program. The continuation is used only while the body runs, and only to leave it with a value. Nothing between
//! the call and its body adds marks, handlers or winders: they would need a lambda. So the continuation is used at most once, and never
//! after the call returned, as `call/ec` and `call/1cc` require.

use ragwort_vm_core::Request;

use super::Form;
use crate::Prim;
use crate::Var;
use crate::hash::{HashMap, HashSet};
use crate::ir::Supply;
use crate::ir::l0::{Callee, Clause, Id, L0, Node, Span};

/// Turns each call of `call/cc` with a lambda into a block where it can. Inner calls are turned first, so an outer call sees their
/// bodies.
pub fn run(form: &mut Form<'_, '_, '_>) {
    let mut listed = HashSet::default();
    for call in form.calls {
        if let Callee::Import(import) = call.callee
            && import.inlined(form.mc, 1).and_then(|inline| inline.request()).is_some_and(captures)
        {
            listed.insert(call.at);
        }
    }
    let mut blocks = Vec::new();
    let mut escapes = HashSet::default();
    for id in form.tree.deep(form.root) {
        if let Some(function) = escaping(form.tree, id, &listed) {
            blocks.push((id, function));
            escapes.insert(form.tree[function.params][0]);
        }
    }
    for &(at, function) in blocks.iter().rev() {
        let escape = form.tree[function.params][0];
        let exits = Exits { own: escape, outer: &escapes };
        let breaking = breaking(form.tree, function.body, exits);
        let Some(carried) = Check::carried(form.tree, exits, function.body, &breaking) else { continue };
        let mut rewrite = Rewrite { tree: form.tree, supply: form.supply, exits, breaking: &breaking, carried: &carried };
        rewrite.run(function.body);
        form.replace(at, function.body);
    }
}

/// The continuations that a block's body can leave by.
#[derive(Clone, Copy)]
struct Exits<'e> {
    /// The continuation of the block.
    own: Var,
    /// The continuations of every `call/cc` that may become a block. Those of the `call/cc`s around this one are among them.
    outer: &'e HashSet<Var>,
}

impl Exits<'_> {
    /// Returns whether `id` calls a continuation of the set with one argument, and which: `Some(true)` for the block's own.
    fn calls<'id>(self, tree: &L0<'id, '_>, id: Id<'id>) -> Option<bool> {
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

    /// Returns the call of a continuation that `id` amounts to: `id` itself, or the argument of a call of a variable with that one
    /// argument, inside an [`Node::Outside`] or not.
    fn leaves<'id>(self, tree: &L0<'id, '_>, id: Id<'id>) -> Option<Id<'id>> {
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

/// Returns whether `request` calls a procedure with the continuation of the call: `call/cc`, `call/ec` or `call/1cc`.
fn captures(request: Request) -> bool {
    matches!(request, Request::CallCc | Request::CallEc | Request::CallOneShot)
}

/// Returns the clause of the lambda of `id` if `id` passes a lambda of one clause with one plain parameter to `call/cc`. `listed` holds the calls of imports that
/// only pass their argument to `call/cc`.
fn escaping<'id>(tree: &L0<'id, '_>, id: Id<'id>, listed: &HashSet<Id<'id>>) -> Option<Clause<'id>> {
    let args = match tree[id] {
        Node::Intrinsic(Prim::Request(request), args) if captures(request) => args,
        Node::App(_, args) if listed.contains(&id) => args,
        _ => return None,
    };
    let &[arg] = &tree[args] else { return None };
    let Node::Lambda(fun) = tree[arg] else { return None };
    let function = tree.single(fun)?;
    if tree[function.params].len() != 1 || function.optional != 0 || function.rest.is_some() {
        return None;
    }
    Some(function)
}

/// Returns the nodes in `body` that hold a call of a continuation of `exits`, lambdas included.
fn breaking<'id>(tree: &L0<'id, '_>, body: Id<'id>, exits: Exits<'_>) -> HashSet<Id<'id>> {
    let mut parents = HashMap::default();
    let mut calls = Vec::new();
    let mut todo = vec![body];
    while let Some(id) = todo.pop() {
        if exits.calls(tree, id).is_some() {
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

/// A place in the body of the lambda.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Spot {
    /// A place where a call of the continuation can be. Places with the same number go on the same way when they end with a value.
    /// The body goes on as way 0: its value is the value of the block.
    Statement(u32),
    /// A place whose value is used.
    Value,
    /// A place inside a lambda that is not carried.
    Lambda,
}

impl Spot {
    /// Returns the spot of a part of a whole at `self` whose value is used. A part of a lambda stays in the lambda.
    fn value(self) -> Spot {
        if self == Spot::Lambda {
            Spot::Lambda
        } else {
            Spot::Value
        }
    }
}

/// The groups of lambdas that a block carries: the ID of the first lambda of each group, and the variables of the lambdas.
struct Carried {
    groups: HashSet<u32>,
    members: HashSet<Var>,
}

/// Checks whether a `call/cc` can become a block, and finds the groups of lambdas that the block carries.
///
/// A group is the lambdas of one `let` or `letrec` that binds only lambdas with plain parameters. It is carried if the group is in a
/// statement, and the body only calls its variables, each time where the group itself goes on the same way as the call. A group that
/// turns out not to be is refused, and the body is checked again with its lambdas as lambdas.
struct Check<'t, 'id, 'gc> {
    tree: &'t L0<'id, 'gc>,
    exits: Exits<'t>,
    /// The nodes that hold a call of the continuation. An initial value of a `let` that is one of them goes on its own way, to a join.
    breaking: &'t HashSet<Id<'id>>,
    /// The groups that cannot be carried, by the ID of their first lambda.
    refused: HashSet<u32>,
    /// The variables of the groups being carried, each with its group and the way the group goes on.
    members: HashMap<Var, (u32, u32)>,
    /// The groups refused in this pass.
    newly_refused: Vec<u32>,
    /// The groups carried in this pass.
    groups: HashSet<u32>,
    /// The number of ways handed out so far.
    ways: u32,
    /// For the way of the body of each guard in a statement, the way of the guard.
    outer: HashMap<u32, u32>,
    /// The ways that go on to a join.
    joined: HashSet<u32>,
}

impl<'t, 'id, 'gc> Check<'t, 'id, 'gc> {
    /// Returns the groups that the block carries, or `None` if the `call/cc` cannot become a block.
    fn carried(tree: &'t L0<'id, 'gc>, exits: Exits<'t>, body: Id<'id>, breaking: &'t HashSet<Id<'id>>) -> Option<Carried> {
        let mut refused = HashSet::default();
        loop {
            let mut check = Check {
                tree,
                exits,
                breaking,
                refused,
                members: HashMap::default(),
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

    /// Returns a new way to go on.
    fn fresh(&mut self) -> u32 {
        self.ways += 1;
        self.ways
    }

    /// Returns the group of `binds` if it can be carried in a place at `spot`.
    fn group(&self, binds: Span<'id, (Var, Id<'id>)>, spot: Spot) -> Option<u32> {
        let Spot::Statement(_) = spot else { return None };
        let first = first_lambda(self.tree, binds)?;
        if self.refused.contains(&first) {
            None
        } else {
            Some(first)
        }
    }

    /// Starts carrying the group `group` of `binds`, which is in a statement of way `way`. Pushes its lambdas' bodies onto `todo`.
    fn carry(&mut self, group: u32, binds: Span<'id, (Var, Id<'id>)>, way: u32, todo: &mut Vec<(Id<'id>, Spot)>) {
        self.groups.insert(group);
        for &(var, init) in &self.tree[binds] {
            self.members.insert(var, (group, way));
            if let Node::Lambda(fun) = self.tree[init] {
                for clause in &self.tree[self.tree[fun].clauses] {
                    todo.push((clause.body, Spot::Statement(way)));
                }
            }
        }
    }

    /// Refuses the group of member `var`.
    fn refuse(&mut self, var: Var) {
        if let Some(&(group, _)) = self.members.get(&var)
            && !self.newly_refused.contains(&group)
        {
            self.newly_refused.push(group);
        }
    }

    /// Returns whether `call` calls a member of a group being carried.
    fn is_member_call(&self, call: Id<'id>) -> bool {
        matches!(self.tree[call], Node::App(callee, _) if matches!(self.tree[callee], Node::Ref(var) if self.members.contains_key(&var)))
    }

    /// Returns the spot that a call from a statement of way `way` reaches when it leaves `count` guards.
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

    /// Scans the body once. Returns `false` if the continuation is used where it cannot be.
    fn scan(&mut self, body: Id<'id>) -> bool {
        let tree = self.tree;
        let mut todo = vec![(body, Spot::Statement(0))];
        while let Some((id, spot)) = todo.pop() {
            // A call of a continuation where a part of the body ends. The block's own continuation passes its value on as the block
            // does. An outer one is left to the outer block.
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
                        if spot != Spot::Statement(way) {
                            self.refuse(var);
                        }
                        todo.extend(tree[args].iter().map(|&arg| (arg, spot.value())));
                    }
                    // A named `let` calls its `letrec`.
                    Node::Letrec(binds, call)
                        if matches!(tree[call], Node::Ref(var) if tree[binds].iter().any(|&(bound, _)| bound == var))
                            && let (Some(group), Spot::Statement(way)) = (self.group(binds, spot), spot) =>
                    {
                        self.carry(group, binds, way, &mut todo);
                        todo.extend(tree[args].iter().map(|&arg| (arg, spot.value())));
                    }
                    _ => {
                        todo.push((callee, spot.value()));
                        todo.extend(tree[args].iter().map(|&arg| (arg, spot.value())));
                    }
                },
                Node::Let(binds, body) | Node::Letrec(binds, body) if let (Some(group), Spot::Statement(way)) = (self.group(binds, spot), spot) => {
                    self.carry(group, binds, way, &mut todo);
                    todo.push((body, spot));
                }
                Node::Let(binds, body) => {
                    for &(_, init) in &tree[binds] {
                        let init_spot = if matches!(spot, Spot::Statement(_)) && self.breaking.contains(&init) {
                            let way = self.fresh();
                            self.joined.insert(way);
                            Spot::Statement(way)
                        } else {
                            spot.value()
                        };
                        todo.push((init, init_spot));
                    }
                    todo.push((body, spot));
                }
                Node::Letrec(binds, body) => {
                    todo.extend(tree[binds].iter().map(|&(_, init)| (init, spot.value())));
                    todo.push((body, spot));
                }
                Node::If(test, then, other) => todo.extend([(test, spot.value()), (then, spot), (other, spot)]),
                Node::Switch(index, arms, other) => {
                    todo.push((index, spot.value()));
                    todo.extend(tree[arms].iter().map(|&arm| (arm, spot)));
                    todo.push((other, spot));
                }
                // A call of a carried lambda in the body would be made in the guard, so the body goes on its own way. A call of the
                // continuation leaves the guard.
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
                // A call that leaves guards goes on as the place outside them does. Only a call of a carried lambda can stay where a
                // join would have to be called instead.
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

/// Returns the ID of the first lambda of `binds`, if `binds` binds only lambdas with plain parameters.
fn first_lambda<'id>(tree: &L0<'id, '_>, binds: Span<'id, (Var, Id<'id>)>) -> Option<u32> {
    let mut first = None;
    for &(_, init) in &tree[binds] {
        let Node::Lambda(fun) = tree[init] else { return None };
        let clause = tree.single(fun)?;
        if clause.optional != 0 || clause.rest.is_some() {
            return None;
        }
        first = first.or(Some(tree[fun].id));
    }
    first
}

/// How a part of the body goes on when it ends with a value.
#[derive(Clone, Copy)]
enum Exit {
    /// The value is the value of the block.
    Return,
    /// The value is passed to this join, which is bound inside the given number of guards.
    Call(Var, u32),
}

/// Rewrites the body of a lambda that becomes a block. See the [module docs](self).
struct Rewrite<'r, 'id, 'gc> {
    tree: &'r mut L0<'id, 'gc>,
    supply: &'r mut Supply,
    exits: Exits<'r>,
    breaking: &'r HashSet<Id<'id>>,
    carried: &'r Carried,
}

impl<'id> Rewrite<'_, 'id, '_> {
    /// Rewrites the statements of `body`, from the outside in. Each node is changed in place.
    fn run(&mut self, body: Id<'id>) {
        let mut todo = vec![(body, Exit::Return, 0)];
        while let Some((id, exit, guards)) = todo.pop() {
            if let Some(call) = self.exits.leaves(self.tree, id) {
                // The block's own continuation is left with the value. An outer one stays a call.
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
                Node::App(callee, _) if let Node::Letrec(binds, _) = self.tree[callee] && self.is_carried(binds) => self.carry(binds, exit, guards, &mut todo),
                Node::Outside(_, call) if matches!(self.tree[call], Node::App(callee, _) if self.is_member(callee)) => {}
                Node::If(_, then, other) => todo.extend([(then, exit, guards), (other, exit, guards)]),
                Node::Switch(_, arms, other) => {
                    todo.extend(self.tree[arms].iter().map(|&arm| (arm, exit, guards)));
                    todo.push((other, exit, guards));
                }
                Node::Guard(_, _, body, handler) => todo.extend([(body, exit, guards + 1), (handler, exit, guards)]),
                Node::Let(binds, body) | Node::Letrec(binds, body) if self.is_carried(binds) => {
                    self.carry(binds, exit, guards, &mut todo);
                    todo.push((body, exit, guards));
                }
                Node::Let(binds, body) => match self.tree[binds].iter().position(|(_, init)| self.breaking.contains(init)) {
                    Some(index) => self.split(id, index, exit, guards, &mut todo),
                    None => todo.push((body, exit, guards)),
                },
                Node::Letrec(_, body) => todo.push((body, exit, guards)),
                _ => self.leave(id, exit, guards),
            }
        }
    }

    fn is_member(&self, callee: Id<'id>) -> bool {
        matches!(self.tree[callee], Node::Ref(var) if self.carried.members.contains(&var))
    }

    fn is_carried(&self, binds: Span<'id, (Var, Id<'id>)>) -> bool {
        first_lambda(self.tree, binds).is_some_and(|first| self.carried.groups.contains(&first))
    }

    /// Pushes the bodies of the lambdas of the carried group `binds`. They go on as the group does.
    fn carry(&self, binds: Span<'id, (Var, Id<'id>)>, exit: Exit, guards: u32, todo: &mut Vec<(Id<'id>, Exit, u32)>) {
        for &(_, init) in &self.tree[binds] {
            if let Node::Lambda(fun) = self.tree[init] {
                for clause in &self.tree[self.tree[fun].clauses] {
                    todo.push((clause.body, exit, guards));
                }
            }
        }
    }

    /// Puts the node of `from` at `id`, with its site.
    fn replace(&mut self, id: Id<'id>, from: Id<'id>) {
        let (node, site) = (self.tree[from], self.tree.site(from));
        self.tree.set(id, node);
        self.tree.set_site(id, site);
    }

    /// Splits the `let` at `id` at its binding `index`, whose initial value calls the continuation. The rest of the `let` becomes a
    /// join, which the initial value calls where it ends with a value.
    fn split(&mut self, id: Id<'id>, index: usize, exit: Exit, guards: u32, todo: &mut Vec<(Id<'id>, Exit, u32)>) {
        let Node::Let(binds, body) = self.tree[id] else { return };
        let binds = self.tree[binds].to_vec();
        let (var, init) = binds[index];
        self.tree.at(self.tree.site(id));
        let rest = if index + 1 < binds.len() {
            let after = self.tree.list(binds[index + 1..].iter().copied());
            self.tree.add(Node::Let(after, body))
        } else {
            body
        };
        let join = self.supply.fresh_var();
        let params = self.tree.list([var]);
        let lambda = self.supply.fresh_lambda();
        let fun = self.tree.lambda(lambda, Clause { optional: 0, params, rest: None, body: rest });
        let code = self.tree.add(Node::Lambda(fun));
        let joined = self.tree.list([(join, code)]);
        let mut node = Node::Let(joined, init);
        if index > 0 {
            let inner = self.tree.add(node);
            let before = self.tree.list(binds[..index].iter().copied());
            node = Node::Let(before, inner);
        }
        self.tree.set(id, node);
        todo.extend([(rest, exit, guards), (init, Exit::Call(join, guards), guards)]);
    }

    /// Makes the value of the node at `id` go on as `exit` says.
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
