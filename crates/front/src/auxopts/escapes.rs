//! Converts escape-only `call/cc`, `call/ec`, and `call/1cc` invocations into local control flow
//! (avoiding continuation capture):
//!
//! ```text
//! (call/cc (lambda (k) (let ((_ (if (bad? x) (k #f) (void)))) (work x))))
//!     =>   (let ((j (lambda (_) (work x)))) (if (bad? x) #f (j (void))))
//! ```
//!
//! Applies when the lambda takes a single plain continuation parameter `k` and every use of `k` is
//! a 1-argument call in a statement/exit position (including inside local `let`/`letrec` lambdas
//! such as `lower` loops/joins and [`unfold`](super::unfold) loops that are only called in matching
//! exit positions). Calls to an outer candidate continuation are preserved so enclosing `call/cc`
//! forms can also be converted.
//!
//! Rewriting replaces `(k v)` with `v` and splits any `let` whose initializer calls `k` by turning
//! the remainder of the `let` into a local join procedure (wrapping calls that cross guards in
//! [`Node::Outside`]). Subsequent contification turns the joins and carried lambdas into jumps.
//!
//! Soundness: no marks, handlers, or dynamic-wind winders can intervene between the call and its
//! body without introducing a non-carried lambda, so the continuation is never invoked after return
//! or more than once.

use ragwort_vm_core::Request;

use super::Form;
use crate::Prim;
use crate::Var;
use crate::hash::{HashMap, HashSet};
use crate::ir::Supply;
use crate::ir::l0::{Callee, Clause, Id, L0, Node, Span};

/// Eliminates escape-only `call/cc` invocations bottom-up so outer calls see rewritten inner bodies.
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

/// Escape continuations reachable from the current block.
#[derive(Clone, Copy)]
struct Exits<'e> {
    /// Current block's continuation parameter.
    own: Var,
    /// Continuation parameters of all candidate `call/cc` blocks (including enclosing ones).
    outer: &'e HashSet<Var>,
}

impl Exits<'_> {
    /// Returns `Some(true)` if `id` is a 1-arg call to `self.own`, `Some(false)` for an outer exit, or `None`.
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

    /// Unwraps an exit call from `id`, allowing an enclosing [`Node::Outside`] or a single-argument call to a variable (e.g. `(join (k v))`).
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

/// Returns `true` for continuation-capturing requests (`call/cc`, `call/ec`, `call/1cc`).
fn captures(request: Request) -> bool {
    matches!(request, Request::CallCc | Request::CallEc | Request::CallOneShot)
}

/// Returns the single 1-parameter clause if `id` invokes `call/cc` (directly or via a `listed` import) on a plain 1-arg lambda.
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

/// Returns all nodes in `body` (including nested lambdas) that contain an exit call.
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
/// A `let`/`letrec` of plain-parameter lambdas in statement position is carried if every reference
/// is a call in the same continuation context; groups that violate this are added to `refused` and
/// the scan repeats until fixed point.
struct Check<'t, 'id, 'gc> {
    tree: &'t L0<'id, 'gc>,
    exits: Exits<'t>,
    /// Nodes containing an exit call; `let` initializers in this set split into a new join continuation.
    breaking: &'t HashSet<Id<'id>>,
    /// First-lambda IDs of groups disqualified from carrying.
    refused: HashSet<u32>,
    /// Carried lambda variables mapped to `(group_id, continuation_id)`.
    members: HashMap<Var, (u32, u32)>,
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

    /// Allocates a fresh continuation ID.
    fn fresh(&mut self) -> u32 {
        self.ways += 1;
        self.ways
    }

    /// Returns the group ID of `binds` if eligible for carrying at `spot`.
    fn group(&self, binds: Span<'id, (Var, Id<'id>)>, spot: Spot) -> Option<u32> {
        let Spot::Statement(_) = spot else { return None };
        let first = first_lambda(self.tree, binds)?;
        if self.refused.contains(&first) {
            None
        } else {
            Some(first)
        }
    }

    /// Registers `binds` as carried group `group` with continuation `way` and queues its lambda bodies.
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

/// Returns the first lambda's ID if `binds` consists solely of single-clause plain-parameter lambdas.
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
    tree: &'r mut L0<'id, 'gc>,
    supply: &'r mut Supply,
    exits: Exits<'r>,
    breaking: &'r HashSet<Id<'id>>,
    carried: &'r Carried,
}

impl<'id> Rewrite<'_, 'id, '_> {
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

    /// Queues the bodies of carried lambda group `binds` with the group's exit destination.
    fn carry(&self, binds: Span<'id, (Var, Id<'id>)>, exit: Exit, guards: u32, todo: &mut Vec<(Id<'id>, Exit, u32)>) {
        for &(_, init) in &self.tree[binds] {
            if let Node::Lambda(fun) = self.tree[init] {
                for clause in &self.tree[self.tree[fun].clauses] {
                    todo.push((clause.body, exit, guards));
                }
            }
        }
    }

    /// Overwrites node `id` (and its source site) with `from`.
    fn replace(&mut self, id: Id<'id>, from: Id<'id>) {
        let (node, site) = (self.tree[from], self.tree.site(from));
        self.tree.set(id, node);
        self.tree.set_site(id, site);
    }

    /// Splits `let` node `id` at breaking binding `index`, wrapping the remaining bindings and body in a join lambda.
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
