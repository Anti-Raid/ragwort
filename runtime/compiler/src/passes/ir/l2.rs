//! `L2`: the node-table IR produced by `letrec` fixing and optimized by cp0. Similar to
//! [`L3`](super::l3), but without joins; assignment lowering converts it to L3.

use crate::front::ir::language;
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::table::Shape;
use ragwort_common_core::objects::{StructType, StructTypeFields};
use ragwort_common_intrinsics::Intrinsic;

use crate::passes::{Prim, SlotOp, Var};

language! {
    pub(crate) table L2;
    node Node {
        Quote(value: Value<'gc>),
        Ref(var: Var),
        If(test: Id<'id>, then: Id<'id>, other: Id<'id>),
        /// See [`Core::Switch`](crate::passes::Core::Switch).
        Switch(index: Id<'id>, arms: Span<'id, Id<'id>>, other: Id<'id>),
        Seq(first: Id<'id>, second: Id<'id>),
        /// See [`Core::Guard`](crate::passes::Core::Guard). The flag says whether the guard is traced.
        Guard(var: Var, traced: bool, body: Id<'id>, handler: Id<'id>),
        /// A call made outside the innermost guards around it, as many as the number says. It is the jump of a `Break` or a `Continue`
        /// that leaves those guards. The call is in tail position of their bodies. See [`crate::passes::lower`].
        Outside(guards: u32, call: Id<'id>),
        Let(binds: Span<'id, Bind<'id>>, body: Id<'id>),
        /// Assigns a variable and evaluates to void.
        Set(var: Var, value: Id<'id>),
        App(callee: Id<'id>, args: Span<'id, Id<'id>>),
        Lambda(fun: Fun<'id>),
        Intrinsic(prim: Prim, args: Span<'id, Id<'id>>),
        ApplyIntrinsic(prim: Prim, args: Span<'id, Id<'id>>),
    }
    functions functions: Function<'id>, Fun, function, clauses clauses: Clause<'id>;
    lists { ids: Id<'id>, binds: Bind<'id>, groups: (Var, Fun<'id>), vars: Var }
    leaves { Value<'gc>, Var, Prim, bool, u32 }
}

/// A [`Node::Let`] binding, visible to subsequent bindings and the body.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Bind<'id> {
    Val(Var, Id<'id>),
    /// A mutually recursive function group, with every function visible in every body.
    Fix(Span<'id, (Var, Fun<'id>)>),
}

impl<'gc> Node<'_, 'gc> {
    /// Returns the value of the node if it is a constant.
    pub(crate) fn quoted(self) -> Option<Value<'gc>> {
        match self {
            Node::Quote(value) => Some(value),
            _ => None,
        }
    }
}

impl<'id, 'gc> Children<'id, 'gc> for Bind<'id> {
    fn each(self, _: &L2<'id, 'gc>, visit: &mut impl FnMut(Id<'id>)) {
        if let Bind::Val(_, init) = self {
            visit(init);
        }
    }
}

impl<'id, 'gc> Bodies<'id, 'gc> for Bind<'id> {
    fn bodies(self, tree: &L2<'id, 'gc>, visit: &mut impl FnMut(Id<'id>)) {
        if let Bind::Fix(group) = self {
            for &(_, fun) in &tree[group] {
                for clause in &tree[tree[fun].clauses] {
                    visit(clause.body);
                }
            }
        }
    }
}

/// A lambda's function record.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Function<'id> {
    /// Distinguishes this lambda from every other in the expression being compiled.
    pub(crate) id: u32,
    /// The clauses of the function. A call runs the first one that takes its number of arguments. A lambda has one clause, and a
    /// `case-lambda` has one for each of its clauses.
    pub(crate) clauses: Span<'id, Clause<'id>>,
    /// Whether cp0 made the function as a branch join (see `Cp0::split_other`): a function of no parameters that the branches of an
    /// `if` call in place of their shared `else`. Copies and templates keep the mark, so cp0 keeps the calls of a join as calls,
    /// which contification makes jumps.
    pub(crate) join: bool,
}

/// A clause of a [`Function`]: its parameters and its body.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Clause<'id> {
    /// Number of trailing entries in `params` that a call may omit.
    pub(crate) optional: u32,
    pub(crate) params: Span<'id, Var>,
    /// Receives the arguments past `params` as a list, if any.
    pub(crate) rest: Option<Var>,
    pub(crate) body: Id<'id>,
}

impl<'id, 'gc> L2<'id, 'gc> {
    /// Returns the clause of `fun`, if it has exactly one.
    #[allow(dead_code)]
    pub(crate) fn single(&self, fun: Fun<'id>) -> Option<Clause<'id>> {
        match self[self[fun].clauses] {
            [clause] => Some(clause),
            _ => None,
        }
    }
}

impl<'id, 'gc> L2<'id, 'gc> {
    /// Returns the variables introduced by `bind`.
    pub(crate) fn vars(&self, bind: Bind<'id>) -> impl Iterator<Item = Var> + '_ {
        let (one, group) = match bind {
            Bind::Val(var, _) => (Some(var), &[][..]),
            Bind::Fix(group) => (None, &self[group]),
        };
        one.into_iter().chain(group.iter().map(|&(var, _)| var))
    }

    /// Returns the index of the clause of `fun` that a call with `argc` arguments runs: the first one that takes them.
    pub(crate) fn clause_taking(&self, fun: Fun<'id>, argc: usize) -> Option<usize> {
        self[self[fun].clauses].iter().position(|&clause| self.takes(clause, argc))
    }

    /// Returns whether `clause` takes `argc` arguments.
    pub(crate) fn takes(&self, clause: Clause<'id>, argc: usize) -> bool {
        let most = self[clause.params].len();
        let least = most - clause.optional as usize;
        match clause.rest {
            None => (least..=most).contains(&argc),
            Some(_) => argc >= least,
        }
    }

    /// Returns the positional parameters and the rest parameter of every clause of `fun`.
    pub(crate) fn params(&self, fun: Fun<'id>) -> impl Iterator<Item = Var> + '_ {
        self[self[fun].clauses].iter().flat_map(move |clause| self.clause_params(*clause))
    }

    /// Returns the positional parameters and the rest parameter of `clause`.
    pub(crate) fn clause_params(&self, clause: Clause<'id>) -> impl Iterator<Item = Var> + '_ {
        self[clause.params].iter().copied().chain(clause.rest)
    }

    /// Recognizes `(make-struct 'type v ...)` with a constant struct type and the correct field count.
    /// Returns the type and arguments, including the type argument, when the call cannot fault.
    pub(crate) fn made_struct(&self, mc: &Mutation<'gc>, id: Id<'id>) -> Option<(Gc<'gc, StructType>, Span<'id, Id<'id>>)> {
        let Node::Intrinsic(Prim::Intrinsic(Intrinsic::MakeStruct), args) = self[id] else { return None };
        let (&kind, values) = self[args].split_first()?;
        let Node::Quote(kind) = self[kind] else { return None };
        let kind = kind.downcast::<StructType>(mc)?;
        if kind.fields(mc) as usize == values.len() {
            Some((kind, args))
        } else {
            None
        }
    }

    /// Returns whether `id` makes a new table from a shape, and the arguments that make it: `(make-shaped-table shape value ...)` with a
    /// constant shape and one value for each of its keys. The first argument is the shape. The table can also be frozen at once, as
    /// `(table-freeze! (make-shaped-table ...))`; the flag says so. Making such a table cannot fault, and freezing a table that nothing
    /// else holds changes nothing that a program can see.
    pub(crate) fn made_table(&self, mc: &Mutation<'gc>, id: Id<'id>) -> Option<(bool, Span<'id, Id<'id>>)> {
        let (frozen, made) = match self[id] {
            Node::Intrinsic(Prim::Intrinsic(Intrinsic::TableFreeze), args) => match self[args] {
                [made] => (true, made),
                _ => return None,
            },
            _ => (false, id),
        };
        let Node::Intrinsic(Prim::Intrinsic(Intrinsic::MakeShapedTable), args) = self[made] else { return None };
        let (&shape, values) = self[args].split_first()?;
        let Node::Quote(shape) = self[shape] else { return None };
        if Shape::of(shape)?.len(mc) != values.len() {
            return None;
        }
        Some((frozen, args))
    }

    /// Returns whether evaluating `id` cannot fault or cause side effects.
    pub(crate) fn is_pure(&self, mc: &Mutation<'gc>, id: Id<'id>) -> bool {
        // Most nodes asked about are leaves; they need no work list.
        match self[id] {
            Node::Quote(_) | Node::Ref(_) | Node::Lambda(_) | Node::Intrinsic(Prim::Slot(SlotOp::Load, _), _) => return true,
            Node::Set(..) | Node::App(..) | Node::Outside(..) | Node::ApplyIntrinsic(..) => return false,
            _ => {}
        }
        let mut todo = vec![id];
        while let Some(id) = todo.pop() {
            let args = match self[id] {
                Node::Quote(_) | Node::Ref(_) | Node::Lambda(_) | Node::Intrinsic(Prim::Slot(SlotOp::Load, _), _) => continue,
                Node::Seq(first, second) => {
                    todo.extend([first, second]);
                    continue;
                }
                Node::If(test, then, other) => {
                    todo.extend([test, then, other]);
                    continue;
                }
                Node::Switch(..) | Node::Let(..) => {
                    self.children(id, |child| todo.push(child));
                    continue;
                }
                // A pure body raises nothing, so the handler never runs.
                Node::Guard(_, _, body, _) => {
                    todo.push(body);
                    continue;
                }
                // `values` gives one value only with one argument. With any other number it fails where one value is read.
                Node::Intrinsic(Prim::Values, args) if self[args].len() != 1 => return false,
                Node::Intrinsic(prim @ (Prim::Intrinsic(_) | Prim::Machine(_) | Prim::Values | Prim::Taken | Prim::Host { .. }), args) if prim.is_discardable() => args,
                Node::Intrinsic(_, args) if self.made_struct(mc, id).is_some() => args,
                // A new table from a shape, frozen or not. Its values are the arguments that remain to check.
                Node::Intrinsic(..) if let Some((_, args)) = self.made_table(mc, id) => args,
                Node::Set(..) | Node::App(..) | Node::Outside(..) | Node::Intrinsic(..) | Node::ApplyIntrinsic(..) => return false,
            };
            todo.extend(&self[args]);
        }
        true
    }

    /// Returns whether any normal return value of `id` is guaranteed not to be false (`#f`, `#nil` or `#none`).
    pub(crate) fn is_always_truthy(&self, id: Id<'id>) -> bool {
        let mut todo = vec![id];
        while let Some(id) = todo.pop() {
            let truthy = match self[id] {
                Node::Quote(value) => value.is_true(),
                Node::Lambda(_) | Node::Set(..) => true,
                Node::Intrinsic(prim @ (Prim::Intrinsic(_) | Prim::Machine(_)), _) => prim.is_always_truthy(),
                Node::Seq(_, last) | Node::Let(_, last) => {
                    todo.push(last);
                    true
                }
                Node::If(_, then, other) | Node::Guard(_, _, then, other) => {
                    todo.extend([then, other]);
                    true
                }
                Node::Switch(_, arms, other) => {
                    todo.extend(&self[arms]);
                    todo.push(other);
                    true
                }
                Node::Ref(_) | Node::App(..) | Node::Outside(..) | Node::Intrinsic(..) | Node::ApplyIntrinsic(..) => false,
            };
            if !truthy {
                return false;
            }
        }
        true
    }

    /// Panics if the tree rooted at `root` is malformed. Used by debug-build checks.
    #[cfg(debug_assertions)]
    pub(crate) fn check(&self, root: Id<'id>) {
        if let Err(error) = self.verify(root) {
            panic!("malformed L2: {error}");
        }
    }

    /// Checks the tree and function bodies reachable from `root`. Each reachable node and function must
    /// have one parent; each variable must have one binding and be referenced only within its lexical
    /// scope. Unreachable nodes are ignored.
    #[cfg(debug_assertions)]
    pub(crate) fn verify(&self, root: Id<'id>) -> Result<(), String> {
        use crate::passes::hash::HashSet;

        enum Task<'id> {
            Expr(Id<'id>),
            Function(Fun<'id>),
            Bind(Var),
            Unbind(Var),
        }
        let mut owned = vec![false; self.nodes.len()];
        let mut funs = vec![false; self.functions.len()];
        let mut bound = HashSet::default();
        let mut locals = HashSet::default();
        let mut todo = vec![Task::Expr(root)];
        let mut then = Vec::new();
        while let Some(task) = todo.pop() {
            match task {
                Task::Bind(var) => {
                    if !bound.insert(var) {
                        return Err(format!("{var:?} is bound twice"));
                    }
                    locals.insert(var);
                }
                Task::Unbind(var) => _ = locals.remove(&var),
                Task::Function(fun) => {
                    if std::mem::replace(&mut funs[fun.0 as usize], true) {
                        return Err(format!("{fun:?} has two parents"));
                    }
                    for clause in &self[self[fun].clauses] {
                        if clause.optional as usize > self[clause.params].len() {
                            return Err(format!("{fun:?} has more optional parameters than parameters"));
                        }
                        todo.extend(self.clause_params(*clause).map(Task::Unbind));
                        todo.push(Task::Expr(clause.body));
                        todo.extend(self.clause_params(*clause).map(Task::Bind));
                    }
                }
                Task::Expr(id) => {
                    if std::mem::replace(&mut owned[id.0 as usize], true) {
                        return Err(format!("{id:?} has two parents"));
                    }
                    if let Node::Ref(var) | Node::Set(var, _) = self[id]
                        && !locals.contains(&var)
                    {
                        return Err(format!("{id:?}, {:?}, refers to what isn't in scope", self[id]));
                    }
                    match self[id] {
                        Node::Let(binds, body) => {
                            for &bind in &self[binds] {
                                match bind {
                                    Bind::Val(var, init) => then.extend([Task::Expr(init), Task::Bind(var)]),
                                    Bind::Fix(group) => {
                                        then.extend(self[group].iter().map(|&(var, _)| Task::Bind(var)));
                                        then.extend(self[group].iter().map(|&(_, fun)| Task::Function(fun)));
                                    }
                                }
                            }
                            then.push(Task::Expr(body));
                            for &bind in &self[binds] {
                                then.extend(self.vars(bind).map(Task::Unbind));
                            }
                        }
                        Node::Lambda(fun) => then.push(Task::Function(fun)),
                        Node::Guard(var, _, body, handler) => then.extend([Task::Expr(body), Task::Bind(var), Task::Expr(handler), Task::Unbind(var)]),
                        _ => self.children(id, |child| then.push(Task::Expr(child))),
                    }
                    todo.extend(then.drain(..).rev());
                }
            }
        }
        Ok(())
    }
}
