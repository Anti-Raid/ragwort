//! `L1`: the compiler's copy of [`L0`](ragwort_common_front::ir::l0), which [`copy`] makes. It has the same forms, and uses a
//! node table like [`L2`](super::l2), but still contains `letrec` forms. The passes after it read only this table, so the
//! compiler can give it forms of its own without changing `L0`.

use ragwort_common_front::ir::l0::{self, L0};
use ragwort_common_front::language;
use ragwort_common_types::gc::Value;

use crate::{CompileError, Prim, Var};

language! {
    pub(crate) table L1;
    node Node {
        Quote(value: Value<'gc>),
        Ref(var: Var),
        If(test: Id<'id>, then: Id<'id>, other: Id<'id>),
        /// See [`Core::Switch`](crate::Core::Switch).
        Switch(index: Id<'id>, arms: Span<'id, Id<'id>>, other: Id<'id>),
        /// See [`Core::Guard`](crate::Core::Guard). The flag says whether the guard is traced.
        Guard(var: Var, traced: bool, body: Id<'id>, handler: Id<'id>),
        /// A call made outside the innermost guards around it, as many as the number says. It is the jump of a `Break` or a `Continue`
        /// that leaves those guards. The call is in tail position of their bodies. See [`crate::lower`].
        Outside(guards: u32, call: Id<'id>),
        Let(binds: Span<'id, (Var, Id<'id>)>, body: Id<'id>),
        Letrec(binds: Span<'id, (Var, Id<'id>)>, body: Id<'id>),
        Set(var: Var, value: Id<'id>),
        App(callee: Id<'id>, args: Span<'id, Id<'id>>),
        Lambda(fun: Fun<'id>),
        Intrinsic(prim: Prim, args: Span<'id, Id<'id>>),
        ApplyIntrinsic(prim: Prim, args: Span<'id, Id<'id>>),
    }
    functions functions: Function<'id>, Fun, function, clauses clauses: Clause<'id>;
    lists { ids: Id<'id>, binds: (Var, Id<'id>), vars: Var }
    leaves { Value<'gc>, Var, Prim, bool, u32 }
}

impl<'id, 'gc> Children<'id, 'gc> for (Var, Id<'id>) {
    fn each(self, _: &L1<'id, 'gc>, visit: &mut impl FnMut(Id<'id>)) {
        visit(self.1);
    }
}

impl<'id, 'gc> Bodies<'id, 'gc> for (Var, Id<'id>) {
    fn bodies(self, _: &L1<'id, 'gc>, _: &mut impl FnMut(Id<'id>)) {}
}

/// A lambda's function record.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Function<'id> {
    /// Distinguishes this lambda from every other in the expression being compiled.
    pub(crate) id: u32,
    /// The clauses of the function. A call runs the first one that takes its number of arguments. A lambda has one clause, and a
    /// `case-lambda` has one for each of its clauses.
    pub(crate) clauses: Span<'id, Clause<'id>>,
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

impl<'id, 'gc> L1<'id, 'gc> {
    /// Returns the positional parameters and the rest parameter of every clause of `fun`.
    pub(crate) fn params(&self, fun: Fun<'id>) -> impl Iterator<Item = Var> + '_ {
        self[self[fun].clauses].iter().flat_map(move |clause| self[clause.params].iter().copied().chain(clause.rest))
    }

    /// Returns the clause of `fun`, if it has exactly one.
    #[allow(dead_code)]
    pub(crate) fn single(&self, fun: Fun<'id>) -> Option<Clause<'id>> {
        match self[self[fun].clauses] {
            [clause] => Some(clause),
            _ => None,
        }
    }
}

/// Copies `L0` forms into an empty table. The nodes, functions and list elements keep their order, so each keeps its position: a
/// node of `L0` and its copy have the same [`Id::index`].
impl<'id, 'gc> L1<'id, 'gc> {
    /// Copies the `L0` form `from`, whose root is `root`, into this empty table, and returns the root's ID here.
    ///
    /// Returns [`CompileError::Unexpanded`] if `from` holds a node that the front end expands before a back end sees the form.
    pub(crate) fn copy(&mut self, from: &L0<'_, 'gc>, root: l0::Id<'_>) -> Result<Id<'id>, CompileError> {
        for &from_node in from.nodes() {
            self.nodes.push(Self::copied_node(from_node)?);
        }
        self.sites.extend_from_slice(from.sites());
        for function in from.functions() {
            self.functions.push(Function { id: function.id, clauses: Self::copied_span(function.clauses) });
        }
        for clause in from.items::<l0::Clause<'_>>() {
            let l0::Clause { optional, params, rest, body } = *clause;
            self.clauses.push(Clause { optional, params: Self::copied_span(params), rest, body: Self::copied_id(body) });
        }
        for &item in from.items::<l0::Id<'_>>() {
            self.ids.push(Self::copied_id(item));
        }
        for &(var, value) in from.items::<(Var, l0::Id<'_>)>() {
            self.binds.push((var, Self::copied_id(value)));
        }
        self.vars.extend_from_slice(from.items::<Var>());
        Ok(Self::copied_id(root))
    }

    fn copied_id(id: l0::Id<'_>) -> Id<'id> {
        Id(id.index(), std::marker::PhantomData)
    }

    fn copied_span<T, U>(span: l0::Span<'_, T>) -> Span<'id, U> {
        let (start, len) = span.range();
        Span { start, len, of: std::marker::PhantomData }
    }

    fn copied_node(node: l0::Node<'_, 'gc>) -> Result<Node<'id, 'gc>, CompileError> {
        Ok(match node {
            l0::Node::Quote(value) => Node::Quote(value),
            l0::Node::Ref(var) => Node::Ref(var),
            l0::Node::If(test, then, other) => Node::If(Self::copied_id(test), Self::copied_id(then), Self::copied_id(other)),
            l0::Node::Switch(index, arms, other) => Node::Switch(Self::copied_id(index), Self::copied_span(arms), Self::copied_id(other)),
            l0::Node::Guard(var, traced, body, handler) => Node::Guard(var, traced, Self::copied_id(body), Self::copied_id(handler)),
            l0::Node::Outside(guards, call) => Node::Outside(guards, Self::copied_id(call)),
            l0::Node::Let(binds, body) => Node::Let(Self::copied_span(binds), Self::copied_id(body)),
            l0::Node::Letrec(binds, body) => Node::Letrec(Self::copied_span(binds), Self::copied_id(body)),
            l0::Node::Set(var, value) => Node::Set(var, Self::copied_id(value)),
            l0::Node::App(callee, args) => Node::App(Self::copied_id(callee), Self::copied_span(args)),
            l0::Node::Lambda(fun) => Node::Lambda(Fun(fun.index(), std::marker::PhantomData)),
            l0::Node::Intrinsic(prim, args) => Node::Intrinsic(prim, Self::copied_span(args)),
            l0::Node::ApplyIntrinsic(prim, args) => Node::ApplyIntrinsic(prim, Self::copied_span(args)),
            l0::Node::OptionalLambda(..) | l0::Node::KeywordApp(..) => return Err(CompileError::Unexpanded),
        })
    }
}
