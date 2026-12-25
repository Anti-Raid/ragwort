//! `L0`: lexical core forms after module variables have been lowered to slot operations. It is what
//! the `lower` pass makes of a top-level form, and what every back end reads. It still contains `letrec` forms.
//!
//! A call is kept as written. If its callee is a module variable or an import, the call is also listed as a [`Call`].
//!
//! `lower` keeps [`Node::OptionalLambda`] as it is written. A checker reads it so. The `params` pass then expands it into plain
//! nodes, before any other pass runs. A back end never sees it.

use ragwort_common_types::gc::Value;

use crate::front::module::Import;
use crate::front::{Prim, Var};

use super::language;

language! {
    pub table L0;
    node Node {
        Quote(value: Value<'gc>),
        Ref(var: Var),
        If(test: Id<'id>, then: Id<'id>, other: Id<'id>),
        /// See [`Core::Switch`](crate::front::Core::Switch).
        Switch(index: Id<'id>, arms: Span<'id, Id<'id>>, other: Id<'id>),
        /// See [`Core::Guard`](crate::front::Core::Guard). The flag says whether the guard is traced.
        Guard(var: Var, traced: bool, body: Id<'id>, handler: Id<'id>),
        /// A call made outside the innermost guards around it, as many as the number says. It is the jump of a `Break` or a `Continue`
        /// that leaves those guards. The call is in tail position of their bodies. See the `lower` pass.
        Outside(guards: u32, call: Id<'id>),
        Let(binds: Span<'id, (Var, Id<'id>)>, body: Id<'id>),
        Letrec(binds: Span<'id, (Var, Id<'id>)>, body: Id<'id>),
        Set(var: Var, value: Id<'id>),
        App(callee: Id<'id>, args: Span<'id, Id<'id>>),
        Lambda(fun: Fun<'id>),
        /// A lambda with optional parameters. See [`Core::OptionalLambda`](crate::front::Core::OptionalLambda). The function's parameters
        /// are those of the formals, in the order written. It has no optional parameters of its own.
        OptionalLambda(fun: Fun<'id>, formals: Span<'id, Formal<'id>>),
        Intrinsic(prim: Prim, args: Span<'id, Id<'id>>),
        ApplyIntrinsic(prim: Prim, args: Span<'id, Id<'id>>),
    }
    functions functions: Function<'id>, Fun, function, clauses clauses: Clause<'id>;
    lists { ids: Id<'id>, binds: (Var, Id<'id>), vars: Var, formals: Formal<'id> }
    leaves { Value<'gc>, Var, Prim, bool, u32 }
}

impl<'id, 'gc> Children<'id, 'gc> for (Var, Id<'id>) {
    fn each(self, _: &L0<'id, 'gc>, visit: &mut impl FnMut(Id<'id>)) {
        visit(self.1);
    }
}

impl<'id, 'gc> Bodies<'id, 'gc> for (Var, Id<'id>) {
    fn bodies(self, _: &L0<'id, 'gc>, _: &mut impl FnMut(Id<'id>)) {}
}

/// The default of one parameter of a [`Node::OptionalLambda`]. The default is code of the lambda: it runs when a call omits the
/// argument, after the defaults of the parameters before it.
#[derive(Clone, Copy, Debug)]
pub struct Formal<'id> {
    pub default: Option<Id<'id>>,
}

impl<'id, 'gc> Children<'id, 'gc> for Formal<'id> {
    fn each(self, _: &L0<'id, 'gc>, _: &mut impl FnMut(Id<'id>)) {}
}

impl<'id, 'gc> Bodies<'id, 'gc> for Formal<'id> {
    fn bodies(self, _: &L0<'id, 'gc>, visit: &mut impl FnMut(Id<'id>)) {
        if let Some(default) = self.default {
            visit(default);
        }
    }
}

/// A call whose callee names a module variable or an import. See the [module docs](self).
#[derive(Clone, Copy)]
pub struct Call<'id, 'gc> {
    /// The [`Node::App`] of the call.
    pub at: Id<'id>,
    pub callee: Callee<'gc>,
}

/// What the callee of a [`Call`] names.
#[derive(Clone, Copy)]
pub enum Callee<'gc> {
    /// A variable of the module being compiled, by slot.
    Variable(u32),
    Import(Import<'gc>),
}

/// A lambda's function record.
#[derive(Clone, Copy, Debug)]
pub struct Function<'id> {
    /// Distinguishes this lambda from every other in the expression being compiled.
    pub id: u32,
    /// The clauses of the function. A call runs the first one that takes its number of arguments. A lambda has one clause, and a
    /// `case-lambda` has one for each of its clauses.
    pub clauses: Span<'id, Clause<'id>>,
}

impl<'id, 'gc> L0<'id, 'gc> {
    /// Adds a function with the one clause `clause`, and returns it.
    pub fn lambda(&mut self, id: u32, clause: Clause<'id>) -> Fun<'id> {
        let clauses = self.list([clause]);
        self.function(Function { id, clauses })
    }

    /// Returns the clause of `fun`, if it has exactly one.
    pub fn single(&self, fun: Fun<'id>) -> Option<Clause<'id>> {
        match self[self[fun].clauses] {
            [clause] => Some(clause),
            _ => None,
        }
    }
}

/// A clause of a [`Function`]: its parameters and its body.
#[derive(Clone, Copy, Debug)]
pub struct Clause<'id> {
    /// Number of trailing entries in `params` that a call may omit.
    pub optional: u32,
    pub params: Span<'id, Var>,
    /// Receives the arguments past `params` as a list, if any.
    pub rest: Option<Var>,
    pub body: Id<'id>,
}
