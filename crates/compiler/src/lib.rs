//! A Chez-style micropass compiler compiling [`Core`] forms into [`ragwort_vm`] [`Bytecode`](ragwort_vm::objects::Bytecode).
//!
//! Each pass either optimizes code within an intermediate representation or simplifies the grammar by
//! eliminating forms:
//! 0. `unfold`: Replaces each call of an import whose template holds local procedures, such as the loop of `for-each`, with the
//!    template's body. It works on [`Core`], so a loop that calls a lambda argument becomes a loop in the caller.
//! 1. `lower`: Validates [`Core`] AST structures and lowers module-level variable references (`Place::Slot`)
//!    into slot primitives, producing `L1`.
//! 2. `letrec`: Implements Waddell–Sarkar–Dybvig `letrec` / `letrec*` fixing (`L1 -> L2`), transforming
//!    `Letrec` blocks into flat, sequential `Let` bindings of values and `Fix` groups (strongly connected
//!    components of unassigned mutually recursive lambdas) to prevent deep nesting of definitions.
//! 3. `cp0`: A source-level optimizer (`L2 -> L2`) performing copy and constant propagation, pure intrinsic
//!    constant folding, beta-reduction, local procedure inlining, conditional branch simplification, and dead-binding elimination.
//! 4. `assign`: Performs assignment conversion (`L2 -> L3`) in two phases around `contify`. The first phase lowers
//!    `L2` to `L3` and keeps each `Set`. The second phase, which runs after contification, moves a mutated variable
//!    into an explicit heap box (`MakeBox`, `Unbox`, `SetBox`) only if it cannot stay in a frame register, for
//!    example because a closure captures it. Every other mutated variable stays in its register.
//! 5. `contify`: Contification pass (`L3 -> L3`), converting local functions whose calls all return to the same
//!    point (including self-recursive loops) into in-frame control-flow joins (`L3::Join` / `L3::Jump`).
//! 6. `closure`: Closure conversion (`L3 -> L4`), resolving lexical variable references into [`ir::VarRef::Local`]
//!    versus [`ir::VarRef::Upvalue`] and computing each closure's upvalue capture table.
//! 7. `l5`: Lowers each function into a control flow graph of basic blocks in SSA form (`L4 -> L5`). Debug builds
//!    verify SSA and block invariants across all compiled functions.
//! 8. `select`: Chooses the VM instruction of every operation and the order of the blocks (`L5 -> L6`). It gives
//!    constant operands to the instructions that take them, numbers the table hints, and fuses a test into the
//!    branch on its result and an intrinsic into the return of its result.
//! 9. `allocate`: Assigns a frame register or a spill slot to every value of an `L6` function.
//! 10. `emit`: Writes the bytecode of an allocated `L6` function (`L6 -> Closure`): staged call arguments, parallel
//!     moves, jump offsets, constants and the position table.
//!
//! Four optimizations run between these passes without changing the representation: `locals` replaces local
//! structs with their fields and `letrec::prune` removes the bindings left unused, both on `L2` after `cp0`,
//! `merge` replaces redundant reads and calls with earlier values on `L5` before `select`, and `licm` then moves
//! code that gives the same value in every round of a loop to before the loop.
//!
//! Each IR is represented as a flat arena table of nodes. Every pass following `lower` processes expressions
//! iteratively using its own explicit work stack, preventing machine call stack exhaustion regardless of expression
//! nesting or inlining depth. In debug builds, invariant assertions validate the IR tables produced by each pass.

mod allocate;
mod assign;
mod closure;
mod contify;
mod cp0;
mod emit;
mod hash;
pub mod ir;
pub mod keyword;
mod l5;
mod l6;
mod letrec;
mod licm;
mod locals;
mod lower;
mod merge;
pub mod module;
mod select;
pub mod steps;
pub mod structs;
mod unfold;

#[cfg(test)]
#[path = "tests/compile.rs"]
mod tests;

use std::fmt;

use ragwort_alloc::Arena;

use ragwort_types::Wire;
use ragwort_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_types::symbol::Keyword;
use ragwort_types::syntax::SyntaxSpan;
use ragwort_types::vector::AnyVector;
use ragwort_vm::objects::{Module, ModuleFields};
use ragwort_vm::{HostDef, Intrinsic, Request};

/// A local variable identifier, numbered uniquely by the expander so no two bindings share the same ID.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Var(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Local(Var),
    /// A reference to module variable slot `slot`. If `checked` is false, the front end has verified
    /// that the slot is already defined wherever this code executes, and any [`Core::Set`] targeting it
    /// acts as its initialization.
    Slot { slot: u32, checked: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Prim {
    Intrinsic(Intrinsic),
    Request(Request),
    /// An invocation of a host function defined in the enclosing module's static host table.
    Host(&'static HostDef),
    /// An access to module variable slot `slot`, lowered from a [`Place::Slot`].
    Slot(SlotOp, u32),
}

/// The operation performed by a [`Prim::Slot`]: load operations take 0 arguments, while store operations
/// take 1 argument (the value to write). Checked variants raise an error at runtime if the slot is uninitialized.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum SlotOp {
    Load,
    LoadChecked,
    Store,
    StoreChecked,
}

impl SlotOp {
    /// Returns the argument arity expected by this slot operation.
    pub fn arity(self) -> usize {
        match self {
            SlotOp::Load | SlotOp::LoadChecked => 0,
            SlotOp::Store | SlotOp::StoreChecked => 1,
        }
    }
}

/// A parameter of an [`OptionalLambda`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Formal<'gc> {
    pub var: Var,
    /// The keyword of a keyword parameter, or `None` for a positional parameter.
    pub keyword: Option<Keyword<'gc>>,
    /// The default value expression, or `None` if the parameter is required. The default is evaluated inside the procedure when a call omits the argument. It may refer to the parameters written before this one.
    pub default: Option<Core<'gc>>,
}

/// A lambda with optional or keyword parameters, as Racket's `lambda` takes them.
///
/// For `(lambda (a [b 2] #:k [k 3] . rest) body)`, `params` holds `a`, `b` and `k` in written order:
///
/// - `a` has no default, so it is required.
/// - `b` has a default, so it is an optional positional parameter. A required positional parameter must not follow an optional one.
/// - `k` is a keyword parameter. A call passes it as `#:k value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionalLambda<'gc> {
    /// A unique identifier, like [`Lambda::id`]. The plain lambda that the compiler builds from this one uses it.
    pub id: u32,
    pub params: Vec<Formal<'gc>>,
    /// An optional rest parameter that receives any excess positional arguments as a list.
    pub rest: Option<Var>,
    pub body: Box<Core<'gc>>,
    /// The procedure's name, as in [`Lambda::name`].
    pub name: Option<Value<'gc>>,
    /// The position of the definition, as in [`Lambda::at`].
    pub at: Option<Position<'gc>>,
}

/// One argument of a [`Core::KeywordApp`]. `keyword` is `None` for a positional argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg<'gc> {
    pub keyword: Option<Keyword<'gc>>,
    pub value: Core<'gc>,
}

/// A position in source text: the source it belongs to, as the value of a [`SyntaxSource`](ragwort_types::syntax::SyntaxSource), and a byte offset into that source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position<'gc> {
    pub source: Value<'gc>,
    pub offset: u32,
}

impl<'gc> Position<'gc> {
    /// Returns the position where `span` starts, or `None` for a span that belongs to no source.
    pub fn of(mc: &Mutation<'gc>, span: SyntaxSpan<'gc>) -> Option<Self> {
        Some(Self { source: span.source()?.value(mc), offset: span.start() })
    }
}

impl<'gc> Core<'gc> {
    /// Returns the source position of this expression, if it is a call or a built-in operation that has one.
    pub fn position(&self) -> Option<Position<'gc>> {
        match self {
            Core::App(_, _, at) | Core::Intrinsic(_, _, at) | Core::ApplyIntrinsic(_, _, at) | Core::KeywordApp(_, _, at) => *at,
            Core::Unfolded(unfolded) => unfolded.at,
            _ => None,
        }
    }
}

/// A lambda expression in the [`Core`] AST.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lambda<'gc> {
    /// A unique identifier distinguishing this lambda from all others within the compilation unit.
    pub id: u32,
    /// The number of trailing parameters in `params` that callers may omit, which default to
    /// [`Value::UNSUPPLIED`](ragwort_types::gc::Value::UNSUPPLIED).
    pub optional: u32,
    pub params: Vec<Var>,
    /// An optional rest parameter that receives any excess arguments as a list.
    pub rest: Option<Var>,
    pub body: Box<Core<'gc>>,
    /// The symbol the lambda is bound to by the definition or binding form that created it, if any. Error reports show it as the procedure's name.
    pub name: Option<Value<'gc>>,
    /// The position where the lambda's source form starts, if a front end read it from source. Error reports show it as the procedure's location.
    pub at: Option<Position<'gc>>,
}

/// A `case-lambda` expression in the [`Core`] AST: a procedure with several clauses. A call runs the first clause that takes the number of arguments
/// of the call. A call with a number that no clause takes is an arity error.
///
/// A clause is a lambda without optional parameters. The compiler makes one procedure of all the clauses. The procedure takes as many arguments as the
/// widest clause, and the code at its start goes to the clause for the number that it got.
///
/// A clause can have any number of parameters. If the widest clause does not fit the parameter registers of a frame, the procedure takes its
/// arguments as a list instead, counts them, and applies the clause. That is slower, and its arity error does not say which numbers it takes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseLambda<'gc> {
    /// A unique identifier, as [`Lambda::id`]. Each clause has an identifier of its own too.
    pub id: u32,
    pub clauses: Vec<Lambda<'gc>>,
    /// The symbol the procedure is bound to, as [`Lambda::name`].
    pub name: Option<Value<'gc>>,
    /// The position where the form starts, as [`Lambda::at`].
    pub at: Option<Position<'gc>>,
}

/// The parts of a [`Core::Guard`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Guard<'gc> {
    /// The variable that holds the raised value in the handler.
    pub var: Var,
    pub body: Core<'gc>,
    pub handler: Core<'gc>,
    /// Whether a value that this guard catches gets a traceback when it is raised. `#:no-traceback` clears it.
    pub traced: bool,
}

/// A call of an imported procedure that the compiler replaced with the body of the procedure's template. See [`Core::Unfolded`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unfolded<'gc> {
    /// The name of the procedure, a symbol. A traceback shows it for an error in the body.
    pub name: Value<'gc>,
    /// The file that defines the procedure, as a string, and the line where its definition starts, if known.
    pub origin: Option<(Value<'gc>, u32)>,
    pub body: Box<Core<'gc>>,
    /// The position of the call, as for [`Core::App`].
    pub at: Option<Position<'gc>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Core<'gc> {
    Quote(Value<'gc>),
    Ref(Place),
    If(Box<Core<'gc>>, Box<Core<'gc>>, Box<Core<'gc>>),
    /// `Switch(index, arms, default)` evaluates `index`. If it is the fixnum `k`, and `k` is a position in `arms`, the switch
    /// evaluates arm `k`. Otherwise it evaluates `default`. The node reaches the back end, which jumps to the arm by a table. See
    /// [`Op::Switch`](ragwort_vm::Op::Switch).
    Switch(Box<Core<'gc>>, Vec<Core<'gc>>, Box<Core<'gc>>),
    /// Parallel lexical bindings: none of the bound `Var`s are in scope within the initialization expressions.
    Let(Vec<(Var, Core<'gc>)>, Box<Core<'gc>>),
    /// Recursive lexical bindings (`letrec` / `letrec*`): all bound `Var`s are in scope across all
    /// initialization expressions and the body.
    Letrec(Vec<(Var, Core<'gc>)>, Box<Core<'gc>>),
    /// Mutates a local variable or module slot; evaluates to `#<void>`.
    Set(Place, Box<Core<'gc>>),
    /// Calls a procedure with arguments. The last field is the source position of the call, which error reports use. It is `None` for a call that a front end or the compiler generated.
    App(Box<Core<'gc>>, Vec<Core<'gc>>, Option<Position<'gc>>),
    Lambda(Lambda<'gc>),
    /// A procedure with several clauses. See [`CaseLambda`].
    CaseLambda(CaseLambda<'gc>),
    /// Applies a built-in operation to arguments. The last field is the source position, as for `App`.
    Intrinsic(Prim, Vec<Core<'gc>>, Option<Position<'gc>>),
    /// Invokes an intrinsic whose final argument is a list that is spread into remaining arguments, analogous to `apply`. The last field is the source position, as for `App`.
    ApplyIntrinsic(Prim, Vec<Core<'gc>>, Option<Position<'gc>>),
    /// A lambda with optional or keyword parameters. The compiler turns it into a plain lambda that evaluates the defaults. If any parameter has a keyword, the compiler also wraps that lambda in a keyword procedure.
    OptionalLambda(OptionalLambda<'gc>),
    /// A call with keyword arguments. The arguments are in written order, which is also their evaluation order. The last field is the source position, as for `App`.
    ///
    /// If the compiler knows that the callee is a keyword procedure that accepts the arguments, the call goes directly to its core procedure. Otherwise the keywords are matched when the call runs.
    KeywordApp(Box<Core<'gc>>, Vec<Arg<'gc>>, Option<Position<'gc>>),
    /// A reference to a module-level binding by name. The symbol names a variable of the module being built, or an import. The span covers the name in the source and locates the error if the name is unbound.
    ///
    /// The compiler resolves the name. A front end therefore only has to tell local variables apart from all other names.
    Global(Value<'gc>, SyntaxSpan<'gc>),
    /// An assignment to a module variable by name. The fields are the variable's name (a symbol), the new value, and the span of the name.
    SetGlobal(Value<'gc>, Box<Core<'gc>>, SyntaxSpan<'gc>),
    /// A loop. The body is evaluated again and again, until a [`Core::Break`] of the loop is evaluated. The loop then evaluates to the value of the `Break`.
    ///
    /// The variable is the label of the loop. It is a variable of its own, which no other form binds and no [`Core::Ref`] reads. [`Core::Break`] and [`Core::Continue`] name the loop by it, so they can leave or restart an outer loop from inside an inner one.
    ///
    /// # Where a break or a continue can be
    ///
    /// A `Break` or `Continue` is a statement of the loop body: after it, nothing of the body is evaluated for its value. It can be in these places, and in no others:
    ///
    /// - the body of the loop itself;
    /// - a branch of an `If` that is in such a place;
    /// - the body of a `Let` or `Letrec` that is in such a place;
    /// - the initial value of a `Let` binding, if the `Let` is in such a place. A sequence of statements is a `Let` that binds each statement to a variable nobody reads, so this is how a statement before the end of a block can leave the loop;
    /// - the body of an inner `Loop` or [`Core::Block`] that is in such a place;
    /// - the value of a `Break` that is in such a place.
    ///
    /// It cannot be in the test of an `If`, in an argument of a call, in an assigned value, or in a lambda inside the loop. The compiler rejects those with [`CompileError::Jump`].
    ///
    /// The loop runs in the frame of the procedure that contains it. Variables that the body assigns stay in registers, unless a closure captures them.
    Loop(Var, Box<Core<'gc>>),
    /// Leaves the loop or block with this label. The loop or block evaluates to the value. A front end that has no value for it passes
    /// `#<void>`. See [`Core::Loop`]. The span covers the form in the source, and locates the error if the `Break` is in a place where it
    /// cannot be.
    ///
    /// The value is evaluated where the loop or block would leave its value. If that is the tail position of a procedure, the value is in
    /// tail position too, and several values pass through.
    Break(Var, Box<Core<'gc>>, SyntaxSpan<'gc>),
    /// Starts the next round of the loop with this label. See [`Core::Loop`]. The span is as for [`Core::Break`].
    Continue(Var, SyntaxSpan<'gc>),
    /// A block. The body is evaluated once. The block evaluates to the value of the body, or to the value of a [`Core::Break`] of the
    /// block.
    ///
    /// The variable is the label of the block, as for [`Core::Loop`]. A `Break` of the block can be in the same places as a `Break` of a
    /// loop. A [`Core::Continue`] cannot name a block. The block runs in the frame of the procedure that contains it, and a `Break` of it
    /// is a jump.
    ///
    /// A front end writes an early `return` as a block around the body of the procedure, and a `Break` of the block. The compiler also
    /// turns a `call/cc` whose continuation is only called, and only where a `Break` could be, into a block.
    Block(Var, Box<Core<'gc>>),
    /// Evaluates the body. If a value is raised while the body runs, in this procedure or in a procedure that it calls, the stack goes
    /// back to this procedure. Then the handler is evaluated, with the raised value in the guard's variable. The guard's value is the
    /// value of the body, or the value of the handler.
    ///
    /// The body and the handler are code of the procedure that contains the guard. So entering a guard costs almost nothing. The
    /// body is not in tail position. A [`Core::Break`] or a [`Core::Continue`] in the body leaves the guard, if the guard is in a place
    /// where one could be. The code after the jump is not guarded.
    Guard(Box<Guard<'gc>>),
    /// A reference to a binding imported from another module. The compiler reads the value from that module. A call of an imported procedure is inlined if the procedure has an inline template.
    Import(module::Import<'gc>),
    /// The body of an inlined call. The body is evaluated in the place of the call. Front ends do not make it. The compiler makes it
    /// for a call of an import whose template holds local procedures, so that the body is part of the caller's code before lowering.
    ///
    /// Positions in the body whose source is a string are lines of the procedure's file. A traceback shows them as part of the
    /// inlined call. Other positions belong to the caller.
    Unfolded(Unfolded<'gc>),
}

impl Core<'_> {
    fn is_leaf(&self) -> bool {
        matches!(self, Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) | Core::Continue(..))
    }

    /// Extracts non-leaf child expressions from `self` and pushes them onto `out`, replacing them with leaf placeholder nodes.
    fn take_parts(&mut self, out: &mut std::vec::Vec<Self>) {
        fn take<'gc>(part: &mut Core<'gc>, out: &mut std::vec::Vec<Core<'gc>>) {
            if !part.is_leaf() {
                out.push(std::mem::replace(part, Core::Quote(Value::VOID)));
            }
        }
        match self {
            Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) | Core::Continue(..) => {}
            Core::Loop(_, body) | Core::Block(_, body) | Core::Break(_, body, _) => take(body, out),
            Core::Unfolded(unfolded) => take(&mut unfolded.body, out),
            Core::Guard(guard) => {
                take(&mut guard.body, out);
                take(&mut guard.handler, out);
            }
            Core::If(test, consequent, other) => [test, consequent, other].into_iter().for_each(|part| take(part, out)),
            Core::Switch(index, arms, other) => {
                take(index, out);
                arms.iter_mut().for_each(|arm| take(arm, out));
                take(other, out);
            }
            Core::Let(binds, body) | Core::Letrec(binds, body) => {
                binds.iter_mut().for_each(|(_, init)| take(init, out));
                take(body, out);
            }
            Core::Set(_, value) => take(value, out),
            Core::App(function, args, _) => {
                take(function, out);
                args.iter_mut().for_each(|arg| take(arg, out));
            }
            Core::SetGlobal(_, value, _) => take(value, out),
            Core::Lambda(lambda) => take(&mut lambda.body, out),
            Core::CaseLambda(case) => case.clauses.iter_mut().for_each(|clause| take(&mut clause.body, out)),
            Core::OptionalLambda(lambda) => {
                lambda.params.iter_mut().filter_map(|formal| formal.default.as_mut()).for_each(|default| take(default, out));
                take(&mut lambda.body, out);
            }
            Core::KeywordApp(function, args, _) => {
                take(function, out);
                args.iter_mut().for_each(|arg| take(&mut arg.value, out));
            }
            Core::Intrinsic(_, args, _) | Core::ApplyIntrinsic(_, args, _) => args.iter_mut().for_each(|arg| take(arg, out)),
        }
    }
}

impl<'gc> Core<'gc> {
    /// Pushes the child expressions of `self` onto `out`. Leaves are pushed too. See [`Core::assigned_names`].
    pub(crate) fn parts<'c>(&'c self, out: &mut std::vec::Vec<&'c Self>) {
        match self {
            Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) | Core::Continue(..) => {}
            Core::Loop(_, body) | Core::Block(_, body) | Core::Break(_, body, _) => out.push(body),
            Core::Unfolded(unfolded) => out.push(&unfolded.body),
            Core::Guard(guard) => out.extend([&guard.body, &guard.handler]),
            Core::If(test, consequent, other) => out.extend([&**test, &**consequent, &**other]),
            Core::Switch(index, arms, other) => {
                out.push(index);
                out.extend(arms.iter());
                out.push(other);
            }
            Core::Let(binds, body) | Core::Letrec(binds, body) => {
                out.extend(binds.iter().map(|(_, init)| init));
                out.push(body);
            }
            Core::Set(_, value) | Core::SetGlobal(_, value, _) => out.push(value),
            Core::App(function, args, _) => {
                out.push(function);
                out.extend(args.iter());
            }
            Core::Lambda(lambda) => out.push(&lambda.body),
            Core::CaseLambda(case) => out.extend(case.clauses.iter().map(|clause| &*clause.body)),
            Core::OptionalLambda(lambda) => {
                out.extend(lambda.params.iter().filter_map(|formal| formal.default.as_ref()));
                out.push(&lambda.body);
            }
            Core::KeywordApp(function, args, _) => {
                out.push(function);
                out.extend(args.iter().map(|arg| &arg.value));
            }
            Core::Intrinsic(_, args, _) | Core::ApplyIntrinsic(_, args, _) => out.extend(args.iter()),
        }
    }

    /// Pushes the child expressions of `self` onto `out`, in the order of [`Core::parts`].
    pub(crate) fn parts_mut<'c>(&'c mut self, out: &mut std::vec::Vec<&'c mut Self>) {
        match self {
            Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) | Core::Continue(..) => {}
            Core::Loop(_, body) | Core::Block(_, body) | Core::Break(_, body, _) => out.push(body),
            Core::Unfolded(unfolded) => out.push(&mut unfolded.body),
            Core::Guard(guard) => out.extend([&mut guard.body, &mut guard.handler]),
            Core::If(test, consequent, other) => out.extend([&mut **test, &mut **consequent, &mut **other]),
            Core::Switch(index, arms, other) => {
                out.push(index);
                out.extend(arms.iter_mut());
                out.push(other);
            }
            Core::Let(binds, body) | Core::Letrec(binds, body) => {
                out.extend(binds.iter_mut().map(|(_, init)| init));
                out.push(body);
            }
            Core::Set(_, value) | Core::SetGlobal(_, value, _) => out.push(value),
            Core::App(function, args, _) => {
                out.push(function);
                out.extend(args.iter_mut());
            }
            Core::Lambda(lambda) => out.push(&mut lambda.body),
            Core::CaseLambda(case) => out.extend(case.clauses.iter_mut().map(|clause| &mut *clause.body)),
            Core::OptionalLambda(lambda) => {
                out.extend(lambda.params.iter_mut().filter_map(|formal| formal.default.as_mut()));
                out.push(&mut lambda.body);
            }
            Core::KeywordApp(function, args, _) => {
                out.push(function);
                out.extend(args.iter_mut().map(|arg| &mut arg.value));
            }
            Core::Intrinsic(_, args, _) | Core::ApplyIntrinsic(_, args, _) => out.extend(args.iter_mut()),
        }
    }

    /// Returns a copy of `self`. Unlike `clone`, it copies one node at a time, so a deep expression cannot overflow the stack.
    pub(crate) fn copy(&self) -> Self {
        let mut root = self.shallow();
        let (mut sources, mut targets) = (Vec::new(), Vec::new());
        let mut todo = vec![(self, &mut root)];
        while let Some((source, target)) = todo.pop() {
            source.parts(&mut sources);
            target.parts_mut(&mut targets);
            for (source, target) in sources.drain(..).zip(targets.drain(..)) {
                *target = source.shallow();
                todo.push((source, target));
            }
        }
        root
    }

    /// Returns a copy of this node alone. Each of its child expressions is `#<void>` in the copy. See [`Core::copy`].
    fn shallow(&self) -> Self {
        fn void<'gc>() -> Box<Core<'gc>> {
            Box::new(Core::Quote(Value::VOID))
        }
        fn voids<'gc>(count: usize) -> Vec<Core<'gc>> {
            (0..count).map(|_| Core::Quote(Value::VOID)).collect()
        }
        fn lambda<'gc>(lambda: &Lambda<'gc>) -> Lambda<'gc> {
            Lambda { id: lambda.id, optional: lambda.optional, params: lambda.params.clone(), rest: lambda.rest, body: void(), name: lambda.name, at: lambda.at }
        }
        match self {
            Core::Quote(value) => Core::Quote(*value),
            Core::Ref(place) => Core::Ref(*place),
            Core::Import(import) => Core::Import(*import),
            Core::Global(name, span) => Core::Global(*name, *span),
            Core::Continue(label, span) => Core::Continue(*label, *span),
            Core::Loop(label, _) => Core::Loop(*label, void()),
            Core::Block(label, _) => Core::Block(*label, void()),
            Core::Break(label, _, span) => Core::Break(*label, void(), *span),
            Core::Unfolded(unfolded) => Core::Unfolded(Unfolded { name: unfolded.name, origin: unfolded.origin, body: void(), at: unfolded.at }),
            Core::Guard(guard) => Core::Guard(Box::new(Guard { var: guard.var, body: Core::Quote(Value::VOID), handler: Core::Quote(Value::VOID), traced: guard.traced })),
            Core::If(..) => Core::If(void(), void(), void()),
            Core::Switch(_, arms, _) => Core::Switch(void(), voids(arms.len()), void()),
            Core::Let(binds, _) => Core::Let(binds.iter().map(|&(var, _)| (var, Core::Quote(Value::VOID))).collect(), void()),
            Core::Letrec(binds, _) => Core::Letrec(binds.iter().map(|&(var, _)| (var, Core::Quote(Value::VOID))).collect(), void()),
            Core::Set(place, _) => Core::Set(*place, void()),
            Core::SetGlobal(name, _, span) => Core::SetGlobal(*name, void(), *span),
            Core::App(_, args, at) => Core::App(void(), voids(args.len()), *at),
            Core::Lambda(this) => Core::Lambda(lambda(this)),
            Core::CaseLambda(case) => Core::CaseLambda(CaseLambda { id: case.id, clauses: case.clauses.iter().map(lambda).collect(), name: case.name, at: case.at }),
            Core::OptionalLambda(optional) => {
                let mut params = Vec::with_capacity(optional.params.len());
                for formal in &optional.params {
                    let default = formal.default.as_ref().map(|_| Core::Quote(Value::VOID));
                    params.push(Formal { var: formal.var, keyword: formal.keyword, default });
                }
                Core::OptionalLambda(OptionalLambda { id: optional.id, params, rest: optional.rest, body: void(), name: optional.name, at: optional.at })
            }
            Core::KeywordApp(_, args, at) => {
                let args = args.iter().map(|arg| Arg { keyword: arg.keyword, value: Core::Quote(Value::VOID) }).collect();
                Core::KeywordApp(void(), args, *at)
            }
            Core::Intrinsic(prim, args, at) => Core::Intrinsic(*prim, voids(args.len()), *at),
            Core::ApplyIntrinsic(prim, args, at) => Core::ApplyIntrinsic(*prim, voids(args.len()), *at),
        }
    }

    /// Returns the smallest variable number and the smallest lambda ID that `self` does not use.
    pub(crate) fn unused(&self) -> (u32, u32) {
        fn above(var: Var) -> u32 {
            var.0.saturating_add(1)
        }
        let (mut vars, mut lambdas) = (0, 0);
        let mut todo = vec![self];
        while let Some(core) = todo.pop() {
            match core {
                Core::Loop(label, _) | Core::Block(label, _) => vars = vars.max(above(*label)),
                Core::Guard(guard) => vars = vars.max(above(guard.var)),
                Core::Let(binds, _) | Core::Letrec(binds, _) => vars = binds.iter().fold(vars, |most, &(var, _)| most.max(above(var))),
                Core::Lambda(lambda) => {
                    lambdas = lambdas.max(lambda.id.saturating_add(1));
                    vars = lambda.params.iter().chain(&lambda.rest).fold(vars, |most, &var| most.max(above(var)));
                }
                Core::CaseLambda(case) => {
                    lambdas = lambdas.max(case.id.saturating_add(1));
                    for clause in &case.clauses {
                        lambdas = lambdas.max(clause.id.saturating_add(1));
                        vars = clause.params.iter().chain(&clause.rest).fold(vars, |most, &var| most.max(above(var)));
                    }
                }
                Core::OptionalLambda(lambda) => {
                    lambdas = lambdas.max(lambda.id.saturating_add(1));
                    vars = lambda.params.iter().map(|formal| formal.var).chain(lambda.rest).fold(vars, |most, var| most.max(above(var)));
                }
                _ => {}
            }
            core.parts(&mut todo);
        }
        (vars, lambdas)
    }

    /// Pushes onto `out` the name of each module variable that `self` assigns by name, with [`Core::SetGlobal`].
    pub(crate) fn assigned_names(&self, out: &mut std::vec::Vec<Value<'gc>>) {
        let mut todo = vec![self];
        while let Some(core) = todo.pop() {
            if let Core::SetGlobal(name, ..) = core {
                out.push(*name);
            }
            core.parts(&mut todo);
        }
    }
}

/// Iteratively drops child subexpressions using an explicit heap stack, preventing call stack overflow
/// when deallocating deeply nested AST structures.
impl Drop for Core<'_> {
    fn drop(&mut self) {
        let mut parts = std::vec::Vec::new();
        self.take_parts(&mut parts);
        while let Some(mut part) = parts.pop() {
            part.take_parts(&mut parts);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompileError {
    /// A [`Var`] was referenced without an enclosing lexical binding in scope.
    Unbound(Var),
    /// A [`Var`] identifier was bound multiple times within the same scope.
    Rebound(Var),
    /// Multiple [`Lambda`] nodes share the same identifier `id`.
    SameLambda(u32),
    /// A [`Lambda`] specifies an optional parameter count exceeding its total parameter count.
    TooManyOptional(u32),
    /// An [`OptionalLambda`] has two parameters with the same keyword, or a required positional parameter after an optional one.
    Formals(u32),
    /// A [`Core::KeywordApp`] passes two arguments by the same keyword.
    SameKeyword,
    /// An intrinsic was invoked with an unsupported number of arguments.
    Arity { prim: Prim, expected: ragwort_vm::ExpectedArity, got: usize },
    /// The number of constants in the compilation unit exceeded the 2^32 indexable limit.
    TooManyConstants,
    /// Attempted to call a host function not registered in the target module's host table.
    UnknownHost(&'static HostDef),
    /// Attempted to access a variable slot not present in the target module.
    UnknownSlot(u32),
    /// A function needs more frame registers than are available. Its optional parameters do not fit in the parameter registers, its parameter counts cannot be encoded, or a group of mutually recursive closures is larger than the scratch registers.
    TooManyRegisters,
    /// A host function call supplied more arguments than can fit into an execution frame.
    TooManyArguments,
    /// An import is referenced where it cannot be used as a value.
    Import(module::Unusable),
    /// A module-level name is used incorrectly. The name is at bytes `start..end` of its source.
    Global { kind: GlobalError, start: u32, end: u32 },
    /// A [`Core::Break`] or [`Core::Continue`] of the loop or block with this label is in a place where it cannot be. Either no loop or block with the label encloses it in the same procedure, it is in a part of the body that is evaluated for its value, or it is a `Continue` of a block. See [`Core::Loop`]. The form is at bytes `start..end` of its source.
    Jump { label: Var, start: u32, end: u32 },
    OutOfMemory,
}

/// The kind of error in a [`Core::Global`] or [`Core::SetGlobal`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GlobalError {
    /// The module neither defines nor imports the name.
    Unbound,
    /// The name is assigned, but it is immutable: an import, a binding of a struct declaration, or a keyword procedure.
    Immutable,
    /// The name is an import that cannot be used as a value.
    Import(module::Unusable),
}

impl From<OutOfMemory> for CompileError {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<ragwort_types::Error> for CompileError {
    fn from(_: ragwort_types::Error) -> Self {
        Self::OutOfMemory
    }
}

impl fmt::Display for CompileError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Import(module::Unusable::Uninitialized) => write!(formatter, "imported binding not yet initialized"),
            Self::Import(module::Unusable::MatchOnly) => write!(formatter, "struct constructor not provided by module"),
            Self::Global { kind: GlobalError::Unbound, .. } => write!(formatter, "undefined identifier"),
            Self::Global { kind: GlobalError::Immutable, .. } => write!(formatter, "cannot assign to immutable binding"),
            Self::Global { kind: GlobalError::Import(unusable), .. } => Self::Import(*unusable).fmt(formatter),
            Self::Unbound(var) => write!(formatter, "unbound variable {}", var.0),
            Self::Rebound(var) => write!(formatter, "variable {} bound more than once", var.0),
            Self::SameLambda(id) => write!(formatter, "lambda {id} appears more than once"),
            Self::TooManyOptional(id) => write!(formatter, "lambda {id} has more optional parameters than parameters"),
            Self::Formals(id) => write!(formatter, "lambda {id} repeats a keyword, or has a required parameter after an optional one"),
            Self::SameKeyword => write!(formatter, "duplicate keyword argument in call"),
            Self::Jump { .. } => write!(formatter, "break or continue where a value is needed, or continue of a block"),
            Self::Arity { prim: Prim::Intrinsic(intrinsic), expected, got } => write!(formatter, "wrong number of arguments to {} ({expected}, got {got})", intrinsic.name()),
            Self::Arity { prim: Prim::Request(request), expected, got } => write!(formatter, "wrong number of arguments to {} ({expected}, got {got})", request.name()),
            Self::Arity { prim: Prim::Host(host), expected, got } => write!(formatter, "wrong number of arguments to host function {} ({expected}, got {got})", host.name),
            Self::Arity { prim: Prim::Slot(_, slot), expected, got } => write!(formatter, "wrong number of arguments to module variable {slot} ({expected}, got {got})"),
            Self::TooManyConstants => write!(formatter, "too many constants (exceeds 2^32)"),
            Self::UnknownHost(host) => write!(formatter, "host function {} is not defined in this module", host.name),
            Self::UnknownSlot(slot) => write!(formatter, "module variable {slot} does not exist"),
            Self::TooManyRegisters => write!(formatter, "too many local variables (exceeds 2^32)"),
            Self::TooManyArguments => write!(formatter, "too many arguments for host call frame"),
            Self::OutOfMemory => write!(formatter, "out of memory"),
        }
    }
}

impl std::error::Error for CompileError {}

/// Compiles AST expression `core` in the context of `module` through the micropass pipeline into a
/// zero-argument [`Closure`](ragwort_vm::objects::Closure) ready for execution by [`ragwort_vm::Machine::new`].
pub fn compile<'gc>(mc: &Mutation<'gc>, module: Option<Gc<'gc, Module>>, core: &Core<'gc>) -> Result<Value<'gc>, CompileError> {
    compile_in(mc, module, core, None).map(|(thunk, _)| thunk)
}

/// Compiles `core` like [`compile`], with an optional module context `unit`.
///
/// With a `unit`, the compiler resolves module-level names, and calls of the module's struct and keyword procedures. If the form defines a procedure that has an inline template, the template is returned with the thunk.
/// So is the closure that the form stores in the procedure's variable, if the compiler made it in advance.
pub(crate) fn compile_in<'gc>(
    mc: &Mutation<'gc>,
    module: Option<Gc<'gc, Module>>,
    core: &Core<'gc>,
    unit: Option<&module::Unit<'_, 'gc>>,
) -> Result<(Value<'gc>, Option<module::Defined<'gc>>), CompileError> {
    let arena = Arena::new();
    let mut inline = None;
    let mut names = ir::Origins::default();
    let slots = module.and_then(|module| AnyVector::of(module.names(mc)));
    let mut l5 = to_l5(mc, &arena, core, &mut names, slots, unit, &mut inline)?;
    // Neither pass changes the jumps of a function, so they share its flow.
    for function in &mut l5.functions {
        if let Some(flow) = l5::Flow::of(function) {
            merge::merge(mc, function, &flow);
            licm::hoist(function, &flow);
        }
    }
    #[cfg(debug_assertions)]
    l5::check(&l5);
    let emitted = emit::emit(mc, module, &l5, &names)?;
    let defining = unit.and_then(|unit| unit.defining());
    let closure = emitted.stored.iter().rev().find(|&&(slot, _)| Some(slot) == defining).map(|&(_, closure)| closure);
    Ok((emitted.thunk, inline.map(|(inline, whole)| module::Defined { inline, whole, closure })))
}

/// Transforms `core` through the lowering, fixing, optimization, assignment conversion, and closure conversion passes to produce an L5 SSA program.
fn to_l5<'a, 'gc>(
    mc: &Mutation<'gc>,
    arena: &'a Arena,
    core: &Core<'gc>,
    names: &mut ir::Origins<'gc>,
    slot_names: Option<AnyVector<'gc>>,
    unit: Option<&module::Unit<'_, 'gc>>,
    inline: &mut Option<(module::Inline, bool)>,
) -> Result<l5::Program<'a, 'gc>, CompileError> {
    let unfolded = unfold::unfold(mc, core, unit)?;
    let core = unfolded.as_ref().unwrap_or(core);
    // Each intermediate IR table is deallocated as soon as the subsequent pass completes.
    // The first table has no table before it to take its sizes from. Most forms are small.
    ir::l1::scope_sized(ir::Sizes { nodes: 128, functions: 8, items: 64 }, |mut l1| {
        let (root, supply, plain) = lower::lower(mc, &mut l1, core, names, slot_names, unit)?;
        if let Some(fun) = unit.and_then(|unit| unit.defining()).and_then(|slot| lower::defined(&l1, root, slot)) {
            *inline = module::Inline::of_function(mc, &l1, &names.sites, fun, names.get(l1[fun].id).at, &plain, unit.map(module::Unit::builder));
        }
        ir::l2::scope_sized(l1.sizes(), move |mut src| {
            let (root, supply) = letrec::fix_letrec(mc, &l1, root, &mut src, supply);
            drop(l1);
            #[cfg(debug_assertions)]
            src.check(root);
            ir::l2::scope_sized(src.sizes(), move |mut l2| {
                let (root, mut supply) = cp0::optimize(mc, &mut src, root, &mut l2, supply, names, unit);
                drop(src);
                locals::replace(mc, &mut l2, root, &mut supply);
                letrec::prune(mc, &mut l2, root);
                #[cfg(debug_assertions)]
                l2.check(root);
                ir::l3::scope_sized(l2.sizes(), move |mut l3| {
                    let (root, assigned) = assign::lower(&mut l3, &l2, root);
                    drop(l2);
                    #[cfg(debug_assertions)]
                    l3.check(root);
                    contify::contify(&mut l3, root);
                    #[cfg(debug_assertions)]
                    l3.check(root);
                    assign::convert(&mut l3, root, &assigned, &mut supply);
                    #[cfg(debug_assertions)]
                    l3.check(root);
                    ir::l4::scope_sized(l3.sizes(), move |mut l4| {
                        let root = closure::closure_convert(&mut l4, &l3, root);
                        drop(l3);
                        #[cfg(debug_assertions)]
                        l4.check(root);
                        l5::lower(arena, mc, &l4, root)
                    })
                })
            })
        })
    })
}
