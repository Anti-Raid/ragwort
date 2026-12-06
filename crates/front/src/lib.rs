//! The shared front half of ragwort's compilers. Front ends build [`Core`] forms, and this crate lowers each top-level form to
//! [`L0`](ir::l0), which a [`Backend`] compiles.
//!
//! - [`Core`]: the forms that a front end, such as Scheme's, builds. Their names are not resolved yet.
//! - [`module`]: builds a module form by form. A [`ModuleBuilder`](module::ModuleBuilder) hands each lowered form to its back end.
//! - `lower`: turns a form into `L0`. It resolves names, imports and loops. Calls, optional and keyword parameters and `case-lambda`
//!   stay as written.
//! - `params`: expands optional and keyword parameters, keyword calls and `case-lambda` into plain `L0`. It always runs after `lower`.
//! - [`auxopts`]: optional passes that expand calls from templates, for back ends that want them.
//! - [`ir`]: the `L0` table, and the names and source sites that a compile records.
//! - [`image`]: saves modules that have run, and loads them into other arenas.
//! - [`libraries`]: modules that are built once and shared by many arenas. A [`Load`](libraries::Load) compiles their source files.

pub mod auxopts;
pub mod hash;
pub mod image;
pub mod ir;
pub mod keyword;
pub mod libraries;
mod lower;
pub mod module;
mod params;
pub mod steps;
pub mod structs;

use std::fmt;


use ragwort_types::Wire;
use ragwort_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_types::symbol::Keyword;
use ragwort_types::syntax::SyntaxSpan;
use ragwort_types::vector::AnyVector;
use ragwort_vm_core::objects::{Module, ModuleFields};
use ragwort_vm_core::{IntrinsicRef, IntrinsicTable, ExpectedArity, Groups, CoreIntrinsic, Request};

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
    Core(CoreIntrinsic),
    Request(Request),
    /// An operation of an intrinsic group. See [`ragwort_vm_core::intrinsics`](mod@ragwort_vm_core::intrinsics).
    Intrinsic(IntrinsicRef),
    /// An access to module variable slot `slot`, lowered from a [`Place::Slot`].
    Slot(SlotOp, u32),
}

impl Prim {
    /// Returns the numbers of arguments the primitive takes. `None` means any number.
    pub fn expected_arity(self) -> Option<ExpectedArity> {
        match self {
            Prim::Core(intrinsic) => intrinsic.arity().map(|arity| ExpectedArity::Exactly(u32::from(arity))),
            Prim::Request(request) => Some(request.expected_arity()),
            Prim::Intrinsic(intrinsic) => Some(intrinsic.def().expected_arity()),
            Prim::Slot(op, _) => Some(ExpectedArity::Exactly(op.arity() as u32)),
        }
    }

    /// Returns whether the primitive takes `count` arguments.
    pub fn takes(self, count: usize) -> bool {
        self.expected_arity().is_none_or(|expected| expected.takes(count))
    }

    /// Returns whether a call can call a procedure. Such a call needs a frame of its own, and a continuation captured in the
    /// procedure includes it. Requests and reply intrinsics can call one.
    pub fn calls(self) -> bool {
        match self {
            Prim::Request(_) => true,
            Prim::Intrinsic(intrinsic) => intrinsic.def().calls(),
            Prim::Core(_) | Prim::Slot(..) => false,
        }
    }

    /// Returns whether the result of a call can be dropped with the call. See [`CoreIntrinsic::is_discardable`].
    pub fn is_discardable(self) -> bool {
        match self {
            Prim::Core(intrinsic) => intrinsic.is_discardable(),
            Prim::Intrinsic(intrinsic) => intrinsic.def().is_discardable(),
            Prim::Request(_) | Prim::Slot(..) => false,
        }
    }

    /// Returns whether calls can run in another order. See [`CoreIntrinsic::is_reorderable`].
    pub fn is_reorderable(self) -> bool {
        match self {
            Prim::Core(intrinsic) => intrinsic.is_reorderable(),
            Prim::Intrinsic(intrinsic) => intrinsic.def().is_reorderable(),
            Prim::Request(_) | Prim::Slot(..) => false,
        }
    }

    /// Returns whether a call with constant arguments can run at compile time. See [`CoreIntrinsic::is_pure_foldable`].
    pub fn is_pure_foldable(self) -> bool {
        match self {
            Prim::Core(intrinsic) => intrinsic.is_pure_foldable(),
            Prim::Intrinsic(intrinsic) => intrinsic.def().is_pure_foldable(),
            Prim::Request(_) | Prim::Slot(..) => false,
        }
    }

    /// Returns whether a second call with the same arguments gives the same result. See [`CoreIntrinsic::is_stable`].
    pub fn is_stable(self) -> bool {
        match self {
            Prim::Core(intrinsic) => intrinsic.is_stable(),
            Prim::Intrinsic(intrinsic) => intrinsic.def().is_stable(),
            Prim::Request(_) | Prim::Slot(..) => false,
        }
    }

    /// Returns whether a call reads or changes the state of the running task. See [`CoreIntrinsic::is_dynamic`].
    pub fn is_dynamic(self) -> bool {
        match self {
            Prim::Core(intrinsic) => intrinsic.is_dynamic(),
            Prim::Intrinsic(intrinsic) => intrinsic.def().is_dynamic(),
            Prim::Request(_) => true,
            Prim::Slot(..) => false,
        }
    }

    /// Returns whether the result is never false. See [`CoreIntrinsic::is_always_truthy`].
    pub fn is_always_truthy(self) -> bool {
        match self {
            Prim::Core(intrinsic) => intrinsic.is_always_truthy(),
            Prim::Intrinsic(intrinsic) => intrinsic.def().is_always_truthy(),
            Prim::Request(_) | Prim::Slot(..) => false,
        }
    }

    /// Returns whether source code may name the primitive. See [`CoreIntrinsic::is_compiler_only`].
    pub fn is_compiler_only(self) -> bool {
        match self {
            Prim::Core(intrinsic) => intrinsic.is_compiler_only(),
            Prim::Request(_) | Prim::Intrinsic(_) | Prim::Slot(..) => false,
        }
    }
}

/// The intrinsic groups whose operations a module's code names, and the groups of the machine that runs the code.
#[derive(Clone, Copy, Debug)]
pub struct Callable {
    /// The groups of the machine. An operation is compiled with the number of its group here.
    pub groups: Groups,
    /// The groups whose operations `rg/intr` names, in the order they are searched. The standard groups are searched after them.
    pub visible: &'static [&'static IntrinsicTable],
}

/// The standard groups, and no others.
impl Default for Callable {
    fn default() -> Self {
        Callable::new(ragwort_intrinsics::STANDARD, &[])
    }
}

impl Callable {
    /// Returns the groups `groups` of the machine, with the operations of `visible` named.
    pub const fn new(groups: Groups, visible: &'static [&'static IntrinsicTable]) -> Callable {
        Callable { groups, visible }
    }

    /// Returns the operation named `name` of the first visible group that has one. Fails with the group's name if the machine
    /// lacks that group.
    pub fn find(self, name: &str) -> Result<Option<IntrinsicRef>, &'static str> {
        for table in self.visible.iter().chain(ragwort_intrinsics::TABLES) {
            let Some(op) = table.find(name) else { continue };
            let Some(group) = self.groups.number(table.name) else { return Err(table.name) };
            return Ok(self.groups.op(group, op));
        }
        Ok(None)
    }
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
/// of the call. A call with a number that no clause takes is an arity error. A `case-lambda` without clauses refuses every call.
///
/// A clause is a lambda without optional parameters. The compiler makes one procedure with a clause for each clause. The VM picks the clause
/// when the call enters the procedure. The compiler picks it when it knows the number of arguments of a call.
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Core<'gc> {
    Quote(Value<'gc>),
    Ref(Place),
    If(Box<Core<'gc>>, Box<Core<'gc>>, Box<Core<'gc>>),
    /// `Switch(index, arms, default)` evaluates `index`. If it is the fixnum `k`, and `k` is a position in `arms`, the switch
    /// evaluates arm `k`. Otherwise it evaluates `default`. The node reaches the back end, which jumps to the arm by a table. See
    /// [`Op::Switch`](ragwort_vm_core::Op::Switch).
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
    Arity { prim: Prim, expected: ragwort_vm_core::ExpectedArity, got: usize },
    /// The number of constants in the compilation unit exceeded the 2^32 indexable limit.
    TooManyConstants,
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
    /// A back end got an `L0` form that still holds an optional lambda, a keyword call or a `case-lambda`. The `params` pass expands
    /// these before any back end sees a form, so this error means a bug in the front end.
    Unexpanded,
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

impl CompileError {
    /// Returns the byte position in the source where the error is, if the error has one.
    pub fn start(&self) -> Option<u32> {
        match self {
            CompileError::Global { start, .. } | CompileError::Jump { start, .. } => Some(*start),
            _ => None,
        }
    }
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
            Self::Arity { prim: Prim::Core(intrinsic), expected, got } => write!(formatter, "wrong number of arguments to {} ({expected}, got {got})", intrinsic.name()),
            Self::Arity { prim: Prim::Request(request), expected, got } => write!(formatter, "wrong number of arguments to {} ({expected}, got {got})", request.name()),
            Self::Arity { prim: Prim::Intrinsic(intrinsic), expected, got } => write!(formatter, "wrong number of arguments to {} ({expected}, got {got})", intrinsic.name()),
            Self::Arity { prim: Prim::Slot(_, slot), expected, got } => write!(formatter, "wrong number of arguments to module variable {slot} ({expected}, got {got})"),
            Self::TooManyConstants => write!(formatter, "too many constants (exceeds 2^32)"),
            Self::UnknownSlot(slot) => write!(formatter, "module variable {slot} does not exist"),
            Self::TooManyRegisters => write!(formatter, "too many local variables (exceeds 2^32)"),
            Self::TooManyArguments => write!(formatter, "too many arguments for host call frame"),
            Self::Unexpanded => write!(formatter, "internal error: a back end got optional parameters, a keyword call or a case-lambda that were not expanded"),
            Self::OutOfMemory => write!(formatter, "out of memory"),
        }
    }
}

impl std::error::Error for CompileError {}

/// A back end: compiles the `L0` form of a top-level form to code that runs it. [`compile`] and a
/// [`ModuleBuilder`](module::ModuleBuilder) call it after lowering.
pub trait Backend {
    /// Returns the auxiliary passes that run on each form before [`Backend::compile`] gets it.
    fn auxopts(&self) -> auxopts::AuxOpts;

    /// Compiles `form`. `names` holds the names and source sites that lowering recorded. `module` owns the code, and `unit` is the
    /// module context of a form of a module.
    fn compile<'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        module: Option<Gc<'gc, Module>>,
        form: Lowered<'id, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError>;
}

/// A top-level form lowered to `L0`.
pub struct Lowered<'id, 'gc> {
    pub tree: ir::l0::L0<'id, 'gc>,
    pub root: ir::l0::Id<'id>,
    /// The next fresh variable and lambda numbers.
    pub supply: ir::Supply,
}

/// What a back end makes of a form.
pub struct Compiled<'gc> {
    /// The procedure of no parameters that runs the form.
    pub thunk: Value<'gc>,
    /// The constant closures that the form stores in module variables, as pairs of a slot and a closure. A later pair for the same
    /// slot replaces an earlier one.
    pub stored: Vec<(u32, Value<'gc>)>,
}

/// Lowers `core` into the empty table `tree`, runs the auxiliary passes of `opts`, and returns the root and the variable supply.
/// `slots` names the module variables. With a `unit`, the form is a form of that module.
pub fn lower_form<'id, 'gc>(
    mc: &Mutation<'gc>,
    tree: &mut ir::l0::L0<'id, 'gc>,
    core: &Core<'gc>,
    names: &mut ir::Origins<'gc>,
    slots: Option<AnyVector<'gc>>,
    unit: Option<&module::Unit<'_, 'gc>>,
    opts: auxopts::AuxOpts,
) -> Result<(ir::l0::Id<'id>, ir::Supply), CompileError> {
    let (root, supply, _) = lower_with(mc, tree, core, names, slots, unit, opts)?;
    Ok((root, supply))
}

/// Does what [`lower_form`] does. Also returns the expanded calls of the module's own procedures, each with the plain call that it
/// stands for. See [`auxopts::inline::run`].
fn lower_with<'id, 'gc>(
    mc: &Mutation<'gc>,
    tree: &mut ir::l0::L0<'id, 'gc>,
    core: &Core<'gc>,
    names: &mut ir::Origins<'gc>,
    slots: Option<AnyVector<'gc>>,
    unit: Option<&module::Unit<'_, 'gc>>,
    opts: auxopts::AuxOpts,
) -> Result<(ir::l0::Id<'id>, ir::Supply, hash::HashMap<ir::l0::Id<'id>, ir::l0::Id<'id>>), CompileError> {
    let (root, mut supply, mut calls) = lower::lower(mc, tree, core, names, slots, unit)?;
    params::run(mc, tree, root, &mut calls, &mut supply, unit)?;
    let mut form = auxopts::Form { mc, tree, root, calls: &calls, names, supply: &mut supply, slots, unit };
    if opts.unfold {
        auxopts::unfold::run(&mut form)?;
    }
    if opts.structs {
        auxopts::structs::run(&mut form);
    }
    let mut plain = hash::HashMap::default();
    if opts.inline {
        plain = auxopts::inline::run(&mut form, false)?;
    } else if opts.wrappers {
        plain = auxopts::inline::run(&mut form, true)?;
    }
    if opts.escapes {
        auxopts::escapes::run(&mut form);
    }
    Ok((root, supply, plain))
}

/// Lowers `core`, an expression outside any module, and compiles it in the context of `module` with `backend`. Returns the procedure
/// of no parameters that runs it.
pub fn compile<'gc>(mc: &Mutation<'gc>, module: Option<Gc<'gc, Module>>, core: &Core<'gc>, backend: &dyn Backend) -> Result<Value<'gc>, CompileError> {
    compile_in(mc, module, core, None, backend).map(|(thunk, _)| thunk)
}

/// Lowers `core` and compiles it with `backend`, with an optional module context `unit`.
///
/// With a `unit`, the names of the module and the calls of its struct and keyword procedures are resolved. If the form defines a
/// procedure that has an inline template, the template is returned with the code. So is the closure that the form stores in the
/// procedure's variable, if the back end made it in advance.
pub(crate) fn compile_in<'gc>(
    mc: &Mutation<'gc>,
    module: Option<Gc<'gc, Module>>,
    core: &Core<'gc>,
    unit: Option<&module::Unit<'_, 'gc>>,
    backend: &dyn Backend,
) -> Result<(Value<'gc>, Option<module::Defined<'gc>>), CompileError> {
    let mut names = ir::Origins::default();
    let slots = module.and_then(|module| AnyVector::of(module.names(mc)));
    // The first table has no table before it to take its sizes from. Most forms are small.
    ir::l0::scope_sized(ir::Sizes { nodes: 128, functions: 8, items: 64 }, |mut tree| {
        let opts = backend.auxopts();
        let (root, supply, plain) = lower_with(mc, &mut tree, core, &mut names, slots, unit, opts)?;
        let mut inline = None;
        // A back end that inlines only wrappers gets only the templates of wrappers. See `AuxOpts::wrappers`.
        if let Some(fun) = unit.and_then(|unit| unit.defining()).and_then(|slot| lower::defined(&tree, root, slot))
            && (opts.inline || module::Inline::may_wrap(&tree, fun))
        {
            inline = module::Inline::of_function(mc, &tree, &names.sites, fun, names.get(tree[fun].id).at, &plain, unit.map(module::Unit::builder))
                .filter(|(inline, _)| opts.inline || inline.is_wrapper());
        }
        let compiled = backend.compile(mc, module, Lowered { tree, root, supply }, &mut names, unit)?;
        let defining = unit.and_then(|unit| unit.defining());
        let closure = compiled.stored.iter().rev().find(|&&(slot, _)| Some(slot) == defining).map(|&(_, closure)| closure);
        Ok((compiled.thunk, inline.map(|(inline, whole)| module::Defined { inline, whole, closure })))
    })
}
