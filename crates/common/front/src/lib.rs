//! Shared compiler front end. Language front ends construct [`Core`] forms, which this crate lowers
//! to [`L0`](ir::l0) for a [`Backend`] to compile.
//!
//! - [`Core`]: Surface AST produced by language front ends, prior to name resolution.
//! - [`module`]: Incremental module construction via [`ModuleBuilder`](module::ModuleBuilder).
//! - `lower`: Lowers [`Core`] to `L0`, resolving names, imports, and loops while leaving optional/keyword
//!   parameters, keyword calls, and `case-lambda` intact.
//! - `params`: Desugars optional/keyword parameters, keyword calls, and `case-lambda` into plain `L0`.
//! - [`template`]: Inline templates that the compiler makes and integrates, and that interfaces store.
//! - [`ir`]: The `L0` IR table, origin names, and source site metadata.
//! - [`image`]: Serialization and loading of initialized modules across arenas.
//! - [`bundle`]: modules built ahead of time, shared between arenas and loaded on demand via [`Load`](bundle::Load).

pub mod backend;
pub mod hash;
pub mod image;
pub mod ir;
pub mod keyword;
pub mod bundle;
mod lower;
pub mod module;
mod params;
pub mod steps;
pub mod structs;
pub mod template;

use std::fmt;


use ragwort_common_types::Wire;
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, OutOfWork, Value};
use ragwort_common_types::symbol::Keyword;
use ragwort_common_types::syntax::SyntaxSpan;
use ragwort_common_types::vector::AnyVector;
use ragwort_common_core::objects::{Module, ModuleFields};
use ragwort_common_core::host::{HostDef, HostFlags};
use ragwort_common_core::{ExpectedArity, MachineOp, Request, Traits};
use ragwort_common_intrinsics::{Intrinsic, Needs};

pub use backend::{Backend, BackendCompile, Ran};

#[cfg(test)]
#[path = "tests/callable.rs"]
mod tests;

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
    /// An operation on the running task. See [`MachineOp`].
    Machine(MachineOp),
    /// An access to module variable slot `slot`, lowered from a [`Place::Slot`].
    Slot(SlotOp, u32),
    /// Host call `index`, numbered across the libraries of the module's [`Callable`] in order. Its arity and flags are copied
    /// here, so the compiler needs no table.
    Host { index: u16, arity: ExpectedArity, flags: HostFlags },
}

impl Prim {
    /// Returns the numbers of arguments the primitive takes. `None` means any number.
    pub fn expected_arity(self) -> Option<ExpectedArity> {
        match self {
            Prim::Intrinsic(intrinsic) => Some(intrinsic.expected_arity()),
            Prim::Request(request) => Some(request.expected_arity()),
            Prim::Machine(op) => Some(op.expected_arity()),
            Prim::Slot(op, _) => Some(ExpectedArity::Exactly(op.arity() as u32)),
            Prim::Host { arity, .. } => Some(arity),
        }
    }

    /// Returns whether the primitive takes `count` arguments.
    pub fn takes(self, count: usize) -> bool {
        self.expected_arity().is_none_or(|expected| expected.takes(count))
    }

    /// Returns whether invoking this primitive can call back into a procedure (requiring a call frame
    /// and appearing in captured continuations). True for requests and host calls.
    pub fn calls(self) -> bool {
        matches!(self, Prim::Request(_) | Prim::Host { .. })
    }

    /// Returns the flags that the compiler may use. A request reads or changes the running task.
    pub fn traits(self) -> Traits {
        match self {
            Prim::Intrinsic(intrinsic) => intrinsic.traits(),
            Prim::Machine(op) => op.traits(),
            Prim::Request(_) => Traits::DYNAMIC,
            Prim::Slot(..) => Traits::empty(),
            Prim::Host { flags, .. } => flags.traits(),
        }
    }

    /// Returns the kind of the values that a call makes, if the primitive makes a new object.
    pub fn makes(self) -> Option<ragwort_common_core::kind::Kind> {
        match self {
            Prim::Intrinsic(intrinsic) => intrinsic.makes(),
            Prim::Request(_) | Prim::Machine(_) | Prim::Slot(..) | Prim::Host { .. } => None,
        }
    }

    /// Returns the kinds of the values that a call returns. See [`Intrinsic::returns`].
    pub fn returns(self) -> ragwort_common_core::kind::Kinds {
        match self {
            Prim::Intrinsic(intrinsic) => intrinsic.returns(),
            _ => ragwort_common_core::kind::Kinds::ALL,
        }
    }

    /// Returns the kinds that the arguments of a call have once it returns. See [`Intrinsic::needs`].
    pub fn needs(self) -> Needs {
        match self {
            Prim::Intrinsic(intrinsic) => intrinsic.needs(),
            _ => Needs::Any,
        }
    }

    /// Returns whether the result of a call can be dropped with the call. See [`Intrinsic::is_discardable`].
    pub fn is_discardable(self) -> bool {
        self.traits().contains(Traits::DISCARD)
    }

    /// Returns whether calls can run in another order. See [`Intrinsic::is_reorderable`].
    pub fn is_reorderable(self) -> bool {
        self.traits().is_reorderable()
    }

    /// Returns whether a call with constant arguments can run at compile time. See [`Intrinsic::is_pure_foldable`].
    pub fn is_pure_foldable(self) -> bool {
        self.traits().contains(Traits::FOLD)
    }

    /// Returns whether a second call with the same arguments gives the same result. See [`Intrinsic::is_stable`].
    pub fn is_stable(self) -> bool {
        self.traits().is_stable()
    }

    /// Returns whether a call reads or changes the state of the running task. See [`Intrinsic::is_dynamic`].
    pub fn is_dynamic(self) -> bool {
        self.traits().contains(Traits::DYNAMIC)
    }

    /// Returns whether the result is never false. See [`Intrinsic::is_always_truthy`].
    pub fn is_always_truthy(self) -> bool {
        self.traits().contains(Traits::TRUTHY)
    }

    /// Returns whether source code may not name the primitive. See [`Intrinsic::is_compiler_only`].
    pub fn is_compiler_only(self) -> bool {
        match self {
            Prim::Intrinsic(intrinsic) => intrinsic.is_compiler_only(),
            Prim::Request(_) | Prim::Machine(_) | Prim::Slot(..) | Prim::Host { .. } => false,
        }
    }

    /// Returns the primitive as the callee of a simplification rule, if it is an intrinsic.
    #[inline]
    pub fn callee(self) -> Option<Intrinsic> {
        match self {
            Prim::Intrinsic(intrinsic) => Some(intrinsic),
            Prim::Request(_) | Prim::Machine(_) | Prim::Slot(..) | Prim::Host { .. } => None,
        }
    }
}

impl From<Intrinsic> for Prim {
    #[inline]
    fn from(intrinsic: Intrinsic) -> Self {
        Prim::Intrinsic(intrinsic)
    }
}

/// What a module's code can call besides the standard primitives, which every module can name with `rg/intr` and `rg/req`:
/// the host calls of the runtime's host libraries, in the order that the runtime installs them.
#[derive(Clone, Copy, Debug, Default)]
pub struct Callable {
    pub hosts: &'static [&'static [HostDef]],
}

impl Callable {
    /// No host calls.
    pub const NONE: Callable = Callable { hosts: &[] };

    /// Returns the `Callable` of the host libraries `hosts`, whose declarations are [`HostLibrary::DEFS`](ragwort_common_core::host::HostLibrary::DEFS).
    pub const fn new(hosts: &'static [&'static [HostDef]]) -> Callable {
        Callable { hosts }
    }

    /// Returns the host call named `name` as a primitive, if a library declares one. The first library that declares the name wins.
    pub fn find(self, name: &str) -> Option<Prim> {
        let mut index = 0usize;
        for library in self.hosts {
            for def in library.iter() {
                if def.name == name {
                    let index = u16::try_from(index).ok()?;
                    return Some(Prim::Host { index, arity: def.arity, flags: def.flags });
                }
                index += 1;
            }
        }
        None
    }

    /// Returns the name of the first host call that has the name of a standard primitive or of an earlier host call. `rg/intr` finds
    /// the standard primitive or the earlier call by that name, so the host call would never run. A runtime refuses such libraries.
    pub fn clash(self) -> Option<&'static str> {
        let mut seen = std::collections::HashSet::new();
        for library in self.hosts {
            for def in library.iter() {
                if is_standard_name(def.name) || !seen.insert(def.name) {
                    return Some(def.name);
                }
            }
        }
        None
    }

    /// Returns the names of the host calls, numbered across the libraries in order.
    pub fn names(self) -> Vec<&'static str> {
        let mut names = Vec::new();
        for library in self.hosts {
            for def in library.iter() {
                names.push(def.name);
            }
        }
        names
    }

    /// Returns whether the host calls start with ones named `names`, in that order. Code compiled against `names` then runs here:
    /// it numbers its host calls by position.
    pub fn starts_with<S: AsRef<str>>(self, names: &[S]) -> bool {
        let own = self.names();
        if own.len() < names.len() {
            return false;
        }
        for (position, name) in names.iter().enumerate() {
            if own[position] != name.as_ref() {
                return false;
            }
        }
        true
    }

    /// Returns the declaration of host call `index`, numbered across the libraries in order.
    pub fn def(self, index: u16) -> Option<&'static HostDef> {
        let mut rest = usize::from(index);
        for library in self.hosts {
            if let Some(def) = library.get(rest) {
                return Some(def);
            }
            rest -= library.len();
        }
        None
    }

    /// Returns the builtin struct named `name`. No struct is declared until host calls replace intrinsic groups.
    pub fn builtin_struct(self, _name: &str) -> Option<&'static ragwort_common_core::structs::BuiltinStruct> {
        None
    }

    /// Returns the operation that a program makes instances of the builtin struct `declared` with, if the struct names one.
    /// See [`BuiltinStruct::constructor`](ragwort_common_core::structs::BuiltinStruct::constructor).
    pub fn constructor_of(self, _declared: &ragwort_common_core::structs::BuiltinStruct) -> Option<Intrinsic> {
        None
    }
}

/// Returns whether `name` names an intrinsic, a machine operation or a request.
fn is_standard_name(name: &str) -> bool {
    for intrinsic in Intrinsic::ALL {
        if intrinsic.name() == name {
            return true;
        }
    }
    name.parse::<MachineOp>().is_ok() || name.parse::<Request>().is_ok()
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

/// A lambda with optional or keyword parameters (e.g. Racket's `lambda`).
///
/// For `(lambda (a [b 2] #:k [k 3] . rest) body)`, `params` holds `a`, `b`, and `k` in source order:
/// - `a` has no default (required positional).
/// - `b` has a default (optional positional; required positional parameters may not follow optional ones).
/// - `k` is a keyword parameter, passed as `#:k value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionalLambda<'gc> {
    /// Unique identifier (same convention as [`Lambda::id`]), reused by the lowered plain lambda.
    pub id: u32,
    pub params: Vec<Formal<'gc>>,
    /// Optional rest parameter receiving excess positional arguments as a list.
    pub rest: Option<Var>,
    pub body: Box<Core<'gc>>,
    /// Procedure name for diagnostics (see [`Lambda::name`]).
    pub name: Option<Value<'gc>>,
    /// Definition source position (see [`Lambda::at`]).
    pub at: Option<Position<'gc>>,
}

/// One argument of a [`Core::KeywordApp`]; `keyword` is `None` for positional arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg<'gc> {
    pub keyword: Option<Keyword<'gc>>,
    pub value: Core<'gc>,
}

/// A source position: a [`SyntaxSource`](ragwort_common_types::syntax::SyntaxSource) value and a byte offset into it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position<'gc> {
    pub source: Value<'gc>,
    pub offset: u32,
}

impl<'gc> Position<'gc> {
    /// Returns the start position of `span`, or `None` if `span` has no source.
    pub fn of(mc: &Mutation<'gc>, span: SyntaxSpan<'gc>) -> Option<Self> {
        Some(Self { source: span.source()?.value(mc), offset: span.start() })
    }
}

impl<'gc> Core<'gc> {
    /// Returns the source position of this call or intrinsic expression, if present.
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
    /// [`Value::UNSUPPLIED`](ragwort_common_types::gc::Value::UNSUPPLIED).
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

/// A multi-clause `case-lambda` expression in the [`Core`] AST.
///
/// Calls dispatch to the first clause matching the argument count, or raise an arity error if none match
/// (an empty `case-lambda` rejects all calls). Clauses cannot have optional parameters. Dispatch is
/// resolved statically when call arity is known and by the VM otherwise.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseLambda<'gc> {
    /// Unique identifier (see [`Lambda::id`]); each clause also has a distinct ID.
    pub id: u32,
    pub clauses: Vec<Lambda<'gc>>,
    /// Procedure name for diagnostics (see [`Lambda::name`]).
    pub name: Option<Value<'gc>>,
    /// Definition source position (see [`Lambda::at`]).
    pub at: Option<Position<'gc>>,
}

/// Components of a [`Core::Guard`] exception handler.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Guard<'gc> {
    /// Local variable bound to the raised value inside `handler`.
    pub var: Var,
    pub body: Core<'gc>,
    pub handler: Core<'gc>,
    /// Whether exceptions caught by this guard capture a traceback (`false` for `#:no-traceback`).
    pub traced: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Core<'gc> {
    Quote(Value<'gc>),
    Ref(Place),
    If(Box<Core<'gc>>, Box<Core<'gc>>, Box<Core<'gc>>),
    /// `Switch(index, arms, default)`: if `index` evaluates to fixnum `k` within `0..arms.len()`,
    /// evaluates `arms[k]`; otherwise evaluates `default`. Compiled to a jump table via [`Op::Switch`](ragwort_bytecode_core::Op::Switch).
    Switch(Box<Core<'gc>>, Vec<Core<'gc>>, Box<Core<'gc>>),
    /// Parallel lexical bindings: none of the bound `Var`s are in scope within the initialization expressions.
    Let(Vec<(Var, Core<'gc>)>, Box<Core<'gc>>),
    /// Recursive lexical bindings (`letrec` / `letrec*`): all bound `Var`s are in scope across all
    /// initialization expressions and the body.
    Letrec(Vec<(Var, Core<'gc>)>, Box<Core<'gc>>),
    /// Mutates a local variable or module slot; evaluates to `#<void>`.
    Set(Place, Box<Core<'gc>>),
    /// Procedure call with optional source position for diagnostics (`None` for compiler-generated calls).
    App(Box<Core<'gc>>, Vec<Core<'gc>>, Option<Position<'gc>>),
    Lambda(Lambda<'gc>),
    /// Multi-clause procedure; see [`CaseLambda`].
    CaseLambda(CaseLambda<'gc>),
    /// Intrinsic invocation with optional source position.
    Intrinsic(Prim, Vec<Core<'gc>>, Option<Position<'gc>>),
    /// Spreads the final list argument into the intrinsic, analogous to `apply`, with optional source position.
    ApplyIntrinsic(Prim, Vec<Core<'gc>>, Option<Position<'gc>>),
    /// Lambda with optional or keyword parameters, lowered to a plain lambda (and keyword wrapper if needed).
    OptionalLambda(OptionalLambda<'gc>),
    /// Call with keyword arguments in source (and evaluation) order, with optional source position.
    /// Dispatches directly to the core procedure when statically matched, or matches keywords at runtime.
    KeywordApp(Box<Core<'gc>>, Vec<Arg<'gc>>, Option<Position<'gc>>),
    /// Reference to a module-level variable or import by symbol, with source span for unbound errors.
    /// Resolved during lowering so front ends only distinguish locals from globals.
    Global(Value<'gc>, SyntaxSpan<'gc>),
    /// Assignment to a module variable by symbol, paired with the new value and the name's source span.
    SetGlobal(Value<'gc>, Box<Core<'gc>>, SyntaxSpan<'gc>),
    /// Structured loop that repeats its body until exited by a matching [`Core::Break`], evaluating to the break value.
    ///
    /// The `Var` is a unique label (never bound elsewhere or read via [`Core::Ref`]) targeted by [`Core::Break`]
    /// and [`Core::Continue`]. Runs in the enclosing procedure's frame so mutated locals stay in registers unless captured.
    /// The loop variables are bound to their inits for the first round. The inits are outside the loop. Each later round gets the
    /// values of a [`Core::Continue`]. The end of the body starts the next round with the current values.
    ///
    /// # Valid jump positions
    ///
    /// `Break` and `Continue` must appear in statement position (not evaluated for a value):
    /// - the loop body itself;
    /// - a branch of an `If` in statement position;
    /// - the body of a `Let` or `Letrec` in statement position;
    /// - a `Let` initializer when the `Let` is in statement position (allowing early exits in statement sequences);
    /// - the body of an inner `Loop` or [`Core::Block`] in statement position;
    /// - the value of a `Break` in statement position.
    ///
    /// Jumps in `If` conditions, call arguments, assignment RHS, or nested lambdas fail with [`CompileError::Jump`].
    Loop(Var, Vec<(Var, Core<'gc>)>, Box<Core<'gc>>),
    /// Exits the enclosing loop or block with this label, yielding the value (use `#<void>` if none).
    /// The value is evaluated in the loop/block's result position (preserving tail position and multiple values).
    /// Span locates invalid jump errors; see [`Core::Loop`].
    Break(Var, Box<Core<'gc>>, SyntaxSpan<'gc>),
    /// Restarts the enclosing loop with this label, with one value for each loop variable. With no values, the variables keep their
    /// current values. Span locates invalid jump errors; see [`Core::Loop`].
    Continue(Var, Vec<Core<'gc>>, SyntaxSpan<'gc>),
    /// Binds each variable to one of the values of the producer, and evaluates the body. The producer must give exactly as many values,
    /// at most 8. Unlike a lambda, the body can [`Core::Break`] and [`Core::Continue`] where the `Receive` is in statement position.
    Receive(Vec<Var>, Box<Core<'gc>>, Box<Core<'gc>>),
    /// Single-pass labeled block evaluating to its body or to a matching [`Core::Break`] value.
    ///
    /// Runs in the enclosing frame with the same jump-position rules as [`Core::Loop`] (except [`Core::Continue`]
    /// cannot target a block). Used for early returns and non-escaping `call/cc`.
    Block(Var, Box<Core<'gc>>),
    /// Evaluates `body`; if an exception is raised dynamically within `body`, unwinds to this frame and evaluates
    /// `handler` with the raised value bound to `guard.var`.
    ///
    /// Compiled inline in the enclosing procedure's frame. `body` is not in tail position; a [`Core::Break`] or
    /// [`Core::Continue`] out of `body` exits the guard so code after the jump is unguarded.
    Guard(Box<Guard<'gc>>),
    /// Reference to an imported binding; calls to imported procedures with an inline template are inlined.
    Import(module::Import<'gc>),
}

impl Core<'_> {
    fn is_leaf(&self) -> bool {
        match self {
            Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) => true,
            Core::Continue(_, values, _) => values.is_empty(),
            _ => false,
        }
    }

    /// Extracts non-leaf child expressions from `self` and pushes them onto `out`, replacing them with leaf placeholder nodes.
    fn take_parts(&mut self, out: &mut std::vec::Vec<Self>) {
        fn take<'gc>(part: &mut Core<'gc>, out: &mut std::vec::Vec<Core<'gc>>) {
            if !part.is_leaf() {
                out.push(std::mem::replace(part, Core::Quote(Value::VOID)));
            }
        }
        match self {
            Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) => {}
            Core::Continue(_, values, _) => values.iter_mut().for_each(|value| take(value, out)),
            Core::Loop(_, binds, body) => {
                binds.iter_mut().for_each(|(_, init)| take(init, out));
                take(body, out);
            }
            Core::Block(_, body) | Core::Break(_, body, _) => take(body, out),
            Core::Receive(_, producer, body) => {
                take(producer, out);
                take(body, out);
            }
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
    /// Pushes all direct child expressions of `self` (including leaves) onto `out`. See [`Core::assigned_names`].
    pub(crate) fn parts<'c>(&'c self, out: &mut std::vec::Vec<&'c Self>) {
        match self {
            Core::Quote(_) | Core::Ref(_) | Core::Import(_) | Core::Global(..) => {}
            Core::Continue(_, values, _) => out.extend(values.iter()),
            Core::Loop(_, binds, body) => {
                out.extend(binds.iter().map(|(_, init)| init));
                out.push(body);
            }
            Core::Block(_, body) | Core::Break(_, body, _) => out.push(body),
            Core::Receive(_, producer, body) => out.extend([&**producer, &**body]),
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

    /// Collects all module variable names assigned via [`Core::SetGlobal`] within `self`.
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
    Arity { prim: Prim, expected: ragwort_common_core::ExpectedArity, got: usize },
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
    /// A host call has the name of a standard primitive or of an earlier host call. See [`Callable::clash`].
    HostName(&'static str),
    /// The back end has no compiler yet, such as wasm until its compiler exists.
    NoCompiler,
    /// The back end cannot compile this construct yet. The text names it.
    NotYet(&'static str),
    /// A module-level name is used incorrectly. The name is at bytes `start..end` of its source.
    Global { kind: GlobalError, start: u32, end: u32 },
    /// Invalid [`Core::Break`] or [`Core::Continue`] at bytes `start..end`: missing enclosing label in the
    /// same procedure, jump in value position, or `Continue` targeting a block. See [`Core::Loop`].
    Jump { label: Var, start: u32, end: u32 },
    /// A [`Core::Continue`] at bytes `start..end` gives `got` values to a loop of `expected` variables.
    ContinueCount { expected: usize, got: usize, start: u32, end: u32 },
    /// Internal error: backend received unexpanded optional lambdas, keyword calls, or `case-lambda` after `params`.
    Unexpanded,
    /// Internal error: a back end received IR that violates a compiler invariant. The text names the violation.
    InvalidIrFound(&'static str),
    /// Internal error: the bytecode check found `problem` at instruction `pc` of code that a back end made. `operand` is the number
    /// the problem is about, such as a register.
    Unverified { pc: u32, problem: &'static str, operand: Option<u32> },
    OutOfMemory,
    /// The compile used up its work allowance. See [`Mutation::spend_work`].
    OutOfFuel,
    /// The compiler's tables for one form do not fit in what is left of the arena's budget. See [`Mutation::fits`]. Also used when
    /// a count of the compiled code, such as its functions or instructions, does not fit in 32 bits.
    TooLarge,
}

/// Error kind for a [`Core::Global`] or [`Core::SetGlobal`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GlobalError {
    /// Name is neither defined nor imported by the module.
    Unbound,
    /// Attempted assignment to an immutable binding (import, struct binding, or keyword procedure).
    Immutable,
    /// Import cannot be used as a runtime value.
    Import(module::Unusable),
}

impl CompileError {
    /// Returns the starting byte offset of the error in source, if available.
    pub fn start(&self) -> Option<u32> {
        match self {
            CompileError::Global { start, .. } | CompileError::Jump { start, .. } | CompileError::ContinueCount { start, .. } => Some(*start),
            _ => None,
        }
    }
}

impl From<OutOfMemory> for CompileError {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<OutOfWork> for CompileError {
    fn from(_: OutOfWork) -> Self {
        Self::OutOfFuel
    }
}

impl From<ragwort_common_types::Error> for CompileError {
    fn from(error: ragwort_common_types::Error) -> Self {
        match error {
            ragwort_common_types::Error::OutOfWork => Self::OutOfFuel,
            _ => Self::OutOfMemory,
        }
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
            Self::HostName(name) => write!(formatter, "host call {name} has the name of a standard primitive or another host call"),
            Self::NoCompiler => formatter.write_str("this back end cannot compile yet"),
            Self::NotYet(construct) => write!(formatter, "this back end cannot compile {construct} yet"),
            Self::Unbound(var) => write!(formatter, "unbound variable {}", var.0),
            Self::Rebound(var) => write!(formatter, "variable {} bound more than once", var.0),
            Self::SameLambda(id) => write!(formatter, "lambda {id} appears more than once"),
            Self::TooManyOptional(id) => write!(formatter, "lambda {id} has more optional parameters than parameters"),
            Self::Formals(id) => write!(formatter, "lambda {id} repeats a keyword, or has a required parameter after an optional one"),
            Self::SameKeyword => write!(formatter, "duplicate keyword argument in call"),
            Self::Jump { .. } => write!(formatter, "break or continue where a value is needed, or continue of a block"),
            Self::ContinueCount { expected, got, .. } => write!(formatter, "wrong number of values to continue (expected {expected} or none, got {got})"),
            Self::Arity { prim: Prim::Intrinsic(intrinsic), expected, got } => write!(formatter, "wrong number of arguments to {} ({expected}, got {got})", intrinsic.name()),
            Self::Arity { prim: Prim::Request(request), expected, got } => write!(formatter, "wrong number of arguments to {} ({expected}, got {got})", request.name()),
            Self::Arity { prim: Prim::Host { index, .. }, expected, got } => write!(formatter, "wrong number of arguments to host call {index} ({expected}, got {got})"),
            Self::Arity { prim: Prim::Machine(op), expected, got } => write!(formatter, "wrong number of arguments to {} ({expected}, got {got})", op.name()),
            Self::Arity { prim: Prim::Slot(_, slot), expected, got } => write!(formatter, "wrong number of arguments to module variable {slot} ({expected}, got {got})"),
            Self::TooManyConstants => write!(formatter, "too many constants (exceeds 2^32)"),
            Self::UnknownSlot(slot) => write!(formatter, "module variable {slot} does not exist"),
            Self::TooManyRegisters => write!(formatter, "too many parameters or mutually recursive procedures: they do not fit in the frame's registers"),
            Self::TooManyArguments => write!(formatter, "too many arguments for host call frame"),
            Self::Unexpanded => write!(formatter, "internal error: a back end got optional parameters, a keyword call or a case-lambda that were not expanded"),
            Self::InvalidIrFound(problem) => write!(formatter, "internal error: invalid IR ({problem})"),
            Self::Unverified { pc, problem, operand: Some(operand) } => write!(formatter, "internal error: bad bytecode at instruction {pc}: {problem} ({operand})"),
            Self::Unverified { pc, problem, operand: None } => write!(formatter, "internal error: bad bytecode at instruction {pc}: {problem}"),
            Self::OutOfMemory => write!(formatter, "out of memory"),
            Self::OutOfFuel => write!(formatter, "out of fuel"),
            Self::TooLarge => write!(formatter, "code too large: the compiler needs more memory than the heap limit allows"),
        }
    }
}

impl std::error::Error for CompileError {}

/// A top-level form lowered to `L0`.
pub struct Lowered<'id, 'gc> {
    pub tree: ir::l0::L0<'id, 'gc>,
    pub root: ir::l0::Id<'id>,
    /// Next fresh variable and lambda IDs.
    pub supply: ir::Supply,
    /// The imports that the form reads as constants, by the bits of their values. A back end finds an import's template through it.
    /// The bits name an object only while no collection runs, so a `Lowered` lives within one mutation.
    pub imports: hash::HashMap<u64, module::Import<'gc>>,
}

/// Compilation output of a single top-level form.
pub struct Compiled<'gc> {
    /// Zero-argument thunk that executes the form.
    pub thunk: Value<'gc>,
    /// Pre-built closures stored into module slots as `(slot, closure)` pairs; later entries override earlier ones.
    pub stored: Vec<(u32, Value<'gc>)>,
    /// The templates of the procedures that the form stores in the variables of [`Unit::templates`](module::Unit::templates).
    pub templates: Vec<Made>,
}

/// The template of a procedure that a form stores in a module variable.
pub struct Made {
    pub slot: u32,
    pub inline: template::Inline,
    /// Whether the template keeps every traceback entry of the procedure's code.
    pub whole: bool,
}

/// Lowers `core` into empty `tree`, and returns its root, the supply of fresh names, and the imports it reads as constants (see
/// [`Lowered::imports`]). `slots` provides module variable names; `unit` supplies module context when compiling a module form.
pub fn lower_form<'id, 'gc>(
    mc: &Mutation<'gc>,
    tree: &mut ir::l0::L0<'id, 'gc>,
    core: &Core<'gc>,
    names: &mut ir::Origins<'gc>,
    slots: Option<AnyVector<'gc>>,
    unit: Option<&module::Unit<'_, 'gc>>,
) -> Result<(ir::l0::Id<'id>, ir::Supply, hash::HashMap<u64, module::Import<'gc>>), CompileError> {
    let (root, mut supply, mut calls, imported) = lower::lower(mc, tree, core, names, slots, unit)?;
    params::run(mc, tree, root, &mut calls, &mut supply, unit)?;
    let mut imports = hash::HashMap::default();
    for read in &imported {
        if let ir::l0::Callee::Import(import) = read.callee
            && let ir::l0::Node::Quote(value) = tree[read.at]
        {
            imports.insert(value.to_bits(), import);
        }
    }
    Ok((root, supply, imports))
}

/// Lowers and compiles standalone expression `core` in `module` with `backend`, returning its zero-argument thunk.
pub fn compile<'gc>(mc: &Mutation<'gc>, module: Option<Gc<'gc, Module>>, core: &Core<'gc>, backend: &dyn BackendCompile) -> Result<Value<'gc>, CompileError> {
    compile_in(mc, module, core, None, backend).map(|(thunk, _)| thunk)
}

/// Lowers and compiles `core` with `backend` and optional module context `unit`.
///
/// With `unit`, resolves module bindings, struct calls, and keyword calls, and returns any inline
/// template and pre-built closure for a defined procedure.
pub(crate) fn compile_in<'gc>(
    mc: &Mutation<'gc>,
    module: Option<Gc<'gc, Module>>,
    core: &Core<'gc>,
    unit: Option<&module::Unit<'_, 'gc>>,
    backend: &dyn BackendCompile,
) -> Result<(Value<'gc>, Vec<module::Defined<'gc>>), CompileError> {
    let mut names = ir::Origins::default();
    let slots = module.and_then(|module| AnyVector::of(module.names(mc)));
    // Initial capacity hint for small forms.
    ir::l0::scope_sized(ir::Sizes { nodes: 128, functions: 8, items: 64 }, |mut tree| {
        let (root, supply, imports) = lower_form(mc, &mut tree, core, &mut names, slots, unit)?;
        let compiled = backend.compile(mc, module, Lowered { tree, root, supply, imports }, &mut names, unit)?;
        let mut defined = Vec::with_capacity(compiled.templates.len());
        for Made { slot, inline, whole } in compiled.templates {
            let closure = compiled.stored.iter().rev().find(|&&(stored, _)| stored == slot).map(|&(_, closure)| closure);
            defined.push(module::Defined { slot, inline, whole, closure });
        }
        Ok((compiled.thunk, defined))
    })
}
