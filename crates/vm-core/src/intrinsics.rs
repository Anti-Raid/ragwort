//! Pluggable intrinsic groups dispatched through a flat function-pointer table.
//!
//! Each [`Group`] provides a static [`IntrinsicTable`] of operations. Composing groups via
//! [`intrinsics!`](crate::intrinsics!) yields a [`Groups`] set that both the compiler and VM
//! reference by index, keeping the VM dispatch loop compiled once regardless of the active groups.
//!
//! ```ignore
//! type Bot = ragwort_vm::intrinsics!(Text, Discord);   // (Text, (Discord, ()))
//! ```
//!
//! Operations are either **value** ops (return a `Value` inline inside the VM step) or **reply**
//! ops (return a [`Reply`]: value, tail/non-tail call, raise, yield, or deferral).

use ragwort_types::gc::{Frame, Gc, Mutation, Value};
use ragwort_types::pair::Pairs;

use crate::objects::Task;
pub use crate::core_intrinsic::{Needs, Test};
use crate::kind::{Kind, Kinds};
use crate::simplify::Rule;
use crate::structs::{BuiltinStruct, Structs};
use crate::{Context, Fault, Fuel};
use crate::frame::{ExpectedArity, Shape};
use crate::module::{HostArgs, HostContext, Modules, Reply};
use std::any::TypeId;
use std::sync::OnceLock;

pub use crate::core_intrinsic::{Operands, Rest};

bitflags::bitflags! {
    /// What the compiler may assume about the calls of an operation. The flags mean what the flags of the same names mean for an
    /// [`CoreIntrinsic`](crate::CoreIntrinsic).
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct Traits: u16 {
        /// A call with constant arguments can run at compile time.
        const FOLD = 1;
        /// A call whose result is unused can be dropped. It can also move, unless it is [`Traits::DYNAMIC`].
        ///
        /// So the operation must not refuse its arguments. The error of a dropped call is lost, and a call that moved fails
        /// outside the `guard` that it was written in. Running out of memory is the one failure it may have.
        ///
        /// A call of a [stable](Traits::is_stable) operation that is also `DISCARD` can move out of a loop, even from a branch
        /// that never runs. So such an operation must be cheap: no large allocation, and no work that grows with its arguments.
        const DISCARD = 1 << 1;
        /// Calls have no effect that another such call could see, so they can run in any order. A call may still fault.
        const REORDER = 1 << 2;
        /// The operation is a test of one value's kind, and never faults.
        const PREDICATE = 1 << 3;
        /// The result is never a false value.
        const TRUTHY = 1 << 4;
        /// The operation reads or changes the state of the running task.
        const DYNAMIC = 1 << 6;
        /// A call with two arguments gives the same result with them swapped.
        const COMMUTE = 1 << 7;
        /// A 1- or 2-operand instruction runs the operation on a fast path for simple operands. Only a
        /// [`CoreIntrinsic`](crate::CoreIntrinsic) has one; see `Apply::small1` and `Apply::small` in `ragwort-intrinsics`.
        const DIRECT = 1 << 8;
        /// The result of a [`Traits::FOLD`] operation can depend on state that a program changes, such as an element of a vector.
        const CHANGES = 1 << 9;
        /// The result is a new object made from the arguments. The compiler shows a variable bound to such a call to rules as
        /// [`Known::Made`](crate::simplify::Known::Made). The operation must also be [`Traits::DISCARD`].
        const CONSTRUCTS = 1 << 10;
        /// Blame faults on the first argument (procedure, symbol, or `(symbol . ...)` pair) and strip it from irritants.
        /// Allowed on reply ops too; ignored by the compiler. See [`Operation::First`](crate::failure::Operation::First).
        const FOR_FIRST = 1 << 12;
        /// Only code that the compiler or a front end generates calls the operation. No source can name it, so it can trust its
        /// arguments. Allowed on reply ops too.
        const COMPILER_ONLY = 1 << 13;
    }
}

impl Traits {
    /// Returns whether calls can run in another order: they have no effect, or one that no other such call sees. A call may
    /// still fault, and then only which fault comes first changes.
    pub const fn is_reorderable(self) -> bool {
        (self.contains(Traits::DISCARD) && !self.contains(Traits::DYNAMIC)) || self.contains(Traits::REORDER)
    }

    /// Returns whether a second call with the same arguments gives the same result: it folds, and reads nothing a program changes.
    pub const fn is_stable(self) -> bool {
        self.contains(Traits::FOLD) && !self.contains(Traits::CHANGES)
    }
}

/// Value op entry point for arbitrary argument counts (passed as a slice). See [`ValueFns`].
pub type SliceFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, Option<Gc<'gc, Task>>, &mut Fault, &[Value<'gc>]) -> Value<'gc>;

/// Value op entry point for 1 argument. See [`ValueFns`].
pub type OneFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, Option<Gc<'gc, Task>>, &mut Fault, Value<'gc>) -> Value<'gc>;

/// Value op entry point for 2 arguments. See [`ValueFns`].
pub type TwoFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, Option<Gc<'gc, Task>>, &mut Fault, Value<'gc>, Value<'gc>) -> Value<'gc>;

/// Value op entry point for 3 arguments. See [`ValueFns`].
pub type ThreeFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, Option<Gc<'gc, Task>>, &mut Fault, Value<'gc>, Value<'gc>, Value<'gc>) -> Value<'gc>;

/// Entry points for a value operation (`one`/`two`/`three` pass arguments in registers; all other counts use `slice`).
///
/// `task` is `None` during compile-time constant folding. On error, writes the [`Fault`] to the out-parameter
/// and returns [`Value::VALUES`] as a sentinel (value ops never return `Value::VALUES`).
#[derive(Clone, Copy, Debug)]
pub struct ValueFns {
    pub slice: SliceFn,
    pub one: OneFn,
    pub two: TwoFn,
    pub three: ThreeFn,
}

impl ValueFns {
    /// Fallback [`ValueFns`] slice entry for reply operations; always fails with [`Fault::Malformed`].
    fn refuse_slice<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: &[Value<'gc>]) -> Value<'gc> {
        Self::failed(fault, Fault::Malformed)
    }

    /// Fallback 1-argument [`ValueFns`] entry for reply operations.
    fn refuse_one<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>) -> Value<'gc> {
        Self::failed(fault, Fault::Malformed)
    }

    /// Fallback 2-argument [`ValueFns`] entry for reply operations.
    fn refuse_two<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>, _: Value<'gc>) -> Value<'gc> {
        Self::failed(fault, Fault::Malformed)
    }

    /// Fallback 3-argument [`ValueFns`] entry for reply operations.
    fn refuse_three<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>, _: Value<'gc>, _: Value<'gc>) -> Value<'gc> {
        Self::failed(fault, Fault::Malformed)
    }

    /// Unwraps `result`, or writes the error into `fault` and returns [`Value::VALUES`] as a sentinel. Used by the wrappers of [`Group`](derive@crate::Group); see [`ValueFns`].
    #[doc(hidden)]
    #[inline(always)]
    pub fn returned<'gc>(result: Result<Value<'gc>, Fault>, fault: &mut Fault) -> Value<'gc> {
        match result {
            Ok(value) => value,
            Err(error) => {
                *fault = error;
                Value::VALUES
            }
        }
    }

    /// Returns `result` if it is an error or an instance of exactly `declared`, and [`Fault::NotBuilt`] otherwise. The code of
    /// `#[derive(Group)]` calls it for an operation with `builds`. See [`IntrinsicOp::builds`].
    #[doc(hidden)]
    #[inline]
    pub fn exact<'gc>(mc: &Mutation<'gc>, result: Result<Value<'gc>, Fault>, declared: &BuiltinStruct) -> Result<Value<'gc>, Fault> {
        let value = result?;
        if Structs(mc).is_exactly_builtin(value, declared) {
            Ok(value)
        } else {
            Err(Self::not_built(mc, value))
        }
    }

    /// Keeps `value`, which an operation returned against its `builds`, for the error that names its struct. See
    /// [`Mutation::not_built`].
    #[cold]
    fn not_built<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Fault {
        match Pairs::new(mc).cons(value, Value::NULL) {
            Ok(held) => {
                mc.set_not_built(held.value(mc));
                Fault::NotBuilt
            }
            Err(_) => Fault::OutOfMemory,
        }
    }

    /// Writes `error` to `fault` and returns [`Value::VALUES`]. See [`ValueFns::returned`].
    #[doc(hidden)]
    #[cold]
    pub fn failed<'gc>(fault: &mut Fault, error: Fault) -> Value<'gc> {
        *fault = error;
        Value::VALUES
    }

    /// Converts a [`ValueFns`] return value and out-parameter `fault` back into a `Result`. Callers initialize `fault` to [`Fault::WrongType`] so an accidental [`Value::VALUES`] return still fails cleanly.
    #[inline(always)]
    fn checked<'gc>(value: Value<'gc>, fault: Fault) -> Result<Value<'gc>, Fault> {
        if value == Value::VALUES {
            return Err(fault);
        }
        Ok(value)
    }

    /// Compile-time arity check used by the wrappers of [`Group`](derive@crate::Group).
    #[doc(hidden)]
    #[inline(always)]
    pub const fn accepts(arity: i64, count: u64) -> bool {
        if arity == Shape::EVEN {
            return count.is_multiple_of(2);
        }
        Shape::of(arity).takes(count)
    }

    /// Returns `true` if `arity` only accepts 1, 2, or 3 arguments (fixed-size array fast path).
    #[doc(hidden)]
    #[inline(always)]
    pub const fn in_arrays(arity: i64) -> bool {
        let shape = Shape::of(arity);
        shape.required >= 1 && !shape.rest && shape.required + shape.optional <= 3
    }
}

/// Dispatch table entry for one operation; the mismatched kind's entry points return [`Fault::Malformed`].
#[derive(Clone, Copy, Debug)]
pub struct OpFns {
    pub values: ValueFns,
    pub reply: ReplyFn,
}

impl OpFns {
    /// Stub value entry points that always fail with [`Fault::Malformed`].
    const REFUSED: ValueFns = ValueFns { slice: ValueFns::refuse_slice, one: ValueFns::refuse_one, two: ValueFns::refuse_two, three: ValueFns::refuse_three };

    /// Builds dispatch entry points for `op`.
    pub fn of(op: &IntrinsicOp) -> OpFns {
        match op.run {
            IntrinsicFn::Value(values) => OpFns { values, reply: OpFns::refuse_reply },
            IntrinsicFn::Reply(reply) => OpFns { values: OpFns::REFUSED, reply },
        }
    }

    /// Fallback [`ReplyFn`] for value operations; always fails with [`Fault::Malformed`].
    fn refuse_reply<'s, 'gc>(_: &mut HostContext<'s, 'gc>, _: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
        Err(Fault::Malformed)
    }

    /// Looks up `OpFns` at flat `index`, failing with [`Fault::Malformed`] if out of bounds.
    #[inline(always)]
    fn find(intrinsics: &[OpFns], index: u16) -> Result<&OpFns, Fault> {
        intrinsics.get(usize::from(index)).ok_or(Fault::Malformed)
    }

    /// Dispatches the reply operation at flat `index`. Fails with [`Fault::Malformed`] if out of bounds or not a reply op.
    #[inline(always)]
    pub fn reply<'s, 'gc>(intrinsics: &[OpFns], index: u16, cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
        (Self::find(intrinsics, index)?.reply)(cx, args)
    }
}

/// Reply op entry point; fails with [`Fault::Arity`] on argument count mismatch.
pub type ReplyFn = for<'s, 'gc> fn(&mut HostContext<'s, 'gc>, HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault>;

/// Entry point variant for an [`IntrinsicOp`]: inline value op or [`Reply`] op.
#[derive(Clone, Copy, Debug)]
pub enum IntrinsicFn {
    Value(ValueFns),
    Reply(ReplyFn),
}

/// Metadata and entry points for one operation in an [`IntrinsicTable`].
#[derive(Clone, Copy, Debug)]
pub struct IntrinsicOp {
    pub name: &'static str,
    /// Encoded arity (same format as [`crate::objects::Bytecode`]).
    pub arity: i64,
    pub traits: Traits,
    pub run: IntrinsicFn,
    /// Optional compile-time rewrite rule for `cp0`. See [`crate::simplify`].
    pub rule: Option<Rule>,
    /// The kind of every value it returns, for an operation that makes a new object.
    pub makes: Option<Kind>,
    /// The builtin struct that every returned value is an instance of. The instance is of the struct itself, and not of a
    /// subtype. The compiler relies on it. `#[derive(Group)]` checks each result, so an operation that breaks it fails with
    /// [`Fault::NotBuilt`], and its result is not used. A table built by hand with [`IntrinsicOp::building`] is not checked.
    pub builds: Option<&'static BuiltinStruct>,
    /// The kinds of the values it returns, or [`Kinds::ALL`] if unknown. See [`IntrinsicOp::returns`].
    pub returns: Kinds,
    /// The kinds that its arguments have once a call returns. See [`crate::CoreIntrinsic::needs`].
    pub needs: Needs,
    /// What it accepts, for a type predicate. See [`crate::CoreIntrinsic::test`].
    pub test: Option<Test>,
}

impl IntrinsicOp {
    /// Returns an operation that returns a value. `run` runs it, and checks the number of arguments against `arity`.
    #[inline]
    pub const fn value(name: &'static str, arity: i64, traits: Traits, run: ValueFns) -> Self {
        IntrinsicOp { name, arity, traits, run: IntrinsicFn::Value(run), rule: None, makes: None, builds: None, returns: Kinds::ALL, needs: Needs::Any, test: None }
    }

    /// Returns an operation that returns a [`Reply`]. `run` runs it, and checks the number of arguments against `arity`.
    #[inline]
    pub const fn reply(name: &'static str, arity: i64, traits: Traits, run: ReplyFn) -> Self {
        IntrinsicOp { name, arity, traits, run: IntrinsicFn::Reply(run), rule: None, makes: None, builds: None, returns: Kinds::ALL, needs: Needs::Any, test: None }
    }

    /// Returns the operation with the rule `rule`.
    pub const fn with_rule(self, rule: Rule) -> Self {
        IntrinsicOp { rule: Some(rule), ..self }
    }

    /// Returns the operation with result kind `kind`.
    pub const fn with_kind(self, kind: Kind) -> Self {
        IntrinsicOp { makes: Some(kind), ..self }
    }

    /// Returns the operation as one that returns instances of the builtin struct `built`. See [`IntrinsicOp::builds`].
    pub const fn building(self, built: &'static BuiltinStruct) -> Self {
        IntrinsicOp { makes: Some(Kind::Struct), builds: Some(built), ..self }
    }

    /// Returns the operation whose calls return values of `kinds`.
    pub const fn with_returns(self, kinds: Kinds) -> Self {
        IntrinsicOp { returns: kinds, ..self }
    }

    /// Returns the operation whose arguments have the kinds `needs` once a call returns.
    pub const fn with_needs(self, needs: Needs) -> Self {
        IntrinsicOp { needs, ..self }
    }

    /// Returns the operation as a type predicate that accepts what `test` says.
    pub const fn with_test(self, test: Test) -> Self {
        IntrinsicOp { test: Some(test), ..self }
    }

    /// Returns the kinds of the values that a call returns, or [`Kinds::ALL`] if unknown. An operation that makes a new
    /// object returns its kind.
    pub const fn returns(&self) -> Kinds {
        match self.makes {
            Some(kind) => Kinds::of(kind),
            None => self.returns,
        }
    }

    /// Returns whether the operation takes `count` arguments.
    #[inline]
    pub fn takes(&self, count: usize) -> bool {
        if self.arity == Shape::EVEN {
            return count.is_multiple_of(2);
        }
        Modules::takes(self.arity, count)
    }

    /// Returns the numbers of arguments the operation takes.
    pub fn expected_arity(&self) -> ExpectedArity {
        if self.arity == Shape::EVEN {
            return ExpectedArity::Even;
        }
        ExpectedArity::from(Shape::of(self.arity))
    }

    /// Returns whether a call can call a procedure. Only a reply operation can.
    #[inline]
    pub const fn calls(&self) -> bool {
        matches!(self.run, IntrinsicFn::Reply(_))
    }

    /// Returns whether an error of the operation names what its first argument names. See [`Traits::FOR_FIRST`].
    #[inline]
    pub const fn runs_for_first(&self) -> bool {
        self.traits.contains(Traits::FOR_FIRST)
    }

    /// Returns whether no source can name the operation. See [`Traits::COMPILER_ONLY`].
    #[inline]
    pub const fn is_compiler_only(&self) -> bool {
        self.traits.contains(Traits::COMPILER_ONLY)
    }

    /// Returns the flags that the compiler may use. A reply operation has none.
    pub const fn flags(&self) -> Traits {
        if self.calls() {
            Traits::empty()
        } else {
            self.traits
        }
    }

    /// Returns whether the flag `flag` holds. A reply operation has none.
    const fn has(&self, flag: Traits) -> bool {
        self.flags().contains(flag)
    }

    /// Returns whether a call with constant arguments can run at compile time. See [`crate::CoreIntrinsic::is_pure_foldable`].
    pub const fn is_pure_foldable(&self) -> bool {
        self.has(Traits::FOLD)
    }

    /// See [`crate::CoreIntrinsic::is_discardable`].
    pub const fn is_discardable(&self) -> bool {
        self.has(Traits::DISCARD)
    }

    /// See [`crate::CoreIntrinsic::is_reorderable`].
    pub const fn is_reorderable(&self) -> bool {
        self.flags().is_reorderable()
    }

    /// See [`crate::CoreIntrinsic::is_always_truthy`].
    pub const fn is_always_truthy(&self) -> bool {
        self.has(Traits::TRUTHY)
    }

    /// See [`crate::CoreIntrinsic::is_dynamic`].
    pub const fn is_dynamic(&self) -> bool {
        self.has(Traits::DYNAMIC)
    }

    /// See [`crate::CoreIntrinsic::is_stable`].
    pub const fn is_stable(&self) -> bool {
        self.flags().is_stable()
    }

    /// See [`crate::CoreIntrinsic::is_commutative_binary`].
    pub const fn is_commutative_binary(&self) -> bool {
        self.has(Traits::COMMUTE)
    }

    /// Returns whether a call makes a new object from its arguments. See [`Traits::CONSTRUCTS`].
    pub const fn constructs(&self) -> bool {
        self.has(Traits::CONSTRUCTS) && self.has(Traits::DISCARD)
    }

    /// Evaluates value operation `def` with `args` outside the VM loop (with no active task). Fails with [`Fault::Malformed`] for reply operations.
    pub fn run_outside<'gc>(&self, mc: &Mutation<'gc>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let IntrinsicFn::Value(values) = self.run else { return Err(Fault::Malformed) };
        let mut fault = Fault::WrongType;
        ValueFns::checked((values.slice)(mc, fuel, None, &mut fault, args), fault)
    }
}

/// Static descriptor table for an intrinsic group. `name` identifies the group in images and diagnostics.
#[derive(Debug)]
pub struct IntrinsicTable {
    pub name: &'static str,
    pub ops: &'static [IntrinsicOp],
    /// The struct types that the group declares. See [`BuiltinStruct`].
    pub structs: &'static [BuiltinStruct],
}

impl IntrinsicTable {
    /// Returns the operation index for `name`, or `None` if absent.
    #[inline]
    pub fn find(&self, name: &str) -> Option<u16> {
        let index = self.ops.iter().position(|op| op.name == name)?;
        u16::try_from(index).ok()
    }
}

/// Compact handle to an operation within a group set (created by [`Groups::op`]), stored in compiled primitive calls.
#[derive(Clone, Copy)]
pub struct IntrinsicRef {
    /// The group's entry in [`REGISTERED`]. An index instead of a reference keeps compiler nodes small.
    table: u8,
    group: u8,
    op: u16,
    /// Flat index of this group's first operation across the entire group set.
    first: u16,
}

impl IntrinsicRef {
    /// Returns this group's index in the set.
    pub fn group(self) -> u8 {
        self.group
    }

    /// Returns the group's [`IntrinsicTable`].
    #[inline]
    pub fn table(self) -> &'static IntrinsicTable {
        REGISTERED[usize::from(self.table)].get().expect("a reference names a registered group").1
    }

    /// Returns the operation's index within its group.
    #[inline]
    pub fn op(self) -> u16 {
        self.op
    }

    /// Returns the flat index of this operation across all groups in the set, used in bytecode instructions. See [`Groups::at`].
    #[inline]
    pub fn index(self) -> u16 {
        self.first + self.op
    }

    /// Returns the operation's [`IntrinsicOp`] descriptor.
    pub fn def(self) -> &'static IntrinsicOp {
        self.table().ops.get(usize::from(self.op)).expect("a reference names an operation of its group")
    }

    #[inline]
    pub fn name(self) -> &'static str {
        self.def().name
    }

    /// Evaluates this operation with `args` outside the VM loop (for constant folding). Fails with [`Fault::Malformed`] for reply operations.
    #[inline]
    pub fn run<'gc>(self, mc: &Mutation<'gc>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        self.def().run_outside(mc, args, fuel)
    }

    /// Returns a handle to operation `op` in the same group, if valid.
    pub fn sibling(self, op: u16) -> Option<IntrinsicRef> {
        self.table().ops.get(usize::from(op))?;
        Some(IntrinsicRef { op, ..self })
    }
}

/// Shows the group's number and name and the operation's name.
impl std::fmt::Debug for IntrinsicRef {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "IntrinsicRef({} {}/{})", self.group, self.table().name, self.name())
    }
}

/// Equality compares group index, group name, and operation index.
impl PartialEq for IntrinsicRef {
    fn eq(&self, other: &Self) -> bool {
        (self.group, self.table().name, self.op) == (other.group, other.table().name, other.op)
    }
}

impl Eq for IntrinsicRef {}

/// A group of operations. `#[derive(Group)]` declares one, on an enum with a variant for each operation.
///
/// ```ignore
/// /// Weak references.
/// #[derive(Group)]
/// #[group(name = "weak", number = 10, calls = Weak::run)]
/// pub enum Weak {
///     /// `(make-weak x)`: ...
///     #[op("make-weak", 1, DISCARD | TRUTHY | CONSTRUCTS, makes = Weak)] MakeWeak,
///     #[op("weak?", 1, FOLD | DISCARD | PREDICATE, rule = Weak::is_weak)] IsWeak,
/// }
/// ```
///
/// # The group
///
/// `#[group(..)]` has these parts:
///
/// - `name = ".."` is the name of the group in images and diagnostics.
/// - `number = N` is [`Group::NUMBER`].
/// - `calls = function` names the function that runs the value operations, and `replies = function` the one that runs the
///   reply operations. A group has at least one. Both take the operation as the enum.
/// - `structs(A, B)` lists the builtin structs of the group. See [`Declaration`](crate::structs::Declaration).
/// - `crate = path` names this crate, for a crate that does not depend on it by the name `ragwort_vm_core`. The path can be
///   of a module that exports the same items, as `ragwort_vm` does.
///
/// # An operation
///
/// `#[op("name", arity, FLAGS)]` declares a value operation, as [`IntrinsicOp::value`] does, and `#[reply(..)]` a reply
/// operation, as [`IntrinsicOp::reply`] does. The flags are [`Traits`], written `A | B`, and can be left out. These can follow:
///
/// - `rule = function` gives the operation a [`Rule`].
/// - `makes = Kind` says that the operation returns a new object of this [`Kind`].
/// - `builds = Struct` says that the operation returns instances of a struct of the group. See [`IntrinsicOp::builds`].
/// - `returns = kinds` gives the [`Kinds`] of the values a call returns. See [`IntrinsicOp::returns`].
/// - `needs_all = kinds` or `needs_first = kinds` gives the kinds that every argument, or the first, has once a call
///   returns. See [`IntrinsicOp::needs`].
/// - `test = test` says what a type predicate accepts. See [`IntrinsicOp::test`].
///
/// The arity is encoded as in [`crate::objects::Bytecode`], or is [`Shape::EVEN`] for an even number of arguments.
///
/// An operation that refuses some arguments is not [`Traits::DISCARD`]. This is easy to get wrong for the constructor of a
/// struct, which often checks what it is given.
///
/// # Generated code
///
/// - `Clone`, `Copy`, `Debug`, `PartialEq`, `Eq` and `Hash` for the enum. A derive cannot see the other derives of its
///   item, so it cannot add only the missing ones.
/// - `ALL`, `of`, `op`, `def`, `name` and `run` on the enum.
/// - The table, in a `static`. It names one function for each operation and number of arguments, so that the compiler
///   resolves the `match` of the group's function for each.
pub trait Group: 'static {
    const TABLE: &'static IntrinsicTable;
    /// The number of the group. No other group of a set may have it, and numbers below 256 are for Ragwort's own groups. The
    /// ids of the group's struct types hold it. See [`BuiltinStruct`].
    const NUMBER: u16;
}

/// Singly-linked list of group tables in registration order (used by [`Intrinsics::GROUPS`]).
#[derive(Debug)]
pub struct GroupList {
    table: &'static IntrinsicTable,
    next: Option<&'static GroupList>,
    /// The type of the group, which tells groups with the same name apart.
    id: fn() -> TypeId,
    /// The group's number. See [`Group::NUMBER`].
    number: u16,
}

impl GroupList {
    /// Returns whether a group of `list` has the number `number`.
    const fn numbered(mut list: Option<&'static GroupList>, number: u16) -> bool {
        while let Some(entry) = list {
            if entry.number == number {
                return true;
            }
            list = entry.next;
        }
        false
    }

    /// Returns the entry of this group in [`REGISTERED`], adding one if needed. Returns `None` if all entries are taken.
    fn register(&'static self) -> Option<u8> {
        let id = (self.id)();
        for (index, entry) in REGISTERED.iter().enumerate() {
            // Another thread may take a free entry first. The loop then checks that entry's group.
            let &(taken, _) = entry.get_or_init(|| (id, self.table));
            if taken == id {
                return u8::try_from(index).ok();
            }
        }
        None
    }
}

/// The most groups that a program can make references to.
const MAX_REGISTERED: usize = 255;

/// The groups that references were made to, in order of first use, with their types.
static REGISTERED: [OnceLock<(TypeId, &'static IntrinsicTable)>; MAX_REGISTERED] = [const { OnceLock::new() }; MAX_REGISTERED];

/// A set of groups, numbered from 0 in order. See the [module documentation](self).
pub trait Intrinsics: 'static {
    /// Linked list of group tables, stored as a constant so machines and compilers can wrap it in [`Groups`].
    const GROUPS: Option<&'static GroupList>;
}

/// Empty group set.
impl Intrinsics for () {
    const GROUPS: Option<&'static GroupList> = None;
}

/// Prepends group `First` (index 0) before `Others`.
impl<First: Group, Others: Intrinsics> Intrinsics for (First, Others) {
    const GROUPS: Option<&'static GroupList> = {
        // The id of a builtin struct holds the number of its group. Two groups with one number would share ids.
        assert!(!GroupList::numbered(Others::GROUPS, First::NUMBER), "two groups of the set have the same number");
        Some(&GroupList { table: First::TABLE, next: Others::GROUPS, id: TypeId::of::<First>, number: First::NUMBER })
    };
}

/// Max register-argument count copied to a stack array in [`Context::run_value_in_registers`] before spilling to a `Vec`.
const ON_STACK: usize = 8;

impl<'gc> Context<'_, 'gc> {
    /// Dispatches the value operation at flat `index` (see [`IntrinsicRef::index`]) with `args`. Fails with [`Fault::Malformed`] if out of bounds or not a value op, and [`Fault::Arity`] on argument-count mismatch.
    #[inline(always)]
    pub fn run_value(&mut self, index: u16, args: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
        let run = OpFns::find(self.intrinsics, index)?.values.slice;
        let mut fault = Fault::WrongType;
        ValueFns::checked(run(self.mc, &mut self.fuel, Some(self.task), &mut fault, args), fault)
    }
    /// 1-argument fast path for [`Context::run_value`].
    #[inline(always)]
    pub fn run_value1(&mut self, index: u16, first: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let run = OpFns::find(self.intrinsics, index)?.values.one;
        let mut fault = Fault::WrongType;
        ValueFns::checked(run(self.mc, &mut self.fuel, Some(self.task), &mut fault, first), fault)
    }
    /// 2-argument fast path for [`Context::run_value`].
    #[inline(always)]
    pub fn run_value2(&mut self, index: u16, first: Value<'gc>, second: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let run = OpFns::find(self.intrinsics, index)?.values.two;
        let mut fault = Fault::WrongType;
        ValueFns::checked(run(self.mc, &mut self.fuel, Some(self.task), &mut fault, first, second), fault)
    }
    /// 3-argument fast path for [`Context::run_value`].
    #[inline(always)]
    pub fn run_value3(&mut self, index: u16, first: Value<'gc>, second: Value<'gc>, third: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let run = OpFns::find(self.intrinsics, index)?.values.three;
        let mut fault = Fault::WrongType;
        ValueFns::checked(run(self.mc, &mut self.fuel, Some(self.task), &mut fault, first, second, third), fault)
    }
    /// Dispatches [`Context::run_value`] using `count` consecutive registers starting at `base` in `frame`.
    #[inline(always)]
    pub fn run_value_in_registers(&mut self, index: u16, frame: Frame<'_, 'gc>, base: u8, count: u8) -> Result<Value<'gc>, Fault> {
        match count {
            1 => return self.run_value1(index, frame.get(base)),
            2 => return self.run_value2(index, frame.get(base), frame.get(base.wrapping_add(1))),
            3 => return self.run_value3(index, frame.get(base), frame.get(base.wrapping_add(1)), frame.get(base.wrapping_add(2))),
            _ => {}
        }
        let count = usize::from(count);
        if count <= ON_STACK {
            let mut values = [Value::VOID; ON_STACK];
            for (offset, slot) in values[..count].iter_mut().enumerate() {
                *slot = frame.get(base.wrapping_add(offset as u8));
            }
            return self.run_value(index, &values[..count]);
        }
        let mut values = Vec::with_capacity(count);
        for offset in 0..count {
            values.push(frame.get(base.wrapping_add(offset as u8)));
        }
        self.run_value(index, &values)
    }
}

/// Runtime handle to an ordered set of intrinsic groups (wrapping [`Intrinsics::GROUPS`]).
#[derive(Clone, Copy)]
pub struct Groups {
    list: Option<&'static GroupList>,
}

impl Groups {
    /// The empty set.
    pub const NONE: Groups = Groups::of::<()>();

    /// Returns the groups of `B`.
    pub const fn of<B: Intrinsics>() -> Groups {
        Groups { list: B::GROUPS }
    }

    /// Returns the tables of the groups, in order.
    pub fn iter(self) -> impl Iterator<Item = &'static IntrinsicTable> {
        self.lists().map(|list| list.table)
    }

    /// Flattens all operations across groups into a dispatch slice indexed by [`IntrinsicRef::index`].
    pub fn calls(self) -> Box<[OpFns]> {
        let mut calls = Vec::new();
        for table in self.iter() {
            for op in table.ops {
                calls.push(OpFns::of(op));
            }
        }
        calls.into_boxed_slice()
    }

    fn lists(self) -> impl Iterator<Item = &'static GroupList> {
        std::iter::successors(self.list, |list| list.next)
    }

    /// Returns the number of groups.
    #[inline]
    pub fn len(self) -> usize {
        self.iter().count()
    }

    /// Returns whether the set has no groups.
    #[inline]
    pub fn is_empty(self) -> bool {
        self.list.is_none()
    }

    /// Returns the table of group `group`.
    #[inline]
    pub fn get(self, group: u8) -> Option<&'static IntrinsicTable> {
        self.iter().nth(usize::from(group))
    }

    /// Returns the number of the group named `name`.
    #[inline]
    pub fn number(self, name: &str) -> Option<u8> {
        let position = self.iter().position(|table| table.name == name)?;
        u8::try_from(position).ok()
    }

    /// Returns a handle to operation `op` in `group`, if in bounds.
    #[inline]
    pub fn op(self, group: u8, op: u16) -> Option<IntrinsicRef> {
        let mut first = 0usize;
        for (number, list) in self.lists().enumerate() {
            if number == usize::from(group) {
                list.table.ops.get(usize::from(op))?;
                u16::try_from(first + usize::from(op)).ok()?;
                return Some(IntrinsicRef { table: list.register()?, group, op, first: first as u16 });
            }
            first += list.table.ops.len();
        }
        None
    }

    /// Returns a handle to the operation at flat `index` across all groups, if in bounds. See [`IntrinsicRef::index`].
    pub fn at(self, index: u16) -> Option<IntrinsicRef> {
        let mut first = 0usize;
        for (number, list) in self.lists().enumerate() {
            let count = list.table.ops.len();
            if usize::from(index) < first + count {
                return self.op(u8::try_from(number).ok()?, (usize::from(index) - first) as u16);
            }
            first += count;
        }
        None
    }
}

impl Default for Groups {
    fn default() -> Self {
        Groups::NONE
    }
}

/// Lists the names of the groups.
impl std::fmt::Debug for Groups {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_list().entries(self.iter().map(|table| table.name)).finish()
    }
}

/// Expands a list of group types into a nested tuple implementing [`Intrinsics`]: `intrinsics!(A, B)` becomes `(A, (B, ()))`.
#[macro_export]
macro_rules! intrinsics {
    () => { () };
    ($first:ty $(, $others:ty)* $(,)?) => { ($first, $crate::intrinsics!($($others),*)) };
}
