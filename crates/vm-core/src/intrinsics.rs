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

use crate::objects::Task;
use crate::kind::Kind;
use crate::simplify::Rule;
use crate::structs::BuiltinStruct;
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

    /// Unwraps `result`, or writes the error into `fault` and returns [`Value::VALUES`] as a sentinel. Used by [`group!`](crate::group!) wrappers; see [`ValueFns`].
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

    /// Compile-time arity check used by [`group!`](crate::group!) wrappers.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn accepts(arity: i64, count: u64) -> bool {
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

/// What an operation tells the compiler about a [`BuiltinStruct`]. The compiler trusts it, as it trusts the [`Traits`].
#[derive(Clone, Copy, Debug)]
pub enum StructFact {
    /// The operation is a test of one value. It returns `#t` for an instance of the struct or of a subtype, and `#f` for any
    /// other value. `builtin_test` in [`group!`](crate::group!) declares such an operation and writes its code.
    Tests(&'static BuiltinStruct),
    /// Every value that the operation returns is an instance of the struct itself, and not of a subtype.
    Builds(&'static BuiltinStruct),
    /// The operation takes one value and returns its field at this position. It faults unless the value is an instance of
    /// the struct or of a subtype. `builtin_get` in [`group!`](crate::group!) declares such an operation and writes its code.
    Reads(&'static BuiltinStruct, u16),
    /// The operation takes a value and what to store in its field at this position. It faults unless the value is an
    /// instance of the struct or of a subtype. `builtin_set` in [`group!`](crate::group!) declares such an operation and writes its code.
    Writes(&'static BuiltinStruct, u16),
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
    /// What the operation tells the compiler about a builtin struct.
    pub shows: Option<StructFact>,
}

impl IntrinsicOp {
    /// Returns an operation that returns a value. `run` runs it, and checks the number of arguments against `arity`.
    #[inline]
    pub const fn value(name: &'static str, arity: i64, traits: Traits, run: ValueFns) -> Self {
        IntrinsicOp { name, arity, traits, run: IntrinsicFn::Value(run), rule: None, makes: None, shows: None }
    }

    /// Returns an operation that returns a [`Reply`]. `run` runs it, and checks the number of arguments against `arity`.
    #[inline]
    pub const fn reply(name: &'static str, arity: i64, traits: Traits, run: ReplyFn) -> Self {
        IntrinsicOp { name, arity, traits, run: IntrinsicFn::Reply(run), rule: None, makes: None, shows: None }
    }

    /// Returns the operation with the rule `rule`.
    pub const fn with_rule(self, rule: Rule) -> Self {
        IntrinsicOp { rule: Some(rule), ..self }
    }

    /// Returns the operation with result kind `kind`.
    pub const fn with_kind(self, kind: Kind) -> Self {
        IntrinsicOp { makes: Some(kind), ..self }
    }

    /// Returns the operation as the test of the builtin struct `tested`. See [`StructFact::Tests`].
    pub const fn testing(self, tested: &'static BuiltinStruct) -> Self {
        IntrinsicOp { shows: Some(StructFact::Tests(tested)), ..self }
    }

    /// Returns the operation as the read of field `field` of the builtin struct `read`. See [`StructFact::Reads`].
    pub const fn reading(self, read: &'static BuiltinStruct, field: u16) -> Self {
        IntrinsicOp { shows: Some(StructFact::Reads(read, field)), ..self }
    }

    /// Returns the operation as the write of field `field` of the builtin struct `written`. See [`StructFact::Writes`].
    pub const fn writing(self, written: &'static BuiltinStruct, field: u16) -> Self {
        IntrinsicOp { shows: Some(StructFact::Writes(written, field)), ..self }
    }

    /// Returns the operation as one that returns instances of the builtin struct `built`. See [`StructFact::Builds`].
    pub const fn building(self, built: &'static BuiltinStruct) -> Self {
        IntrinsicOp { makes: Some(Kind::Struct), shows: Some(StructFact::Builds(built)), ..self }
    }

    /// Returns whether the operation takes `count` arguments.
    #[inline]
    pub fn takes(&self, count: usize) -> bool {
        Modules::takes(self.arity, count)
    }

    /// Returns the numbers of arguments the operation takes.
    pub fn expected_arity(&self) -> ExpectedArity {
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

/// A group of operations. The [`group!`](crate::group!) macro declares one.
pub trait Group: 'static {
    const TABLE: &'static IntrinsicTable;
    /// The number of the group. No other group of a set may have it, and numbers below 256 are for Ragwort's own groups. The
    /// ids of the group's struct types hold it. See [`builtin_structs!`](crate::builtin_structs!).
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

/// Declares an intrinsic group enum and its [`Group`] implementation. `calls` specifies the
/// value-op dispatcher and `replies` the reply-op dispatcher (at least one is required); both
/// receive the operation as the generated enum.
///
/// `number N` gives the group its number. See [`Group::NUMBER`]. `structs Name` after it gives
/// the group the struct types of `Name`, which [`builtin_structs!`](crate::builtin_structs!) declares.
///
/// Operations use `Variant = value(name, arity, FLAGS)` or `reply(...)` (matching
/// [`IntrinsicOp::value`] / [`IntrinsicOp::reply`] and [`Traits`] flags), with optional `rule f`
/// attaching a [`Rule`].
///
/// These forms tell the compiler about the group's structs. See [`StructFact`]. The macro writes the code of the first three,
/// so no dispatcher runs them.
///
/// - `Variant = builtin_test(name, Structs::Struct)` declares the test of a struct.
/// - `Variant = builtin_get(name, Structs::Struct, "field")` declares the accessor of a field. It also reads a private field.
/// - `Variant = builtin_set(name, Structs::Struct, "field")` declares the mutator of a field, which must be `MUTABLE`.
/// - `builds Structs::Struct` after an operation says that it returns instances of the struct.
///
/// A field that the struct does not declare is an error when the group is compiled.
///
/// Generates per-operation monomorphized wrapper functions in the static table so LLVM can
/// constant-fold the enum dispatch.
///
/// ```ignore
/// ragwort_vm_core::group! {
///     /// Weak references.
///     pub enum Weak in "weak" number 10 calls run {
///         /// `(make-weak x)`: ...
///         MakeWeak = value("make-weak", 1, DISCARD | TRUTHY | CONSTRUCTS),
///         IsWeak = value("weak?", 1, FOLD | DISCARD | PREDICATE) rule is_weak,
///     }
/// }
/// ```
#[macro_export]
macro_rules! group {
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident in $group:literal number $number:literal $(structs $structs:ident)? calls $call:path, replies $reply:path { $($body:tt)* }
    ) => {
        $crate::group!(@define [$(#[$meta])*] $vis $name $group $number [$($structs)?] [$call] [$reply] { $($body)* });
    };
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident in $group:literal number $number:literal $(structs $structs:ident)? calls $call:path { $($body:tt)* }
    ) => {
        $crate::group!(@define [$(#[$meta])*] $vis $name $group $number [$($structs)?] [$call] [] { $($body)* });
    };
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident in $group:literal number $number:literal $(structs $structs:ident)? replies $reply:path { $($body:tt)* }
    ) => {
        $crate::group!(@define [$(#[$meta])*] $vis $name $group $number [$($structs)?] [] [$reply] { $($body)* });
    };
    (
        @define [$($meta:tt)*] $vis:vis $name:ident $group:literal $number:literal [$($structs:ident)?] [$($call:path)?] [$($reply:path)?] {
            $($(#[$doc:meta])* $variant:ident = $kind:ident($text:literal, $arity:expr $(, $($flag:ident)|+)? $(, $field:literal)?) $(makes $made:ident)? $(builds $built:ident :: $built_as:ident)? $(rule $rule:path)?),* $(,)?
        }
    ) => {
        $($meta)*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        #[repr(u16)]
        $vis enum $name {
            $($(#[$doc])* $variant),*
        }

        impl $name {
            /// All operations in declaration order.
            pub const ALL: &'static [$name] = &[$($name::$variant),*];

            /// Converts a numeric index to its enum variant.
            pub const fn of(op: u16) -> Option<$name> {
                if (op as usize) < Self::ALL.len() {
                    Some(Self::ALL[op as usize])
                } else {
                    None
                }
            }

            /// Returns the numeric index of this operation.
            pub const fn op(self) -> u16 {
                self as u16
            }

            /// Returns this operation's [`IntrinsicOp`](crate::IntrinsicOp) descriptor.
            pub fn def(self) -> &'static $crate::IntrinsicOp {
                &<$name as $crate::Group>::TABLE.ops[self as usize]
            }

            /// Returns this operation's Scheme name.
            pub fn name(self) -> &'static str {
                self.def().name
            }

            /// Evaluates this operation with `args` outside the VM loop; see [`IntrinsicRef::run`](crate::IntrinsicRef::run).
            pub fn run<'gc>(self, mc: &$crate::gc::Mutation<'gc>, args: &[$crate::gc::Value<'gc>], fuel: &mut $crate::Fuel) -> Result<$crate::gc::Value<'gc>, $crate::Fault> {
                self.def().run_outside(mc, args, fuel)
            }

            $(
                /// Slice-argument wrapper for value operation `OP` with encoded arity `ARITY` (delegates 1–3 arg fixed-arity ops to specialized wrappers). See [`ValueFns`](crate::ValueFns).
                #[inline(never)]
                fn call_slice<'gc, const OP: u16, const ARITY: i64>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    args: &[$crate::gc::Value<'gc>],
                ) -> $crate::gc::Value<'gc> {
                    if !$crate::intrinsics::ValueFns::accepts(ARITY, args.len() as u64) {
                        return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity);
                    }
                    if $crate::intrinsics::ValueFns::in_arrays(ARITY) {
                        return match *args {
                            [first] => $name::call_one::<OP, ARITY>(mc, fuel, task, fault, first),
                            [first, second] => $name::call_two::<OP, ARITY>(mc, fuel, task, fault, first, second),
                            [first, second, third] => $name::call_three::<OP, ARITY>(mc, fuel, task, fault, first, second, third),
                            _ => $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity),
                        };
                    }
                    let Some(op) = $name::of(OP) else { return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Malformed) };
                    $crate::intrinsics::ValueFns::returned($call(op, &mut $crate::HostContext { mc, fuel, task }, args), fault)
                }

                /// 1-argument wrapper for value operation `OP`. See [`ValueFns`](crate::ValueFns).
                #[inline(never)]
                fn call_one<'gc, const OP: u16, const ARITY: i64>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    first: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    if !$crate::intrinsics::ValueFns::accepts(ARITY, 1) {
                        return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity);
                    }
                    let Some(op) = $name::of(OP) else { return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Malformed) };
                    $crate::intrinsics::ValueFns::returned($call(op, &mut $crate::HostContext { mc, fuel, task }, [first]), fault)
                }

                /// 2-argument wrapper for value operation `OP`. See [`ValueFns`](crate::ValueFns).
                #[inline(never)]
                fn call_two<'gc, const OP: u16, const ARITY: i64>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    first: $crate::gc::Value<'gc>,
                    second: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    if !$crate::intrinsics::ValueFns::accepts(ARITY, 2) {
                        return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity);
                    }
                    let Some(op) = $name::of(OP) else { return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Malformed) };
                    $crate::intrinsics::ValueFns::returned($call(op, &mut $crate::HostContext { mc, fuel, task }, [first, second]), fault)
                }

                /// 3-argument wrapper for value operation `OP`. See [`ValueFns`](crate::ValueFns).
                #[inline(never)]
                fn call_three<'gc, const OP: u16, const ARITY: i64>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    first: $crate::gc::Value<'gc>,
                    second: $crate::gc::Value<'gc>,
                    third: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    if !$crate::intrinsics::ValueFns::accepts(ARITY, 3) {
                        return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity);
                    }
                    let Some(op) = $name::of(OP) else { return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Malformed) };
                    $crate::intrinsics::ValueFns::returned($call(op, &mut $crate::HostContext { mc, fuel, task }, [first, second, third]), fault)
                }
            )?

            $(
                /// Slice-argument wrapper for the test of the struct at `AT` in the group's list. See [`StructFact::Tests`](crate::intrinsics::StructFact::Tests).
                #[allow(dead_code)]
                fn test_slice<'gc, const AT: u16>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    args: &[$crate::gc::Value<'gc>],
                ) -> $crate::gc::Value<'gc> {
                    match *args {
                        [first] => $name::test_one::<AT>(mc, fuel, task, fault, first),
                        _ => $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity),
                    }
                }

                /// 1-argument wrapper for the test of the struct at `AT`.
                #[allow(dead_code)]
                fn test_one<'gc, const AT: u16>(
                    mc: &$crate::gc::Mutation<'gc>,
                    _: &mut $crate::Fuel,
                    _: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    first: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    let Some(declared) = $structs::TABLE.get(AT as usize) else { return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Malformed) };
                    $crate::gc::Value::boolean($crate::structs::Structs(mc).builtin_of(first, declared).is_some())
                }

                /// Slice-argument wrapper for the read of field `FIELD` of the struct at `AT`. See [`StructFact::Reads`](crate::intrinsics::StructFact::Reads).
                #[allow(dead_code)]
                fn get_slice<'gc, const AT: u16, const FIELD: u16>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    args: &[$crate::gc::Value<'gc>],
                ) -> $crate::gc::Value<'gc> {
                    match *args {
                        [first] => $name::get_one::<AT, FIELD>(mc, fuel, task, fault, first),
                        _ => $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity),
                    }
                }

                /// 1-argument wrapper for the read of field `FIELD` of the struct at `AT`.
                #[allow(dead_code)]
                fn get_one<'gc, const AT: u16, const FIELD: u16>(
                    mc: &$crate::gc::Mutation<'gc>,
                    _: &mut $crate::Fuel,
                    _: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    first: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    let Some(declared) = $structs::TABLE.get(AT as usize) else { return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Malformed) };
                    $crate::intrinsics::ValueFns::returned($crate::structs::Structs(mc).builtin_field(first, declared, FIELD as usize), fault)
                }

                /// Slice-argument wrapper for the write of field `FIELD` of the struct at `AT`. See [`StructFact::Writes`](crate::intrinsics::StructFact::Writes).
                #[allow(dead_code)]
                fn set_slice<'gc, const AT: u16, const FIELD: u16>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    args: &[$crate::gc::Value<'gc>],
                ) -> $crate::gc::Value<'gc> {
                    match *args {
                        [first, second] => $name::set_two::<AT, FIELD>(mc, fuel, task, fault, first, second),
                        _ => $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity),
                    }
                }

                /// 2-argument wrapper for the write of field `FIELD` of the struct at `AT`.
                #[allow(dead_code)]
                fn set_two<'gc, const AT: u16, const FIELD: u16>(
                    mc: &$crate::gc::Mutation<'gc>,
                    _: &mut $crate::Fuel,
                    _: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    first: $crate::gc::Value<'gc>,
                    second: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    let Some(declared) = $structs::TABLE.get(AT as usize) else { return $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Malformed) };
                    match $crate::structs::Structs(mc).set_builtin_field(first, declared, FIELD as usize, second) {
                        Ok(()) => $crate::gc::Value::VOID,
                        Err(refused) => $crate::intrinsics::ValueFns::failed(fault, refused),
                    }
                }

                /// 1-argument wrapper for a generated operation that takes two arguments.
                #[allow(dead_code)]
                fn refuse_one<'gc>(
                    _: &$crate::gc::Mutation<'gc>,
                    _: &mut $crate::Fuel,
                    _: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    _: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity)
                }

                /// 2-argument wrapper for a generated operation that takes one argument.
                #[allow(dead_code)]
                fn refuse_two<'gc>(
                    _: &$crate::gc::Mutation<'gc>,
                    _: &mut $crate::Fuel,
                    _: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    _: $crate::gc::Value<'gc>,
                    _: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity)
                }

                /// 3-argument wrapper for a generated operation, which takes fewer arguments.
                #[allow(dead_code)]
                fn refuse_three<'gc>(
                    _: &$crate::gc::Mutation<'gc>,
                    _: &mut $crate::Fuel,
                    _: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    _: $crate::gc::Value<'gc>,
                    _: $crate::gc::Value<'gc>,
                    _: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    $crate::intrinsics::ValueFns::failed(fault, $crate::Fault::Arity)
                }
            )?

            $(
                /// Wrapper for reply operation `OP` with encoded arity `ARITY`.
                fn reply_op<'s, 'gc, const OP: u16, const ARITY: i64>(cx: &mut $crate::HostContext<'s, 'gc>, args: $crate::HostArgs<'s, 'gc>) -> Result<$crate::Reply<'gc>, $crate::Fault> {
                    let Some(op) = $name::of(OP) else { return Err($crate::Fault::Malformed) };
                    if !$crate::intrinsics::ValueFns::accepts(ARITY, args.len() as u64) {
                        return Err($crate::Fault::Arity);
                    }
                    $reply(op, cx, args)
                }
            )?
        }

        impl $crate::Group for $name {
            const NUMBER: u16 = $number;

            // Stored in a `static` so wrapper functions are monomorphized once in the defining crate.
            const TABLE: &'static $crate::IntrinsicTable = {
                static TABLE: $crate::IntrinsicTable = $crate::IntrinsicTable {
                    name: $group,
                    ops: &[$($crate::group!(@op $name, $variant, $kind, $text, $arity, [$($($flag)|+)?] $(, field $field)? $(, $rule)?)$(.with_kind($crate::kind::Kind::$made))?$(.building($built::$built_as.def()))?),*],
                    structs: $crate::group!(@structs $($structs)?),
                };
                &TABLE
            };
        }
    };
    (@structs) => {
        &[]
    };
    (@structs $structs:ident) => {
        $structs::TABLE
    };
    (@op $name:ident, $variant:ident, value, $text:literal, $arity:expr, [$($flag:ident)|*]) => {
        $crate::IntrinsicOp::value($text, $arity, $crate::Traits::from_bits_truncate(0 $(| $crate::Traits::$flag.bits())*), $crate::ValueFns {
            slice: $name::call_slice::<{ $name::$variant as u16 }, { $arity }>,
            one: $name::call_one::<{ $name::$variant as u16 }, { $arity }>,
            two: $name::call_two::<{ $name::$variant as u16 }, { $arity }>,
            three: $name::call_three::<{ $name::$variant as u16 }, { $arity }>,
        })
    };
    (@op $name:ident, $variant:ident, builtin_test, $text:literal, $tested:expr, []) => {
        $crate::IntrinsicOp::value($text, 1, $crate::Traits::from_bits_truncate($crate::Traits::FOLD.bits() | $crate::Traits::DISCARD.bits() | $crate::Traits::PREDICATE.bits()), $crate::ValueFns {
            slice: $name::test_slice::<{ $tested as u16 }>,
            one: $name::test_one::<{ $tested as u16 }>,
            two: $name::refuse_two,
            three: $name::refuse_three,
        }).testing($tested.def())
    };
    // Not `DISCARD`: the compiler learns from a read that returned that its argument is an instance.
    (@op $name:ident, $variant:ident, builtin_get, $text:literal, $read:expr, [], field $field:literal) => {
        $crate::IntrinsicOp::value($text, 1, $crate::Traits::REORDER, $crate::ValueFns {
            slice: $name::get_slice::<{ $read as u16 }, { $read.def().position($field) }>,
            one: $name::get_one::<{ $read as u16 }, { $read.def().position($field) }>,
            two: $name::refuse_two,
            three: $name::refuse_three,
        }).reading($read.def(), $read.def().position($field))
    };
    (@op $name:ident, $variant:ident, builtin_set, $text:literal, $written:expr, [], field $field:literal) => {
        $crate::IntrinsicOp::value($text, 2, $crate::Traits::empty(), $crate::ValueFns {
            slice: $name::set_slice::<{ $written as u16 }, { $written.def().written_position($field) }>,
            one: $name::refuse_one,
            two: $name::set_two::<{ $written as u16 }, { $written.def().written_position($field) }>,
            three: $name::refuse_three,
        }).writing($written.def(), $written.def().written_position($field))
    };
    (@op $name:ident, $variant:ident, reply, $text:literal, $arity:expr, [$($flag:ident)|*]) => {
        $crate::IntrinsicOp::reply($text, $arity, $crate::Traits::from_bits_truncate(0 $(| $crate::Traits::$flag.bits())*), $name::reply_op::<{ $name::$variant as u16 }, { $arity }>)
    };
    (@op $name:ident, $variant:ident, $kind:ident, $text:literal, $arity:expr, [$($flag:ident)|*], $rule:path) => {
        $crate::group!(@op $name, $variant, $kind, $text, $arity, [$($flag)|*]).with_rule($rule)
    };
}
