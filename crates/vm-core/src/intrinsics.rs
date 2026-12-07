//! Intrinsic groups: the primitives that a program calls, grouped and dispatched statically.
//!
//! A [`Group`] is a table of operations. Each operation holds the Rust function that runs it. A machine runs code that calls the
//! groups of a set, its [`Groups`]. Each call names its group and operation by number. The machine finds the operation in its
//! group's table and calls its function through a function pointer. So the run loop is compiled once, in this crate, whatever the
//! groups are, and every group is called the same way.
//!
//! A set is written as a type, a [`Intrinsics`]. Groups compose as nested pairs, ending in `()`. The [`intrinsics!`](crate::intrinsics!)
//! macro writes the type, and [`Groups::of`] gives its groups:
//!
//! ```ignore
//! type Bot = ragwort_vm::intrinsics!(Text, Discord);   // (Text, (Discord, ()))
//! ```
//!
//! An operation is one of two kinds. A value operation returns a value and runs inside the instruction that calls it. A reply
//! operation returns a [`Reply`]: a value, a call, a raise or a deferral.

use ragwort_types::gc::{Frame, Gc, Mutation, Value};

use crate::objects::Task;
use crate::simplify::Rule;
use crate::{Context, Fault, Fuel};
use crate::frame::{ExpectedArity, Shape};
use crate::module::{HostArgs, HostContext, Reply, takes};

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
        /// The result of a [`Traits::FOLD`] operation can depend on state that a program changes, such as an element of a vector.
        const CHANGES = 1 << 9;
        /// The result is a new object made from the arguments. The compiler shows a variable bound to such a call to rules as
        /// [`Known::Made`](crate::simplify::Known::Made). The operation must also be [`Traits::DISCARD`].
        const CONSTRUCTS = 1 << 10;
        /// The result is a new object of a kind of the group's own, so no type predicate of the core holds for it. For example,
        /// `(pair? (make-weak x))` is `#f`. The operation must also be [`Traits::DISCARD`].
        const OWN_KIND = 1 << 11;
        /// The operation runs for what its first argument names: a procedure, a symbol, or a pair whose first element is a symbol.
        /// An error of the operation names that, and not the operation, and lists the other arguments. See [`Operation::First`](crate::failure::Operation::First). A
        /// reply operation can have this flag too. It tells the compiler nothing.
        const FOR_FIRST = 1 << 12;
    }
}

/// Runs a value operation with the arguments in a slice. See [`ValueFns`].
pub type SliceFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, Option<Gc<'gc, Task>>, &mut Fault, &[Value<'gc>]) -> Value<'gc>;

/// Runs a value operation with one argument. See [`ValueFns`].
pub type OneFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, Option<Gc<'gc, Task>>, &mut Fault, Value<'gc>) -> Value<'gc>;

/// Runs a value operation with two arguments. See [`ValueFns`].
pub type TwoFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, Option<Gc<'gc, Task>>, &mut Fault, Value<'gc>, Value<'gc>) -> Value<'gc>;

/// Runs a value operation with three arguments. See [`ValueFns`].
pub type ThreeFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, Option<Gc<'gc, Task>>, &mut Fault, Value<'gc>, Value<'gc>, Value<'gc>) -> Value<'gc>;

/// The functions that run a value operation. A call with one, two or three arguments goes to `one`, `two` or `three`, which take
/// the arguments in registers. Any other call goes to `slice`.
///
/// Each function takes the machine's [`Mutation`], its fuel and its running task, which is `None` when the compiler folds a call.
/// It returns the value of the call. On a fault, it writes the fault to its `&mut Fault` and returns [`Value::VALUES`]. A value
/// operation never returns that marker, so the caller makes one test. If the operation does not take that many arguments, the
/// fault is [`Fault::Arity`].
#[derive(Clone, Copy, Debug)]
pub struct ValueFns {
    pub slice: SliceFn,
    pub one: OneFn,
    pub two: TwoFn,
    pub three: ThreeFn,
}

/// The functions of one operation, as a machine calls them. Those of the other kind of operation fail with [`Fault::Malformed`].
#[derive(Clone, Copy, Debug)]
pub struct OpFns {
    pub values: ValueFns,
    pub reply: ReplyFn,
}

impl OpFns {
    /// The functions that fail, for no operation.
    const REFUSED: ValueFns = ValueFns { slice: refuse_slice, one: refuse_one, two: refuse_two, three: refuse_three };

    /// Returns the functions of `op`.
    pub fn of(op: &IntrinsicOp) -> OpFns {
        match op.run {
            IntrinsicFn::Value(values) => OpFns { values, reply: refuse_reply },
            IntrinsicFn::Reply(reply) => OpFns { values: OpFns::REFUSED, reply },
        }
    }
}

/// Runs a reply operation with its arguments. It fails with [`Fault::Arity`] if the operation does not take that many arguments.
pub type ReplyFn = for<'s, 'gc> fn(&mut HostContext<'s, 'gc>, HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault>;

/// The function that runs an operation. A value operation returns a value and runs inside the instruction that calls it. A reply
/// operation returns a [`Reply`].
#[derive(Clone, Copy, Debug)]
pub enum IntrinsicFn {
    Value(ValueFns),
    Reply(ReplyFn),
}

/// One operation of a group.
#[derive(Clone, Copy, Debug)]
pub struct IntrinsicOp {
    pub name: &'static str,
    /// The numbers of arguments it takes, encoded as a [`crate::objects::Bytecode`] encodes them.
    pub arity: i64,
    pub traits: Traits,
    pub run: IntrinsicFn,
    /// The rule that simplifies its calls when code is compiled. See [`crate::simplify`].
    pub rule: Option<Rule>,
}

impl IntrinsicOp {
    /// Returns an operation that returns a value. `run` runs it, and checks the number of arguments against `arity`.
    #[inline]
    pub const fn value(name: &'static str, arity: i64, traits: Traits, run: ValueFns) -> Self {
        IntrinsicOp { name, arity, traits, run: IntrinsicFn::Value(run), rule: None }
    }

    /// Returns an operation that returns a [`Reply`]. `run` runs it, and checks the number of arguments against `arity`.
    #[inline]
    pub const fn reply(name: &'static str, arity: i64, traits: Traits, run: ReplyFn) -> Self {
        IntrinsicOp { name, arity, traits, run: IntrinsicFn::Reply(run), rule: None }
    }

    /// Returns the operation with the rule `rule`.
    pub const fn with_rule(self, rule: Rule) -> Self {
        IntrinsicOp { rule: Some(rule), ..self }
    }

    /// Returns whether the operation takes `count` arguments.
    #[inline]
    pub fn takes(&self, count: usize) -> bool {
        takes(self.arity, count)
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

    /// Returns whether the flag `flag` holds. A reply operation has none.
    const fn has(&self, flag: Traits) -> bool {
        !self.calls() && self.traits.contains(flag)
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
        (self.has(Traits::DISCARD) && !self.has(Traits::DYNAMIC)) || self.has(Traits::REORDER)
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
        self.has(Traits::FOLD) && !self.has(Traits::CHANGES)
    }

    /// See [`crate::CoreIntrinsic::is_commutative_binary`].
    pub const fn is_commutative_binary(&self) -> bool {
        self.has(Traits::COMMUTE)
    }

    /// Returns whether a call makes a new object from its arguments. See [`Traits::CONSTRUCTS`].
    pub const fn constructs(&self) -> bool {
        self.has(Traits::CONSTRUCTS) && self.has(Traits::DISCARD)
    }

    /// Returns whether the result is a new object of a kind of the group's own. See [`Traits::OWN_KIND`].
    pub const fn makes_own_kind(&self) -> bool {
        self.has(Traits::OWN_KIND) && self.has(Traits::DISCARD)
    }
}

/// The operations of a group, by number. `name` names the group in images and errors.
#[derive(Debug)]
pub struct IntrinsicTable {
    pub name: &'static str,
    pub ops: &'static [IntrinsicOp],
}

impl IntrinsicTable {
    /// Returns the number of the operation named `name`.
    #[inline]
    pub fn find(&self, name: &str) -> Option<u16> {
        let index = self.ops.iter().position(|op| op.name == name)?;
        u16::try_from(index).ok()
    }
}

/// One operation of a group: the group's number in its set, the group, and the operation's number there. [`Groups::op`] makes one.
/// It is small, because every primitive call in the compilers' code holds one.
#[derive(Clone, Copy)]
pub struct IntrinsicRef {
    list: &'static GroupList,
    group: u8,
    op: u16,
    /// The index of the group's first operation among the operations of all the groups of the set.
    first: u16,
}

impl IntrinsicRef {
    /// Returns the number of the group.
    pub fn group(self) -> u8 {
        self.group
    }

    /// Returns the table of the group.
    #[inline]
    pub fn table(self) -> &'static IntrinsicTable {
        self.list.table
    }

    /// Returns the number of the operation in its group.
    #[inline]
    pub fn op(self) -> u16 {
        self.op
    }

    /// Returns the index of the operation among the operations of all the groups of the set, in order. An instruction names the
    /// operation by it. See [`Groups::at`].
    #[inline]
    pub fn index(self) -> u16 {
        self.first + self.op
    }

    /// Returns the operation.
    pub fn def(self) -> &'static IntrinsicOp {
        self.table().ops.get(usize::from(self.op)).expect("a reference names an operation of its group")
    }

    #[inline]
    pub fn name(self) -> &'static str {
        self.def().name
    }

    /// Runs the operation with `args`, as the compiler does to fold a call with constant arguments. Fails as a call in the loop
    /// does, and with [`Fault::Malformed`] for a reply operation.
    #[inline]
    pub fn run<'gc>(self, mc: &Mutation<'gc>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        run_outside(self.def(), mc, args, fuel)
    }

    /// Returns operation `op` of the same group.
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

/// Two references are equal if they name the same operation of groups of the same name and number.
impl PartialEq for IntrinsicRef {
    fn eq(&self, other: &Self) -> bool {
        (self.group, self.table().name, self.op) == (other.group, other.table().name, other.op)
    }
}

impl Eq for IntrinsicRef {}

/// A group of operations. The [`group!`](crate::group!) macro declares one.
pub trait Group: 'static {
    const TABLE: &'static IntrinsicTable;
}

/// The groups of a set, as a list of their tables in order. [`Intrinsics::GROUPS`] is one.
#[derive(Debug)]
pub struct GroupList {
    table: &'static IntrinsicTable,
    next: Option<&'static GroupList>,
}

/// Fails with [`Fault::Malformed`]. It is the [`ValueFns`] function of a reply operation.
fn refuse_slice<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: &[Value<'gc>]) -> Value<'gc> {
    failed(fault, Fault::Malformed)
}

/// Works like [`refuse_slice`], for one argument.
fn refuse_one<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>) -> Value<'gc> {
    failed(fault, Fault::Malformed)
}

/// Works like [`refuse_slice`], for two arguments.
fn refuse_two<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>, _: Value<'gc>) -> Value<'gc> {
    failed(fault, Fault::Malformed)
}

/// Fails with [`Fault::Malformed`]. It is the [`ReplyFn`] of a value operation.
fn refuse_reply<'s, 'gc>(_: &mut HostContext<'s, 'gc>, _: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    Err(Fault::Malformed)
}

/// Works like [`refuse_slice`], for three arguments.
fn refuse_three<'gc>(_: &Mutation<'gc>, _: &mut Fuel, _: Option<Gc<'gc, Task>>, fault: &mut Fault, _: Value<'gc>, _: Value<'gc>, _: Value<'gc>) -> Value<'gc> {
    failed(fault, Fault::Malformed)
}

/// A set of groups, numbered from 0 in order. See the [module documentation](self).
pub trait Intrinsics: 'static {
    /// The groups. It is a constant, so a machine and the compilers can hold it as [`Groups`].
    const GROUPS: Option<&'static GroupList>;
}

/// The set without groups.
impl Intrinsics for () {
    const GROUPS: Option<&'static GroupList> = None;
}

/// Group `First` as group 0, followed by the groups of `Others`.
impl<First: Group, Others: Intrinsics> Intrinsics for (First, Others) {
    const GROUPS: Option<&'static GroupList> = Some(&GroupList { table: First::TABLE, next: Others::GROUPS });
}

/// Runs value operation `def` with `args` outside the loop, with no task. Fails as [`IntrinsicRef::run`] does.
pub fn run_outside<'gc>(def: &IntrinsicOp, mc: &Mutation<'gc>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    let IntrinsicFn::Value(values) = def.run else { return Err(Fault::Malformed) };
    let mut fault = Fault::WrongType;
    checked((values.slice)(mc, fuel, None, &mut fault, args), fault)
}

/// Returns the value of `result`, or writes its fault to `fault` and returns the marker of several values. The functions that
/// [`group!`](crate::group!) writes return what it returns. See [`ValueFns`].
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

/// Writes `error` to `fault` and returns the marker of several values. See [`returned`].
#[doc(hidden)]
#[cold]
pub fn failed<'gc>(fault: &mut Fault, error: Fault) -> Value<'gc> {
    *fault = error;
    Value::VALUES
}

/// Returns `value`, which a function of [`ValueFns`] returned, or the fault that it wrote to `fault`. The caller sets `fault` to
/// [`Fault::WrongType`] before the call, so that is the fault if an operation returned the marker of several values itself.
#[inline(always)]
fn checked<'gc>(value: Value<'gc>, fault: Fault) -> Result<Value<'gc>, Fault> {
    if value == Value::VALUES {
        return Err(fault);
    }
    Ok(value)
}

/// Returns whether an operation of encoded arity `arity` takes `count` arguments. The functions that [`group!`](crate::group!) writes
/// call it with constants, so it runs at compile time.
#[doc(hidden)]
#[inline(always)]
pub const fn accepts(arity: i64, count: u64) -> bool {
    Shape::of(arity).takes(count)
}

/// Returns whether an operation of encoded arity `arity` takes only one, two or three arguments. A call of it always has its
/// arguments in an array of a size known at compile time.
#[doc(hidden)]
#[inline(always)]
pub const fn in_arrays(arity: i64) -> bool {
    let shape = Shape::of(arity);
    shape.required >= 1 && !shape.rest && shape.required + shape.optional <= 3
}

/// Returns the functions of the operation at `index` of `intrinsics`. Fails with [`Fault::Malformed`] if there is none.
#[inline(always)]
fn find(intrinsics: &[OpFns], index: u16) -> Result<&OpFns, Fault> {
    intrinsics.get(usize::from(index)).ok_or(Fault::Malformed)
}

/// Runs the value operation at `index` (see [`IntrinsicRef::index`]) with `args`, for an instruction of the loop. Fails with
/// [`Fault::Malformed`] if the machine has no such value operation, and with [`Fault::Arity`] if the operation does not take that
/// many arguments.
#[inline(always)]
pub fn value<'gc>(cx: &mut Context<'_, 'gc>, index: u16, args: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
    let run = find(cx.intrinsics, index)?.values.slice;
    let mut fault = Fault::WrongType;
    checked(run(cx.mc, &mut cx.fuel, Some(cx.task), &mut fault, args), fault)
}

/// Works like [`value`], for one argument.
#[inline(always)]
pub fn value1<'gc>(cx: &mut Context<'_, 'gc>, index: u16, first: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let run = find(cx.intrinsics, index)?.values.one;
    let mut fault = Fault::WrongType;
    checked(run(cx.mc, &mut cx.fuel, Some(cx.task), &mut fault, first), fault)
}

/// Works like [`value`], for two arguments.
#[inline(always)]
pub fn value2<'gc>(cx: &mut Context<'_, 'gc>, index: u16, first: Value<'gc>, second: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let run = find(cx.intrinsics, index)?.values.two;
    let mut fault = Fault::WrongType;
    checked(run(cx.mc, &mut cx.fuel, Some(cx.task), &mut fault, first, second), fault)
}

/// Works like [`value`], for three arguments.
#[inline(always)]
pub fn value3<'gc>(cx: &mut Context<'_, 'gc>, index: u16, first: Value<'gc>, second: Value<'gc>, third: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let run = find(cx.intrinsics, index)?.values.three;
    let mut fault = Fault::WrongType;
    checked(run(cx.mc, &mut cx.fuel, Some(cx.task), &mut fault, first, second, third), fault)
}

/// The number of arguments in registers that [`value_in_registers`] copies to an array on the stack. More go to a vector.
const ON_STACK: usize = 8;

/// Works like [`value`], for the `count` arguments in the registers of `frame` from `base` on.
#[inline(always)]
pub fn value_in_registers<'gc>(cx: &mut Context<'_, 'gc>, index: u16, frame: Frame<'_, 'gc>, base: u8, count: u8) -> Result<Value<'gc>, Fault> {
    match count {
        1 => return value1(cx, index, frame.get(base)),
        2 => return value2(cx, index, frame.get(base), frame.get(base.wrapping_add(1))),
        3 => return value3(cx, index, frame.get(base), frame.get(base.wrapping_add(1)), frame.get(base.wrapping_add(2))),
        _ => {}
    }
    let count = usize::from(count);
    if count <= ON_STACK {
        let mut values = [Value::VOID; ON_STACK];
        for (offset, slot) in values[..count].iter_mut().enumerate() {
            *slot = frame.get(base.wrapping_add(offset as u8));
        }
        return value(cx, index, &values[..count]);
    }
    let mut values = Vec::with_capacity(count);
    for offset in 0..count {
        values.push(frame.get(base.wrapping_add(offset as u8)));
    }
    value(cx, index, &values)
}

/// Runs the reply operation at `index` of `intrinsics`. Fails as [`value`] does.
#[inline(always)]
pub fn reply<'s, 'gc>(intrinsics: &[OpFns], index: u16, cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    (find(intrinsics, index)?.reply)(cx, args)
}

/// The groups of a set, numbered from 0 in order. It holds [`Intrinsics::GROUPS`]. A machine runs code that calls them, and the
/// compilers read their tables.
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

    /// Returns the functions of the operations of all the groups, in order, as a machine calls them. See [`IntrinsicRef::index`].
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

    /// Returns a reference to operation `op` of group `group`, if there is one.
    #[inline]
    pub fn op(self, group: u8, op: u16) -> Option<IntrinsicRef> {
        let mut first = 0usize;
        for (number, list) in self.lists().enumerate() {
            if number == usize::from(group) {
                list.table.ops.get(usize::from(op))?;
                u16::try_from(first + usize::from(op)).ok()?;
                return Some(IntrinsicRef { list, group, op, first: first as u16 });
            }
            first += list.table.ops.len();
        }
        None
    }

    /// Returns a reference to the operation at `index` among the operations of all the groups, if there is one. See
    /// [`IntrinsicRef::index`].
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

/// Writes the type of a set of groups: `intrinsics!(A, B)` is `(A, (B, ()))`.
#[macro_export]
macro_rules! intrinsics {
    () => { () };
    ($first:ty $(, $others:ty)* $(,)?) => { ($first, $crate::intrinsics!($($others),*)) };
}

/// Declares a group: an enum with one variant per operation, numbered in order, and its [`Group`] impl. `calls` names the function
/// that runs the value operations, and `replies` the one that runs the reply operations. A group names at least one of them. They
/// take the operation as the enum.
///
/// Each operation is `Variant = value(name, arity, FLAG | FLAG)` or `reply(...)`, as [`IntrinsicOp::value`] and [`IntrinsicOp::reply`]
/// take them, with the flags of [`Traits`]. `rule f` after it gives it a [`Rule`].
///
/// The macro writes one function for each operation, which calls `calls` or `replies` with that operation. The operation is a
/// constant there, so the compiler can leave out the `match` on it. The table holds these functions.
///
/// ```ignore
/// ragwort_vm_core::group! {
///     /// Weak references.
///     pub enum Weak in "weak" calls run {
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
        $vis:vis enum $name:ident in $group:literal calls $call:path, replies $reply:path { $($body:tt)* }
    ) => {
        $crate::group!(@define [$(#[$meta])*] $vis $name $group [$call] [$reply] { $($body)* });
    };
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident in $group:literal calls $call:path { $($body:tt)* }
    ) => {
        $crate::group!(@define [$(#[$meta])*] $vis $name $group [$call] [] { $($body)* });
    };
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident in $group:literal replies $reply:path { $($body:tt)* }
    ) => {
        $crate::group!(@define [$(#[$meta])*] $vis $name $group [] [$reply] { $($body)* });
    };
    (
        @define [$($meta:tt)*] $vis:vis $name:ident $group:literal [$($call:path)?] [$($reply:path)?] {
            $($(#[$doc:meta])* $variant:ident = $kind:ident($text:literal, $arity:expr $(, $($flag:ident)|+)?) $(rule $rule:path)?),* $(,)?
        }
    ) => {
        $($meta)*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        #[repr(u16)]
        $vis enum $name {
            $($(#[$doc])* $variant),*
        }

        impl $name {
            /// Every operation, in the order of its number.
            pub const ALL: &'static [$name] = &[$($name::$variant),*];

            /// Returns the operation numbered `op`.
            pub const fn of(op: u16) -> Option<$name> {
                if (op as usize) < Self::ALL.len() {
                    Some(Self::ALL[op as usize])
                } else {
                    None
                }
            }

            /// Returns the number of the operation.
            pub const fn op(self) -> u16 {
                self as u16
            }

            /// Returns the declaration of the operation.
            pub fn def(self) -> &'static $crate::IntrinsicOp {
                &<$name as $crate::Group>::TABLE.ops[self as usize]
            }

            /// Returns the name of the operation.
            pub fn name(self) -> &'static str {
                self.def().name
            }

            /// Runs the operation with `args` outside the loop, as [`IntrinsicRef::run`](crate::IntrinsicRef::run) does.
            pub fn run<'gc>(self, mc: &$crate::gc::Mutation<'gc>, args: &[$crate::gc::Value<'gc>], fuel: &mut $crate::Fuel) -> Result<$crate::gc::Value<'gc>, $crate::Fault> {
                $crate::intrinsics::run_outside(self.def(), mc, args, fuel)
            }

            $(
                /// Runs value operation `OP`, which takes the numbers of arguments that `ARITY` encodes, with the arguments in a
                /// slice. See [`ValueFns`](crate::ValueFns). An operation that takes only one, two or three arguments runs in the
                /// function for that number.
                #[inline(never)]
                fn call_slice<'gc, const OP: u16, const ARITY: i64>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    args: &[$crate::gc::Value<'gc>],
                ) -> $crate::gc::Value<'gc> {
                    if !$crate::intrinsics::accepts(ARITY, args.len() as u64) {
                        return $crate::intrinsics::failed(fault, $crate::Fault::Arity);
                    }
                    if $crate::intrinsics::in_arrays(ARITY) {
                        return match *args {
                            [first] => $name::call_one::<OP, ARITY>(mc, fuel, task, fault, first),
                            [first, second] => $name::call_two::<OP, ARITY>(mc, fuel, task, fault, first, second),
                            [first, second, third] => $name::call_three::<OP, ARITY>(mc, fuel, task, fault, first, second, third),
                            _ => $crate::intrinsics::failed(fault, $crate::Fault::Arity),
                        };
                    }
                    let Some(op) = $name::of(OP) else { return $crate::intrinsics::failed(fault, $crate::Fault::Malformed) };
                    $crate::intrinsics::returned($call(op, &mut $crate::HostContext { mc, fuel, task }, args), fault)
                }

                /// Runs value operation `OP` with one argument. See [`ValueFns`](crate::ValueFns).
                #[inline(never)]
                fn call_one<'gc, const OP: u16, const ARITY: i64>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    first: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    if !$crate::intrinsics::accepts(ARITY, 1) {
                        return $crate::intrinsics::failed(fault, $crate::Fault::Arity);
                    }
                    let Some(op) = $name::of(OP) else { return $crate::intrinsics::failed(fault, $crate::Fault::Malformed) };
                    $crate::intrinsics::returned($call(op, &mut $crate::HostContext { mc, fuel, task }, [first]), fault)
                }

                /// Runs value operation `OP` with two arguments. See [`ValueFns`](crate::ValueFns).
                #[inline(never)]
                fn call_two<'gc, const OP: u16, const ARITY: i64>(
                    mc: &$crate::gc::Mutation<'gc>,
                    fuel: &mut $crate::Fuel,
                    task: Option<$crate::gc::Gc<'gc, $crate::objects::Task>>,
                    fault: &mut $crate::Fault,
                    first: $crate::gc::Value<'gc>,
                    second: $crate::gc::Value<'gc>,
                ) -> $crate::gc::Value<'gc> {
                    if !$crate::intrinsics::accepts(ARITY, 2) {
                        return $crate::intrinsics::failed(fault, $crate::Fault::Arity);
                    }
                    let Some(op) = $name::of(OP) else { return $crate::intrinsics::failed(fault, $crate::Fault::Malformed) };
                    $crate::intrinsics::returned($call(op, &mut $crate::HostContext { mc, fuel, task }, [first, second]), fault)
                }

                /// Runs value operation `OP` with three arguments. See [`ValueFns`](crate::ValueFns).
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
                    if !$crate::intrinsics::accepts(ARITY, 3) {
                        return $crate::intrinsics::failed(fault, $crate::Fault::Arity);
                    }
                    let Some(op) = $name::of(OP) else { return $crate::intrinsics::failed(fault, $crate::Fault::Malformed) };
                    $crate::intrinsics::returned($call(op, &mut $crate::HostContext { mc, fuel, task }, [first, second, third]), fault)
                }
            )?

            $(
                /// Runs reply operation `OP`, which takes the numbers of arguments that `ARITY` encodes.
                fn reply_op<'s, 'gc, const OP: u16, const ARITY: i64>(cx: &mut $crate::HostContext<'s, 'gc>, args: $crate::HostArgs<'s, 'gc>) -> Result<$crate::Reply<'gc>, $crate::Fault> {
                    let Some(op) = $name::of(OP) else { return Err($crate::Fault::Malformed) };
                    if !$crate::intrinsics::accepts(ARITY, args.len() as u64) {
                        return Err($crate::Fault::Arity);
                    }
                    $reply(op, cx, args)
                }
            )?
        }

        impl $crate::Group for $name {
            // The table is a static, so the functions of the operations are compiled once, in this crate, and not in each crate that
            // reads the table.
            const TABLE: &'static $crate::IntrinsicTable = {
                static TABLE: $crate::IntrinsicTable = $crate::IntrinsicTable {
                    name: $group,
                    ops: &[$($crate::group!(@op $name, $variant, $kind, $text, $arity, [$($($flag)|+)?] $(, $rule)?)),*],
                };
                &TABLE
            };
        }
    };
    (@op $name:ident, $variant:ident, value, $text:literal, $arity:expr, [$($flag:ident)|*]) => {
        $crate::IntrinsicOp::value($text, $arity, $crate::Traits::from_bits_truncate(0 $(| $crate::Traits::$flag.bits())*), $crate::ValueFns {
            slice: $name::call_slice::<{ $name::$variant as u16 }, { $arity }>,
            one: $name::call_one::<{ $name::$variant as u16 }, { $arity }>,
            two: $name::call_two::<{ $name::$variant as u16 }, { $arity }>,
            three: $name::call_three::<{ $name::$variant as u16 }, { $arity }>,
        })
    };
    (@op $name:ident, $variant:ident, reply, $text:literal, $arity:expr, [$($flag:ident)|*]) => {
        $crate::IntrinsicOp::reply($text, $arity, $crate::Traits::from_bits_truncate(0 $(| $crate::Traits::$flag.bits())*), $name::reply_op::<{ $name::$variant as u16 }, { $arity }>)
    };
    (@op $name:ident, $variant:ident, $kind:ident, $text:literal, $arity:expr, [$($flag:ident)|*], $rule:path) => {
        $crate::group!(@op $name, $variant, $kind, $text, $arity, [$($flag)|*]).with_rule($rule)
    };
}
