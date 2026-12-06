//! Intrinsic groups: the primitives that a program calls, grouped and dispatched statically.
//!
//! A [`Group`] is a table of operations and the Rust functions that run them. A machine runs code that calls the groups of a set,
//! its [`Groups`]. Each call names its group and operation by number. The machine finds the group's functions in a table and calls
//! them through function pointers. So the run loop is compiled once, in this crate, whatever the groups are. Within a group, the
//! operation is chosen by a `match` on its number.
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

use ragwort_types::gc::{Mutation, Value};

use crate::core_intrinsic::Registers;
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
    }
}

/// Whether an operation returns a value or a [`Reply`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntrinsicKind {
    Value,
    Reply,
}

/// One operation of a group.
#[derive(Clone, Copy, Debug)]
pub struct IntrinsicOp {
    pub name: &'static str,
    /// The numbers of arguments it takes, encoded as a [`crate::objects::Bytecode`] encodes them.
    pub arity: i64,
    pub traits: Traits,
    pub kind: IntrinsicKind,
    /// The rule that simplifies its calls when code is compiled. See [`crate::simplify`].
    pub rule: Option<Rule>,
}

impl IntrinsicOp {
    /// Returns an operation that returns a value.
    #[inline]
    pub const fn value(name: &'static str, arity: i64, traits: Traits) -> Self {
        IntrinsicOp { name, arity, traits, kind: IntrinsicKind::Value, rule: None }
    }

    /// Returns an operation that returns a [`Reply`].
    #[inline]
    pub const fn reply(name: &'static str, arity: i64, traits: Traits) -> Self {
        IntrinsicOp { name, arity, traits, kind: IntrinsicKind::Reply, rule: None }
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
        matches!(self.kind, IntrinsicKind::Reply)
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
}

/// Runs a value operation of one group with arguments in a slice.
type RunSlice = for<'gc> fn(u16, &mut HostContext<'_, 'gc>, &[Value<'gc>]) -> Result<Value<'gc>, Fault>;

/// Runs a value operation of one group with arguments in registers.
type RunRegisters = for<'f, 'gc> fn(u16, &mut HostContext<'_, 'gc>, Registers<'f, 'gc>) -> Result<Value<'gc>, Fault>;

/// Runs a reply operation of one group.
type RunReply = for<'s, 'gc> fn(u16, &mut HostContext<'s, 'gc>, HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault>;

/// Runs value operation `op` of `G` with `args`. Fails with [`Fault::Malformed`] if `G` has no such value operation, and with
/// [`Fault::Arity`] if the operation does not take that many arguments.
fn run_slice<'gc, G: Group>(op: u16, cx: &mut HostContext<'_, 'gc>, args: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
    check(G::TABLE, op, IntrinsicKind::Value, args.len())?;
    G::call(op, cx, args)
}

/// Runs value operation `op` of `G` with `args` outside the loop, with no task. Fails as [`IntrinsicRef::run`] does.
pub fn run_outside<'gc, G: Group>(op: u16, mc: &Mutation<'gc>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    let value = run_slice::<G>(op, &mut HostContext { mc, fuel, task: None }, args)?;
    if value == Value::VALUES {
        return Err(Fault::WrongType);
    }
    Ok(value)
}

/// Works like [`run_slice`], for arguments in registers.
fn run_registers<'gc, G: Group>(op: u16, cx: &mut HostContext<'_, 'gc>, args: Registers<'_, 'gc>) -> Result<Value<'gc>, Fault> {
    check(G::TABLE, op, IntrinsicKind::Value, args.count())?;
    G::call(op, cx, args)
}

/// Runs reply operation `op` of `G` with `args`. Fails as [`run_slice`] does.
fn run_reply<'s, 'gc, G: Group>(op: u16, cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    check(G::TABLE, op, IntrinsicKind::Reply, args.len())?;
    G::reply(op, cx, args)
}

impl IntrinsicRef {
    /// Returns the number of the group.
    pub fn group(self) -> u8 {
        self.group
    }

    /// Returns the table of the group.
    #[inline]
    pub fn table(self) -> &'static IntrinsicTable {
        self.list.entry.table
    }

    /// Returns the number of the operation in its group.
    #[inline]
    pub fn op(self) -> u16 {
        self.op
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
        let value = (self.list.entry.slice)(self.op, &mut HostContext { mc, fuel, task: None }, args)?;
        if value == Value::VALUES {
            return Err(Fault::WrongType);
        }
        Ok(value)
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

/// A group of operations and the functions that run them.
pub trait Group: 'static {
    const TABLE: &'static IntrinsicTable;

    /// Runs value operation `op` with `args`. The caller has checked that `op` is a value operation of the table and takes that
    /// many arguments.
    fn call<'gc>(op: u16, cx: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault>;

    /// Runs reply operation `op` with `args`. The caller has checked it as for [`Group::call`]. A group without reply operations
    /// keeps this default.
    fn reply<'s, 'gc>(op: u16, cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
        let _ = (op, cx, args);
        Err(Fault::Malformed)
    }
}

/// The groups of a set, as a list in order: each group's table and the functions that run its operations. [`Intrinsics::GROUPS`] is
/// one.
#[derive(Debug)]
pub struct GroupList {
    entry: Entry,
    next: Option<&'static GroupList>,
}

/// One group of a set: its table and the functions that run its operations.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    table: &'static IntrinsicTable,
    slice: RunSlice,
    registers: RunRegisters,
    reply: RunReply,
}

impl Entry {
    const fn of<G: Group>() -> Entry {
        Entry { table: G::TABLE, slice: run_slice::<G>, registers: run_registers::<G>, reply: run_reply::<G> }
    }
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
    const GROUPS: Option<&'static GroupList> = Some(&GroupList { entry: Entry::of::<First>(), next: Others::GROUPS });
}

/// Checks that `table` has an operation `op` of kind `kind` that takes `count` arguments.
#[inline(always)]
fn check(table: &IntrinsicTable, op: u16, kind: IntrinsicKind, count: usize) -> Result<(), Fault> {
    let def = table.ops.get(usize::from(op)).ok_or(Fault::Malformed)?;
    if def.kind != kind {
        return Err(Fault::Malformed);
    }
    if !def.takes(count) {
        return Err(Fault::Arity);
    }
    Ok(())
}

/// Runs value operation `op` of group `group` with the arguments in registers, for an instruction of the loop. Fails with
/// [`Fault::Malformed`] if the machine has no such group.
#[inline(always)]
pub fn value_in_registers<'gc>(cx: &mut Context<'_, 'gc>, group: u8, op: u16, args: Registers<'_, 'gc>) -> Result<Value<'gc>, Fault> {
    let entry = *cx.intrinsics.get(usize::from(group)).ok_or(Fault::Malformed)?;
    let value = (entry.registers)(op, &mut HostContext { mc: cx.mc, fuel: &mut cx.fuel, task: Some(cx.task) }, args);
    returned(cx, value)
}

/// Works like [`value_in_registers`], for arguments in a slice.
#[inline(always)]
pub fn value<'gc>(cx: &mut Context<'_, 'gc>, group: u8, op: u16, args: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
    let entry = *cx.intrinsics.get(usize::from(group)).ok_or(Fault::Malformed)?;
    let value = (entry.slice)(op, &mut HostContext { mc: cx.mc, fuel: &mut cx.fuel, task: Some(cx.task) }, args);
    returned(cx, value)
}

/// Runs reply operation `op` of group `group` of `intrinsics`. Fails as [`value_in_registers`] does.
#[inline(always)]
pub fn reply<'s, 'gc>(intrinsics: &[Entry], group: u8, op: u16, cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    let entry = intrinsics.get(usize::from(group)).ok_or(Fault::Malformed)?;
    (entry.reply)(op, cx, args)
}

/// Checks the value that a value operation returned. The marker of several values is not a value, so an operation that returns it
/// fails.
#[inline(always)]
fn returned<'gc>(cx: &mut Context<'_, 'gc>, value: Result<Value<'gc>, Fault>) -> Result<Value<'gc>, Fault> {
    let value = value?;
    if value == Value::VALUES {
        return Err(Fault::WrongType);
    }
    if cx.mc.step_due() {
        cx.fuel.pause();
    }
    Ok(value)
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
        self.lists().map(|list| list.entry.table)
    }

    /// Returns the groups as the table that a machine calls them through.
    #[inline]
    pub fn entries(self) -> Box<[Entry]> {
        self.lists().map(|list| list.entry).collect()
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
        let list = self.lists().nth(usize::from(group))?;
        list.entry.table.ops.get(usize::from(op))?;
        Some(IntrinsicRef { list, group, op })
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
/// that runs the value operations, and the optional `replies` the one that runs the reply operations. They take the operation as
/// the enum.
///
/// Each operation is `Variant = value(name, arity, FLAG | FLAG)` or `reply(...)`, as [`IntrinsicOp::value`] and [`IntrinsicOp::reply`]
/// take them, with the flags of [`Traits`]. `rule f` after it gives it a [`Rule`].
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
        $vis:vis enum $name:ident in $group:literal calls $call:path $(, replies $reply:path)? {
            $($(#[$doc:meta])* $variant:ident = $kind:ident($text:literal, $arity:expr $(, $($flag:ident)|+)?) $(rule $rule:path)?),* $(,)?
        }
    ) => {
        $(#[$meta])*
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
                $crate::intrinsics::run_outside::<$name>(self.op(), mc, args, fuel)
            }
        }

        impl $crate::Group for $name {
            const TABLE: &'static $crate::IntrinsicTable = &$crate::IntrinsicTable {
                name: $group,
                ops: &[$($crate::group!(@op $kind, $text, $arity, [$($($flag)|+)?] $(, $rule)?)),*],
            };

            #[inline]
            fn call<'gc>(op: u16, cx: &mut $crate::HostContext<'_, 'gc>, args: impl $crate::Operands<'gc>) -> Result<$crate::gc::Value<'gc>, $crate::Fault> {
                match $name::of(op) {
                    Some(op) => $call(op, cx, args),
                    None => Err($crate::Fault::Malformed),
                }
            }

            $(
                fn reply<'s, 'gc>(op: u16, cx: &mut $crate::HostContext<'s, 'gc>, args: $crate::HostArgs<'s, 'gc>) -> Result<$crate::Reply<'gc>, $crate::Fault> {
                    match $name::of(op) {
                        Some(op) => $reply(op, cx, args),
                        None => Err($crate::Fault::Malformed),
                    }
                }
            )?
        }
    };
    (@op $kind:ident, $text:literal, $arity:expr, [$($flag:ident)|*]) => {
        $crate::IntrinsicOp::$kind($text, $arity, $crate::Traits::from_bits_truncate(0 $(| $crate::Traits::$flag.bits())*))
    };
    (@op $kind:ident, $text:literal, $arity:expr, [$($flag:ident)|*], $rule:path) => {
        $crate::group!(@op $kind, $text, $arity, [$($flag)|*]).with_rule($rule)
    };
}
