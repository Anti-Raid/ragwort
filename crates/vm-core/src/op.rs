//! Defines the virtual machine instruction set. Register operands are `u8` indices within the active frame window; jump offsets are relative to the instruction immediately following the jump.

use std::cell::Cell;
use std::fmt;

use ragwort_types::{Error, Wire, named};
use ragwort_types::gc::{Frame, Gc, Mutation, OutOfMemory, OutOfWork, Slots, Value};
use ragwort_types::constant::Constants;
use ragwort_types::num::NumError;
use ragwort_types::string::StrError;
use ragwort_types::table::TableError;
use ragwort_types::vector::VectorError;

use crate::objects::{self, Task};
use crate::frame::Shape;
use crate::{CoreIntrinsic, Request};

named! {
    /// A virtual machine instruction. Each variant is packed into 8 bytes, comprising an opcode tag, register operands, and an optional 32-bit immediate index or jump offset.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
    pub enum Op {
        /// Copies the value from register `src` into register `dst`.
        Move { dst: u8, src: u8 } = "move",
        /// Performs a parallel copy of registers `(src1, src2)` into `(dst1, dst2)`.
        Move2 { dst1: u8, src1: u8, dst2: u8, src2: u8 } = "move2",
        /// Loads the constant value at index `index` from the module constant pool into register `dst`.
        LoadConst { dst: u8, index: u32 } = "load-const",
        /// Unconditionally jumps by `offset` instructions relative to the next instruction.
        Jump { offset: i32 } = "jump",
        /// Branches by `offset` instructions if register `test` contains a false value (see `Value::is_false`).
        JumpIfFalse { test: u8, offset: i32 } = "jump-if-false",
        /// Jump-table dispatch over `count + 1` trailing [`Op::Jump`] entries.
        /// If `index` is a fixnum `low + i` with `0 <= i < count`, takes entry `i`; otherwise takes the last entry (default).
        Switch { index: u8, low: i16, count: u32 } = "switch",
        /// Jump-table dispatch on the variant index of `value` in enum type `kind` (`variant-index`). Non-matching values take entry `count`.
        SwitchVariant { value: u8, count: u16, kind: u32 } = "switch-variant",
        /// Jump-table dispatch on `Kind::of(value).number()` (`kind-index`). Kinds `>= count` take entry `count`. See [`crate::kind::Kind`].
        SwitchKind { value: u8, count: u16 } = "switch-kind",
        /// Linear-scan jump-table dispatch comparing `value` against `count` constants starting at `keys` (default at entry `count`).
        /// When `equal` is set, non-interned strings are compared by value against interned string keys.
        SwitchKeys { value: u8, count: u8, equal: bool, keys: u32 } = "switch-keys",
        /// Hash-table jump-table dispatch looking up `value` in constant table `table` (default at entry 0, matched entries at 1..).
        /// When `equal` is false, non-interned strings miss and take entry 0.
        SwitchTable { value: u8, equal: bool, table: u32 } = "switch-table",
        /// Executes unary `intrinsic` on `a`, branching by `offset` if truthiness matches `branch_if`.
        BranchCore1 { a: u8, intrinsic: CoreIntrinsic, branch_if: bool, offset: i16 } = "branch-core1",
        /// Executes binary `intrinsic` on `(a, b)`, branching by `offset` if truthiness matches `branch_if`.
        BranchCore2 { a: u8, b: u8, intrinsic: CoreIntrinsic, branch_if: bool, offset: i16 } = "branch-core2",
        /// Compares `a` with immediate `imm` using `compare` and branches by `offset` if the result matches `branch_if` (fixnum fast path, generic fallback).
        BranchCmpImm { a: u8, imm: i16, compare: Compare, branch_if: bool, offset: i16 } = "branch-cmp-imm",
        /// Compares `a` and `b` using `compare` and branches by `offset` if the result matches `branch_if` (fixnum fast path, generic fallback).
        BranchCmp { a: u8, b: u8, compare: Compare, branch_if: bool, offset: i16 } = "branch-cmp",
        /// Adds `step` to `a`, compares against `b` using `compare`, and branches by `offset` if the result matches `branch_if` (counted-loop fast path).
        LoopNext { a: u8, b: u8, step: i8, compare: Compare, branch_if: bool, offset: i16 } = "loop-next",
        /// Immediate-limit variant of [`Op::LoopNext`].
        LoopNextImm { a: u8, step: i8, limit: i8, compare: Compare, branch_if: bool, offset: i16 } = "loop-next-imm",
        /// Invokes the procedure in register `base` with `args` arguments located in subsequent registers. The callee's frame begins at `base` and overlaps the caller's frame, placing arguments directly in the callee's argument registers without copying. Any caller-saved state must reside below `base`, which must be located beyond the caller's link slot.
        Call { base: u8, args: u8 } = "call",
        /// Performs a tail call to the procedure in register `base` with `args` arguments, shifting arguments down into the current frame window. The existing return link is preserved so the callee returns directly to the current caller.
        TailCall { base: u8, args: u8 } = "tail-call",
        /// Calls the procedure in register `base` with the values the last call returned, which are in the accumulator. One value becomes the only argument, in register `base + 1`. Emitted after the call to the producer of a `call-with-values`.
        CallReceived { base: u8 } = "call-received",
        /// Tail-call variant of `CallReceived`: the procedure returns directly to the current caller.
        TailCallReceived { base: u8 } = "tail-call-received",
        /// Takes the values that the call at register `base` returned, which must be exactly `count`, into the registers from `base`. Any other number is an arity fault, as when a procedure of `count` parameters is called with the values. Emitted after the call to the producer of a `call-with-values` whose consumer is a lambda: its body then runs in place, with its parameters in those registers.
        TakeValues { base: u8, count: u8 } = "take-values",
        /// Copies register `src` into the accumulator and returns control to the caller.
        Return { src: u8 } = "return",
        /// Loads the return value currently in the accumulator into register `dst`. Fails with [`Fault::ValueCount`] unless the accumulator holds exactly one value.
        LoadAcc { dst: u8 } = "load-acc",
        /// Loads the values in the accumulator into register `dst` as a list, however many there are. Emitted after the call to the producer of a `collect`.
        LoadValues { dst: u8 } = "load-values",
        /// Loads the task's `dynamic-wind` state into register `dst`. This is the intrinsic `winders`. A guard whose body makes a call saves the state with it.
        LoadWinders { dst: u8 } = "load-winders",
        /// Returns to the caller and leaves the accumulator unchanged. The caller receives the values that the last call or operation returned, whatever their number.
        ReturnReceived = "return-received",
        /// Returns the values in `count` registers starting at `src` to the caller. This is `(values x ...)` in tail position. Any number of values other than one is returned as the marker [`Value::VALUES`] in the accumulator, with a list of the values. Only a receiving call or another return accepts the marker.
        ReturnValues { src: u8, count: u8 } = "return-values",
        /// Returns values as `ReturnValues` does, with the last operand spread as in `apply`. The values are those in the first `args - 1` registers starting at `base`, followed by the elements of the list in the last of the `args` registers.
        ReturnSpread { base: u8, args: u8 } = "return-spread",
        /// Loads upvalue `index` of the current closure into register `dst`. Upvalues are populated upon closure creation; mutable variables are captured within indirection boxes accessed via box intrinsics.
        LoadUpvalue { dst: u8, index: u32 } = "load-upvalue",
        /// Creates `count` closures from the bytecode objects at constant pool indices `code..code + count`, and stores them in registers `dst..dst + count`. Then initializes each closure's upvalues according to its capture list. All closures are allocated before any upvalue is initialized. So mutually recursive procedures (such as from `letrec`) can capture each other through the registers.
        NewClosure { dst: u8, count: u8, code: u32 } = "new-closure",
        /// Invokes `intrinsic` on `args` operand registers starting at `base`, storing the result in the accumulator. Emitted by the compiler for non-rebound primitive procedures, enabling optimized execution paths such as in-place fixnum arithmetic.
        CallCore { base: u8, args: u8, intrinsic: CoreIntrinsic } = "call-core",
        /// Executes unary `intrinsic` on register operand `a` and writes the result into register `dst`.
        CallCore1 { dst: u8, a: u8, intrinsic: CoreIntrinsic } = "call-core1",
        /// Executes binary `intrinsic` on register operands `(a, b)` and writes the result into register `dst`.
        CallCore2 { dst: u8, a: u8, b: u8, intrinsic: CoreIntrinsic } = "call-core2",
        /// Adds registers `a` and `b` into `dst`. Two fixnums with a fixnum sum are added here. Anything else goes to the `+` intrinsic.
        Add { dst: u8, a: u8, b: u8 } = "add",
        /// Subtracts register `b` from register `a` into `dst`, as [`Op::Add`] adds.
        Sub { dst: u8, a: u8, b: u8 } = "sub",
        /// Multiplies registers `a` and `b` into `dst`, as [`Op::Add`] adds.
        Mul { dst: u8, a: u8, b: u8 } = "mul",
        /// Loads the head of the pair in register `a` into `dst`. Anything but a pair goes to the `car` intrinsic, which raises the error.
        Car { dst: u8, a: u8 } = "car",
        /// Loads the tail of the pair in register `a` into `dst`, as [`Op::Car`] loads the head.
        Cdr { dst: u8, a: u8 } = "cdr",
        /// Loads element `b` of the vector in register `a` into `dst`. A vector in the arena and a fixnum index in range are read
        /// here. Anything else goes to the `vector-ref` intrinsic.
        VectorRef { dst: u8, a: u8, b: u8 } = "vector-ref",
        /// Adds the immediate constant `imm` to register `a` and writes the result into register `dst`. Performs in-place fixnum addition if `a` is a fixnum and the sum does not overflow, falling back to generic addition (`+`) otherwise. Emitted for additions or subtractions with small integer literals without allocating a constant register.
        AddImm { dst: u8, a: u8, imm: i16 } = "add-imm",
        /// Reads field `k` from the structure in register `a` and stores it in `dst` (corresponding to `(struct-field a k)`). Emitted when static analysis confirms `a` is a struct containing field index `k`, avoiding a register for the field offset.
        StructField { dst: u8, a: u8, k: u16 } = "struct-field",
        /// Reads field `k` from the structure in register `a` and stores it in `dst`, as `(struct-ref a type k)` does. First verifies that `a` is an instance of the struct type at constant pool index `kind`. Neither the type descriptor nor the field index occupies a register.
        StructRef { dst: u8, a: u8, k: u8, kind: u32 } = "struct-ref",
        /// Executes ternary `intrinsic` on register operands `(a, b, c)` and writes the result into register `dst`.
        CallCore3 { dst: u8, a: u8, b: u8, c: u8, intrinsic: CoreIntrinsic } = "call-core3",
        /// Inline-cached `(table-ref table key #f)` for a constant key stored in [`crate::objects::Hints`] slot `hint`.
        TableRefHinted { dst: u8, table: u8, hint: u16 } = "table-ref-hinted",
        /// Inline-cached `(table-ref table key default)` for a constant key stored in `hint`.
        TableRefOrHinted { dst: u8, table: u8, default: u8, hint: u16 } = "table-ref-or-hinted",
        /// Inline-cached `(table-set! table key value)` for a constant key stored in `hint`; writes `#<void>` to `dst`.
        TableSetHinted { dst: u8, table: u8, value: u8, hint: u16 } = "table-set-hinted",
        /// Inline-cached `(table-has? table key)` for a constant key stored in `hint`.
        TableHasHinted { dst: u8, table: u8, hint: u16 } = "table-has-hinted",
        /// Inline-cached `(dot-ref object name owner)` (`object.name`) for a constant field name in `hint` and module owner token at `owner` from the end of `Hints`.
        /// Tables default to `#nil`; structs cache `(StructType, field_index)` on hit and check privacy via [`crate::structs::Structs::field_named`] on miss.
        DotRefHinted { dst: u8, object: u8, hint: u16, owner: u16 } = "dot-ref-hinted",
        /// Inline-cached `(dot-set! object name owner value)` for a constant field name in `hint`; writes `#<void>` to `dst`.
        DotSetHinted { dst: u8, object: u8, value: u8, hint: u16, owner: u16 } = "dot-set-hinted",
        /// Inline-cached `(struct-meta-ref object key)` for a constant key in `hint`. Each way of the hint holds a struct type and its entry
        /// for the key. A meta table is frozen and set once, so an entry never goes out of date.
        StructMetaRefHinted { dst: u8, object: u8, hint: u16 } = "struct-meta-ref-hinted",
        /// Executes `intrinsic` on the argument registers and immediately returns the result to the caller. Built-in procedures referenced as first-class values compile to a closure wrapping this single instruction.
        TailCallCore { base: u8, args: u8, intrinsic: CoreIntrinsic } = "tail-call-core",
        /// Dispatches runtime control operation `request` to the execution loop with `args` argument registers starting at `base`. For requests that invoke procedures (such as `call/cc`), execution resumes after this instruction when the procedure returns. So `base` must be past the current frame's link slot.
        CallRequest { base: u8, args: u8, request: Request } = "call-request",
        /// Tail-call variant of `CallRequest`. Any procedure that the request invokes replaces the current frame and returns directly to the current frame's caller. An example is `(call/cc f)` in tail position.
        TailCallRequest { base: u8, args: u8, request: Request } = "tail-call-request",
        /// Executes `intrinsic` with its arguments spread as in `apply`. The registers before the last are passed as positional arguments. The last register holds a list of the remaining arguments.
        ApplyCore { base: u8, args: u8, intrinsic: CoreIntrinsic } = "apply-core",
        /// Executes runtime control operation `request` with `apply`-style argument spreading, where the final register among the `args` contains a list of trailing arguments.
        ApplyRequest { base: u8, args: u8, request: Request } = "apply-request",
        /// Tail-call variant of `ApplyRequest`, reusing the current frame so any invoked procedure returns directly to this frame's caller.
        TailApplyRequest { base: u8, args: u8, request: Request } = "tail-apply-request",
        /// Allocates a new [`crate::objects::Spill`] buffer initialized with `count` void slots and stores it in register `dst`. Emitted at procedure entry for frames whose local variables exceed available registers.
        NewSpill { dst: u8, count: u32 } = "new-spill",
        /// Loads the value at index `slot` from the spill buffer in register `spill` into register `dst`.
        LoadSpill { dst: u8, spill: u8, slot: u32 } = "load-spill",
        /// Stores the value in register `src` into index `slot` of the spill buffer in register `spill`.
        StoreSpill { src: u8, spill: u8, slot: u32 } = "store-spill",
        /// Loads top-level variable index `slot` from the enclosing [`crate::objects::Module`] into register `dst`, used when the compiler has proven the variable is already defined.
        LoadSlot { dst: u8, slot: u32 } = "load-slot",
        /// Loads top-level variable index `slot` from the enclosing [`crate::objects::Module`] into register `dst`, raising [`Fault::Unbound`] if the variable is still `UNDEFINED`.
        LoadSlotChecked { dst: u8, slot: u32 } = "load-slot-checked",
        /// Stores register `src` into top-level variable index `slot` of the enclosing [`crate::objects::Module`], used for initial variable definitions.
        StoreSlot { src: u8, slot: u32 } = "store-slot",
        /// Stores register `src` into top-level variable index `slot` of the enclosing [`crate::objects::Module`] (as in `set!`), raising [`Fault::Unbound`] if the variable is currently `UNDEFINED`.
        StoreSlotChecked { src: u8, slot: u32 } = "store-slot-checked",
        /// Calls value intrinsic `index` with `args` registers starting at `base`, writing the result to the accumulator.
        /// See [`crate::IntrinsicRef::index`] and [`crate::intrinsics`](mod@crate::intrinsics).
        Intrinsic { base: u8, args: u8, index: u16 } = "intrinsic",
        /// Tail-call variant of [`Op::Intrinsic`].
        TailIntrinsic { base: u8, args: u8, index: u16 } = "tail-intrinsic",
        /// Calls unary value intrinsic `index` on `a`, writing the result to `dst`.
        Intrinsic1 { dst: u8, a: u8, index: u16 } = "intrinsic1",
        /// Calls binary value intrinsic `index` on `(a, b)`, writing the result to `dst`.
        Intrinsic2 { dst: u8, a: u8, b: u8, index: u16 } = "intrinsic2",
        /// Calls ternary value intrinsic `index` on `(a, b, c)`, writing the result to `dst`.
        Intrinsic3 { dst: u8, a: u8, b: u8, c: u8, index: u16 } = "intrinsic3",
        /// Calls reply intrinsic `index` with `args` registers starting at `base` (laid out like a procedure call so [`crate::Reply::Call`] runs in place).
        CallIntrinsic { base: u8, args: u8, index: u16 } = "call-intrinsic",
        /// Tail-call variant of [`Op::CallIntrinsic`].
        TailCallIntrinsic { base: u8, args: u8, index: u16 } = "tail-call-intrinsic",
        /// Runs the value operation at `index` with its arguments spread as in `apply`, and writes the result
        /// into the accumulator. The registers before the last of the `args` registers at `base` are passed as they are. The last
        /// holds a list of the remaining arguments.
        ApplyIntrinsic { base: u8, args: u8, index: u16 } = "apply-intrinsic",
    }
}

const _: () = assert!(size_of::<Op>() == 8);
const _: () = assert!(size_of::<Result<Control, Fault>>() == 8);

impl Op {
    /// Returns the instruction that runs `intrinsic` on register `a` into `dst`: its own instruction if it has one.
    pub fn intrinsic1(dst: u8, a: u8, intrinsic: CoreIntrinsic) -> Op {
        match intrinsic {
            CoreIntrinsic::Car => Op::Car { dst, a },
            CoreIntrinsic::Cdr => Op::Cdr { dst, a },
            _ => Op::CallCore1 { dst, a, intrinsic },
        }
    }

    /// Returns the specialized binary instruction for `intrinsic` if one exists, otherwise [`Op::CallCore2`].
    pub fn intrinsic2(dst: u8, a: u8, b: u8, intrinsic: CoreIntrinsic) -> Op {
        match intrinsic {
            CoreIntrinsic::Add => Op::Add { dst, a, b },
            CoreIntrinsic::Sub => Op::Sub { dst, a, b },
            CoreIntrinsic::Mul => Op::Mul { dst, a, b },
            CoreIntrinsic::VectorRef => Op::VectorRef { dst, a, b },
            _ => Op::CallCore2 { dst, a, b, intrinsic },
        }
    }

    /// Returns the fallback [`CoreIntrinsic`] for a specialized instruction (e.g. `Add` -> `CoreIntrinsic::Add`), or `None`.
    #[inline]
    pub fn own_intrinsic(self) -> Option<CoreIntrinsic> {
        Some(match self {
            Op::Add { .. } => CoreIntrinsic::Add,
            Op::Sub { .. } => CoreIntrinsic::Sub,
            Op::Mul { .. } => CoreIntrinsic::Mul,
            Op::Car { .. } => CoreIntrinsic::Car,
            Op::Cdr { .. } => CoreIntrinsic::Cdr,
            Op::VectorRef { .. } => CoreIntrinsic::VectorRef,
            Op::BranchCmp { compare, .. } | Op::BranchCmpImm { compare, .. } => compare.intrinsic(),
            _ => return None,
        })
    }
}

/// Specifies the source location from which a captured upvalue is loaded when creating a closure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Capture {
    /// Captures the value from register `r` of the enclosing frame, read after all closures in a `NewClosure` instruction have been allocated.
    Register(u8),
    /// Captures upvalue index `u` from the enclosing closure.
    Upvalue(u32),
    /// Captures index `slot` from the spill buffer residing in register `spill` of the enclosing frame.
    Spill { spill: u8, slot: u32 },
}

/// Comparison predicate for [`Op::BranchCmp`] and [`Op::BranchCmpImm`], matching the corresponding [`CoreIntrinsic`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Compare {
    NumEq,
    Lt,
    Gt,
    Le,
    Ge,
    FxEq,
    FxLt,
    FxGt,
    FxLe,
    FxGe,
}

impl Compare {
    /// Maps a comparison [`CoreIntrinsic`] to its [`Compare`] variant, if any.
    #[inline]
    pub fn of(intrinsic: CoreIntrinsic) -> Option<Self> {
        Some(match intrinsic {
            CoreIntrinsic::NumEq => Compare::NumEq,
            CoreIntrinsic::Lt => Compare::Lt,
            CoreIntrinsic::Gt => Compare::Gt,
            CoreIntrinsic::Le => Compare::Le,
            CoreIntrinsic::Ge => Compare::Ge,
            CoreIntrinsic::FxEq => Compare::FxEq,
            CoreIntrinsic::FxLt => Compare::FxLt,
            CoreIntrinsic::FxGt => Compare::FxGt,
            CoreIntrinsic::FxLe => Compare::FxLe,
            CoreIntrinsic::FxGe => Compare::FxGe,
            _ => return None,
        })
    }

    /// Returns the corresponding [`CoreIntrinsic`] for this comparison.
    #[inline]
    pub fn intrinsic(self) -> CoreIntrinsic {
        match self {
            Compare::NumEq => CoreIntrinsic::NumEq,
            Compare::Lt => CoreIntrinsic::Lt,
            Compare::Gt => CoreIntrinsic::Gt,
            Compare::Le => CoreIntrinsic::Le,
            Compare::Ge => CoreIntrinsic::Ge,
            Compare::FxEq => CoreIntrinsic::FxEq,
            Compare::FxLt => CoreIntrinsic::FxLt,
            Compare::FxGt => CoreIntrinsic::FxGt,
            Compare::FxLe => CoreIntrinsic::FxLe,
            Compare::FxGe => CoreIntrinsic::FxGe,
        }
    }

    /// Returns the result of comparing two fixnums.
    #[inline(always)]
    pub fn holds(self, left: i64, right: i64) -> bool {
        match self {
            Compare::NumEq | Compare::FxEq => left == right,
            Compare::Lt | Compare::FxLt => left < right,
            Compare::Gt | Compare::FxGt => left > right,
            Compare::Le | Compare::FxLe => left <= right,
            Compare::Ge | Compare::FxGe => left >= right,
        }
    }

    /// Returns the result of comparing `left` and `right` if both are fixnums, and `None` otherwise.
    #[inline(always)]
    pub fn holds_fixnums(self, left: Value<'_>, right: Value<'_>) -> Option<bool> {
        Some(self.holds(left.as_fixnum()?, right.as_fixnum()?))
    }
}

/// A single `case-lambda` clause: its encoded arity (see [`Shape`]) and entry PC. See [`ClauseTable`](crate::objects::ClauseTable).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct Clause {
    pub arity: i64,
    pub pc: u32,
}

/// `case-lambda` clauses in declaration order paired with an arity dispatch table.
///
/// `counts[n]` stores the index of the first clause accepting `n` arguments, or [`Clauses::NO_CLAUSE`].
/// The table extends one slot past the largest fixed+optional parameter count; that final entry
/// handles all larger argument counts (matching the first variadic clause, if any).
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct Clauses {
    list: Box<[Clause]>,
    counts: Box<[u32]>,
    /// The register slot of the return link. See [`crate::frame::Link::slot_of_clauses`].
    link: u8,
}

impl Clauses {
    /// Sentinel dispatch-table entry indicating no clause accepts that argument count.
    pub const NO_CLAUSE: u32 = u32::MAX;

    /// Builds a [`Clauses`] dispatch table for `list`.
    pub fn new(list: Box<[Clause]>) -> Self {
        let mut widest = 0;
        for clause in &list {
            if clause.arity != Shape::NONE {
                let shape = Shape::of(clause.arity);
                widest = widest.max(shape.required + shape.optional);
            }
        }
        let mut counts = Vec::with_capacity(widest as usize + 2);
        for count in 0..=widest + 1 {
            let first = list.iter().position(|clause| clause.arity != Shape::NONE && Shape::of(clause.arity).takes(count));
            counts.push(first.and_then(|index| u32::try_from(index).ok()).unwrap_or(Self::NO_CLAUSE));
        }
        let link = crate::frame::Link::slot_of_clauses(list.iter().map(|clause| clause.arity));
        Clauses { list, counts: counts.into_boxed_slice(), link }
    }

    /// Returns the return-link register slot (placed past the widest clause's parameters).
    #[inline]
    pub fn link(&self) -> u8 {
        self.link
    }

    /// Returns the clauses, in the order they are tried.
    #[inline]
    pub fn list(&self) -> &[Clause] {
        &self.list
    }

    /// Returns the first clause accepting `count` arguments, or `None`.
    #[inline(always)]
    pub fn of_count(&self, count: u64) -> Option<Clause> {
        let last = self.counts.len().checked_sub(1)?;
        let entry = usize::try_from(count).map_or(last, |count| count.min(last));
        let index = self.counts[entry];
        self.list.get(index as usize).copied()
    }
}

/// Guarded PC range within a [`Bytecode`](crate::objects::Bytecode). A raise while active at
/// `pc - 1` (the pending call or faulting instruction) inside `start..end` jumps to `handler`
/// in the same frame with the raised value in the accumulator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct GuardRange {
    /// Start PC of the guarded instruction range (inclusive).
    pub start: u32,
    /// End PC of the guarded instruction range (exclusive).
    pub end: u32,
    /// Handler entry PC jumped to when a raise is caught in `start..end`.
    pub handler: u32,
    /// Register or spill slot holding the saved `dynamic-wind` stack at guard entry (`None` if the body makes no calls).
    pub winders: Option<Capture>,
    /// Whether catching a condition here captures a stack traceback (`false` for `rg/guard/no-traceback`).
    pub traced: bool,
}

/// What the loop needs to run a closure: the parts of its code, and its upvalues.
#[derive(Clone, Copy)]
pub struct Procedure<'gc> {
    /// The region index of the closure.
    pub closure: u32,
    /// Running bytecode, used by hinted table instructions to access [`objects::Hints`].
    pub code: Gc<'gc, objects::Bytecode>,
    pub ops: &'gc [Op],
    /// The active module's constant pool table, indexed by `LoadConst` and struct instructions.
    pub constants: Constants<'gc>,
    /// Enclosing module's top-level variable slots, or `None` if not in a module.
    pub variables: Option<Slots<'gc>>,
    /// Captured upvalues belonging to the closure.
    pub upvalues: Slots<'gc>,
    pub arity: i64,
    /// The register of the frame's return link.
    pub link: u8,
    /// Multi-clause dispatch table, if the code is a `case-lambda`.
    pub clauses: Option<&'gc Clauses>,
}

/// A [`Procedure`] in a cache entry of the loop. The context refers to the entry of the running closure.
///
/// The fields are cells, so the loop can load another closure into an entry while the context refers to a different one.
pub struct Loaded<'gc> {
    closure: Cell<u32>,
    code: Cell<Gc<'gc, objects::Bytecode>>,
    ops: Cell<&'gc [Op]>,
    constants: Cell<Constants<'gc>>,
    variables: Cell<Option<Slots<'gc>>>,
    upvalues: Cell<Slots<'gc>>,
    arity: Cell<i64>,
    link: Cell<u8>,
    clauses: Cell<Option<&'gc Clauses>>,
}

impl<'gc> Loaded<'gc> {
    pub fn new(procedure: Procedure<'gc>) -> Self {
        let Procedure { closure, code, ops, constants, variables, upvalues, arity, link, clauses } = procedure;
        Loaded {
            closure: Cell::new(closure),
            code: Cell::new(code),
            ops: Cell::new(ops),
            constants: Cell::new(constants),
            variables: Cell::new(variables),
            upvalues: Cell::new(upvalues),
            arity: Cell::new(arity),
            link: Cell::new(link),
            clauses: Cell::new(clauses),
        }
    }

    /// Replaces the entry's procedure.
    pub fn set(&self, procedure: Procedure<'gc>) {
        let Procedure { closure, code, ops, constants, variables, upvalues, arity, link, clauses } = procedure;
        self.closure.set(closure);
        self.code.set(code);
        self.ops.set(ops);
        self.constants.set(constants);
        self.variables.set(variables);
        self.upvalues.set(upvalues);
        self.arity.set(arity);
        self.link.set(link);
        self.clauses.set(clauses);
    }

    #[inline(always)]
    pub fn closure(&self) -> u32 {
        self.closure.get()
    }

    #[inline(always)]
    pub fn code(&self) -> Gc<'gc, objects::Bytecode> {
        self.code.get()
    }

    #[inline(always)]
    pub fn ops(&self) -> &'gc [Op] {
        self.ops.get()
    }

    #[inline(always)]
    pub fn constants(&self) -> Constants<'gc> {
        self.constants.get()
    }

    #[inline(always)]
    pub fn variables(&self) -> Option<Slots<'gc>> {
        self.variables.get()
    }

    #[inline(always)]
    pub fn upvalues(&self) -> Slots<'gc> {
        self.upvalues.get()
    }

    #[inline(always)]
    pub fn arity(&self) -> i64 {
        self.arity.get()
    }

    #[inline(always)]
    pub fn link(&self) -> u8 {
        self.link.get()
    }

    #[inline(always)]
    pub fn clauses(&self) -> Option<&'gc Clauses> {
        self.clauses.get()
    }
}

/// Execution context provided to instruction execution, encapsulating VM registers, stack frame, constant pool, upvalues, and fuel.
pub struct Context<'s, 'gc> {
    pub mc: &'s Mutation<'gc>,
    /// The currently executing coroutine [`Task`], accessed by dynamic-wind and continuation intrinsics.
    pub task: Gc<'gc, Task>,
    pub frame: Frame<'s, 'gc>,
    /// The running closure: its code, constants, module variables, and upvalues. One pointer, so a call or a return only moves it.
    pub loaded: &'s Loaded<'gc>,
    /// Instruction slice of the running code, copied from `loaded` for the dispatch, and used by `Switch` to read jump-table entries.
    pub ops: &'gc [Op],
    pub acc: Value<'gc>,
    /// The list of values the last call returned, when `acc` is [`Value::VALUES`].
    pub values: Value<'gc>,
    pub fuel: Fuel,
    /// Flat intrinsic dispatch table indexed by [`crate::IntrinsicRef::index`].
    pub intrinsics: &'s [crate::intrinsics::OpFns],
}

impl<'gc> Context<'_, 'gc> {
    /// Returns what [`Context::values`] holds for `count` values that a procedure left in registers from `first`: both numbers, as a
    /// fixnum. A list of values is never a fixnum, so the two forms tell themselves apart.
    #[inline]
    pub fn place(first: u8, count: u8) -> Value<'gc> {
        Value::fixnum(i64::from(first) << 8 | i64::from(count)).expect("two bytes are a fixnum")
    }

    /// Returns the first register and the number of the values that `values` places in registers, or `None` if it is a list. See
    /// [`Context::place`].
    #[inline]
    pub fn placed(values: Value<'_>) -> Option<(u8, u8)> {
        let both = values.as_fixnum()?;
        Some(((both >> 8) as u8, both as u8))
    }
}

/// Tracks remaining execution fuel for cooperative multitasking and bounded execution: calls and branches consume one unit from `run`, pausing execution when exhausted. Computationally heavy intrinsics deduct from `run` and then `rest`. Pausing execution (e.g. for GC step cycles) transfers remaining `run` fuel to `rest`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fuel {
    pub run: u64,
    pub rest: u64,
}

impl Fuel {
    /// Returns the total remaining execution fuel (`run + rest`), saturating on overflow.
    #[inline]
    pub fn left(self) -> u64 {
        self.run.saturating_add(self.rest)
    }

    /// Forces the virtual machine to pause at the next call or branch by moving all active `run` fuel into `rest`.
    #[inline]
    pub fn pause(&mut self) {
        (self.run, self.rest) = (0, self.left());
    }

    /// Returns newly allocated `value`, pausing the VM fuel budget if GC step thresholds have
    /// been reached so the execution step can yield and the garbage collector can proceed at the next
    /// call or jump boundary.
    #[inline(always)]
    pub fn made<'gc>(&mut self, mc: &Mutation<'gc>, value: Value<'gc>) -> Value<'gc> {
        if mc.step_due() {
            self.pause();
        }
        value
    }

    /// Returns how many bytes of text the remaining fuel covers (1 unit per 1,024 bytes).
    #[inline]
    pub fn bytes_left(self) -> u64 {
        self.left().saturating_mul(crate::equal::PER_FUEL)
    }

    /// Charges `work` units of work: a unit of fuel for each [`PER_FUEL`](crate::equal::PER_FUEL) units. What is left over
    /// counts against the work allowance, so that many small operations between two calls add up. See
    /// [`Mutation::spend_work`].
    #[inline]
    pub fn spend_work(&mut self, mc: &Mutation<'_>, work: u64) -> Result<(), Fault> {
        self.spend(work / crate::equal::PER_FUEL)?;
        mc.spend_work(work % crate::equal::PER_FUEL)?;
        Ok(())
    }

    /// Charges for writing `bytes` bytes of text.
    #[inline]
    pub fn spend_bytes(&mut self, mc: &Mutation<'_>, bytes: usize) -> Result<(), Fault> {
        self.spend_work(mc, bytes as u64)
    }

    /// Deducts `units` of fuel, consuming from `run` first and then `rest`. Returns [`Fault::OutOfFuel`] if the total remaining fuel is insufficient.
    #[inline]
    pub fn spend(&mut self, units: u64) -> Result<(), Fault> {
        let past = units.saturating_sub(self.run);
        if past > self.rest {
            return Err(Fault::OutOfFuel);
        }
        (self.run, self.rest) = (self.run - (units - past), self.rest - past);
        Ok(())
    }
}

/// Specifies the control-flow action to be taken by the VM dispatch loop after executing an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Control {
    Next,
    /// Pauses the run after a jump. The jump has already moved the program counter.
    Pause,
    /// Returns from the current frame to the caller, passing the accumulator value.
    Return,
    /// Exits the inner dispatch loop to finish instruction `0` in the outer loop (calls, requests,
    /// reply ops, or hinted table/dot cache misses). Carrying `Op` keeps `Control` within an 8-byte
    /// layout; per-instruction variants caused LLVM register-allocation regressions (~40% slowdown on arm64).
    Out(Op),
}

/// Represents virtual machine runtime faults and errors. Non-fatal faults are raised within the Scheme program as [`crate::objects::Condition`] objects and terminate execution only if unhandled.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Fault {
    /// Indicates corrupt or invalid bytecode: an out-of-bounds constant or upvalue index, invalid register operand, or invalid arity passed to an intrinsic or request.
    Malformed,
    OutOfMemory,
    /// An intrinsic received an argument of an incompatible type (e.g. calling `car` on a non-pair value).
    WrongType,
    /// An index argument was negative or exceeded the valid bounds of the sequence.
    OutOfRange,
    /// Attempted mutation of an immutable object, such as a literal constant.
    Immutable,
    /// A procedure was called with an incorrect number of arguments.
    Arity,
    /// Attempted to invoke a value that is not a callable procedure.
    NotProcedure,
    /// An abort or continuation capture targeted a prompt tag with no matching active prompt on the continuation chain.
    NoPrompt,
    /// Attempted to reference or mutate an undefined top-level variable.
    Unbound,
    /// Attempted to resume or execute a virtual machine whose task has already terminated.
    Finished,
    /// The virtual machine exhausted its allocated execution fuel, terminating task execution.
    OutOfFuel,
    /// User-level exception raised via `error` or `make-error`.
    Error,
    /// Attempted to resume a coroutine that is not in a pending state (i.e. already running, dead, or failed).
    NotPending,
    /// Syntax error (as created by `make-syntax-error`), indicating malformed syntax such as a macro use unmatched by any `syntax-case` pattern.
    Syntax,
    /// Keyword argument error: an unsupported keyword was supplied or a required keyword parameter was omitted.
    Keyword,
    /// Single-value context received zero or multiple values (e.g. `(+ 1 (values 2 3))`).
    ValueCount,
    /// Invoked an expired continuation (`call/1cc` already resumed or returned; `call/ec` already exited).
    ContinuationUsed,
    /// Struct field lookup (`p.x`) named a missing field or a field private to another module.
    NoField,
    /// Host function yielded outside a coroutine.
    NoCoroutine,
    /// The host cancelled the machine. See `ragwort_vm::CancelToken`.
    Cancelled,
    /// `(set! p.x v)` named a field that is declared with a predicate. Only the field's mutator checks the value.
    CheckedField,
    /// An operation declared with `builds` returned a value that is not an instance of its struct itself. The compiler relies on
    /// `builds`, so the value is not used. See `IntrinsicOp::builds`.
    NotBuilt,
    Num(NumError),
    Str(StrError),
    /// An argument was of the wrong type. Its kind is `wrong-type`, as for [`Fault::WrongType`], and the message names the argument.
    WrongArgument(Argument),
    /// An argument was outside the range that the operation takes. Its kind is `out-of-range`, as for [`Fault::OutOfRange`], and the
    /// message names the argument.
    ArgumentOutOfRange(Argument),
    /// An operation needs room that a collection inside the step could free. The instruction loop runs it again inside a
    /// `Collecting` scope, so no program sees this fault. Anywhere else it counts as [`Fault::OutOfMemory`].
    NeedsCollection,
}

/// Names the argument of a [`Fault::WrongArgument`] or a [`Fault::ArgumentOutOfRange`], and says what it should have been.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct Argument {
    /// The position of the argument, from `0`. A position above 255 is given as 255.
    pub position: u8,
    pub expected: Expected,
    /// Whether the fault is in an element of the argument, such as an item of a list, and not in the argument itself.
    pub element: bool,
}

impl Argument {
    /// Returns the argument at `position`, which should have been `expected`.
    pub fn new(position: usize, expected: Expected) -> Self {
        Argument { position: u8::try_from(position).unwrap_or(u8::MAX), expected, element: false }
    }

    /// Returns the same argument, with the fault in one of its elements.
    pub fn in_element(self) -> Self {
        Argument { element: true, ..self }
    }

    /// Returns the fault of this argument being of the wrong type.
    pub fn wrong_type(self) -> Fault {
        Fault::WrongArgument(self)
    }

    /// Returns the fault of this argument being out of range.
    pub fn out_of_range(self) -> Fault {
        Fault::ArgumentOutOfRange(self)
    }
}

/// What an argument should have been. See [`Argument`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Expected {
    Boolean,
    Char,
    /// An exact integer of any size.
    Integer,
    /// An exact integer that fits Rust's `i8`, and so on for the integer types below.
    I8,
    I16,
    I32,
    I64,
    I128,
    U8,
    U16,
    U32,
    U64,
    U128,
    /// A real number, exact or not.
    Real,
    Number,
    String,
    Symbol,
    Keyword,
    List,
    Pair,
    Vector,
    Table,
    Struct,
    Procedure,
    Bytevector,
    Coroutine,
    Box,
    StringCursor,
    StringBuilder,
    StringBuffer,
    PromptTag,
    /// An error object.
    Error,
    Syntax,
    StructType,
    WeakRef,
    EphemeronTable,
    /// An external reference to Rust data of the type that the operation takes.
    External,
    /// A kind that has no name here.
    Other,
}

impl Expected {
    /// Returns a description for a message, such as `a string`.
    pub fn describe(self) -> &'static str {
        match self {
            Expected::Boolean => "a boolean",
            Expected::Char => "a character",
            Expected::Integer => "an exact integer",
            Expected::I8 => "an exact integer from -128 to 127",
            Expected::I16 => "an exact integer from -32768 to 32767",
            Expected::I32 => "an exact integer from -2147483648 to 2147483647",
            Expected::I64 => "an exact integer from -9223372036854775808 to 9223372036854775807",
            Expected::I128 => "an exact integer from -170141183460469231731687303715884105728 to 170141183460469231731687303715884105727",
            Expected::U8 => "an exact integer from 0 to 255",
            Expected::U16 => "an exact integer from 0 to 65535",
            Expected::U32 => "an exact integer from 0 to 4294967295",
            Expected::U64 => "an exact integer from 0 to 18446744073709551615",
            Expected::U128 => "an exact integer from 0 to 340282366920938463463374607431768211455",
            Expected::Real => "a real number",
            Expected::Number => "a number",
            Expected::String => "a string",
            Expected::Symbol => "a symbol",
            Expected::Keyword => "a keyword",
            Expected::List => "a list",
            Expected::Pair => "a pair",
            Expected::Vector => "a vector",
            Expected::Table => "a table",
            Expected::Struct => "a struct",
            Expected::Procedure => "a procedure",
            Expected::Bytevector => "a bytevector",
            Expected::Coroutine => "a coroutine",
            Expected::Box => "a box",
            Expected::StringCursor => "a string cursor",
            Expected::StringBuilder => "a string builder",
            Expected::StringBuffer => "a string buffer",
            Expected::PromptTag => "a prompt tag",
            Expected::Error => "an error object",
            Expected::Syntax => "a syntax object",
            Expected::StructType => "a struct type",
            Expected::WeakRef => "a weak reference",
            Expected::EphemeronTable => "an ephemeron table",
            Expected::External => "a host object of another kind",
            Expected::Other => "a value of another kind",
        }
    }
}

/// The description of a fault in a message. See [`Fault::describe`].
pub struct Described(Fault);

impl fmt::Display for Described {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Fault::WrongArgument(argument) | Fault::ArgumentOutOfRange(argument) => {
                let Argument { position, expected, element } = argument;
                let number = u16::from(position) + 1;
                let at = if element {
                    "an element of argument"
                } else {
                    "argument"
                };
                let problem = if matches!(self.0, Fault::WrongArgument(_)) {
                    "wrong type of"
                } else {
                    "out of range:"
                };
                write!(formatter, "{problem} {at} {number} (expected {})", expected.describe())
            }
            fault => formatter.write_str(fault.message()),
        }
    }
}

impl Fault {
    /// String names corresponding to fault kind codes, matching Scheme's `error-object-kind`.
    pub const KINDS: [&str; 27] = [
        "malformed",
        "out-of-memory",
        "wrong-type",
        "out-of-range",
        "immutable",
        "arity",
        "not-procedure",
        "no-prompt",
        "unbound",
        "finished",
        "out-of-fuel",
        "error",
        "not-pending",
        "divide-by-zero",
        "no-exact-value",
        "not-integer",
        "too-long",
        "syntax",
        "keyword",
        "not-utf8",
        "value-count",
        "continuation-used",
        "no-field",
        "no-coroutine",
        "cancelled",
        "checked-field",
        "not-built",
    ];

    /// Short human-readable descriptions indexed by [`Fault::kind`], shown after the operation name (e.g. `car: wrong type of argument: 5`).
    pub const MESSAGES: [&str; 27] = [
        "malformed bytecode",
        "out of memory",
        "wrong type of argument",
        "value out of range",
        "immutable object",
        "wrong number of arguments",
        "not a procedure",
        "no matching prompt",
        "undefined variable",
        "the program has finished",
        "out of fuel",
        "error",
        "coroutine is not suspended",
        "division by zero",
        "no exact value",
        "not an integer",
        "string too long",
        "bad syntax",
        "bad keyword argument",
        "invalid UTF-8",
        "wrong number of values",
        "continuation already used",
        "no such field",
        "yield outside a coroutine",
        "the program was cancelled",
        "field has a predicate: assign it with its mutator",
        "result is not an instance of the struct it builds",
    ];

    /// Returns the short description of this fault from [`Fault::MESSAGES`].
    pub fn message(self) -> &'static str {
        Self::MESSAGES[self.kind()]
    }

    /// Returns the description of this fault for a message. It is [`Fault::message`], or names the argument of a
    /// [`Fault::WrongArgument`] or a [`Fault::ArgumentOutOfRange`], such as `wrong type of argument 2 (expected a string)`.
    pub fn describe(self) -> Described {
        Described(self)
    }

    /// Returns the integer index corresponding to this fault in [`Fault::KINDS`].
    pub fn kind(self) -> usize {
        match self {
            Fault::Malformed => 0,
            Fault::OutOfMemory | Fault::NeedsCollection => 1,
            Fault::WrongType | Fault::WrongArgument(_) => 2,
            Fault::OutOfRange | Fault::Str(StrError::OutOfRange) | Fault::ArgumentOutOfRange(_) => 3,
            Fault::Immutable => 4,
            Fault::Arity => 5,
            Fault::NotProcedure => 6,
            Fault::NoPrompt => 7,
            Fault::Unbound => 8,
            Fault::Finished => 9,
            Fault::OutOfFuel => 10,
            Fault::Error => 11,
            Fault::NotPending => 12,
            Fault::Num(NumError::DivideByZero) => 13,
            Fault::Num(NumError::NoExactValue) => 14,
            Fault::Num(NumError::NotInteger) => 15,
            Fault::Str(StrError::TooLong) => 16,
            Fault::Syntax => 17,
            Fault::Keyword => 18,
            Fault::Str(StrError::NotUtf8) => 19,
            Fault::ValueCount => 20,
            Fault::ContinuationUsed => 21,
            Fault::NoField => 22,
            Fault::NoCoroutine => 23,
            Fault::Cancelled => 24,
            Fault::CheckedField => 25,
            Fault::NotBuilt => 26,
        }
    }

    /// Fails with [`Fault::NeedsCollection`] when allocating `bytes` should wait for a collection inside the step. An operation
    /// calls it before it changes anything or charges fuel, so that its instruction loop can collect and run it again. See
    /// [`Mutation::needs_collection`].
    #[inline]
    pub fn check_room(mc: &Mutation<'_>, bytes: usize) -> Result<(), Fault> {
        if mc.needs_collection(bytes) {
            return Err(Fault::NeedsCollection);
        }
        Ok(())
    }

    /// Returns `true` for fatal faults that terminate execution immediately rather than raising a catchable condition (`Malformed`, `OutOfMemory`, `Finished`, `OutOfFuel`, `Cancelled`).
    #[inline]
    pub fn is_fatal(self) -> bool {
        matches!(self, Fault::Malformed | Fault::OutOfMemory | Fault::NeedsCollection | Fault::Finished | Fault::OutOfFuel | Fault::Cancelled)
    }
}

impl From<OutOfWork> for Fault {
    #[inline]
    fn from(_: OutOfWork) -> Self {
        Self::OutOfFuel
    }
}

impl From<OutOfMemory> for Fault {
    #[inline]
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<VectorError> for Fault {
    #[inline]
    fn from(error: VectorError) -> Self {
        match error {
            VectorError::Immutable => Self::Immutable,
            // External vector host rejected the value; surface as WrongType.
            VectorError::Refused => Self::WrongType,
            VectorError::OutOfRange => Self::OutOfRange,
            VectorError::Arena(error) => error.into(),
        }
    }
}

impl From<TableError> for Fault {
    #[inline]
    fn from(error: TableError) -> Self {
        match error {
            TableError::Immutable => Self::Immutable,
            // External table host rejected the key or value; surface as WrongType.
            TableError::Refused => Self::WrongType,
            TableError::Arena(error) => error.into(),
        }
    }
}

impl From<Error> for Fault {
    #[inline]
    fn from(error: Error) -> Self {
        match error {
            Error::OutOfMemory => Self::OutOfMemory,
            Error::OutOfWork => Self::OutOfFuel,
            Error::Num(error) => Self::Num(error),
            Error::Str(error) => Self::Str(error),
        }
    }
}
