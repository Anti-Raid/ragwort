//! Defines the virtual machine instruction set. Register operands are `u8` indices within the active frame window; jump offsets are relative to the instruction immediately following the jump.

use ragwort_types::{Error, Wire, named};
use ragwort_types::gc::{Frame, Gc, Mutation, OutOfMemory, Slots, Value, WINDOW};
use ragwort_types::constant::Constants;
use ragwort_types::num::NumError;
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::string::{StrError, Strings};
use ragwort_types::table::{Table, TableError};
use ragwort_types::vector::{AnyVector, VectorError};

use crate::objects::{self, BytecodeFields, ClosureFields, HINT_KEY, HINT_SLOTS, HintsFields, SpillFields, StructFields, Task, TaskFields};
use crate::frame::Shape;
use crate::{Intrinsic, Request, structs};

#[cfg(test)]
#[path = "tests/op.rs"]
mod tests;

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
        /// Jumps by the entry of a table that follows the instruction. The table is `count + 1` [`Op::Jump`] instructions. If register `index`
        /// holds a fixnum `low + i` with `0 <= i < count`, the instruction goes where entry `i` jumps to. Otherwise it goes where the last
        /// entry jumps to. The entries are never run in order: each offset is relative to the instruction after its entry.
        Switch { index: u8, low: i16, count: u32 } = "switch",
        /// Jumps by a table as [`Op::Switch`] does. The entry is the position of the variant of the value in register `value` among the
        /// variants of the enum whose type is constant `kind`. This is `(variant-index value kind)`. A value of no variant of the enum
        /// takes the last entry.
        SwitchVariant { value: u8, count: u16, kind: u32 } = "switch-variant",
        /// Jumps by a table as [`Op::Switch`] does. Entry `i` is taken if the value in register `value` is the constant at index
        /// `keys + i`. A value that is no key takes the last entry. If `equal` is set, a string that is not interned is compared as the
        /// interned string with its characters, so a key that is an interned string matches every string with its characters.
        SwitchKeys { value: u8, count: u8, equal: bool, keys: u32 } = "switch-keys",
        /// Jumps by a table of [`Op::Jump`] instructions that follows the instruction, as [`Op::Switch`] does, but with the default
        /// first. The value in register `value` is looked up in the table at constant index `table`. The value of a key there is the
        /// number of its entry, from 1. A value that the table does not have takes entry 0. The table compares strings by their
        /// characters. If `equal` is not set, a string that is not interned takes entry 0, so each string key is only itself.
        SwitchTable { value: u8, equal: bool, table: u32 } = "switch-table",
        /// Executes unary `intrinsic` on operand `a`, branching by `offset` if the boolean truthiness of the result matches `branch_if`.
        BranchIntrinsic1 { a: u8, intrinsic: Intrinsic, branch_if: bool, offset: i16 } = "branch-intrinsic1",
        /// Executes binary `intrinsic` on operands `(a, b)`, branching by `offset` if the boolean truthiness of the result matches `branch_if`.
        BranchIntrinsic2 { a: u8, b: u8, intrinsic: Intrinsic, branch_if: bool, offset: i16 } = "branch-intrinsic2",
        /// Compares register `a` with the small integer `imm` by `compare`, and jumps by `offset` if the result is `branch_if`. A
        /// fixnum in `a` is compared here. Any other value goes to the comparison's intrinsic, which gives the same result or fault.
        BranchCmpImm { a: u8, imm: i16, compare: Compare, branch_if: bool, offset: i16 } = "branch-cmp-imm",
        /// Compares registers `a` and `b` by `compare`, and jumps by `offset` if the result is `branch_if`. Two fixnums are compared
        /// here. Anything else goes to the comparison's intrinsic.
        BranchCmp { a: u8, b: u8, compare: Compare, branch_if: bool, offset: i16 } = "branch-cmp",
        /// Adds `step` to register `a`, then compares it with register `b` by `compare`, and jumps by `offset` if the result is
        /// `branch_if`. It ends a round of a counted loop. A fixnum counter and limit are handled here. Anything else goes to the
        /// `+` intrinsic and the comparison's intrinsic, in that order.
        LoopNext { a: u8, b: u8, step: i8, compare: Compare, branch_if: bool, offset: i16 } = "loop-next",
        /// Like [`Op::LoopNext`], with the small integer `limit` in place of register `b`.
        LoopNextImm { a: u8, step: i8, limit: i8, compare: Compare, branch_if: bool, offset: i16 } = "loop-next-imm",
        /// Invokes the procedure in register `base` with `args` arguments located in subsequent registers. The callee's frame begins at `base` and overlaps the caller's frame, placing arguments directly in the callee's argument registers without copying. Any caller-saved state must reside below `base`, which must be located beyond the caller's link slot.
        Call { base: u8, args: u8 } = "call",
        /// Performs a tail call to the procedure in register `base` with `args` arguments, shifting arguments down into the current frame window. The existing return link is preserved so the callee returns directly to the current caller.
        TailCall { base: u8, args: u8 } = "tail-call",
        /// Calls the procedure in register `base` with the values the last call returned, which are in the accumulator. One value becomes the only argument, in register `base + 1`. Emitted after the call to the producer of a `call-with-values`.
        CallReceived { base: u8 } = "call-received",
        /// Tail-call variant of `CallReceived`: the procedure returns directly to the current caller.
        TailCallReceived { base: u8 } = "tail-call-received",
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
        CallIntrinsic { base: u8, args: u8, intrinsic: Intrinsic } = "call-intrinsic",
        /// Executes unary `intrinsic` on register operand `a` and writes the result into register `dst`.
        CallIntrinsic1 { dst: u8, a: u8, intrinsic: Intrinsic } = "call-intrinsic1",
        /// Executes binary `intrinsic` on register operands `(a, b)` and writes the result into register `dst`.
        CallIntrinsic2 { dst: u8, a: u8, b: u8, intrinsic: Intrinsic } = "call-intrinsic2",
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
        CallIntrinsic3 { dst: u8, a: u8, b: u8, c: u8, intrinsic: Intrinsic } = "call-intrinsic3",
        /// `(table-ref table key #f)` for a constant key of any kind. Writes the value of the key in the table in register `table` into `dst`. If the table has no such key, writes `#f`.
        ///
        /// A table with a remembered shape is read at the remembered position, and no key is compared. That holds for every kind of key, because the shape was remembered when this key was found in a table of that shape. A table without a shape is read at the remembered position only if the key there is the same value word as the constant. A key that is an object, such as a long string, can be an equal object with another word. The instruction then leaves the loop, and the key is compared by value there.
        ///
        /// Hint number `hint` of the code holds the key and the places where the key was last found. Those places are tried first. No register holds the key. See [`crate::objects::Hints`].
        TableRefHinted { dst: u8, table: u8, hint: u16 } = "table-ref-hinted",
        /// `(table-ref table key default)` for a key of the kind that `TableRefHinted` takes. Works like `TableRefHinted`. If the table has no such key, writes the value of register `default`.
        TableRefOrHinted { dst: u8, table: u8, default: u8, hint: u16 } = "table-ref-or-hinted",
        /// `(table-set! table key value)` for a key of the kind that `TableRefHinted` takes. Sets the value of the key in the table in register `table`, and writes `#<void>` into `dst`. The hint is used as in `TableRefHinted`.
        TableSetHinted { dst: u8, table: u8, value: u8, hint: u16 } = "table-set-hinted",
        /// `(table-has? table key)` for a key of the kind that `TableRefHinted` takes. Writes `#t` into `dst` if the table in register `table` has the key, and `#f` otherwise. The hint is used as in `TableRefHinted`: a table that has the key at a remembered place is not searched.
        TableHasHinted { dst: u8, table: u8, hint: u16 } = "table-has-hinted",
        /// `(dot-ref object name owner)`, written `object.name`, for a constant name. Writes the field into `dst`.
        ///
        /// - For a table, it works like `TableRefOrHinted` with the default `#nil`.
        /// - For a struct, a place of the hint holds the struct's type and the index of the field.
        ///
        /// The hint holds the name. The owner token is in the code's hints too, in slot `owner` counted from their end. Only a struct
        /// whose type the hint does not remember needs it. See [`crate::structs::field_named`].
        DotRefHinted { dst: u8, object: u8, hint: u16, owner: u16 } = "dot-ref-hinted",
        /// `(dot-set! object name owner value)` for a constant name. Sets the field that `DotRefHinted` would read, and writes `#<void>`
        /// into `dst`. A table gets the key if it has none. A struct's place is remembered only if its field is mutable.
        DotSetHinted { dst: u8, object: u8, value: u8, hint: u16, owner: u16 } = "dot-set-hinted",
        /// Executes `intrinsic` on the argument registers and immediately returns the result to the caller. Built-in procedures referenced as first-class values compile to a closure wrapping this single instruction.
        TailCallIntrinsic { base: u8, args: u8, intrinsic: Intrinsic } = "tail-call-intrinsic",
        /// Dispatches runtime control operation `request` to the execution loop with `args` argument registers starting at `base`. For requests that invoke procedures (such as `call/cc`), execution resumes after this instruction when the procedure returns. So `base` must be past the current frame's link slot.
        CallRequest { base: u8, args: u8, request: Request } = "call-request",
        /// Tail-call variant of `CallRequest`. Any procedure that the request invokes replaces the current frame and returns directly to the current frame's caller. An example is `(call/cc f)` in tail position.
        TailCallRequest { base: u8, args: u8, request: Request } = "tail-call-request",
        /// Executes `intrinsic` with its arguments spread as in `apply`. The registers before the last are passed as positional arguments. The last register holds a list of the remaining arguments.
        ApplyIntrinsic { base: u8, args: u8, intrinsic: Intrinsic } = "apply-intrinsic",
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
        /// Invokes host function index `host` from the enclosing module's host table on `args` argument registers starting at `base`. Arguments are laid out like a procedure call, allowing a returned [`crate::Reply::Call`] to invoke a procedure in place.
        CallHost { base: u8, args: u8, host: u32 } = "call-host",
        TailCallHost { base: u8, args: u8, host: u32 } = "tail-call-host",
    }
}

const _: () = assert!(size_of::<Op>() == 8);

impl Op {
    /// Returns the instruction that runs `intrinsic` on register `a` into `dst`: its own instruction if it has one.
    pub fn intrinsic1(dst: u8, a: u8, intrinsic: Intrinsic) -> Op {
        match intrinsic {
            Intrinsic::Car => Op::Car { dst, a },
            Intrinsic::Cdr => Op::Cdr { dst, a },
            _ => Op::CallIntrinsic1 { dst, a, intrinsic },
        }
    }

    /// Returns the instruction that runs `intrinsic` on registers `a` and `b` into `dst`: its own instruction if it has one.
    pub fn intrinsic2(dst: u8, a: u8, b: u8, intrinsic: Intrinsic) -> Op {
        match intrinsic {
            Intrinsic::Add => Op::Add { dst, a, b },
            Intrinsic::Sub => Op::Sub { dst, a, b },
            Intrinsic::Mul => Op::Mul { dst, a, b },
            Intrinsic::VectorRef => Op::VectorRef { dst, a, b },
            _ => Op::CallIntrinsic2 { dst, a, b, intrinsic },
        }
    }

    /// Returns the intrinsic that an instruction of its own runs when its operands are not simple, such as `+` for [`Op::Add`].
    pub fn own_intrinsic(self) -> Option<Intrinsic> {
        Some(match self {
            Op::Add { .. } => Intrinsic::Add,
            Op::Sub { .. } => Intrinsic::Sub,
            Op::Mul { .. } => Intrinsic::Mul,
            Op::Car { .. } => Intrinsic::Car,
            Op::Cdr { .. } => Intrinsic::Cdr,
            Op::VectorRef { .. } => Intrinsic::VectorRef,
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

/// The comparison of an [`Op::BranchCmpImm`]. Each is the test of the intrinsic with the same name, with a constant second operand.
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
    /// Returns the comparison of `intrinsic`, if it has one.
    pub fn of(intrinsic: Intrinsic) -> Option<Self> {
        Some(match intrinsic {
            Intrinsic::NumEq => Compare::NumEq,
            Intrinsic::Lt => Compare::Lt,
            Intrinsic::Gt => Compare::Gt,
            Intrinsic::Le => Compare::Le,
            Intrinsic::Ge => Compare::Ge,
            Intrinsic::FxEq => Compare::FxEq,
            Intrinsic::FxLt => Compare::FxLt,
            Intrinsic::FxGt => Compare::FxGt,
            Intrinsic::FxLe => Compare::FxLe,
            Intrinsic::FxGe => Compare::FxGe,
            _ => return None,
        })
    }

    /// Returns the intrinsic whose test this is.
    pub fn intrinsic(self) -> Intrinsic {
        match self {
            Compare::NumEq => Intrinsic::NumEq,
            Compare::Lt => Intrinsic::Lt,
            Compare::Gt => Intrinsic::Gt,
            Compare::Le => Intrinsic::Le,
            Compare::Ge => Intrinsic::Ge,
            Compare::FxEq => Intrinsic::FxEq,
            Compare::FxLt => Intrinsic::FxLt,
            Compare::FxGt => Intrinsic::FxGt,
            Compare::FxLe => Intrinsic::FxLe,
            Compare::FxGe => Intrinsic::FxGe,
        }
    }

    /// Returns the result of comparing two fixnums.
    #[inline(always)]
    fn holds(self, left: i64, right: i64) -> bool {
        match self {
            Compare::NumEq | Compare::FxEq => left == right,
            Compare::Lt | Compare::FxLt => left < right,
            Compare::Gt | Compare::FxGt => left > right,
            Compare::Le | Compare::FxLe => left <= right,
            Compare::Ge | Compare::FxGe => left >= right,
        }
    }
}

/// One clause of a procedure that a `case-lambda` made: the encoded arity of the clause (see [`Shape`](crate::frame::Shape)), and the
/// instruction where its code starts. See [`ClauseTable`](crate::objects::ClauseTable).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct Clause {
    pub arity: i64,
    pub pc: u32,
}

/// The clauses of a procedure, in the order they are tried, with a jump table that says which one a number of arguments runs.
///
/// Entry `n` of the table is the index of the first clause that takes `n` arguments, or [`Clauses::NO_CLAUSE`]. The table ends one past
/// the largest number of parameters without the rest parameter of any clause. From there on every clause without a rest parameter
/// refuses the call and every clause with one takes it, so the last entry stands for every larger number.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct Clauses {
    list: Box<[Clause]>,
    counts: Box<[u32]>,
    /// The register slot of the return link. See [`crate::frame::link_slot_of_clauses`].
    link: u8,
}

impl Clauses {
    /// The entry of the jump table for a number of arguments that no clause takes.
    pub const NO_CLAUSE: u32 = u32::MAX;

    /// Returns the clauses `list` with their jump table.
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
        let link = crate::frame::link_slot_of_clauses(list.iter().map(|clause| clause.arity));
        Clauses { list, counts: counts.into_boxed_slice(), link }
    }

    /// Returns the register slot of the return link: past the parameters of the widest clause.
    pub fn link(&self) -> u8 {
        self.link
    }

    /// Returns the clauses, in the order they are tried.
    pub fn list(&self) -> &[Clause] {
        &self.list
    }

    /// Returns the first clause that takes `count` arguments, if one does.
    #[inline(always)]
    pub fn of_count(&self, count: u64) -> Option<Clause> {
        let last = self.counts.len().checked_sub(1)?;
        let entry = usize::try_from(count).map_or(last, |count| count.min(last));
        let index = self.counts[entry];
        self.list.get(index as usize).copied()
    }
}

/// A run of instructions of a [`Bytecode`](crate::objects::Bytecode) that the body of a guard covers. A raise in the run goes on
/// at `handler` in the same frame. The handler starts by loading the raised value from the accumulator.
///
/// A frame's instruction is the one before its `pc`. That is the call for a frame that waits for a call to return, and the
/// faulting instruction for the frame that faulted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct GuardRange {
    /// The first instruction of the run.
    pub start: u32,
    /// The instruction after the run.
    pub end: u32,
    pub handler: u32,
    /// Where the frame holds the `dynamic-wind` state of the start of the guard: a register or a spill slot, never an upvalue. It is
    /// `None` if the body makes no call, as the state then stays the same.
    pub winders: Option<Capture>,
    /// Whether a value that the guard catches gets a traceback when it is raised.
    pub traced: bool,
}

/// Execution context provided to instruction execution, encapsulating VM registers, stack frame, constant pool, upvalues, and fuel.
pub struct Context<'s, 'gc> {
    pub mc: &'s Mutation<'gc>,
    /// The currently executing coroutine [`Task`], accessed by dynamic-wind and continuation intrinsics.
    pub task: Gc<'gc, Task>,
    pub frame: Frame<'s, 'gc>,
    /// The active module's constant pool table, indexed by `LoadConst` and struct instructions.
    pub constants: Constants<'gc>,
    /// The running code. A hinted table instruction reads its hint from it. See [`objects::Hints`].
    pub code: Gc<'gc, objects::Bytecode>,
    /// Captured upvalues belonging to the currently executing closure.
    pub upvalues: Slots<'gc>,
    /// The variables of the module that `code` belongs to. `None` if the code belongs to no module.
    pub variables: Option<Slots<'gc>>,
    pub acc: Value<'gc>,
    /// The list of values the last call returned, when `acc` is [`Value::VALUES`].
    pub values: Value<'gc>,
    pub fuel: Fuel,
}

impl<'gc> Context<'_, 'gc> {
    /// Returns the hint slots of the running code and the index of the first slot of hint `hint`. Returns `None` if the code has no such hint.
    #[inline(always)]
    pub(crate) fn hint(&self, hint: u16) -> Option<(Slots<'gc>, usize)> {
        let hints = self.code.hints(self.mc)?.items(self.mc);
        let slot = HINT_SLOTS * usize::from(hint);
        if slot + HINT_SLOTS <= hints.len() {
            Some((hints, slot))
        } else {
            None
        }
    }

    /// Reads the key of hint `hint` in the table in register `table`, at the first place that the hint remembers. That place has the key whenever the instruction reads tables of one shape, or one table, again and again.
    ///
    /// Returns `None` if the place does not have the key. It also returns `None` if the register holds no table, or if the code has no such hint. The instruction then leaves the loop, and `Run::table_ref` searches the table or reports the fault.
    #[inline(always)]
    fn read_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let table = Table::of(self.frame.get(table))?;
        table.get_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(hints.get(slot + 1)), hints.get(slot))
    }

    /// Tells whether the table in register `table` has the key of hint `hint`, from the first place that the hint remembers. Returns `#t` if
    /// the table has the key at that place. Returns `#f` if the place says that tables of its shape lack the key, and the table has that
    /// shape. See [`absent`]. Returns `None` if the place does not tell. The instruction then leaves the loop.
    #[inline(always)]
    fn has_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let table = Table::of(self.frame.get(table))?;
        let (shape, position) = (hints.get(slot), hints.get(slot + 1));
        if position == absent() {
            return if table.is_shaped(self.mc, shape) {
                Some(Value::FALSE)
            } else {
                None
            };
        }
        table.get_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(position), shape).map(|_| Value::TRUE)
    }

    /// Reads the field of hint `hint` of the table or struct in register `object`, at the first place that the hint remembers. A struct's
    /// place is its type and the index of the field. Returns `None` if the place does not have the field, as [`Context::read_hinted`] does.
    #[inline(always)]
    fn read_dot(&self, object: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let value = self.frame.get(object);
        if let Some(table) = Table::of(value) {
            return table.get_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(hints.get(slot + 1)), hints.get(slot));
        }
        let instance = value.downcast::<objects::Struct>(self.mc)?;
        let fields = instance.items(self.mc);
        let position = remembered(hints.get(slot + 1));
        if Value::object(self.mc, instance.kind(self.mc)?) != hints.get(slot) || position >= fields.len() {
            return None;
        }
        Some(fields.get(position))
    }

    /// Sets the field of hint `hint` of the table or struct in register `object` to the value in register `value`, at the first place that the
    /// hint remembers. Returns whether the field was set, as [`Context::write_hinted`] does.
    #[inline(always)]
    fn write_dot(&self, object: u8, value: u8, hint: u16) -> bool {
        let Some((hints, slot)) = self.hint(hint) else { return false };
        let target = self.frame.get(object);
        if let Some(table) = Table::of(target) {
            return table.set_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(hints.get(slot + 1)), hints.get(slot), self.frame.get(value));
        }
        let Some(instance) = target.downcast::<objects::Struct>(self.mc) else { return false };
        let Some(kind) = instance.kind(self.mc) else { return false };
        let fields = instance.items(self.mc);
        let position = remembered(hints.get(slot + 1));
        if Value::object(self.mc, kind) != hints.get(slot) || position >= fields.len() {
            return false;
        }
        fields.set(self.mc, position, self.frame.get(value));
        true
    }

    /// Sets the value of the key of hint `hint` in the table in register `table`, at the first place that the hint remembers. Returns whether the value was set. If it was not, the instruction leaves the loop, as for [`Context::read_hinted`].
    #[inline(always)]
    fn write_hinted(&self, table: u8, value: u8, hint: u16) -> bool {
        let Some((hints, slot)) = self.hint(hint) else { return false };
        let Some(table) = Table::of(self.frame.get(table)) else { return false };
        table.set_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(hints.get(slot + 1)), hints.get(slot), self.frame.get(value))
    }

    /// Loads the values in the accumulator into register `dst` as a list. Kept out of line, like [`Context::set_values`], so that the instruction loop stays small.
    #[inline(never)]
    fn load_values(&mut self, dst: u8) -> Result<(), Fault> {
        let mc = self.mc;
        let list = if self.acc == Value::VALUES {
            std::mem::replace(&mut self.values, Value::NULL)
        } else {
            Pairs::new(mc).cons(self.acc, Value::NULL)?.value(mc)
        };
        self.frame.set(dst, list);
        if mc.step_due() {
            self.fuel.pause();
        }
        Ok(())
    }

    /// Stores the values of `count` registers starting at `first`, followed by the elements of the proper list `rest`, in the accumulator. Exactly one value is stored as that value. Any other number of values is stored as the marker and a list.
    #[inline(never)]
    fn set_values(&mut self, first: u8, count: u8, rest: Value<'gc>) -> Result<(), Fault> {
        let (mc, frame) = (self.mc, self.frame);
        if count == 1 && rest == Value::NULL {
            self.acc = frame.get(first);
            return Ok(());
        }
        let pairs = Pairs::new(mc);
        let mut list = rest;
        for i in (0..count).rev() {
            list = pairs.cons(frame.get(first + i), list)?.value(mc);
        }
        match Pair::of(list) {
            Some(cell) if cell.tail(mc) == Value::NULL => self.acc = cell.head(mc),
            _ => (self.acc, self.values) = (Value::VALUES, list),
        }
        if mc.step_due() {
            self.fuel.pause();
        }
        Ok(())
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
    pub fn left(self) -> u64 {
        self.run.saturating_add(self.rest)
    }

    /// Forces the virtual machine to pause at the next call or branch by moving all active `run` fuel into `rest`.
    pub fn pause(&mut self) {
        (self.run, self.rest) = (0, self.left());
    }

    /// Returns the bytes of text that the remaining fuel pays for. One unit pays for 1,024 bytes, as for copying text.
    pub fn bytes_left(self) -> u64 {
        self.left().saturating_mul(crate::equal::PER_FUEL)
    }

    /// Deducts the fuel for writing `bytes` bytes of text.
    pub fn spend_bytes(&mut self, bytes: usize) -> Result<(), Fault> {
        self.spend(bytes as u64 / crate::equal::PER_FUEL)
    }

    /// Deducts `units` of fuel, consuming from `run` first and then `rest`. Returns [`Fault::OutOfFuel`] if the total remaining fuel is insufficient.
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
    /// Transfers control to a procedure call starting at register `base` with `args` arguments.
    Call { base: u8, args: u8 },
    TailCall { base: u8, args: u8 },
    /// Calls the procedure in register `base` with the values in the accumulator, as a tail call if `tail` is set.
    CallReceived { base: u8, tail: bool },
    /// Dispatches a control operation `request` with `args` argument registers starting at `base`, unpacking trailing list elements if `spread` is true.
    CallRequest { base: u8, args: u8, request: Request, spread: bool },
    TailCallRequest { base: u8, args: u8, request: Request, spread: bool },
    /// Invokes host function index `host` from the active module with `args` registers starting at `base`.
    Host { base: u8, args: u8, host: u32, tail: bool },
    /// Returns from the current frame to the caller, passing the accumulator value.
    Return,
    /// Finishes a hinted table read whose first remembered place did not have the key. `default` is the register of the value for a missing key, or `None` if that value is `#f`. See [`Op::TableRefHinted`].
    TableRef { dst: u8, table: u8, default: Option<u8>, hint: u16 },
    /// Finishes a hinted table write whose first remembered place did not have the key. See [`Op::TableSetHinted`].
    TableSet { dst: u8, table: u8, value: u8, hint: u16 },
    /// Finishes a hinted test for a key whose first remembered place did not have the key. See [`Op::TableHasHinted`].
    TableHas { dst: u8, table: u8, hint: u16 },
    /// Finishes a dot read whose first remembered place did not have the field. See [`Op::DotRefHinted`].
    DotRef { dst: u8, object: u8, hint: u16, owner: u16 },
    /// Finishes a dot write whose first remembered place did not have the field. See [`Op::DotSetHinted`].
    DotSet { dst: u8, object: u8, value: u8, hint: u16, owner: u16 },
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
    /// A place that takes exactly one value was given none or several, as in `(+ 1 (values 2 3))`.
    ValueCount,
    /// A continuation was called that can no longer be used. A continuation from `call/1cc` can be used once: by calling it, or by
    /// returning from the procedure that `call/1cc` called. A continuation from `call/ec` can be used only until `call/ec` returns.
    ContinuationUsed,
    /// `p.x` named a field that the struct `p` does not have, or that is private to another module.
    NoField,
    Num(NumError),
    Str(StrError),
}

impl Fault {
    /// String names corresponding to fault kind codes, matching Scheme's `error-object-kind`.
    pub const KINDS: [&str; 23] = [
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
    ];

    /// A short description of each fault kind, indexed as [`Fault::KINDS`] is. An error report shows it after the name of the failed operation, as in `car: wrong type of argument: 5`.
    pub const MESSAGES: [&str; 23] = [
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
    ];

    /// Returns the short description of this fault from [`Fault::MESSAGES`].
    pub fn message(self) -> &'static str {
        Self::MESSAGES[self.kind()]
    }

    /// Returns the integer index corresponding to this fault in [`Fault::KINDS`].
    pub fn kind(self) -> usize {
        match self {
            Fault::Malformed => 0,
            Fault::OutOfMemory => 1,
            Fault::WrongType => 2,
            Fault::OutOfRange | Fault::Str(StrError::OutOfRange) => 3,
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
        }
    }

    /// Returns `true` if this fault is fatal. A fatal fault ends the run immediately and is not raised as a condition in the program. The fatal faults are corrupt bytecode, an exhausted heap, an already-finished task, and fuel exhaustion.
    pub fn is_fatal(self) -> bool {
        matches!(self, Fault::Malformed | Fault::OutOfMemory | Fault::Finished | Fault::OutOfFuel)
    }
}

impl From<OutOfMemory> for Fault {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<VectorError> for Fault {
    fn from(error: VectorError) -> Self {
        match error {
            VectorError::Immutable => Self::Immutable,
            // The host of an external vector rejected the value. The program sees a value of the wrong type.
            VectorError::Refused => Self::WrongType,
            VectorError::OutOfRange => Self::OutOfRange,
            VectorError::Arena(error) => error.into(),
        }
    }
}

impl From<TableError> for Fault {
    fn from(error: TableError) -> Self {
        match error {
            TableError::Immutable => Self::Immutable,
            // The host of an external table rejected the key or the value. The program sees a value of the wrong type.
            TableError::Refused => Self::WrongType,
            TableError::Arena(error) => error.into(),
        }
    }
}

impl From<Error> for Fault {
    fn from(error: Error) -> Self {
        match error {
            Error::OutOfMemory => Self::OutOfMemory,
            Error::Num(error) => Self::Num(error),
            Error::Str(error) => Self::Str(error),
        }
    }
}

impl Op {
    /// Executes the instruction against context `cx`, returning a [`Control`] directive indicating the next action for the dispatch loop.
    #[inline(always)]
    pub fn step<'gc>(self, cx: &mut Context<'_, 'gc>, pc: &mut usize) -> Result<Control, Fault> {
        let (mc, frame) = (cx.mc, cx.frame);
        match self {
            Op::Move { dst, src } => frame.set(dst, frame.get(src)),
            Op::Move2 { dst1, src1, dst2, src2 } => {
                let (v1, v2) = (frame.get(src1), frame.get(src2));
                frame.set(dst1, v1);
                frame.set(dst2, v2);
            }
            Op::LoadConst { dst, index } => frame.set(dst, cx.constants.get(mc, index).ok_or(Fault::Malformed)?),
            Op::Jump { offset } => {
                if jump(pc, offset, &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::JumpIfFalse { test, offset } => {
                if frame.get(test).is_false() && jump(pc, offset, &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::Switch { index, low, count } => {
                let count = usize::try_from(count).map_err(|_| Fault::Malformed)?;
                let picked = frame.get(index).as_fixnum().and_then(|picked| picked.checked_sub(i64::from(low))).and_then(|picked| usize::try_from(picked).ok());
                if switch(cx, pc, picked.filter(|&picked| picked < count).unwrap_or(count))? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchVariant { value, count, kind } => {
                let kind = cx.constants.get(mc, kind).ok_or(Fault::Malformed)?;
                let picked = structs::variant_index(mc, frame.get(value), kind)?.as_fixnum().and_then(|picked| usize::try_from(picked).ok());
                let count = usize::from(count);
                if switch(cx, pc, picked.filter(|&picked| picked < count).unwrap_or(count))? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchKeys { value, count, equal, keys } => {
                let mut value = frame.get(value);
                if equal {
                    value = interned(mc, value)?;
                }
                let mut picked = usize::from(count);
                for position in 0..count {
                    let key = cx.constants.get(mc, keys.saturating_add(u32::from(position))).ok_or(Fault::Malformed)?;
                    if key == value {
                        picked = usize::from(position);
                        break;
                    }
                }
                if switch(cx, pc, picked)? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchTable { value, equal, table } => {
                let table = Table::of(cx.constants.get(mc, table).ok_or(Fault::Malformed)?).ok_or(Fault::Malformed)?;
                let value = frame.get(value);
                let mut entry = 0;
                if (equal || !is_loose_string(mc, value))
                    && let Some(found) = table.get(mc, value)?
                {
                    entry = found.as_fixnum().and_then(|found| usize::try_from(found).ok()).ok_or(Fault::Malformed)?;
                }
                if switch(cx, pc, entry)? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchIntrinsic1 { a: operand, intrinsic, branch_if, offset } => {
                let val = match intrinsic.small1(mc, frame.get(operand)) {
                    Some(val) => val,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != 1) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec1(cx, operand)?
                    }
                };
                if val.is_true() == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchIntrinsic2 { a: left, b: right, intrinsic, branch_if, offset } => {
                // A test of two simple operands is done here. Everything else goes to the intrinsic.
                let holds = match intrinsic.small_test(frame.get(left), frame.get(right)) {
                    Some(holds) => holds,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != 2) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec2(cx, left, right)?.is_true()
                    }
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchCmp { a: left, b: right, compare, branch_if, offset } => {
                let holds = if let (Some(first), Some(second)) = (frame.get(left).as_fixnum(), frame.get(right).as_fixnum()) {
                    compare.holds(first, second)
                } else {
                    compare.intrinsic().exec2(cx, left, right)?.is_true()
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::LoopNext { a: counter, b: limit, step, compare, branch_if, offset } => {
                let next = counted(cx, counter, step)?;
                let holds = if let (Some(first), Some(second)) = (next.as_fixnum(), frame.get(limit).as_fixnum()) {
                    compare.holds(first, second)
                } else {
                    compare.intrinsic().exec2(cx, counter, limit)?.is_true()
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::LoopNextImm { a: counter, step, limit, compare, branch_if, offset } => {
                let next = counted(cx, counter, step)?;
                let holds = match next.as_fixnum() {
                    Some(number) => compare.holds(number, i64::from(limit)),
                    None => {
                        let limit = Value::fixnum(i64::from(limit)).ok_or(Fault::Malformed)?;
                        compare.intrinsic().run(mc, &[next, limit], &mut cx.fuel)?.is_true()
                    }
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchCmpImm { a: operand, imm, compare, branch_if, offset } => {
                let value = frame.get(operand);
                let holds = match value.as_fixnum() {
                    Some(number) => compare.holds(number, i64::from(imm)),
                    None => {
                        let constant = Value::fixnum(i64::from(imm)).ok_or(Fault::Malformed)?;
                        compare.intrinsic().run(mc, &[value, constant], &mut cx.fuel)?.is_true()
                    }
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::Call { base, args } => return Ok(Control::Call { base, args }),
            Op::TailCall { base, args } => return Ok(Control::TailCall { base, args }),
            Op::CallReceived { base } => return Ok(Control::CallReceived { base, tail: false }),
            Op::TailCallReceived { base } => return Ok(Control::CallReceived { base, tail: true }),
            Op::Return { src } => {
                cx.acc = frame.get(src);
                return Ok(Control::Return);
            }
            Op::LoadAcc { dst } => {
                if cx.acc == Value::VALUES {
                    return Err(Fault::ValueCount);
                }
                frame.set(dst, cx.acc);
            }
            Op::LoadValues { dst } => cx.load_values(dst)?,
            Op::LoadWinders { dst } => frame.set(dst, cx.task.winders(mc)),
            Op::ReturnReceived => return Ok(Control::Return),
            Op::ReturnValues { src, count } => {
                if usize::from(src) + usize::from(count) > WINDOW {
                    return Err(Fault::Malformed);
                }
                cx.set_values(src, count, Value::NULL)?;
                return Ok(Control::Return);
            }
            Op::ReturnSpread { base, args } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                let rest = frame.get(base + args - 1);
                if !Pairs::new(mc).is_list(rest) {
                    return Err(Fault::WrongType);
                }
                cx.set_values(base, args - 1, rest)?;
                return Ok(Control::Return);
            }
            Op::LoadUpvalue { dst, index } => {
                let index = index as usize;
                if index >= cx.upvalues.len() {
                    return Err(Fault::Malformed);
                }
                frame.set(dst, cx.upvalues.get(index));
            }
            Op::NewClosure { dst, count, code } => {
                if usize::from(dst) + usize::from(count) > WINDOW {
                    return Err(Fault::Malformed);
                }
                for i in 0..count {
                    let index = code.checked_add(u32::from(i)).ok_or(Fault::Malformed)?;
                    let code = cx.constants.get(mc, index).and_then(|constant| constant.downcast::<objects::Bytecode>(mc)).ok_or(Fault::Malformed)?;
                    let captures = code.captures(mc).map_or(0, |slice| slice.len());
                    frame.set(dst + i, Value::object(mc, objects::Closure::new(mc, Some(code), captures, Value::VOID)?));
                }
                if mc.step_due() {
                    cx.fuel.pause();
                }
                for i in 0..count {
                    let closure = frame.get(dst + i).downcast::<objects::Closure>(mc).ok_or(Fault::Malformed)?;
                    let (code, upvalues) = (closure.code(mc).ok_or(Fault::Malformed)?, closure.items(mc));
                    for (j, capture) in code.captures(mc).map_or(&[][..], |slice| slice).iter().enumerate() {
                        let value = match *capture {
                            Capture::Register(register) => frame.get(register),
                            Capture::Upvalue(upvalue) => {
                                let upvalue = upvalue as usize;
                                if upvalue >= cx.upvalues.len() {
                                    return Err(Fault::Malformed);
                                }
                                cx.upvalues.get(upvalue)
                            }
                            Capture::Spill { spill, slot } => spilled(mc, frame, spill, slot)?.get(slot as usize),
                        };
                        upvalues.set(mc, j, value);
                    }
                }
            }
            Op::CallIntrinsic { base, args, intrinsic } | Op::TailCallIntrinsic { base, args, intrinsic } => {
                if usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                // Arithmetic and comparison of two small integers is done here, as in `Op::CallIntrinsic2`. A procedure whose body is `(+ a b)` ends with this instruction.
                let small = if args == 2 {
                    intrinsic.small(frame.get(base), frame.get(base + 1))
                } else {
                    None
                };
                cx.acc = match small {
                    Some(value) => value,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != args) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec(cx, base, args)?
                    }
                };
                if matches!(self, Op::TailCallIntrinsic { .. }) {
                    return Ok(Control::Return);
                }
            }
            Op::CallIntrinsic1 { dst, a: operand, intrinsic } => {
                // `car`, `cdr` and a few tests are done here. Everything else goes to the intrinsic.
                let val = match intrinsic.small1(mc, frame.get(operand)) {
                    Some(val) => val,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != 1) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec1(cx, operand)?
                    }
                };
                frame.set(dst, val);
            }
            Op::CallIntrinsic2 { dst, a: left, b: right, intrinsic } => {
                // Arithmetic of two small integers and tests of two simple operands are done here. Everything else goes to the intrinsic.
                let val = match intrinsic.small(frame.get(left), frame.get(right)) {
                    Some(val) => val,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != 2) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec2(cx, left, right)?
                    }
                };
                frame.set(dst, val);
            }
            Op::Add { dst, a: left, b: right } => {
                let sum = match frame.get(left).fixnum_add(frame.get(right)) {
                    Some(sum) => sum,
                    None => Intrinsic::Add.exec2(cx, left, right)?,
                };
                frame.set(dst, sum);
            }
            Op::Sub { dst, a: left, b: right } => {
                let difference = match frame.get(left).fixnum_sub(frame.get(right)) {
                    Some(difference) => difference,
                    None => Intrinsic::Sub.exec2(cx, left, right)?,
                };
                frame.set(dst, difference);
            }
            Op::Mul { dst, a: left, b: right } => {
                let product = match frame.get(left).fixnum_mul(frame.get(right)) {
                    Some(product) => product,
                    None => Intrinsic::Mul.exec2(cx, left, right)?,
                };
                frame.set(dst, product);
            }
            Op::Car { dst, a: operand } => {
                let head = match Pair::of(frame.get(operand)) {
                    Some(pair) => pair.head(mc),
                    None => Intrinsic::Car.exec1(cx, operand)?,
                };
                frame.set(dst, head);
            }
            Op::Cdr { dst, a: operand } => {
                let tail = match Pair::of(frame.get(operand)) {
                    Some(pair) => pair.tail(mc),
                    None => Intrinsic::Cdr.exec1(cx, operand)?,
                };
                frame.set(dst, tail);
            }
            Op::VectorRef { dst, a: vector, b: position } => {
                let found = match (AnyVector::of(frame.get(vector)), frame.get(position).as_fixnum()) {
                    (Some(items), Some(at)) => usize::try_from(at).ok().and_then(|at| items.get(mc, at)),
                    _ => None,
                };
                let element = match found {
                    Some(element) => element,
                    None => Intrinsic::VectorRef.exec2(cx, vector, position)?,
                };
                frame.set(dst, element);
            }
            Op::AddImm { dst, a: operand, imm } => {
                let (left, right) = (frame.get(operand), Value::fixnum(i64::from(imm)).ok_or(Fault::Malformed)?);
                let sum = match left.fixnum_add(right) {
                    Some(sum) => sum,
                    None => Intrinsic::Add.run(mc, &[left, right], &mut cx.fuel)?,
                };
                frame.set(dst, sum);
            }
            Op::StructField { dst, a: instance, k: index } => frame.set(dst, structs::field(mc, frame.get(instance), usize::from(index))?),
            Op::StructRef { dst, a: instance, k: index, kind } => {
                let kind = cx.constants.get(mc, kind).ok_or(Fault::Malformed)?;
                frame.set(dst, structs::field_of(mc, frame.get(instance), kind, usize::from(index))?);
            }
            Op::CallIntrinsic3 { dst, a: first, b: second, c: third, intrinsic } => {
                if intrinsic.arity().is_some_and(|arity| arity != 3) {
                    return Err(Fault::Malformed);
                }
                let val = intrinsic.exec3(cx, first, second, third)?;
                frame.set(dst, val);
            }
            // A hinted table instruction is finished here if the first place of its hint has the key. Otherwise it leaves the loop.
            Op::TableRefHinted { dst, table, hint } => match cx.read_hinted(table, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::TableRef { dst, table, default: None, hint }),
            },
            Op::TableRefOrHinted { dst, table, default, hint } => match cx.read_hinted(table, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::TableRef { dst, table, default: Some(default), hint }),
            },
            Op::TableHasHinted { dst, table, hint } => match cx.has_hinted(table, hint) {
                Some(has) => frame.set(dst, has),
                None => return Ok(Control::TableHas { dst, table, hint }),
            },
            Op::TableSetHinted { dst, table, value, hint } => {
                if !cx.write_hinted(table, value, hint) {
                    return Ok(Control::TableSet { dst, table, value, hint });
                }
                frame.set(dst, Value::VOID);
            }
            Op::DotRefHinted { dst, object, hint, owner } => match cx.read_dot(object, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::DotRef { dst, object, hint, owner }),
            },
            Op::DotSetHinted { dst, object, value, hint, owner } => {
                if !cx.write_dot(object, value, hint) {
                    return Ok(Control::DotSet { dst, object, value, hint, owner });
                }
                frame.set(dst, Value::VOID);
            }
            Op::CallRequest { base, args, request } | Op::TailCallRequest { base, args, request } => {
                if usize::from(base) + usize::from(args) > WINDOW || !request.takes(usize::from(args)) {
                    return Err(Fault::Malformed);
                }
                return Ok(match self {
                    Op::CallRequest { .. } => Control::CallRequest { base, args, request, spread: false },
                    _ => Control::TailCallRequest { base, args, request, spread: false },
                });
            }
            Op::CallHost { base, args, host } | Op::TailCallHost { base, args, host } => {
                if usize::from(base) + usize::from(args.max(1)) > WINDOW {
                    return Err(Fault::Malformed);
                }
                return Ok(Control::Host { base, args, host, tail: matches!(self, Op::TailCallHost { .. }) });
            }
            Op::ApplyIntrinsic { base, args, intrinsic } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                let mut values: Vec<_> = (0..args - 1).map(|i| frame.get(base + i)).collect();
                values.extend(list(mc, frame.get(base + args - 1))?);
                cx.acc = intrinsic.run_in(mc, Some(cx.task), &values, &mut cx.fuel)?;
            }
            Op::ApplyRequest { base, args, request } | Op::TailApplyRequest { base, args, request } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                return Ok(match self {
                    Op::ApplyRequest { .. } => Control::CallRequest { base, args, request, spread: true },
                    _ => Control::TailCallRequest { base, args, request, spread: true },
                });
            }
            Op::NewSpill { dst, count } => {
                frame.set(dst, Value::object(mc, objects::Spill::new(mc, count as usize, Value::VOID)?));
                if mc.step_due() {
                    cx.fuel.pause();
                }
            }
            Op::LoadSpill { dst, spill, slot } => frame.set(dst, spilled(mc, frame, spill, slot)?.get(slot as usize)),
            Op::StoreSpill { src, spill, slot } => spilled(mc, frame, spill, slot)?.set(mc, slot as usize, frame.get(src)),
            Op::LoadSlot { dst, slot } => frame.set(dst, variables(cx.variables, slot)?.get(slot as usize)),
            Op::LoadSlotChecked { dst, slot } => {
                let value = variables(cx.variables, slot)?.get(slot as usize);
                if value == Value::UNDEFINED {
                    return Err(Fault::Unbound);
                }
                frame.set(dst, value);
            }
            Op::StoreSlot { src, slot } => variables(cx.variables, slot)?.set(mc, slot as usize, frame.get(src)),
            Op::StoreSlotChecked { src, slot } => {
                let variables = variables(cx.variables, slot)?;
                if variables.get(slot as usize) == Value::UNDEFINED {
                    return Err(Fault::Unbound);
                }
                variables.set(mc, slot as usize, frame.get(src));
            }
        }
        Ok(Control::Next)
    }
}

/// Moves the program counter `pc` by `offset` and deducts a unit of fuel. Returns `true` if no run fuel is left, so the run must pause.
///
/// The counter moves before the pause. So a branch condition, which can step the collector, is not evaluated again when the run resumes.
#[inline(always)]
fn jump(pc: &mut usize, offset: i32, fuel: &mut Fuel) -> Result<bool, Fault> {
    *pc = pc.checked_add_signed(offset as isize).ok_or(Fault::Malformed)?;
    if fuel.run == 0 {
        fuel.rest = fuel.rest.saturating_sub(1);
        return Ok(true);
    }
    fuel.run -= 1;
    Ok(false)
}

/// Adds `step` to register `counter`, and returns the sum, which is also left in the register.
#[inline(always)]
fn counted<'gc>(cx: &mut Context<'_, 'gc>, counter: u8, step: i8) -> Result<Value<'gc>, Fault> {
    let (value, step) = (cx.frame.get(counter), Value::fixnum(i64::from(step)).ok_or(Fault::Malformed)?);
    let sum = match value.fixnum_add(step) {
        Some(sum) => sum,
        None => Intrinsic::Add.run(cx.mc, &[value, step], &mut cx.fuel)?,
    };
    cx.frame.set(counter, sum);
    Ok(sum)
}

/// Goes where entry `picked` of the table after a switch jumps to. `pc` is the position of the first entry. Returns `true` if the run
/// must pause, as [`jump`] does.
#[inline(always)]
fn switch(cx: &mut Context<'_, '_>, pc: &mut usize, picked: usize) -> Result<bool, Fault> {
    let entry = pc.checked_add(picked).ok_or(Fault::Malformed)?;
    let Some(&Op::Jump { offset }) = cx.code.ops(cx.mc).and_then(|ops| ops.get(entry)) else { return Err(Fault::Malformed) };
    *pc = entry + 1;
    jump(pc, offset, &mut cx.fuel)
}

/// Returns whether `value` is a string that is not interned. See [`Op::SwitchTable`].
fn is_loose_string<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
    let strings = Strings::new(mc);
    strings.string(value).is_some_and(|string| !strings.is_interned(string))
}

/// Returns the interned string with the characters of `value`, if `value` is a string that is not interned. Returns `value` otherwise,
/// and also when no string with those characters is interned. See [`Op::SwitchKeys`].
fn interned<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let strings = Strings::new(mc);
    let Some(string) = strings.string(value) else { return Ok(value) };
    if strings.is_interned(string) {
        return Ok(value);
    }
    match strings.interned(string)? {
        Some(found) => Ok(found.value()),
        None => Ok(value),
    }
}

/// Retrieves the spill buffer slots from register `spill`, verifying that `slot` is within bounds.
#[inline]
fn spilled<'gc>(mc: &Mutation<'gc>, frame: Frame<'_, 'gc>, spill: u8, slot: u32) -> Result<Slots<'gc>, Fault> {
    let slots = frame.get(spill).downcast::<objects::Spill>(mc).ok_or(Fault::Malformed)?.items(mc);
    if slot as usize >= slots.len() {
        return Err(Fault::Malformed);
    }
    Ok(slots)
}

/// Returns the module variables `variables` of the running code, verifying that `slot` is within bounds.
#[inline(always)]
fn variables(variables: Option<Slots<'_>>, slot: u32) -> Result<Slots<'_>, Fault> {
    variables.filter(|slots| (slot as usize) < slots.len()).ok_or(Fault::Malformed)
}

/// Unpacks the elements of a proper Scheme list into a `Vec<Value>`, returning [`Fault::WrongType`] if the list is improper or non-nil terminated.
fn list<'gc>(mc: &Mutation<'gc>, mut list: Value<'gc>) -> Result<Vec<Value<'gc>>, Fault> {
    let mut items = Vec::new();
    while let Some(pair) = Pair::of(list) {
        items.push(pair.head(mc));
        list = pair.tail(mc);
    }
    if list != Value::NULL {
        return Err(Fault::WrongType);
    }
    Ok(items)
}

/// Returns what the position slot of a place holds when the place remembers that its shape does not have the key. Only a `table-has?`
/// remembers that. Read as a position, it is one that no table has. See [`remembered`].
#[inline(always)]
pub(crate) fn absent<'gc>() -> Value<'gc> {
    Value::TRUE
}

/// Returns the position that a hint slot holds. A slot that is not used yet holds no fixnum. It reads as a position that no table has, so an unused place never has the key.
#[inline(always)]
pub(crate) fn remembered(slot: Value<'_>) -> usize {
    slot.as_fixnum().map_or(usize::MAX, |position| position as usize)
}
