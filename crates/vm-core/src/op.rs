//! Defines the virtual machine instruction set. Register operands are `u8` indices within the active frame window; jump offsets are relative to the instruction immediately following the jump.

use ragwort_types::{Error, Wire, named};
use ragwort_types::gc::{Frame, Gc, Mutation, OutOfMemory, Slots, Value};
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
        BranchCore1 { a: u8, intrinsic: CoreIntrinsic, branch_if: bool, offset: i16 } = "branch-core1",
        /// Executes binary `intrinsic` on operands `(a, b)`, branching by `offset` if the boolean truthiness of the result matches `branch_if`.
        BranchCore2 { a: u8, b: u8, intrinsic: CoreIntrinsic, branch_if: bool, offset: i16 } = "branch-core2",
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
        /// Invokes host function index `host` from the enclosing module's host table on `args` argument registers starting at `base`. Arguments are laid out like a procedure call, allowing a returned [`crate::Reply::Call`] to invoke a procedure in place.
        /// Runs value operation `operation` of intrinsic group `group` on `args` argument registers starting at `base`, and writes the
        /// result into the accumulator. See [`crate::intrinsics`](mod@crate::intrinsics).
        Intrinsic { base: u8, args: u8, group: u8, operation: u16 } = "intrinsic",
        /// Runs a value operation as [`Op::Intrinsic`] does, then returns its result to the caller.
        TailIntrinsic { base: u8, args: u8, group: u8, operation: u16 } = "tail-intrinsic",
        /// Runs value operation `operation` of intrinsic group `group` on register `a`, and writes the result into `dst`.
        Intrinsic1 { dst: u8, a: u8, group: u8, operation: u16 } = "intrinsic1",
        /// Runs value operation `operation` of intrinsic group `group` on registers `a` and `b`, and writes the result into `dst`.
        Intrinsic2 { dst: u8, a: u8, b: u8, group: u8, operation: u16 } = "intrinsic2",
        /// Runs reply operation `operation` of intrinsic group `group` on `args` argument registers starting at `base`. The arguments are
        /// laid out like a procedure call, so a [`crate::Reply::Call`] calls its procedure in place. A value goes to the accumulator.
        CallIntrinsic { base: u8, args: u8, group: u8, operation: u16 } = "call-intrinsic",
        /// Runs a reply operation as [`Op::CallIntrinsic`] does, in tail position.
        TailCallIntrinsic { base: u8, args: u8, group: u8, operation: u16 } = "tail-call-intrinsic",
        /// Runs value operation `operation` of intrinsic group `group` with its arguments spread as in `apply`, and writes the result
        /// into the accumulator. The registers before the last of the `args` registers at `base` are passed as they are. The last
        /// holds a list of the remaining arguments.
        ApplyIntrinsic { base: u8, args: u8, group: u8, operation: u16 } = "apply-intrinsic",
    }
}

const _: () = assert!(size_of::<Op>() == 8);

impl Op {
    /// Returns the instruction that runs `intrinsic` on register `a` into `dst`: its own instruction if it has one.
    pub fn intrinsic1(dst: u8, a: u8, intrinsic: CoreIntrinsic) -> Op {
        match intrinsic {
            CoreIntrinsic::Car => Op::Car { dst, a },
            CoreIntrinsic::Cdr => Op::Cdr { dst, a },
            _ => Op::CallCore1 { dst, a, intrinsic },
        }
    }

    /// Returns the instruction that runs `intrinsic` on registers `a` and `b` into `dst`: its own instruction if it has one.
    pub fn intrinsic2(dst: u8, a: u8, b: u8, intrinsic: CoreIntrinsic) -> Op {
        match intrinsic {
            CoreIntrinsic::Add => Op::Add { dst, a, b },
            CoreIntrinsic::Sub => Op::Sub { dst, a, b },
            CoreIntrinsic::Mul => Op::Mul { dst, a, b },
            CoreIntrinsic::VectorRef => Op::VectorRef { dst, a, b },
            _ => Op::CallCore2 { dst, a, b, intrinsic },
        }
    }

    /// Returns the intrinsic that an instruction of its own runs when its operands are not simple, such as `+` for [`Op::Add`].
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

    /// Returns the intrinsic whose test this is.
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
}

/// One clause of a procedure that a `case-lambda` made: the encoded arity of the clause (see [`Shape`]), and the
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
    #[inline]
    pub fn link(&self) -> u8 {
        self.link
    }

    /// Returns the clauses, in the order they are tried.
    #[inline]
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
    /// The functions of the machine's intrinsic groups, by group number.
    pub intrinsics: &'s [crate::intrinsics::Entry],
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

    /// Returns the bytes of text that the remaining fuel pays for. One unit pays for 1,024 bytes, as for copying text.
    #[inline]
    pub fn bytes_left(self) -> u64 {
        self.left().saturating_mul(crate::equal::PER_FUEL)
    }

    /// Deducts the fuel for writing `bytes` bytes of text.
    #[inline]
    pub fn spend_bytes(&mut self, bytes: usize) -> Result<(), Fault> {
        self.spend(bytes as u64 / crate::equal::PER_FUEL)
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
    /// Transfers control to a procedure call starting at register `base` with `args` arguments.
    Call { base: u8, args: u8 },
    TailCall { base: u8, args: u8 },
    /// Calls the procedure in register `base` with the values in the accumulator, as a tail call if `tail` is set.
    CallReceived { base: u8, tail: bool },
    /// Dispatches a control operation `request` with `args` argument registers starting at `base`, unpacking trailing list elements if `spread` is true.
    CallRequest { base: u8, args: u8, request: Request, spread: bool },
    TailCallRequest { base: u8, args: u8, request: Request, spread: bool },
    /// Invokes host function index `host` from the active module with `args` registers starting at `base`.
    /// Runs reply operation `operation` of intrinsic group `group` with `args` registers starting at `base`.
    Intrinsic { base: u8, args: u8, group: u8, operation: u16, tail: bool },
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
    #[inline]
    pub fn is_fatal(self) -> bool {
        matches!(self, Fault::Malformed | Fault::OutOfMemory | Fault::Finished | Fault::OutOfFuel)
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
            // The host of an external vector rejected the value. The program sees a value of the wrong type.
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
            // The host of an external table rejected the key or the value. The program sees a value of the wrong type.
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
            Error::Num(error) => Self::Num(error),
            Error::Str(error) => Self::Str(error),
        }
    }
}
