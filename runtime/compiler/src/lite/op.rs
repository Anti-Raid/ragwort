//! The operations of the lite tier. A function runs in a frame of registers. An operation takes 32 bits.
//!
//! # Registers
//!
//! An operation names a register with 8 bits. The number counts from the first register of the **window**, which is the first one of the
//! frame when a function starts. [`Op::Shift`] moves the window. An operation that another function can run in, such as a call, leaves
//! it at the first register of the frame again, and so does a jump to the handler of a guard. A field of 16 bits that names a register
//! counts from the first one of the frame, wherever the window is.
//!
//! # Calls
//!
//! A call has room for the header of a continuation record in the registers from `base` up. The procedure comes after it, and then the
//! arguments, [`HEAD`] registers above `base`. They are the first registers of the called function's frame, so nothing is copied. The results
//! start at `base`.
//!
//! # Open values
//!
//! Some operations leave a number of values that is known only when they run: a call with [`WANT_ALL`], and [`Op::Spread`]. These
//! **open values** end at a slot that the loop remembers. The next operation takes them. Its name ends in `Top`, or it is
//! [`Op::List`] or [`Op::Expect`]. Only a [`Op::Shift`] can come between. [`Op::Open`] makes open values of registers, for an operation
//! that takes more values than 8 bits can count.
//!
//! # Coroutines and host functions
//!
//! An operation that resumes a coroutine, yields or calls a host function has its registers as a call has them. What the program gets
//! back are the results.

use ragwort_common_core::packed::{I24, Packed};
use ragwort_wasm_layout::RECORD_HEADER_SLOTS;

/// The slots of a frame before its first register: the header of a continuation record, and the closure.
pub const HEAD: usize = RECORD_HEADER_SLOTS as usize + 1;

/// A `want` that takes any number of results and drops them.
pub const WANT_NONE: u8 = 254;
/// A `want` that takes every result as an open value.
pub const WANT_ALL: u8 = 255;
/// Like [`WANT_ALL`], for a call of a host function in tail position. A procedure that the function has the program call takes the place
/// of the running one.
pub const WANT_TAIL: u8 = 253;
/// A `want` that takes one result, as 1 does, for a variable of `let-values`. There another number of results is an arity error.
pub const WANT_BOUND: u8 = 252;
/// The most results that a call can ask for by their number.
pub const MAX_WANT: usize = 250;

/// Returns whether an operation with `want` takes `count` results.
pub fn takes(want: u8, count: usize) -> bool {
    match want {
        WANT_NONE | WANT_ALL | WANT_TAIL => true,
        WANT_BOUND => count == 1,
        number => number as usize == count,
    }
}

impl Op {
    /// Returns the [`Op::Step`] that does what this operation does before a jump back, if there is one.
    pub fn as_step(self) -> Option<Op> {
        match self {
            Op::AddSmall { to, left, right } if to == left && right > 0 => Some(Op::Step { at: to, by: right }),
            Op::SubSmall { to, left, right } if to == left && right > 0 => Some(Op::Step { at: to, by: -right }),
            _ => None,
        }
    }

    /// Returns this operation for a loop that begins with `test`. It changes if it is an [`Op::Step`] of the register that the test compares.
    pub fn before(self, test: Op) -> Op {
        let Op::Step { at, by } = self else { return self };
        match test {
            Op::TestNumEq { left, right } if left == at && right != at => Op::StepNumEq { at, by, limit: right },
            Op::TestLess { left, right } if left == at && right != at => Op::StepLess { at, by, limit: right },
            Op::TestLessEq { left, right } if left == at && right != at => Op::StepLessEq { at, by, limit: right },
            Op::TestGreater { left, right } if left == at && right != at => Op::StepGreater { at, by, limit: right },
            Op::TestGreaterEq { left, right } if left == at && right != at => Op::StepGreaterEq { at, by, limit: right },
            Op::TestNumEqSmall { left, right } if left == at => match i8::try_from(right) {
                Ok(limit) => Op::StepNumEqSmall { at, by, limit },
                Err(_) => self,
            },
            Op::TestLessSmall { left, right } if left == at => match i8::try_from(right) {
                Ok(limit) => Op::StepLessSmall { at, by, limit },
                Err(_) => self,
            },
            Op::TestLessEqSmall { left, right } if left == at => match i8::try_from(right) {
                Ok(limit) => Op::StepLessEqSmall { at, by, limit },
                Err(_) => self,
            },
            Op::TestGreaterSmall { left, right } if left == at => match i8::try_from(right) {
                Ok(limit) => Op::StepGreaterSmall { at, by, limit },
                Err(_) => self,
            },
            Op::TestGreaterEqSmall { left, right } if left == at => match i8::try_from(right) {
                Ok(limit) => Op::StepGreaterEqSmall { at, by, limit },
                Err(_) => self,
            },
            _ => self,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Packed)]
pub enum Op {
    Move { to: u8, from: u8 },
    /// Moves the window: the registers that the next operations name count from register `first` of the frame.
    Shift { first: u16 },
    /// Moves a value from any register of the frame.
    LoadFar { to: u8, from: u16 },
    /// Moves a value to any register of the frame.
    StoreFar { from: u8, to: u16 },
    /// Loads item `index` of the form's constants.
    Constant { to: u8, index: u16 },
    /// Loads a fixnum.
    Small { to: u8, value: i16 },
    Upvalue { to: u8, index: u16 },
    SelfClosure { to: u8 },

    /// Reads module variable `slot`. The `Checked` forms fail if it is not defined yet.
    Load { to: u8, slot: u16 },
    LoadChecked { to: u8, slot: u16 },
    Store { from: u8, slot: u16 },
    StoreChecked { from: u8, slot: u16 },
    /// Reads a variable of another module that some code assigns. Constant `index` is the module, and the next one is the number of the
    /// variable. Other variables of other modules are constants.
    Import { to: u8, index: u16 },

    /// The offsets of jumps count from the next operation.
    Jump { offset: I24 },
    /// A backward jump. It charges fuel, and the collector can run there.
    Loop { offset: I24 },
    JumpIfFalse { test: u8, offset: i16 },
    JumpIfTrue { test: u8, offset: i16 },

    // Tests. The next operation is a jump. A test that holds skips it, and one that fails takes it.
    TestNull { from: u8 },
    TestPair { from: u8 },
    TestFixnum { from: u8 },
    /// Tests for a value of the kind with number `kind`.
    TestKind { from: u8, kind: u8 },
    TestEq { left: u8, right: u8 },
    TestEqSmall { left: u8, right: i16 },
    TestNumEq { left: u8, right: u8 },
    TestLess { left: u8, right: u8 },
    TestLessEq { left: u8, right: u8 },
    TestGreater { left: u8, right: u8 },
    TestGreaterEq { left: u8, right: u8 },
    TestNumEqSmall { left: u8, right: i16 },
    TestLessSmall { left: u8, right: i16 },
    TestLessEqSmall { left: u8, right: i16 },
    TestGreaterSmall { left: u8, right: i16 },
    TestGreaterEqSmall { left: u8, right: i16 },

    /// Runs one of the `count` operations that follow, which are jumps: the one that register `index` selects. If it holds no
    /// such number, runs the operation after them.
    Switch { index: u8, count: u16 },
    /// Replaces the value in `at` with its position in the vector that is constant `keys`, compared by `eqv?`, or with the length
    /// of the vector if it is not there.
    FindEqv { at: u8, keys: u16 },
    /// Like `FindEqv`, but compares by `equal?`.
    FindEqual { at: u8, keys: u16 },
    KindIndex { to: u8, from: u8 },

    /// Makes a closure of the code in constant `index`, with empty upvalues.
    Closure { to: u8, index: u16 },
    /// Fills the upvalues of `closure` from the `count` operations that follow, which are captures.
    Fill { closure: u8, count: u16 },

    /// Calls the procedure in `base` with `count` arguments. `want` is the number of results, [`WANT_NONE`] or [`WANT_ALL`].
    Call { base: u8, count: u8, want: u8 },
    TailCall { base: u8, count: u8 },
    /// Like `Call`, but the arguments go on up to the end of the open values.
    CallTop { base: u8, want: u8 },
    TailCallTop { base: u8 },
    /// Sets a continuation mark for the call that comes next, whose first register is `base`: the key is in `base`, and the value in
    /// `base + 1`. `tail` is 1 if that is a tail call.
    SetMark { base: u8, tail: u8 },
    /// Calls the procedure of the call at `base` with the current continuation. `escape` is 1 for an escape continuation. With
    /// [`WANT_TAIL`] this is a tail call.
    Capture { base: u8, escape: u8, want: u8 },
    Return { from: u8 },
    ReturnValues { base: u8, count: u8 },
    /// Returns the values from `base` up to the end of the open values.
    ReturnTop { base: u8 },
    /// Puts the items of the list in `at` there as open values.
    Spread { at: u8 },
    /// Makes the values before register `end` of the frame open values.
    Open { end: u16 },
    /// Makes a list of the open values from `base` up, in `base`.
    List { base: u8 },
    /// Fails if there is not exactly one open value from `base` up.
    Expect { base: u8 },

    /// Resumes the coroutine that is where a call has its procedure, with `count` values.
    Resume { base: u8, count: u8, want: u8 },
    ResumeTop { base: u8, want: u8 },
    /// Yields `count` values.
    Yield { base: u8, count: u8, want: u8 },
    YieldTop { base: u8, want: u8 },
    /// Yields the second argument to the coroutine that catches the tag, which is the first one.
    YieldTo { base: u8, want: u8 },
    /// Resumes the coroutine by raising the first argument there.
    ResumeError { base: u8, want: u8 },
    /// Closes the coroutine, or resets it to the procedure that is the first argument unless that is `#f`.
    Close { base: u8, want: u8 },
    /// Adds a finalizer to a coroutine.
    Finally { co: u8, finalizer: u8 },
    /// Runs `debug-info` or `debug-traceback` with `count` arguments. With [`WANT_TAIL`] the request is in tail position.
    DebugInfo { base: u8, count: u8, want: u8 },
    DebugTraceback { base: u8, count: u8, want: u8 },
    /// Calls the host function that the next operation names.
    HostCall { base: u8, count: u8, want: u8 },
    HostCallTop { base: u8, want: u8 },

    Raise { from: u8 },
    /// Raises the value in `from` again. The next register has the calls that led to its first raise.
    RaiseAgain { from: u8 },
    /// Raises an error object for the fault of kind `kind`.
    Fault { kind: u16 },

    /// Runs intrinsic `number` on the registers from `base` up. The result goes into `base`.
    Intrinsic0 { base: u8, number: u16 },
    Intrinsic1 { base: u8, number: u16 },
    Intrinsic2 { base: u8, number: u16 },
    Intrinsic3 { base: u8, number: u16 },
    /// Runs the intrinsic that the next operation names, on `count` registers from `base` up.
    IntrinsicMany { base: u8, count: u8 },
    /// Runs intrinsic `number` on the values from `base` up to the end of the open values.
    IntrinsicTop { base: u8, number: u16 },
    /// Runs a machine operation on the values from `at` up, as many as it takes, and puts the result in `at`.
    Machine { at: u8, number: u16 },

    // Intrinsics that the loop runs itself. They run the intrinsic only for the cases that they do not handle.
    Cons { to: u8, head: u8, tail: u8 },
    Car { to: u8, from: u8 },
    Cdr { to: u8, from: u8 },
    IsNull { to: u8, from: u8 },
    IsPair { to: u8, from: u8 },
    IsFixnum { to: u8, from: u8 },
    IsKind { to: u8, from: u8, kind: u8 },
    Not { to: u8, from: u8 },
    Eq { to: u8, left: u8, right: u8 },
    Add { to: u8, left: u8, right: u8 },
    AddSmall { to: u8, left: u8, right: i8 },
    Sub { to: u8, left: u8, right: u8 },
    SubSmall { to: u8, left: u8, right: i8 },
    Mul { to: u8, left: u8, right: u8 },
    BitAnd { to: u8, left: u8, right: u8 },
    NumEq { to: u8, left: u8, right: u8 },
    Less { to: u8, left: u8, right: u8 },
    LessEq { to: u8, left: u8, right: u8 },
    Greater { to: u8, left: u8, right: u8 },
    GreaterEq { to: u8, left: u8, right: u8 },
    VectorRef { to: u8, vector: u8, index: u8 },
    VectorSet { vector: u8, index: u8, from: u8 },
    VectorLength { to: u8, from: u8 },
    /// Reads the meta table of the table in `from`, or `#f` if it has none.
    TableMeta { to: u8, from: u8 },
    /// Tests whether the value in `from` is a table of the type in `kind`.
    IsOfType { to: u8, from: u8, kind: u8 },
    /// Finds the position of the type of the value in `from` among the variants of the enum in `kind`. It is `#f` for any other value.
    VariantIndex { to: u8, from: u8, kind: u8 },
    Unbox { to: u8, from: u8 },
    /// Moves the value of a local variable, or fails if the definition of the variable has not run yet.
    Defined { to: u8, from: u8 },
    SetBox { target: u8, from: u8 },

    // Table operations with a constant key. The next operation is the `Site` that names their cell.
    /// Reads the value of the key, or `default` if the table does not have it.
    TableRef { to: u8, table: u8, default: u8 },
    /// Reads the value of the key. If the table does not have it, that is `#nil`, or an error if the table is strict.
    TableGet { to: u8, table: u8 },
    TableSet { table: u8, from: u8 },

    // Table operations with a key that is known only when they run. They have no cell.
    /// Does what `TableGet` does.
    KeyedGet { to: u8, table: u8, key: u8 },
    KeyedSet { table: u8, key: u8, from: u8 },

    /// Adds `by` to register `at`, or subtracts its opposite if it is negative. The next operation is a [`Op::Loop`], which runs along with this one.
    Step { at: u8, by: i8 },
    // An [`Op::Step`] of a loop that begins with the test of the same name. It compares register `at` with register `limit`, or with the number `limit`.
    StepNumEq { at: u8, by: i8, limit: u8 },
    StepLess { at: u8, by: i8, limit: u8 },
    StepLessEq { at: u8, by: i8, limit: u8 },
    StepGreater { at: u8, by: i8, limit: u8 },
    StepGreaterEq { at: u8, by: i8, limit: u8 },
    StepNumEqSmall { at: u8, by: i8, limit: i8 },
    StepLessSmall { at: u8, by: i8, limit: i8 },
    StepLessEqSmall { at: u8, by: i8, limit: i8 },
    StepGreaterSmall { at: u8, by: i8, limit: i8 },
    StepGreaterEqSmall { at: u8, by: i8, limit: i8 },

    // Data. These belong to an operation before them, which reads them. The loop never runs one.
    /// A capture of a `Fill`: the value of a register, of an upvalue of the running closure, or that closure.
    CaptureLocal { from: u16 },
    CaptureUpvalue { index: u16 },
    CaptureSelf,
    /// The number of the intrinsic, the host function or the constant of the operation before it.
    Number { number: u16 },
    /// The cell of the table operation before it.
    Site { cell: u16 },
}

impl Op {
    /// Returns whether the operation names a register that counts from the window.
    pub fn uses_window(self) -> bool {
        !matches!(
            self,
            Op::Shift { .. }
                | Op::Open { .. }
                | Op::Jump { .. }
                | Op::Loop { .. }
                | Op::Fault { .. }
                | Op::CaptureLocal { .. }
                | Op::CaptureUpvalue { .. }
                | Op::CaptureSelf
                | Op::Number { .. }
                | Op::Site { .. }
        )
    }

    /// Returns whether the window is at the first register of the frame after the operation.
    pub fn resets_window(self) -> bool {
        matches!(
            self,
            Op::Call { .. }
                | Op::CallTop { .. }
                | Op::Capture { .. }
                | Op::Spread { .. }
                | Op::Resume { .. }
                | Op::ResumeTop { .. }
                | Op::Yield { .. }
                | Op::YieldTop { .. }
                | Op::ResumeError { .. }
                | Op::YieldTo { .. }
                | Op::Close { .. }
                | Op::DebugInfo { .. }
                | Op::DebugTraceback { .. }
                | Op::HostCall { .. }
                | Op::HostCallTop { .. }
        )
    }

    /// Returns whether the operation is a test, which the next one, a jump, belongs to.
    pub fn is_test(self) -> bool {
        matches!(
            self,
            Op::TestNull { .. }
                | Op::TestPair { .. }
                | Op::TestFixnum { .. }
                | Op::TestKind { .. }
                | Op::TestEq { .. }
                | Op::TestEqSmall { .. }
                | Op::TestNumEq { .. }
                | Op::TestLess { .. }
                | Op::TestLessEq { .. }
                | Op::TestGreater { .. }
                | Op::TestGreaterEq { .. }
                | Op::TestNumEqSmall { .. }
                | Op::TestLessSmall { .. }
                | Op::TestLessEqSmall { .. }
                | Op::TestGreaterSmall { .. }
                | Op::TestGreaterEqSmall { .. }
        )
    }

    /// Returns whether open values from before the operation are there for it, or for one after it.
    pub fn takes_open(self) -> bool {
        matches!(
            self,
            Op::Shift { .. }
                | Op::SetMark { .. }
                | Op::CallTop { .. }
                | Op::TailCallTop { .. }
                | Op::ReturnTop { .. }
                | Op::List { .. }
                | Op::Expect { .. }
                | Op::ResumeTop { .. }
                | Op::YieldTop { .. }
                | Op::HostCallTop { .. }
                | Op::IntrinsicTop { .. }
        )
    }

    /// Returns whether the operation counts as a call or as a round of a loop.
    pub fn is_counted(self) -> bool {
        matches!(
            self,
            Op::Loop { .. }
                | Op::Call { .. }
                | Op::TailCall { .. }
                | Op::CallTop { .. }
                | Op::TailCallTop { .. }
                | Op::Capture { .. }
                | Op::Resume { .. }
                | Op::ResumeTop { .. }
                | Op::Yield { .. }
                | Op::YieldTop { .. }
                | Op::ResumeError { .. }
                | Op::YieldTo { .. }
                | Op::Close { .. }
                | Op::DebugInfo { .. }
                | Op::DebugTraceback { .. }
                | Op::HostCall { .. }
                | Op::HostCallTop { .. }
        )
    }

    /// Returns whether the operation can raise or be in progress during a call, so that an error report can ask for its source site.
    pub fn needs_site(self) -> bool {
        !matches!(
            self,
            Op::Move { .. }
                | Op::Shift { .. }
                | Op::LoadFar { .. }
                | Op::StoreFar { .. }
                | Op::Open { .. }
                | Op::Constant { .. }
                | Op::Small { .. }
                | Op::Upvalue { .. }
                | Op::SelfClosure { .. }
                | Op::Load { .. }
                | Op::Store { .. }
                | Op::Jump { .. }
                | Op::Loop { .. }
                | Op::JumpIfFalse { .. }
                | Op::JumpIfTrue { .. }
                | Op::TestNull { .. }
                | Op::TestPair { .. }
                | Op::TestFixnum { .. }
                | Op::TestKind { .. }
                | Op::TestEq { .. }
                | Op::TestEqSmall { .. }
                | Op::Switch { .. }
                | Op::KindIndex { .. }
                | Op::Closure { .. }
                | Op::Fill { .. }
                | Op::Return { .. }
                | Op::ReturnValues { .. }
                | Op::ReturnTop { .. }
                | Op::List { .. }
                | Op::Cons { .. }
                | Op::IsNull { .. }
                | Op::IsPair { .. }
                | Op::IsFixnum { .. }
                | Op::IsKind { .. }
                | Op::Not { .. }
                | Op::Eq { .. }
                | Op::CaptureLocal { .. }
                | Op::CaptureUpvalue { .. }
                | Op::CaptureSelf
                | Op::Number { .. }
                | Op::Site { .. }
        )
    }
}

#[cfg(test)]
#[path = "tests/op.rs"]
mod tests;
