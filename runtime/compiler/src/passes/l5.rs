//! Pass 7 (`L4 -> L5`): transforms each function into a control-flow graph of basic blocks in SSA form.
//!
//! Every SSA value ([`Val`]) is defined exactly once: at function entry, as a basic block parameter,
//! or as the destination of an instruction. Control-flow merges are represented using block parameters
//! passed by jump terminators (following Cranelift-style block arguments rather than traditional φ-nodes).
//! An unboxed `set!` assigns a fresh SSA value to its variable. Contified joins are lowered into basic
//! blocks that accept any variables mutated within their group as additional block parameters. Only jumps
//! can pass arguments to basic blocks; conditional branches target blocks without parameters.
//!
//! A block terminator that performs an operation capable of capturing the current continuation or modifying
//! continuation marks (such as a function call or VM request) remains a tail call when in tail
//! position. In contrast, intrinsics and memory reads cannot capture continuations; in tail position, they
//! are lowered into an instruction followed by an explicit [`End::Return`].
//!
//! Switch and cases nodes (see `crate::passes::cases`) lower into [`End::Switch`] jump tables.
//!
//! Guards lower into dedicated blocks: the predecessor terminates with [`End::Guard`] targeting the
//! body entry and the handler block. Body blocks record their enclosing guard in [`BlockData::guard`].
//! The handler starts with [`Inst::Caught`] and is reachable only from the guard entry, so the
//! register allocator preserves pre-guard values across the entire body. Outer variables mutated
//! inside the body are pinned to a shared home via [`Inst::Pin`] before the guard, updated via
//! [`Inst::Store`] on each assignment, and read from that home in the handler.

use std::fmt;
use std::iter;

use ragwort_common_alloc::{Arena, CollectIn, Vec};
use ragwort_common_types::gc::{Mutation, Value};

use crate::passes::hash::{HashMap, HashSet};

use crate::passes::ir::l4::{Bind, Fun, Id, JoinCode, L4, Match, Node, Span};
use crate::passes::ir::{UpvalSource, VarRef};
use crate::passes::{CompileError, Prim, SlotOp, Var};
use ragwort_common_intrinsics::Intrinsic;

mod facts;
mod flow;
mod loops;
mod lower;
mod pack;
mod print;
mod ssa;
mod unbox;
mod verify;

pub use flow::Flow;
pub use ssa::{Draft, DraftCall, DraftGuard, Head};

#[cfg(test)]
#[path = "tests/l5.rs"]
mod tests;
#[cfg(test)]
#[path = "tests/unbox.rs"]
mod unbox_tests;

/// An SSA value identifier within a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Val(pub u32);

/// Machine representation of an L5 SSA value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rep {
    /// Normal 64-bit tagged GC `Value` (Wasm `i64`, GC-traced in stack records).
    Tagged,
    /// Unboxed signed 63-bit fixnum (`MIN_FIXNUM..=MAX_FIXNUM`, Wasm `i64`, not GC-traced).
    /// Boxing back to [`Rep::Tagged`] is a single `i64.shl 1` (zero allocation).
    I64,
    /// Unboxed IEEE-754 double (Wasm `f64`, not GC-traced).
    F64,
    /// Unboxed boolean `0`/`1` (Wasm `i32`, not GC-traced).
    Bool,
}

/// An unboxed machine operation emitted by [`Program::unbox`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnboxedOp {
    /// Exact 63-bit fixnum addition (guaranteed in fixnum range).
    I64Add,
    /// Exact 63-bit fixnum subtraction (guaranteed in fixnum range).
    I64Sub,
    /// Exact 63-bit fixnum multiplication (guaranteed in fixnum range).
    I64Mul,
    /// Exact 63-bit fixnum bitwise AND.
    I64BitAnd,
    /// Exact 63-bit fixnum comparisons producing [`Rep::Bool`].
    I64Eq,
    I64Lt,
    I64Le,
    I64Gt,
    I64Ge,
    /// Unboxed IEEE-754 `f64` arithmetic.
    F64Add,
    F64Sub,
    F64Mul,
    F64Div,
    /// Unboxed IEEE-754 `f64` comparisons producing [`Rep::Bool`].
    F64Eq,
    F64Lt,
    F64Le,
    F64Gt,
    F64Ge,
    /// Unboxed boolean negation (`i32.eqz`).
    BoolNot,
    /// Exact integer-to-double conversion (`f64.convert_i64_s`, for `|n| <= 2^53`).
    I64ToF64,
}

impl UnboxedOp {
    pub const fn arg_rep(self) -> Rep {
        match self {
            Self::I64Add | Self::I64Sub | Self::I64Mul | Self::I64BitAnd | Self::I64Eq | Self::I64Lt | Self::I64Le | Self::I64Gt | Self::I64Ge | Self::I64ToF64 => Rep::I64,
            Self::F64Add | Self::F64Sub | Self::F64Mul | Self::F64Div | Self::F64Eq | Self::F64Lt | Self::F64Le | Self::F64Gt | Self::F64Ge => Rep::F64,
            Self::BoolNot => Rep::Bool,
        }
    }

    pub const fn dst_rep(self) -> Rep {
        match self {
            Self::I64Add | Self::I64Sub | Self::I64Mul | Self::I64BitAnd => Rep::I64,
            Self::F64Add | Self::F64Sub | Self::F64Mul | Self::F64Div | Self::I64ToF64 => Rep::F64,
            Self::I64Eq | Self::I64Lt | Self::I64Le | Self::I64Gt | Self::I64Ge | Self::F64Eq | Self::F64Lt | Self::F64Le | Self::F64Gt | Self::F64Ge | Self::BoolNot => Rep::Bool,
        }
    }

    #[cfg(any(test, debug_assertions))]
    pub const fn arity(self) -> usize {
        match self {
            Self::BoolNot | Self::I64ToF64 => 1,
            _ => 2,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::I64Add => "i64.add",
            Self::I64Sub => "i64.sub",
            Self::I64Mul => "i64.mul",
            Self::I64BitAnd => "i64.and",
            Self::I64Eq => "i64.eq",
            Self::I64Lt => "i64.lt",
            Self::I64Le => "i64.le",
            Self::I64Gt => "i64.gt",
            Self::I64Ge => "i64.ge",
            Self::F64Add => "f64.add",
            Self::F64Sub => "f64.sub",
            Self::F64Mul => "f64.mul",
            Self::F64Div => "f64.div",
            Self::F64Eq => "f64.eq",
            Self::F64Lt => "f64.lt",
            Self::F64Le => "f64.le",
            Self::F64Gt => "f64.gt",
            Self::F64Ge => "f64.ge",
            Self::BoolNot => "bool.not",
            Self::I64ToF64 => "f64.convert_i64",
        }
    }
}

/// A basic block identifier, representing an index into [`Function::blocks`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Block(pub u32);

/// A compiled program consisting of a sequence of lowered functions.
///
/// The final function in the list represents the top-level program entry point. Earlier functions
/// define the bodies of closures created by subsequent functions, which reference them by their index.
#[derive(Clone, Debug, PartialEq)]
pub struct Program<'a, 'gc> {
    pub functions: Vec<'a, Function<'a, 'gc>>,
}

impl<'a, 'gc> Program<'a, 'gc> {
    pub fn root(&self) -> &Function<'a, 'gc> {
        self.functions.last().expect("a program has the code's own function")
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Function<'a, 'gc> {
    /// The source lambda ID from which this function was derived, or `None` for top-level code.
    pub id: Option<u32>,
    /// The SSA value representing the currently executing closure object (`self`).
    pub this: Val,
    /// The formal parameter values. The caller may omit up to the last `optional` parameters.
    pub params: Vec<'a, Val>,
    pub optional: u32,
    /// The rest parameter holding any surplus arguments as a Scheme list, or `None` if absent.
    pub rest: Option<Val>,
    /// The functions of the later clauses of the procedure, as indices into [`Program::functions`]. This function is the first
    /// clause. The procedure's bytecode holds the code of every clause, in order.
    pub more: Vec<'a, u32>,
    /// Whether the procedure has no clauses and refuses every call. Its body is never run.
    pub takes_none: bool,
    /// The number of upvalues captured by closures of this function.
    pub upvalues: u32,
    /// The basic blocks forming the function's control flow graph.
    ///
    /// The first block (`blocks[0]`) is the entry block; it takes no parameters and has no incoming predecessors.
    pub blocks: Vec<'a, BlockData<'a, 'gc>>,
    /// The total number of SSA values allocated in this function. All valid `Val` IDs are strictly less than this.
    pub values: u32,
    /// The guards of the function. [`BlockData::guard`] numbers them.
    pub guards: Vec<'a, Guard>,
    /// Calls of a function that was made from bytecode. See [`Wait`].
    pub waits: std::vec::Vec<Wait>,
    /// Representation of each SSA value (`0..values`), or empty if every value is [`Rep::Tagged`].
    pub reps: std::vec::Vec<Rep>,
}

impl Function<'_, '_> {
    /// Returns the representation of `value` (defaults to [`Rep::Tagged`]).
    #[inline]
    pub fn rep(&self, value: Val) -> Rep {
        self.reps.get(value.0 as usize).copied().unwrap_or(Rep::Tagged)
    }

    /// Returns whether any value in this function has an unboxed representation.
    #[inline]
    pub fn has_unboxed(&self) -> bool {
        self.reps.iter().any(|&rep| rep != Rep::Tagged)
    }
}

/// A call of a function that was made from bytecode, and what the registers of the frame hold while it waits for the call.
#[derive(Clone, Debug, PartialEq)]
pub struct Wait {
    /// The first value that the call defines, which stands for the call.
    pub result: Val,
    /// The operation after the call.
    pub next: u32,
    /// Pairs of a value and a register that has it. The call does not change these registers.
    pub registers: std::vec::Vec<(Val, u32)>,
}

/// A guard of a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Guard {
    /// The block that catches a raise in the guard's body. It starts with [`Inst::Caught`].
    pub handler: Block,
    /// Whether a value that the guard catches gets a traceback when it is raised.
    pub traced: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct BlockData<'a, 'gc> {
    pub params: Vec<'a, Val>,
    pub insts: Vec<'a, Inst<'a, 'gc>>,
    /// The source site of each instruction, parallel to `insts`: a site number of the compilation's `Sites`, or 0.
    pub sites: std::vec::Vec<u32>,
    pub end: End<'a, 'gc>,
    /// The source site of `end`.
    pub end_site: u32,
    /// The innermost guard whose body the block is in, as an index of [`Function::guards`].
    pub guard: Option<u32>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Inst<'a, 'gc> {
    Const(Val, Value<'gc>),
    Upvalue(Val, u32),
    /// Applies primitive `prim` to `args`. If `spread` is true, the final argument is a list whose
    /// elements are unpacked. Storing into a module variable yields a void value.
    Prim { dst: Val, prim: Prim, args: Vec<'a, Val>, spread: bool },
    Call { dst: Val, f: Val, args: Vec<'a, Val> },
    /// Calls `f` with `args` and takes the values that it returns, which must be as many as `dsts`. Each value defines one of
    /// `dsts`, in order. It is the producer's call of a `call-with-values` whose consumer is a lambda: the lambda's body follows
    /// in place, with its parameters bound to `dsts`.
    Take { dsts: Vec<'a, Val>, f: Val, args: Vec<'a, Val> },
    /// Instantiates closures for each entry in `codes` and binds them to `dsts`. All closure objects
    /// are allocated before environment captures are resolved, enabling mutual recursion.
    Closures { dsts: Vec<'a, Val>, codes: Vec<'a, Code<'a>> },
    /// Receives the value that a guard caught. It is the first instruction of the guard's handler. `winders` holds the
    /// `dynamic-wind` state at the start of the guard. It is `None` if the body makes no call, as then the state cannot change.
    Caught { dst: Val, winders: Option<Val> },
    /// Copies `src` to `dst`, the home of a variable in a guard's body.
    Pin { dst: Val, src: Val },
    /// Writes the value `operands[1]` to the home `operands[0]`. It defines no value.
    Store { operands: [Val; 2] },
    /// Reads item `index` of `vector`, which the compiler made and no program sees. See [`Program::pack`].
    Item { dst: Val, vector: Val, index: u32 },
    /// Unboxed constants.
    ConstI64(Val, i64),
    ConstF64(Val, f64),
    /// Unboxes a statically known tagged fixnum into [`Rep::I64`] (`i64.shr_s 1`).
    UnboxI64 { dst: Val, src: Val },
    /// Boxes a 63-bit fixnum [`Rep::I64`] into [`Rep::Tagged`] (`i64.shl 1`).
    BoxI64 { dst: Val, src: Val },
    /// Unboxes a statically known tagged flonum (inline or boxed) into [`Rep::F64`].
    UnboxF64 { dst: Val, src: Val },
    /// Boxes an IEEE-754 [`Rep::F64`] into [`Rep::Tagged`].
    BoxF64 { dst: Val, src: Val },
    /// Boxes an unboxed [`Rep::Bool`] (`i32`) into [`Rep::Tagged`] (`#t` / `#f`).
    BoxBool { dst: Val, src: Val },
    /// Unboxed machine arithmetic, comparison, or boolean operation.
    Unboxed { dst: Val, op: UnboxedOp, args: Vec<'a, Val> },
    /// Tests whether `src` is a flonum whose number is in the word itself, as an unboxed boolean. A huge or tiny flonum, which is an object, gives false.
    TestFlonum { dst: Val, src: Val },
}

/// The specification for instantiating a closure: the index of its underlying [`Function`] in the
/// [`Program`], followed by its captured values in upvalue index order.
#[derive(Clone, Debug, PartialEq)]
pub struct Code<'a> {
    pub function: u32,
    pub captures: Vec<'a, Captured>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Captured {
    Val(Val),
    Upvalue(u32),
}

#[derive(Clone, Debug, PartialEq)]
pub enum End<'a, 'gc> {
    Jump(Block, Vec<'a, Val>),
    /// Branches conditionally: jumps to `other` if `test` evaluates to a false value (`#f`, `#nil` or `#none`), otherwise jumps to `then`.
    Branch { test: Val, then: Block, other: Block },
    /// Jumps to `targets[i]` if `keys` picks position `i` for `index`, and to `default` if they pick no position. No target takes
    /// parameters.
    Switch { index: Val, keys: Keys<'a, 'gc>, targets: Vec<'a, Block>, default: Block },
    /// Returns one value.
    Return(Val),
    /// Returns every value of the call that produced the value: the call is the block's last instruction. See `lower::Ctx::Returned`.
    ReturnAll(Val),
    /// Returns `args` as the function's values. If `spread` is true, the last argument is a list, and its items are values too.
    ReturnValues { args: Vec<'a, Val>, spread: bool },
    TailCall { f: Val, args: Vec<'a, Val> },
    /// A VM request occurring in tail position.
    TailPrim { prim: Prim, args: Vec<'a, Val>, spread: bool },
    /// Starts a guard: goes on to `body`, the first block of its body. `handler` is the guard's handler. It is a successor of
    /// this block only.
    Guard { body: Block, handler: Block },
}

/// Dispatch strategy for [`End::Switch`].
#[derive(Clone, Debug, PartialEq)]
pub enum Keys<'a, 'gc> {
    /// Dense fixnum range: `low + i` selects `targets[i]`.
    From(i16),
    /// Linear scan over `keys` (fixnums, chars, symbols, keywords, strings); `equal` enables
    /// value-based string comparison (`equal?`/`member`).
    Of { keys: Vec<'a, Value<'gc>>, equal: bool },
    /// Hash-table dispatch over `keys` (same semantics as [`Keys::Of`]; string keys must be
    /// interned when `!equal`).
    Table { keys: Vec<'a, Value<'gc>>, equal: bool },
}

impl Inst<'_, '_> {
    pub fn defs(&self) -> &[Val] {
        match self {
            Inst::Const(dst, _)
            | Inst::ConstI64(dst, _)
            | Inst::ConstF64(dst, _)
            | Inst::Upvalue(dst, _)
            | Inst::Prim { dst, .. }
            | Inst::Call { dst, .. }
            | Inst::Caught { dst, .. }
            | Inst::Pin { dst, .. }
            | Inst::Item { dst, .. }
            | Inst::UnboxI64 { dst, .. }
            | Inst::BoxI64 { dst, .. }
            | Inst::UnboxF64 { dst, .. }
            | Inst::BoxF64 { dst, .. }
            | Inst::BoxBool { dst, .. }
            | Inst::Unboxed { dst, .. }
            | Inst::TestFlonum { dst, .. } => std::slice::from_ref(dst),
            Inst::Closures { dsts, .. } | Inst::Take { dsts, .. } => dsts,
            Inst::Store { .. } => &[],
        }
    }

    pub fn defs_mut(&mut self) -> &mut [Val] {
        match self {
            Inst::Const(dst, _)
            | Inst::ConstI64(dst, _)
            | Inst::ConstF64(dst, _)
            | Inst::Upvalue(dst, _)
            | Inst::Prim { dst, .. }
            | Inst::Call { dst, .. }
            | Inst::Caught { dst, .. }
            | Inst::Pin { dst, .. }
            | Inst::Item { dst, .. }
            | Inst::UnboxI64 { dst, .. }
            | Inst::BoxI64 { dst, .. }
            | Inst::UnboxF64 { dst, .. }
            | Inst::BoxF64 { dst, .. }
            | Inst::BoxBool { dst, .. }
            | Inst::Unboxed { dst, .. }
            | Inst::TestFlonum { dst, .. } => std::slice::from_mut(dst),
            Inst::Closures { dsts, .. } | Inst::Take { dsts, .. } => dsts,
            Inst::Store { .. } => &mut [],
        }
    }

    #[cfg(any(debug_assertions, test))]
    pub fn uses(&self) -> std::vec::Vec<Val> {
        let mut uses = std::vec::Vec::new();
        self.each_use(|value| uses.push(value));
        uses
    }

    pub fn each_use(&self, mut visit: impl FnMut(Val)) {
        match self {
            Inst::Const(..) | Inst::ConstI64(..) | Inst::ConstF64(..) | Inst::Upvalue(..) => {}
            Inst::Caught { winders, .. } => winders.iter().for_each(|&value| visit(value)),
            Inst::Pin { src, .. }
            | Inst::Item { vector: src, .. }
            | Inst::UnboxI64 { src, .. }
            | Inst::BoxI64 { src, .. }
            | Inst::UnboxF64 { src, .. }
            | Inst::BoxF64 { src, .. }
            | Inst::BoxBool { src, .. }
            | Inst::TestFlonum { src, .. } => visit(*src),
            Inst::Store { operands } => operands.iter().for_each(|&value| visit(value)),
            Inst::Prim { args, .. } | Inst::Unboxed { args, .. } => args.iter().for_each(|&value| visit(value)),
            Inst::Call { f: callee, args, .. } | Inst::Take { f: callee, args, .. } => iter::once(callee).chain(args).for_each(|&value| visit(value)),
            Inst::Closures { codes, .. } => {
                for captured in codes.iter().flat_map(|code| &code.captures) {
                    if let Captured::Val(value) = captured {
                        visit(*value);
                    }
                }
            }
        }
    }

    /// Invokes `visit` with a mutable reference to each SSA value read (used) by this instruction.
    pub fn each_use_mut(&mut self, mut visit: impl FnMut(&mut Val)) {
        match self {
            Inst::Const(..) | Inst::ConstI64(..) | Inst::ConstF64(..) | Inst::Upvalue(..) => {}
            Inst::Caught { winders, .. } => winders.iter_mut().for_each(visit),
            Inst::Pin { src, .. }
            | Inst::Item { vector: src, .. }
            | Inst::UnboxI64 { src, .. }
            | Inst::BoxI64 { src, .. }
            | Inst::UnboxF64 { src, .. }
            | Inst::BoxF64 { src, .. }
            | Inst::BoxBool { src, .. }
            | Inst::TestFlonum { src, .. } => visit(src),
            Inst::Store { operands } => operands.iter_mut().for_each(visit),
            Inst::Prim { args, .. } | Inst::Unboxed { args, .. } => args.iter_mut().for_each(visit),
            Inst::Call { f: callee, args, .. } | Inst::Take { f: callee, args, .. } => iter::once(callee).chain(args).for_each(visit),
            Inst::Closures { codes, .. } => {
                for captured in codes.iter_mut().flat_map(|code| &mut code.captures) {
                    if let Captured::Val(value) = captured {
                        visit(value);
                    }
                }
            }
        }
    }
}

impl End<'_, '_> {
    pub fn successors(&self) -> impl Iterator<Item = Block> + '_ {
        let (to, table) = match self {
            End::Jump(to, _) => ([Some(*to), None], &[][..]),
            End::Branch { then, other, .. } => ([Some(*then), Some(*other)], &[][..]),
            End::Guard { body, handler } => ([Some(*body), Some(*handler)], &[][..]),
            End::Switch { targets, default, .. } => ([None, Some(*default)], targets.as_slice()),
            End::Return(_) | End::ReturnAll(_) | End::ReturnValues { .. } | End::TailCall { .. } | End::TailPrim { .. } => ([None, None], &[][..]),
        };
        table.iter().copied().chain(to.into_iter().flatten())
    }

    pub fn successors_mut(&mut self) -> impl Iterator<Item = &mut Block> {
        let (to, table) = match self {
            End::Jump(to, _) => ([Some(to), None], &mut [][..]),
            End::Branch { then, other, .. } => ([Some(then), Some(other)], &mut [][..]),
            End::Guard { body, handler } => ([Some(body), Some(handler)], &mut [][..]),
            End::Switch { targets, default, .. } => ([None, Some(default)], &mut targets[..]),
            End::Return(_) | End::ReturnAll(_) | End::ReturnValues { .. } | End::TailCall { .. } | End::TailPrim { .. } => ([None, None], &mut [][..]),
        };
        table.iter_mut().chain(to.into_iter().flatten())
    }

    #[cfg(any(debug_assertions, test))]
    pub fn uses(&self) -> std::vec::Vec<Val> {
        let mut uses = std::vec::Vec::new();
        self.each_use(|value| uses.push(value));
        uses
    }

    pub fn each_use(&self, mut visit: impl FnMut(Val)) {
        match self {
            End::Jump(_, args) | End::ReturnValues { args, .. } | End::TailPrim { args, .. } => args.iter().for_each(|&value| visit(value)),
            End::Branch { test, .. } | End::Switch { index: test, .. } | End::Return(test) | End::ReturnAll(test) => visit(*test),
            End::TailCall { f: callee, args } => iter::once(callee).chain(args).for_each(|&value| visit(value)),
            End::Guard { .. } => {}
        }
    }

    /// Invokes `visit` with a mutable reference to each SSA value read (used) by this terminator.
    pub fn each_use_mut(&mut self, mut visit: impl FnMut(&mut Val)) {
        match self {
            End::Jump(_, args) | End::ReturnValues { args, .. } | End::TailPrim { args, .. } => args.iter_mut().for_each(visit),
            End::Branch { test, .. } | End::Switch { index: test, .. } | End::Return(test) | End::ReturnAll(test) => visit(test),
            End::TailCall { f: callee, args } => iter::once(callee).chain(args).for_each(visit),
            End::Guard { .. } => {}
        }
    }
}
