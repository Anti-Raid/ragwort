//! The calling convention: how a frame is laid out, how a call passes arguments, and how a
//! procedure returns values.
//!
//! # Frames
//!
//! A frame is a window of [`WINDOW`] registers on the stack segment, starting at its base.
//!
//! - Register [`CLOSURE`] (0) holds the closure that runs in the frame.
//! - Registers from [`ARGS`] (1) hold the parameters. A procedure has at most [`MAX_PARAMS`]
//!   parameter registers. See [`MAX_PARAMS`] for a procedure with more parameters.
//! - The register after the parameters holds the return [`Link`]. [`Link::slot`] returns its index.
//! - The registers after the link are the procedure's locals and the staging area for its calls.
//!
//! A callee's frame overlaps its caller's. The caller puts the procedure in one of its registers,
//! `base`, and the arguments in the registers after it. The callee's frame starts at `base`, so the
//! procedure and the arguments are already where the callee expects them. `base` must be past the
//! caller's link, because everything from `base` up belongs to the callee during the call.
//!
//! ```text
//! caller:  [closure | params | link | locals ... | f | a | b | ...]
//! callee:                                        [f | a | b | link | locals ...]
//! ```
//!
//! A tail call moves the procedure and the arguments down to register 0 of the current frame and
//! keeps the frame's link, so the callee returns to the current frame's caller.
//!
//! # Links
//!
//! A [`Link`] says where a frame returns to: the caller resumes at instruction `pc`, in the frame
//! `base` registers below this one. A `base` of 0 marks the bottom frame of the segment. Returning
//! from it leaves the inner loop, and the outer loop continues with the next record of the
//! continuation chain.
//!
//! A link with `marks` set belongs to a call that changed the continuation marks. The caller's own
//! marks are saved [`SAVED_MARKS`] registers below the callee's base, and the return restores them.
//!
//! # Guards
//!
//! A guard's body and handler live in the enclosing procedure's bytecode, which records guarded PC
//! ranges in [`GuardRange`](crate::GuardRange). On raise, the VM finds the first frame whose
//! active instruction (`pc - 1`, either the pending call or the faulting instruction) falls in a
//! guarded range.
//!
//! Control unwinds to that frame and jumps to the handler, which reads the raised value from the
//! accumulator. Faults within the guarding frame itself jump directly to the handler without
//! unwinding.
//!
//! # Arguments
//!
//! A call passes a number of arguments in registers, optionally followed by the elements of one
//! list. Only `apply` and the calls that receive values pass a list.
//!
//! The callee's side checks the arguments, when the frame is entered:
//!
//! - The number of arguments must fit the procedure's [`Shape`], or the call fails with
//!   [`Fault::Arity`].
//! - A missing optional argument is bound to [`Value::UNSUPPLIED`].
//! - Arguments past the fixed parameters are gathered into the rest parameter's list.
//! - A trailing argument list must be a proper list, or the call fails with [`Fault::WrongType`].
//!
//! The caller performs no validation. Non-closure callees exit the inner loop so the outer loop
//! can dispatch them.
//!
//! # Returned values
//!
//! A procedure returns through the accumulator, which is not a register of any frame.
//!
//! - Single value (common case): the accumulator holds the value directly.
//! - Zero or multiple values: the accumulator holds [`Value::VALUES`] and the values live in a side
//!   list. Only tail-position `(values x ...)` instructions produce this.
//!
//! The consumer validates value counts:
//!
//! - Single-value contexts load the accumulator into a register, failing with [`Fault::ValueCount`]
//!   if it holds [`Value::VALUES`].
//! - Receiving calls (compiled from `call-with-values`) pass the values directly as arguments to
//!   the consumer, checking its arity normally.
//! - Tail returns forward the accumulator unchanged.
//! - Discarded results are not checked.
//!
//! For example, `(+ 1 (f))` loads the result of `(f)` and fails if `f` returned two values, while
//! `(call-with-values f list)` and a tail call `(f)` take whatever `f` returned.

use ragwort_common_types::gc::{Frame, Gc, Mutation, Slots, Value, WINDOW};
use ragwort_common_core::Fault;
use ragwort_common_core::arity::{ExpectedArity, Shape};

use crate::{Clause, Clauses};
use crate::objects::{Bytecode, BytecodeFields, ClauseTableFields, Closure, ClosureFields};

/// Register slot 0 of an execution frame, which holds the closure procedure being called (providing the bytecode, constant table, and captured upvalues).
pub const CLOSURE: u8 = 0;
/// Register index 1, where the first positional argument is placed in an execution frame.
pub const ARGS: u8 = 1;

/// The maximum number of parameter registers available in a frame starting at [`ARGS`]. If a procedure takes more parameters than this limit (counting any rest list as one parameter), the first `MAX_PARAMS - 1` arguments are passed in dedicated registers, and all subsequent arguments are collected into a list in the final parameter register, verified against the procedure's arity.
pub const MAX_PARAMS: u8 = (WINDOW / 4) as u8;

pub use ragwort_common_core::arity::MAX_ARGS;

/// Return links of frames and clause tables of code: `Linkage(mc).link_at(slots, fp)`.
#[derive(Clone, Copy)]
pub struct Linkage<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'m, 'gc> Linkage<'m, 'gc> {
    /// Returns the return [`Link`] register slot for `code`. For `case-lambda`, this sits past the widest clause's parameters so all clauses share the same slot.
    #[inline]
    pub fn link_slot_of_code(self, code: Gc<'gc, Bytecode>) -> Result<u8, Fault> {
        let mc = self.0;
        let Some(clauses) = self.clauses_of(code)? else { return Ok(Link::slot(code.arity(mc))) };
        Ok(clauses.link())
    }

    /// Returns the first clause of `code` accepting `count` arguments, or `None` if none matches. Single-clause code has one implicit clause at PC 0.
    #[inline]
    pub fn clause_for(self, code: Gc<'gc, Bytecode>, count: u64) -> Result<Option<Clause>, Fault> {
        let mc = self.0;
        let arity = code.arity(mc);
        let Some(clauses) = self.clauses_of(code)? else {
            if arity != Shape::NONE && Shape::of(arity).takes(count) {
                return Ok(Some(Clause { arity, pc: 0 }));
            }
            return Ok(None);
        };
        Ok(clauses.of_count(count))
    }

    /// Returns the clause table of `code`, or `None` for single-clause code.
    #[inline]
    pub fn clauses_of(self, code: Gc<'gc, Bytecode>) -> Result<Option<&'gc Clauses>, Fault> {
        let mc = self.0;
        let Some(table) = code.clauses(mc) else { return Ok(None) };
        Ok(Some(table.clauses(mc).ok_or(Fault::Malformed)?))
    }

    /// Returns the combined [`ExpectedArity`] accepted by any clause of `code`.
    #[inline]
    pub fn expected_of_code(self, code: Gc<'gc, Bytecode>) -> Result<ExpectedArity, Fault> {
        let mc = self.0;
        let arity = code.arity(mc);
        let Some(clauses) = self.clauses_of(code)? else {
            if arity == Shape::NONE {
                return Ok(ExpectedArity::OneOf { counts: 0, at_least: None });
            }
            return Ok(ExpectedArity::from(Shape::of(arity)));
        };
        let clauses = clauses.list();
        if let [clause] = clauses {
            return Ok(ExpectedArity::from(Shape::of(clause.arity)));
        }
        let shapes: Vec<Shape> = clauses.iter().map(|clause| Shape::of(clause.arity)).collect();
        Ok(ExpectedArity::union(&shapes))
    }

    /// Computes the register slot index where the return link is located for a frame executing `closure`.
    #[inline]
    pub fn link_slot_of(self, closure: Gc<'gc, Closure>) -> Result<u8, Fault> {
        let mc = self.0;
        self.link_slot_of_code(closure.code(mc).ok_or(Fault::Malformed)?)
    }

    /// Extracts and decodes the return [`Link`] for the frame located at offset `fp` within `slots`.
    #[inline]
    pub fn link_at(self, slots: Slots<'gc>, fp: usize) -> Result<Link, Fault> {
        let mc = self.0;
        let closure = slots.get(fp).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        let at = fp + usize::from(self.link_slot_of(closure)?);
        if at >= slots.len() {
            return Err(Fault::Malformed);
        }
        Link::of(slots.get(at)).ok_or(Fault::Malformed)
    }

    /// Iterates caller frames below `at` (returning via `link`), nearest first, within `slots[floor..]` down to a bottom frame.
    #[inline]
    pub fn callers(self, slots: Slots<'gc>, floor: usize, at: usize, link: Link) -> Callers<'m, 'gc> {
        let mc = self.0;
        Callers { mc, slots, floor, at, link }
    }

    /// Extracts and decodes the return [`Link`] stored in `frame`.
    #[inline]
    pub fn link_of(self, frame: Frame<'_, 'gc>) -> Result<Link, Fault> {
        let mc = self.0;
        let closure = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        Link::of(frame.get(self.link_slot_of(closure)?)).ok_or(Fault::Malformed)
    }

    /// Encodes and writes the return [`Link`] into the designated link slot of `frame`.
    #[inline]
    pub fn set_link(self, frame: Frame<'_, 'gc>, link: Link) -> Result<(), Fault> {
        let mc = self.0;
        let closure = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        frame.set(self.link_slot_of(closure)?, link.value().ok_or(Fault::Malformed)?);
        Ok(())
    }
}

/// Represents a frame's return address and restoration metadata: specifies that the caller resumes at instruction `pc` within its frame located `base` slots below this frame. If `marks` is true (set by a non-tail `with-mark`), returning restores the caller's continuation marks, which are preserved [`SAVED_MARKS`] slots beneath the frame. Corresponds to the return address record in Chez Scheme.
///
/// `tail` marks frames entered via tail call so tracebacks can report the omitted caller frames.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    pub pc: usize,
    pub base: u8,
    pub marks: bool,
    pub tail: bool,
}

/// Slots reserved below a frame with `marks` set (originally holding the mark key and value; the lower slot stores the caller's saved marks).
pub const SAVED_MARKS: u8 = 2;

/// The slot beneath a callee frame where a caller that established continuation marks saves its own marks.
#[derive(Clone, Copy)]
pub struct Kept {
    pub marks: usize,
}

impl Kept {
    /// Computes the slot location for the saved marks stored below frame pointer `fp`, returning [`Fault::Malformed`] if the slot falls below `floor`.
    #[inline]
    pub fn under(fp: usize, floor: usize) -> Result<Kept, Fault> {
        let marks = fp.checked_sub(usize::from(SAVED_MARKS)).filter(|&at| at >= floor).ok_or(Fault::Malformed)?;
        Ok(Kept { marks })
    }
}

impl Link {
    /// The return link for the bottommost frame on the current stack segment, whose caller resides in continuation records beneath it. Returning from this frame triggers stack underflow handling, analogous to Chez Scheme's `dounderflow`.
    pub const BOTTOM: Link = Link { pc: 0, base: 0, marks: false, tail: false };

    /// Constructs a return [`Link`] resuming at instruction index `pc` in the caller frame at offset `base`, with `marks` and `tail` set to `false`.
    #[inline]
    pub fn to(pc: usize, base: u8) -> Link {
        Link { pc, base, marks: false, tail: false }
    }

    #[inline]
    pub fn is_bottom(self) -> bool {
        self.base == 0
    }

    /// Encodes the return link into an unboxed fixnum [`Value`] using the bit layout `(pc << 10) | ((tail as i64) << 9) | ((marks as i64) << 8) | base` for storage in a frame slot.
    #[inline]
    pub fn value<'gc>(self) -> Option<Value<'gc>> {
        Value::fixnum(i64::try_from(self.pc).ok()?.checked_mul(1024)? | i64::from(self.tail) << 9 | i64::from(self.marks) << 8 | i64::from(self.base))
    }

    #[inline]
    pub fn of(value: Value<'_>) -> Option<Link> {
        let bits = u64::try_from(value.as_fixnum()?).ok()?;
        Some(Link { pc: usize::try_from(bits >> 10).ok()?, base: bits as u8, marks: bits & 256 != 0, tail: bits & 512 != 0 })
    }

    /// Returns encoded link `value` with the `tail` bit set.
    #[inline]
    pub fn tailed(value: Value<'_>) -> Value<'_> {
        // Fixnums are left-shifted by 1, so set bit 9 in the shifted payload without a range check; non-fixnums remain invalid and fail in `Link::of`.
        Value::from_bits(value.to_bits() | 512 << 1)
    }

    /// Computes the register slot index where the return [`Link`] is placed for a procedure with the given encoded `arity`, situated immediately after its parameter registers.
    #[inline]
    pub fn slot(arity: i64) -> u8 {
        if arity == Shape::NONE {
            return ARGS;
        }
        ARGS + Shape::of(arity).slots().min(u64::from(MAX_PARAMS)) as u8
    }

    /// Returns the return [`Link`] register slot for a `case-lambda` with clause arities `arities` (placed past the widest clause's parameters).
    pub fn slot_of_clauses(arities: impl IntoIterator<Item = i64>) -> u8 {
        arities.into_iter().map(Link::slot).max().unwrap_or(ARGS)
    }
}

/// A caller frame visited by [`Callers`]: its base offset `at`, resume PC `pc`, and own return `link`.
pub struct Caller {
    pub at: usize,
    pub pc: usize,
    pub link: Link,
}

/// Iterator walking caller frames within a stack slice (see [`Linkage::callers`]). Yields [`Fault::Malformed`] on corrupt frames.
pub struct Callers<'m, 'gc> {
    mc: &'m Mutation<'gc>,
    slots: Slots<'gc>,
    floor: usize,
    at: usize,
    link: Link,
}

impl Iterator for Callers<'_, '_> {
    type Item = Result<Caller, Fault>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.link.is_bottom() {
            return None;
        }
        let above = std::mem::replace(&mut self.link, Link::BOTTOM);
        let pc = above.pc;
        let Some(at) = self.at.checked_sub(usize::from(above.base)).filter(|&at| at >= self.floor && at < self.slots.len()) else { return Some(Err(Fault::Malformed)) };
        Some(Linkage(self.mc).link_at(self.slots, at).map(|link| {
            (self.at, self.link) = (at, link);
            Caller { at, pc, link }
        }))
    }
}

