//! Continuation records on a segment, and the control calls that read and write them: captures, throws, raises, the
//! winders that a jump runs, continuation marks and multiple values. See `ABI.md`, section 4.15.
//!
//! Every control call that moves control returns the byte offset of a record, with the value to return into it in the
//! window's `value`. Compiled code then returns that value into the record, as for an ordinary return. A Scheme error in
//! the call raises instead, so the record is a guard's. Only a broken stack fails with a negative status.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;

use ragwort_common_core::Fault;
use ragwort_common_core::equal::STEP_WORK;
use ragwort_common_core::failure::Failure;
use ragwort_common_core::keyword::Keywords;
use ragwort_common_core::kind::Kind;
use ragwort_common_core::objects::{Condition, KeywordProcedure, KeywordProcedureFields};
use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::{Gc, Mutation, ScratchVec, Segment, Value, slot};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Keyword;
use ragwort_wasm_layout::{
    APPLY_RECORD_SLOTS, ARITY_OPTIONAL_MASK, ARITY_OPTIONAL_SHIFT, ARITY_REQUIRED_MASK, ARITY_REST, ContinuationKind,
    ENTRY_WINDERS, ESCAPE_CONTINUATION, ESCAPE_RECORD_SLOTS, JumpKind, KINDS, PARAMS_MAX, RECORD_HEADER_SLOTS,
    RECORD_KIND_SHIFT, RECORD_LINK, RECORD_MARKED, RECORD_MARKS, RECORD_PARENT_MASK, RECORD_RESUME_SHIFT, RECORD_SIZE,
    RECORD_SLOTS_SHIFT, RecordKind, START_RECORD_SLOTS, Support,
};

use super::{LOW_HALF, SLOT, Stacks, report};
use crate::{
    CORO_CLOSING, CORO_DEAD, CORO_FAILED, CORO_NEW, CORO_RUNNING, CORO_SUSPENDED, CORO_WAITING, ERR_INVALID_ARG,
    ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERR_TYPE, ERROR_SENTINEL, ErrorCode, OK, Runtime,
    WasmCaseClosure, WasmCaseClosureFields, WasmClausesFields, WasmClosure, WasmClosureFields, WasmContinuation,
    WasmContinuationFields, WasmCoroutine, WasmCoroutineFields, WasmJump, WasmJumpFields, WasmWinder, WasmWinderFields,
    clear_error, code, note_allocated, set_last_error, with_arena_mut,
};

#[cfg(test)]
#[path = "tests/records.rs"]
mod tests;

/// Bytes assumed for each object that a control call makes.
const MADE: usize = 64;

/// What [`raise_fault`] raises for code `-1`: the fault of the last [`call_target`] or [`apply_target`] that refused.
const REFUSED_FAULT: i32 = -1;

/// What [`call_target`] returns for a call that goes through the support module's `Apply`, with its arguments in a list.
const THROUGH_APPLY: i32 = -3;

/// What [`escape_done`] returns for a one-shot continuation that was used already.
const USED: i32 = 1;

thread_local! {
    /// The funcref-table index of the support module's first function. See [`set_support`].
    static SUPPORT: Cell<Option<u32>> = const { Cell::new(None) };
    /// The guards of compiled code, by the resume function of the records they cover. See [`add_guard`].
    static GUARDS: RefCell<HashMap<u32, Guard>> = RefCell::new(HashMap::new());
    /// The fault of the last [`call_target`] or [`apply_target`] that refused its procedure.
    static REFUSED: Cell<Option<Fault>> = const { Cell::new(None) };
}

/// The handler of the records that a guard covers.
#[derive(Clone, Copy, Debug)]
struct Guard {
    /// The resume function that a raise calls in place of the record's own.
    handler: u32,
    /// The slot of the record that holds the winders at the guard's start, if the guard saved them.
    winders: Option<usize>,
}

/// Records `base` as the funcref-table index of the support module's first function. The runtime writes records that
/// return into the support functions, in the order of [`Support`]. Stays through `gc_init`.
pub fn set_support(base: u32) -> i32 {
    SUPPORT.set(Some(base));
    clear_error();
    OK
}

/// Forgets the support module, as a thread that never called [`set_support`].
#[cfg(test)]
pub(crate) fn forget_support() {
    SUPPORT.set(None);
}

/// Returns the funcref-table index of support function `which`. Fails with [`ERR_INVALID_ARG`] before [`set_support`].
fn support(which: Support) -> Result<u32, i32> {
    let base = SUPPORT.get().ok_or(ERR_INVALID_ARG)?;
    base.checked_add(which as u32).ok_or(ERR_OUT_OF_BOUNDS)
}

/// Records that a raise reaching a record whose resume function is `resume` calls `handler` in its place, with the record
/// and the raised value. `winders` is the slot of the record that holds the winders at the guard's start, or `0` if the
/// guard did not save them. Stays through `gc_init`.
pub fn add_guard(resume: u32, handler: u32, winders: u32) -> i32 {
    let winders = if winders == 0 {
        None
    } else {
        Some(winders as usize)
    };
    GUARDS.with(|guards| guards.borrow_mut().insert(resume, Guard { handler, winders }));
    clear_error();
    OK
}

/// Returns a byte offset in a segment as the `u32` that records and continuations hold.
fn offset_word(offset: usize) -> Result<u32, i32> {
    u32::try_from(offset).map_err(|_| ERR_OUT_OF_BOUNDS)
}

/// Returns the cell of word `index` of a segment.
fn word(words: &[Cell<u64>], index: usize) -> Result<&Cell<u64>, i32> {
    words.get(index).ok_or(ERR_OUT_OF_BOUNDS)
}

/// A record's header, read from a segment by [`Header::read`].
#[derive(Clone, Copy, Debug)]
struct Header {
    /// Byte offset from `base` of the record below.
    parent: usize,
    /// The funcref-table index of the function that a return into the record calls.
    resume: u32,
    /// Slots of the record, its header included.
    slots: usize,
    kind: RecordKind,
    /// The marks that a return into the record restores, if the record has them.
    marks: Option<u64>,
}

impl Header {
    /// Reads the record at byte offset `at` of `words`, of which the first `top` are in use. Fails with
    /// [`ERR_OUT_OF_BOUNDS`] for a record that does not lie below `top`, and for a call record whose parent is not below
    /// it, so a walk down the parents always ends.
    fn read(words: &[Cell<u64>], top: usize, at: usize) -> Result<Self, i32> {
        if !at.is_multiple_of(SLOT) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let slot = at / SLOT;
        let link = word(words, slot + RECORD_LINK as usize / SLOT)?.get();
        let size = word(words, slot + RECORD_SIZE as usize / SLOT)?.get();
        let slots = ((size & LOW_HALF) >> RECORD_SLOTS_SHIFT) as usize;
        let kind = RecordKind::from_number(size >> RECORD_KIND_SHIFT).ok_or(ERR_OUT_OF_BOUNDS)?;
        let parent = (link & RECORD_PARENT_MASK) as usize;
        if slots < RECORD_HEADER_SLOTS as usize || slot + slots > top {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        if kind == RecordKind::Call && parent >= at {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let marks = if link & RECORD_MARKED != 0 {
            Some(word(words, slot + RECORD_MARKS as usize / SLOT)?.get())
        } else {
            None
        };
        Ok(Header { parent, resume: (link >> RECORD_RESUME_SHIFT) as u32, slots, kind, marks })
    }
}

/// The nearest record below the top that is not a call: the entry record of the run, or the start record of the running
/// coroutine. Captures, throws and raises stop at it.
struct Delimiter {
    /// Byte offset from `base` of the record.
    at: usize,
    header: Header,
    /// The call records above it.
    passed: usize,
}

impl Delimiter {
    /// Walks down the parents from the record at byte offset `frame` of `words`, of which the first `top` are in use.
    fn find(words: &[Cell<u64>], top: usize, frame: usize) -> Result<Self, i32> {
        let mut at = frame;
        let mut passed = 0;
        loop {
            let header = Header::read(words, top, at)?;
            if header.kind != RecordKind::Call {
                return Ok(Delimiter { at, header, passed });
            }
            at = header.parent;
            passed += 1;
        }
    }

    /// Byte offset from `base` of the first slot above the record.
    fn end(&self) -> usize {
        self.at + self.header.slots * SLOT
    }
}

/// Where a jump lands once its winders have run.
enum Landing<'gc> {
    /// The record at `at`, which a guard covers. A raise returns into it through `handler`, after the window shows
    /// `marks`, the marks of the frame that the record returns to, when they differ from the window's.
    Guard { at: usize, handler: u32, winders: Value<'gc>, marks: Option<u64> },
    /// The entry record at `at`, which a raise with no guard reaches.
    Uncaught { at: usize },
    /// The start record of the running coroutine, which a raise with no guard reaches.
    Failed,
    /// Closing (or resetting, when `renew != FALSE`) a coroutine once all its `after` winders have run.
    Closed { renew: Value<'gc> },
    /// The escape record at `at` of continuation `k`.
    Escape { at: usize, k: Gc<'gc, WasmContinuation> },
    /// The escape record at `at` of one-shot continuation `k`, whose records are in place below it. The escape record's
    /// return uses `k`.
    InPlace { at: usize, k: Gc<'gc, WasmContinuation> },
    /// A copy of continuation `k`'s records above `delimiter`. `once` is the one-shot continuation that `k` copies, which
    /// the jump uses.
    Reinstate { delimiter: Delimiter, k: Gc<'gc, WasmContinuation>, once: Option<Gc<'gc, WasmContinuation>> },
    /// A copy of one-shot continuation `k`'s records, which lie in place on another program's segment, above `delimiter`.
    Borrow { delimiter: Delimiter, k: Gc<'gc, WasmContinuation> },
    /// A throw that cannot happen: it raises `fault` instead.
    Refused(Fault),
}

impl<'gc> Landing<'gc> {
    /// Returns the winders that the jump runs to before it lands.
    fn winders(&self, mc: &Mutation<'gc>) -> Value<'gc> {
        match self {
            Landing::Guard { winders, .. } => *winders,
            // A run and a coroutine start with no winders.
            Landing::Uncaught { .. } | Landing::Failed | Landing::Closed { .. } | Landing::Refused(_) => Value::NULL,
            Landing::Escape { k, .. } | Landing::InPlace { k, .. } | Landing::Reinstate { k, .. } | Landing::Borrow { k, .. } => {
                k.winders(mc)
            }
        }
    }
}

/// One element of a winder chain: either a [`WasmWinder`] or a Scheme pair `(winder . parent)` built by `dynamic-wind`.
#[derive(Clone, Copy)]
struct WinderNode<'gc> {
    node: Value<'gc>,
    before: Value<'gc>,
    after: Value<'gc>,
    parent: Value<'gc>,
}

/// Decodes `at` as a winder chain element: either a [`WasmWinder`] or a Scheme pair `(WasmWinder . parent)` built by `dynamic-wind`.
fn winder_node<'gc>(mc: &Mutation<'gc>, at: Value<'gc>) -> Option<WinderNode<'gc>> {
    if let Some(w) = at.downcast::<WasmWinder>(mc) {
        return Some(WinderNode { node: at, before: w.before(mc), after: w.after(mc), parent: w.parent(mc) });
    }
    let cell = Pair::of(at)?;
    let w = cell.head(mc).downcast::<WasmWinder>(mc)?;
    Some(WinderNode { node: at, before: w.before(mc), after: w.after(mc), parent: cell.tail(mc) })
}

/// One thunk that a jump runs: `before` or `after` of a winder, called with the window's winders at `during`. When it
/// returns, the jump goes on with the winders at `after`.
struct Step<'gc> {
    thunk: Value<'gc>,
    during: Value<'gc>,
    after: Value<'gc>,
}

/// Makes an error object for `fault`, as the VM raises it.
fn fault_condition<'gc>(mc: &Mutation<'gc>, fault: Fault) -> Result<Value<'gc>, i32> {
    note_allocated(MADE);
    let failure = mc.frozen(Failure { fault, operation: None }).map_err(code)?;
    let made = Condition::new(mc, failure, Value::VOID, Value::NULL, Value::FALSE).map_err(code)?;
    Ok(Value::object(mc, made))
}

/// Makes a jump of `kind` to `target` that delivers `value`, with `list` when `value` is `VALUES`.
fn make_jump<'gc>(mc: &Mutation<'gc>, kind: JumpKind, target: Value<'gc>, value: Value<'gc>, list: Value<'gc>) -> Result<Gc<'gc, WasmJump>, i32> {
    note_allocated(MADE);
    WasmJump::new(mc, kind as u32, target, value, list).map_err(code)
}

/// Makes a raise of `raised`.
fn make_raise<'gc>(mc: &Mutation<'gc>, raised: Value<'gc>) -> Result<Gc<'gc, WasmJump>, i32> {
    make_jump(mc, JumpKind::Raise, raised, raised, Value::NULL)
}

/// Returns the fault that [`raise_fault`] raises for `code`, or the status that ends the run for a fault that no guard
/// may catch.
fn fault_of(code: i32) -> Result<Fault, i32> {
    let fault = if code == REFUSED_FAULT {
        REFUSED.get().ok_or(ERR_INVALID_ARG)?
    } else if code < 0 {
        let kind = usize::try_from(-(code + 2)).map_err(|_| ERR_INVALID_ARG)?;
        simple_fault(kind).ok_or(ERR_INVALID_ARG)?
    } else {
        status_fault(code)
    };
    if fault.is_fatal() {
        let status = if fault == Fault::OutOfFuel {
            ERR_OUT_OF_WORK
        } else if fault == Fault::OutOfMemory || fault == Fault::NeedsCollection {
            ERR_OUT_OF_MEMORY
        } else {
            ERR_INVALID_ARG
        };
        return Err(status);
    }
    Ok(fault)
}

/// Returns the fault of kind `kind`, an index into [`Fault::KINDS`], for every fault kind.
fn simple_fault(kind: usize) -> Option<Fault> {
    use ragwort_common_types::num::NumError;
    use ragwort_common_types::string::StrError;
    const ALL: [Fault; 27] = [
        Fault::Malformed,
        Fault::OutOfMemory,
        Fault::WrongType,
        Fault::OutOfRange,
        Fault::Immutable,
        Fault::Arity,
        Fault::NotProcedure,
        Fault::Unbound,
        Fault::Finished,
        Fault::OutOfFuel,
        Fault::Error,
        Fault::NotPending,
        Fault::Num(NumError::DivideByZero),
        Fault::Num(NumError::NoExactValue),
        Fault::Num(NumError::NotInteger),
        Fault::Str(StrError::TooLong),
        Fault::Syntax,
        Fault::Keyword,
        Fault::Str(StrError::NotUtf8),
        Fault::ValueCount,
        Fault::ContinuationUsed,
        Fault::NoField,
        Fault::NoCoroutine,
        Fault::Cancelled,
        Fault::CheckedField,
        Fault::NotBuilt,
        Fault::ImproperList,
    ];
    ALL.into_iter().find(|&fault| fault.kind() == kind)
}

/// Returns the fault of a runtime call that failed with `status`: the intrinsic's own when the call was `gc_intrinsic`.
fn status_fault(status: i32) -> Fault {
    if let Some(fault) = crate::intrinsics::last_fault_value()
        && fault.code() == status
    {
        return fault;
    }
    if status == ERR_TYPE {
        Fault::WrongType
    } else if status == ERR_OUT_OF_BOUNDS || status == crate::ERR_NOT_FOUND {
        Fault::OutOfRange
    } else if status == crate::ERR_IMMUTABLE {
        Fault::Immutable
    } else if status == ERR_OUT_OF_MEMORY {
        Fault::OutOfMemory
    } else if status == ERR_OUT_OF_WORK {
        Fault::OutOfFuel
    } else {
        Fault::Malformed
    }
}

impl Stacks {
    /// Returns the running segment's words, the slots in use, and the running coroutine.
    fn running<'gc>(&self, mc: &Mutation<'gc>) -> Result<(&'gc [Cell<u64>], usize), i32> {
        let top = self.used()?;
        let (segment, _) = self.place(mc, Value::from_bits(self.current)).ok_or(ERR_INVALID_ARG)?;
        Ok((segment.item_slots::<slot::u64>(mc).words(), top))
    }

    /// Writes a record of `kind` at `sp` that returns into function `resume`, holding `values` after its header, and makes
    /// it the top record. With `marked`, a return into it restores the current marks. Grows the segment when it is full.
    /// Returns the record's offset.
    fn push_record<'gc>(&mut self, mc: &Mutation<'gc>, resume: u32, kind: RecordKind, marked: bool, values: &[Value<'gc>]) -> Result<usize, i32> {
        let slots = RECORD_HEADER_SLOTS as usize + values.len();
        let (words, top) = self.running(mc)?;
        if top + slots > words.len() {
            self.grow(mc, slots)?;
        }
        let (words, top) = self.running(mc)?;
        let flag = if marked {
            RECORD_MARKED
        } else {
            0
        };
        let frame = self.window.frame.get() as u64;
        word(words, top + RECORD_LINK as usize / SLOT)?.set(frame | flag | u64::from(resume) << RECORD_RESUME_SHIFT);
        word(words, top + RECORD_SIZE as usize / SLOT)?.set(kind.size_word(slots as u32));
        word(words, top + RECORD_MARKS as usize / SLOT)?.set(self.window.marks.get());
        for (index, value) in values.iter().enumerate() {
            word(words, top + RECORD_HEADER_SLOTS as usize + index)?.set(value.to_bits());
        }
        let at = top * SLOT;
        self.window.frame.set(at);
        self.window.sp.set(self.window.sp.get() + slots * SLOT);
        Ok(at)
    }

    /// Makes the record at `at`, `slots` long, the top record, as a return into it expects.
    fn cut_to(&self, at: usize, slots: usize) {
        self.window.frame.set(at);
        self.window.sp.set(self.window.base.get() + at + slots * SLOT);
    }

    fn capture<'gc>(&mut self, mc: &Mutation<'gc>, kind: ContinuationKind) -> Result<Value<'gc>, i32> {
        let winders = Value::from_bits(self.window.winders.get());
        let marks = Value::from_bits(self.window.marks.get());
        let owner = Value::from_bits(self.current);
        if kind == ContinuationKind::Escape {
            note_allocated(MADE);
            let made =
                WasmContinuation::new(mc, winders, marks, owner, 0, 0, 0, kind as u32, false, Value::FALSE, 0, 0, Value::VOID).map_err(code)?;
            let k = Value::object(mc, made);
            let at = self.push_record(mc, support(Support::EscapeExit)?, RecordKind::Call, true, &[k])?;
            made.set_top(mc, offset_word(at)?);
            return Ok(k);
        }
        let (words, top) = self.running(mc)?;
        let frame = self.window.frame.get();
        if kind == ContinuationKind::OneShot {
            // When there are no call records above the delimiter (tail `call/1cc` at the base), returning does not
            // invalidate the continuation; only calling it twice fails.
            if Header::read(words, top, frame)?.kind != RecordKind::Call {
                let found = Delimiter::find(words, top, frame)?;
                let start = found.end();
                if frame != found.at || top != start / SLOT {
                    return Err(ERR_OUT_OF_BOUNDS);
                }
                note_allocated(MADE * 2);
                let empty = WasmContinuation::new(
                    mc,
                    winders,
                    marks,
                    owner,
                    0,
                    offset_word(start)?,
                    offset_word(found.at)?,
                    ContinuationKind::Full as u32,
                    false,
                    Value::FALSE,
                    0,
                    0,
                    Value::VOID,
                )
                .map_err(code)?;
                let made = WasmContinuation::new(
                    mc,
                    winders,
                    marks,
                    owner,
                    0,
                    0,
                    0,
                    kind as u32,
                    false,
                    Value::object(mc, empty),
                    0,
                    0,
                    Value::VOID,
                )
                .map_err(code)?;
                return Ok(Value::object(mc, made));
            }
            // The records stay where they are, so capturing copies nothing and costs the same at any depth. The escape
            // record above the caller's uses the continuation when `call/1cc` returns.
            note_allocated(MADE);
            let below = offset_word(self.one_shot)?;
            let made =
                WasmContinuation::new(mc, winders, marks, owner, 0, 0, 0, kind as u32, false, Value::FALSE, below, 0, Value::VOID).map_err(code)?;
            let k = Value::object(mc, made);
            let at = self.push_record(mc, support(Support::EscapeExit)?, RecordKind::Call, true, &[k])?;
            made.set_top(mc, offset_word(at)?);
            self.one_shot = at;
            return Ok(k);
        }
        let found = Delimiter::find(words, top, frame)?;
        let start = found.end();
        let (count, top_offset) = if frame < start {
            if frame != found.at || top != start / SLOT {
                return Err(ERR_OUT_OF_BOUNDS);
            }
            (0, 0)
        } else {
            (top - start / SLOT, offset_word(frame - start)?)
        };
        // Copying costs one unit a slot, and the walk one a record.
        mc.spend_work((count + found.passed) as u64).map_err(code)?;
        note_allocated(count * SLOT + MADE);
        let start_offset = offset_word(start)?;
        let delimiter = offset_word(found.at)?;
        let made = WasmContinuation::new(
            mc,
            winders,
            marks,
            owner,
            top_offset,
            start_offset,
            delimiter,
            kind as u32,
            false,
            Value::FALSE,
            0,
            count,
            Value::VOID,
        )
        .map_err(code)?;
        if count > 0 {
            let (segment, _) = self.place(mc, owner).ok_or(ERR_INVALID_ARG)?;
            let source = segment.slots(mc).slice(start / SLOT..top).ok_or(ERR_OUT_OF_BOUNDS)?;
            made.items(mc).copy_from(mc, source);
        }
        Ok(Value::object(mc, made))
    }

    /// Returns the one-shot continuation of the escape record at byte offset `at` of `words`, of which the first `top` are
    /// in use. Fails with [`ERR_OUT_OF_BOUNDS`] if there is none.
    fn one_shot_at<'gc>(mc: &Mutation<'gc>, words: &[Cell<u64>], top: usize, at: usize) -> Result<Gc<'gc, WasmContinuation>, i32> {
        let header = Header::read(words, top, at)?;
        if header.kind != RecordKind::Call || support(Support::EscapeExit) != Ok(header.resume) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let held = Value::from_bits(word(words, at / SLOT + ESCAPE_CONTINUATION as usize)?.get());
        let k = held.downcast::<WasmContinuation>(mc).ok_or(ERR_OUT_OF_BOUNDS)?;
        if k.kind(mc) != ContinuationKind::OneShot as u32 {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(k)
    }

    /// Copies the records of one-shot continuation `k`, which lie in place below its escape record at byte offset `at` of
    /// `segment`, into a new full continuation.
    fn copy_one_shot<'gc>(
        mc: &Mutation<'gc>,
        segment: Gc<'gc, Segment>,
        at: usize,
        k: Gc<'gc, WasmContinuation>,
    ) -> Result<Gc<'gc, WasmContinuation>, i32> {
        let words = segment.item_slots::<slot::u64>(mc).words();
        // The records below the escape record end where it starts.
        let end = at / SLOT;
        let caller = Header::read(words, end + ESCAPE_RECORD_SLOTS as usize, at)?.parent;
        let found = Delimiter::find(words, end, caller)?;
        let start = found.end();
        if caller < start {
            return Err(ERR_INVALID_ARG);
        }
        let count = end - start / SLOT;
        // Copying costs one unit a slot, and the walk one a record.
        mc.spend_work((count + found.passed) as u64).map_err(code)?;
        note_allocated(count * SLOT + MADE);
        let made = WasmContinuation::new(
            mc,
            k.winders(mc),
            k.marks(mc),
            k.owner(mc),
            offset_word(caller - start)?,
            offset_word(start)?,
            offset_word(found.at)?,
            ContinuationKind::Full as u32,
            false,
            Value::FALSE,
            0,
            count,
            Value::VOID,
        )
        .map_err(code)?;
        let source = segment.slots(mc).slice(start / SLOT..end).ok_or(ERR_OUT_OF_BOUNDS)?;
        made.items(mc).copy_from(mc, source);
        Ok(made)
    }

    /// Before a jump cuts the records above byte offset `keep` from the running stack, copies the records of every unused
    /// one-shot continuation whose escape record lies above it, so the continuation still works once they are gone.
    fn keep_one_shots<'gc>(&mut self, mc: &Mutation<'gc>, keep: usize) -> Result<(), i32> {
        while self.one_shot > keep {
            let at = self.one_shot;
            let (words, top) = self.running(mc)?;
            let k = Self::one_shot_at(mc, words, top, at)?;
            self.one_shot = k.below(mc) as usize;
            if !k.used(mc) && k.copy(mc) == Value::FALSE {
                let (segment, _) = self.place(mc, Value::from_bits(self.current)).ok_or(ERR_INVALID_ARG)?;
                let copy = Self::copy_one_shot(mc, segment, at, k)?;
                k.set_copy(mc, Value::object(mc, copy));
            }
        }
        Ok(())
    }

    /// Runs `jump` until it lands, or until it needs to call a winder's thunk. Returns the record to return the window's
    /// `value` into.
    fn jump<'gc>(&mut self, mc: &Mutation<'gc>, jump: Gc<'gc, WasmJump>) -> Result<i32, i32> {
        let mut jump = jump;
        loop {
            let landing = if jump.kind(mc) == JumpKind::Throw as u32 {
                self.throw_landing(mc, jump)?
            } else if jump.kind(mc) == JumpKind::Close as u32 {
                Landing::Closed { renew: jump.delivered(mc) }
            } else {
                self.raise_landing(mc)?
            };
            if let Landing::Refused(fault) = landing {
                jump = make_raise(mc, fault_condition(mc, fault)?)?;
                continue;
            }
            if let Some(step) = self.wind_step(mc, landing.winders(mc))? {
                return self.run_thunk(mc, jump, step);
            }
            if let Some(at) = self.land(mc, jump, landing)? {
                return i32::try_from(at).map_err(|_| ERR_OUT_OF_BOUNDS);
            }
        }
    }

    fn throw_landing<'gc>(&self, mc: &Mutation<'gc>, jump: Gc<'gc, WasmJump>) -> Result<Landing<'gc>, i32> {
        let Some(k) = jump.target(mc).downcast::<WasmContinuation>(mc) else {
            return Ok(Landing::Refused(Fault::NotProcedure));
        };
        if k.used(mc) {
            return Ok(Landing::Refused(Fault::ContinuationUsed));
        }
        let (words, top) = self.running(mc)?;
        let kind = k.kind(mc);
        if kind == ContinuationKind::Full as u32 {
            let delimiter = Delimiter::find(words, top, self.window.frame.get())?;
            return Ok(Landing::Reinstate { delimiter, k, once: None });
        }
        if kind == ContinuationKind::OneShot as u32 {
            if let Some(copy) = k.copy(mc).downcast::<WasmContinuation>(mc) {
                let delimiter = Delimiter::find(words, top, self.window.frame.get())?;
                return Ok(Landing::Reinstate { delimiter, k: copy, once: Some(k) });
            }
            if k.owner(mc).to_bits() != self.current {
                let delimiter = Delimiter::find(words, top, self.window.frame.get())?;
                return Ok(Landing::Borrow { delimiter, k });
            }
        }
        // The escape record is still where `call/ec` or `call/1cc` wrote it, so its call has not returned.
        let at = k.top(mc) as usize;
        let held = Header::read(words, top, at).is_ok_and(|header| {
            header.kind == RecordKind::Call
                && support(Support::EscapeExit) == Ok(header.resume)
                && words.get(at / SLOT + ESCAPE_CONTINUATION as usize).map(Cell::get) == Some(Value::object(mc, k).to_bits())
        });
        if k.owner(mc).to_bits() != self.current || !held {
            return Ok(Landing::Refused(Fault::ContinuationUsed));
        }
        if kind == ContinuationKind::OneShot as u32 {
            return Ok(Landing::InPlace { at, k });
        }
        Ok(Landing::Escape { at, k })
    }

    fn raise_landing<'gc>(&self, mc: &Mutation<'gc>) -> Result<Landing<'gc>, i32> {
        let (words, top) = self.running(mc)?;
        let winders = Value::from_bits(self.window.winders.get());
        let mut at = self.window.frame.get();
        let mut marks = None;
        loop {
            let header = Header::read(words, top, at)?;
            // Searching costs one unit a record, as in the VM.
            mc.spend_work(1).map_err(code)?;
            if header.kind.is_entry() {
                return Ok(Landing::Uncaught { at });
            }
            if header.kind == RecordKind::Start {
                return Ok(Landing::Failed);
            }
            let guard = GUARDS.with(|guards| guards.borrow().get(&header.resume).copied());
            if let Some(guard) = guard {
                let saved = match guard.winders {
                    Some(slot) => Value::from_bits(word(words, at / SLOT + slot)?.get()),
                    None => winders,
                };
                // A guard inside a winder that the raise leaves is passed over, as in the VM.
                if Self::is_tail(mc, saved, winders)? {
                    return Ok(Landing::Guard { at, handler: guard.handler, winders: saved, marks });
                }
            }
            if header.marks.is_some() {
                marks = header.marks;
            }
            at = header.parent;
        }
    }

    /// Returns whether the winder chain `tail` is `chain` or one of its parents.
    fn is_tail<'gc>(mc: &Mutation<'gc>, tail: Value<'gc>, chain: Value<'gc>) -> Result<bool, i32> {
        let mut at = chain;
        loop {
            if at == tail {
                return Ok(true);
            }
            let Some(winder) = winder_node(mc, at) else {
                return Ok(false);
            };
            mc.spend_work(1).map_err(code)?;
            at = winder.parent;
        }
    }

    /// Returns the winders of chain `chain`, innermost first. Fails with [`ERR_TYPE`] for a chain that does not end in
    /// the empty list.
    fn winder_list<'gc>(mc: &Mutation<'gc>, chain: Value<'gc>) -> Result<Vec<WinderNode<'gc>>, i32> {
        let mut list = Vec::new();
        let mut at = chain;
        while at != Value::NULL {
            let winder = winder_node(mc, at).ok_or(ERR_TYPE)?;
            mc.spend_work(1).map_err(code)?;
            list.push(winder);
            at = winder.parent;
        }
        Ok(list)
    }

    /// Returns the next thunk on the way from the window's winders to `target`: the `after` of the innermost winder that
    /// `target` lacks, or else the `before` of the outermost winder that the window lacks. `None` when they are the same.
    fn wind_step<'gc>(&self, mc: &Mutation<'gc>, target: Value<'gc>) -> Result<Option<Step<'gc>>, i32> {
        let current = Value::from_bits(self.window.winders.get());
        if current == target {
            return Ok(None);
        }
        let from = Self::winder_list(mc, current)?;
        let to = Self::winder_list(mc, target)?;
        let mut common = 0;
        while common < from.len() && common < to.len() && from[from.len() - 1 - common].node == to[to.len() - 1 - common].node {
            common += 1;
        }
        if from.len() > common {
            let winder = from[0];
            return Ok(Some(Step { thunk: winder.after, during: winder.parent, after: winder.parent }));
        }
        let winder = to[to.len() - 1 - common];
        Ok(Some(Step { thunk: winder.before, during: winder.parent, after: winder.node }))
    }

    /// Validates that `winders` is a proper winder chain (accepting both `WasmWinder` and Scheme lists of `Winder`s) and
    /// installs it as the running program's winders.
    fn set_winders<'gc>(&self, mc: &Mutation<'gc>, winders: Value<'gc>) -> Result<i32, i32> {
        let current = Value::from_bits(self.window.winders.get());
        if winders == Value::NULL || winders == current {
            self.window.winders.set(winders.to_bits());
            return Ok(OK);
        }
        if winder_node(mc, winders).is_some_and(|w| w.parent == current)
            || winder_node(mc, current).is_some_and(|w| w.parent == winders)
        {
            self.window.winders.set(winders.to_bits());
            return Ok(OK);
        }
        let mut at = winders;
        while at != Value::NULL {
            let winder = winder_node(mc, at).ok_or(ERR_TYPE)?;
            mc.spend_work(1).map_err(code)?;
            at = winder.parent;
        }
        self.window.winders.set(winders.to_bits());
        Ok(OK)
    }

    /// Calls `step`'s thunk on top of the stack: a wind record that goes on with `jump` when the thunk returns, and an
    /// apply record above it that calls the thunk. Returns the apply record.
    fn run_thunk<'gc>(&mut self, mc: &Mutation<'gc>, jump: Gc<'gc, WasmJump>, step: Step<'gc>) -> Result<i32, i32> {
        self.push_record(mc, support(Support::Wind)?, RecordKind::Call, false, &[Value::object(mc, jump), step.after])?;
        self.window.winders.set(step.during.to_bits());
        let at = self.push_record(mc, support(Support::Apply)?, RecordKind::Call, false, &[step.thunk, Value::NULL])?;
        self.window.value.set(Value::VOID.to_bits());
        i32::try_from(at).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Lands `jump`: cuts the stack to its record and leaves the value to deliver in the window. Returns the record, or
    /// `None` when the jump goes on in the resumer of a coroutine that the raise ended.
    fn land<'gc>(&mut self, mc: &Mutation<'gc>, jump: Gc<'gc, WasmJump>, landing: Landing<'gc>) -> Result<Option<usize>, i32> {
        // Every landing cuts the records above the one it keeps.
        let keep = match &landing {
            Landing::Guard { at, .. } | Landing::Uncaught { at } | Landing::Escape { at, .. } | Landing::InPlace { at, .. } => *at,
            Landing::Reinstate { delimiter, .. } | Landing::Borrow { delimiter, .. } => delimiter.at,
            Landing::Failed | Landing::Closed { .. } => 0,
            Landing::Refused(_) => return Err(ERR_INVALID_ARG),
        };
        self.keep_one_shots(mc, keep)?;
        let (words, top) = self.running(mc)?;
        let at = match landing {
            Landing::Guard { at, handler, marks, .. } => {
                let header = Header::read(words, top, at)?;
                let link = word(words, at / SLOT + RECORD_LINK as usize / SLOT)?;
                link.set(link.get() & !(u64::from(u32::MAX) << RECORD_RESUME_SHIFT) | u64::from(handler) << RECORD_RESUME_SHIFT);
                if let Some(marks) = marks {
                    self.window.marks.set(marks);
                }
                self.cut_to(at, header.slots);
                at
            }
            Landing::Uncaught { at } => {
                let header = Header::read(words, top, at)?;
                let link = word(words, at / SLOT + RECORD_LINK as usize / SLOT)?;
                let resume = support(Support::RaiseToHost)?;
                link.set(link.get() & !(u64::from(u32::MAX) << RECORD_RESUME_SHIFT) | u64::from(resume) << RECORD_RESUME_SHIFT);
                self.cut_to(at, header.slots);
                at
            }
            Landing::Failed => {
                // If an `after` thunk failed while `co/reset` was closing this coroutine, still reset its body.
                let co = Value::from_bits(self.current).downcast::<WasmCoroutine>(mc);
                let renew = co.filter(|c| c.state(mc) == CORO_CLOSING).map_or(Value::FALSE, |c| c.proc(mc));
                self.leave(mc, CORO_FAILED)?;
                if let Some(co) = co
                    && renew != Value::FALSE
                {
                    self.reset_coroutine_body(mc, co, renew)?;
                }
                return Ok(None);
            }
            Landing::Closed { renew } => {
                let co_val = Value::from_bits(self.current);
                let co = co_val.downcast::<WasmCoroutine>(mc).ok_or(ERR_INVALID_ARG)?;
                let resumer_frame = self.leave(mc, CORO_DEAD)? as usize;
                let returned = if renew != Value::FALSE {
                    self.reset_coroutine_body(mc, co, renew)?;
                    co_val
                } else {
                    Value::VOID
                };
                self.window.value.set(returned.to_bits());
                return Ok(Some(resumer_frame));
            }
            Landing::Escape { at, k } => {
                k.set_used(mc, true);
                self.cut_to(at, ESCAPE_RECORD_SLOTS as usize);
                at
            }
            // The escape record's return uses the continuation.
            Landing::InPlace { at, .. } => {
                self.cut_to(at, ESCAPE_RECORD_SLOTS as usize);
                at
            }
            Landing::Reinstate { delimiter, k, once } => {
                if let Some(once) = once {
                    once.set_used(mc, true);
                }
                self.install(mc, &delimiter, k)?
            }
            Landing::Borrow { delimiter, k } => {
                let (segment, _) = self.place(mc, k.owner(mc)).ok_or(ERR_INVALID_ARG)?;
                let copy = Self::copy_one_shot(mc, segment, k.top(mc) as usize, k)?;
                k.set_used(mc, true);
                self.install(mc, &delimiter, copy)?
            }
            Landing::Refused(_) => return Err(ERR_INVALID_ARG),
        };
        self.window.value.set(jump.delivered(mc).to_bits());
        if jump.delivered(mc) == Value::VALUES {
            self.window.values.set(jump.list(mc).to_bits());
        }
        Ok(Some(at))
    }

    /// Replaces the records above `delimiter` with a copy of continuation `k`'s and shows its marks. Returns its top
    /// record.
    fn install<'gc>(&mut self, mc: &Mutation<'gc>, delimiter: &Delimiter, k: Gc<'gc, WasmContinuation>) -> Result<usize, i32> {
        let items = k.items(mc);
        if items.is_empty() {
            mc.spend_work(delimiter.passed as u64).map_err(code)?;
            self.window.sp.set(self.window.base.get() + delimiter.end());
            self.window.frame.set(delimiter.at);
            self.window.marks.set(k.marks(mc).to_bits());
            return Ok(delimiter.at);
        }
        let (words, top) = self.running(mc)?;
        let first = delimiter.end() / SLOT;
        let items = k.items(mc);
        let end = first + items.len();
        // Copying costs one unit a slot, and the walk one a record.
        mc.spend_work((items.len() + delimiter.passed) as u64).map_err(code)?;
        if end > words.len() {
            self.grow(mc, end - top)?;
        }
        let (segment, _) = self.place(mc, Value::from_bits(self.current)).ok_or(ERR_INVALID_ARG)?;
        segment.slots(mc).slice(first..end).ok_or(ERR_OUT_OF_BOUNDS)?.copy_from(mc, items);
        // The copied records keep the offsets they had where they were captured. Each parent moves with them, and the
        // bottom one returns into this delimiter.
        let words = segment.item_slots::<slot::u64>(mc).words();
        let old_start = k.start(mc) as usize;
        let old_delimiter = k.delimiter(mc) as usize;
        let frame = delimiter.end() + k.top(mc) as usize;
        let mut at = frame;
        loop {
            let cell = word(words, at / SLOT + RECORD_LINK as usize / SLOT)?;
            let link = cell.get();
            let parent = (link & RECORD_PARENT_MASK) as usize;
            if parent == old_delimiter {
                cell.set(link & !RECORD_PARENT_MASK | delimiter.at as u64);
                break;
            }
            let moved = parent.checked_sub(old_start).ok_or(ERR_OUT_OF_BOUNDS)? + delimiter.end();
            if moved >= at {
                return Err(ERR_OUT_OF_BOUNDS);
            }
            cell.set(link & !RECORD_PARENT_MASK | moved as u64);
            at = moved;
        }
        self.window.sp.set(self.window.base.get() + end * SLOT);
        self.window.frame.set(frame);
        self.window.marks.set(k.marks(mc).to_bits());
        Ok(frame)
    }

    fn unwind_run<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<i32, i32> {
        loop {
            let (words, top) = self.running(mc)?;
            let found = Delimiter::find(words, top, self.window.frame.get())?;
            self.keep_one_shots(mc, found.at)?;
            let (words, _) = self.running(mc)?;
            if found.header.kind.is_entry() {
                let winders = word(words, found.at / SLOT + ENTRY_WINDERS as usize)?.get();
                self.window.sp.set(self.window.base.get() + found.at);
                self.window.frame.set(found.header.parent);
                if let Some(marks) = found.header.marks {
                    self.window.marks.set(marks);
                }
                self.window.winders.set(winders);
                return Ok(OK);
            }
            // A start record: the coroutine's body did not return, and it cannot go on.
            self.leave(mc, CORO_DEAD)?;
        }
    }

    /// Sets mark `key` to `value` for the running frame, whose own marks lie above those of its top record. Replaces the
    /// frame's own mark for `key` if it has one, so a loop that sets a mark in tail position runs in constant space.
    fn set_mark<'gc>(&mut self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<i32, i32> {
        let (words, top) = self.running(mc)?;
        let frame = self.window.frame.get();
        let header = Header::read(words, top, frame)?;
        let marks = Value::from_bits(self.window.marks.get());
        // A record without saved marks has seen no mark change while on top: the frame has none of its own yet. Code
        // above an entry or start record starts with no marks, so all of them are its own.
        let under = if header.kind != RecordKind::Call {
            Value::NULL
        } else {
            header.marks.map_or(marks, Value::from_bits)
        };
        let mut own = Vec::new();
        let mut at = marks;
        while at != under {
            let cell = Pair::of(at).ok_or(ERR_TYPE)?;
            own.push(Pair::of(cell.head(mc)).ok_or(ERR_TYPE)?);
            mc.spend_work(1).map_err(code)?;
            at = cell.tail(mc);
        }
        let pairs = Pairs::new(mc);
        let mut replaced = false;
        for mark in &own {
            if mark.head(mc) == key {
                replaced = true;
            }
        }
        let made = if replaced {
            note_allocated(own.len() * 2 * MADE);
            let mut list = under;
            for mark in own.iter().rev() {
                let kept = if mark.head(mc) == key {
                    value
                } else {
                    mark.tail(mc)
                };
                let pair = pairs.cons(mark.head(mc), kept).map_err(code)?.value(mc);
                list = pairs.cons(pair, list).map_err(code)?.value(mc);
            }
            list
        } else {
            note_allocated(2 * MADE);
            let pair = pairs.cons(key, value).map_err(code)?.value(mc);
            pairs.cons(pair, marks).map_err(code)?.value(mc)
        };
        if header.kind == RecordKind::Call && header.marks.is_none() {
            word(words, frame / SLOT + RECORD_MARKS as usize / SLOT)?.set(marks.to_bits());
            let link = word(words, frame / SLOT + RECORD_LINK as usize / SLOT)?;
            link.set(link.get() | RECORD_MARKED);
        }
        self.window.marks.set(made.to_bits());
        Ok(OK)
    }
}

/// Returns `pair` as a mark, a pair of key and value.
fn mark_of(pair: Value<'_>) -> Result<Pair<'_>, i32> {
    Pair::of(pair).ok_or(ERR_TYPE)
}

/// How a control call starts a jump.
#[derive(Clone, Copy)]
enum Begin {
    /// Throws value `value` to continuation `k`.
    Throw { k: u64, value: u64 },
    /// Raises `value`.
    Raise(u64),
    /// Raises an error object for a fault. See [`raise_fault`].
    Fault(i32),
    /// Goes on with a `WasmJump` after a winder's thunk returned.
    Resume(u64),
}

impl Begin {
    /// Makes the jump.
    fn jump<'gc>(self, mc: &Mutation<'gc>, stacks: &Stacks) -> Result<Gc<'gc, WasmJump>, i32> {
        match self {
            Begin::Throw { k, value } => {
                let value = Value::from_bits(value);
                let list = if value == Value::VALUES {
                    Value::from_bits(stacks.window.values.get())
                } else {
                    Value::NULL
                };
                make_jump(mc, JumpKind::Throw, Value::from_bits(k), value, list)
            }
            Begin::Raise(value) => make_raise(mc, Value::from_bits(value)),
            Begin::Fault(code) => make_raise(mc, fault_condition(mc, fault_of(code)?)?),
            Begin::Resume(jump) => Value::from_bits(jump).downcast::<WasmJump>(mc).ok_or(ERR_TYPE),
        }
    }
}

impl Runtime {
    /// Makes the jump that `begin` describes and runs it, and reports the record to return into.
    fn run_jump(&mut self, begin: Begin) -> i32 {
        let Runtime { arena, stacks, .. } = self;
        let result = arena.mutate(|mc| {
            let jump = begin.jump(mc, stacks)?;
            stacks.jump(mc, jump)
        });
        report(result)
    }
}

/// Throws `value` to continuation `k`: runs the winders between here and `k`, then returns `value` to `k`'s top record,
/// or to the record below an escape continuation's escape record. A used one-shot or escape continuation raises
/// `continuation-used`. With `value` `VALUES`, the window's `values` go along.
pub fn throw(k: u64, value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| rt.run_jump(Begin::Throw { k, value }))
}

/// Raises `value`: runs the winders between here and the nearest guard, then returns `value` into the guard's record
/// through its handler. With no guard in the run, the entry record returns to the host with `STATUS_RAISED`; with none in
/// a coroutine, the coroutine dies and the raise goes on in its resumer.
pub fn raise(value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| rt.run_jump(Begin::Raise(value)))
}

/// Raises an error object for a fault, as the VM raises its faults: for `code >= 0`, the fault of a runtime call that
/// failed with status `code`; for `-1`, the fault of the last [`call_target`] or [`apply_target`] that refused; for
/// `-(kind + 2)`, the fault of kind `kind`, an index into `Fault::KINDS`, for kinds that need no detail. A fault that no
/// guard may catch, such as running out of memory, fails with its status instead.
pub fn raise_fault(code: i32) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| rt.run_jump(Begin::Fault(code)))
}

/// Goes on with `jump` after a winder's thunk returned. The support module's wind function calls it.
pub fn jump(jump: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| rt.run_jump(Begin::Resume(jump)))
}

/// Captures a continuation of kind `kind`, a `ContinuationKind`. The caller has written its own record first, so the
/// continuation returns into it.
///
/// - `Full` copies the records above the delimiter: the run's entry record or the coroutine's start record.
/// - `OneShot` copies them too, then writes an escape record above the caller's, so the return of `call/1cc` uses it.
/// - `Escape` copies nothing and writes an escape record, which marks it used when `call/ec` returns.
///
/// The caller then calls the procedure with the continuation as a tail call, so it returns into the top record.
pub fn capture(kind: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let kind = if kind == ContinuationKind::Full as u32 {
                ContinuationKind::Full
            } else if kind == ContinuationKind::OneShot as u32 {
                ContinuationKind::OneShot
            } else if kind == ContinuationKind::Escape as u32 {
                ContinuationKind::Escape
            } else {
                return Err(ERR_INVALID_ARG);
            };
            stacks.capture(mc, kind).map(Value::to_bits)
        });
        report_value(result)
    })
}

/// Writes an apply record that calls `procedure` with the arguments in list `arguments`, and returns its offset, with
/// `#<void>` at the window's `value` to return into it. Compiled code calls this for a call that goes through the support
/// module's `Apply`: one that [`call_target`] answers with `-3`, or one of more than `PARAMS_MAX` arguments.
pub fn apply(procedure: u64, arguments: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let values = [Value::from_bits(procedure), Value::from_bits(arguments)];
            let at = stacks.push_record(mc, support(Support::Apply)?, RecordKind::Call, false, &values)?;
            stacks.window.value.set(Value::VOID.to_bits());
            i32::try_from(at).map_err(|_| ERR_OUT_OF_BOUNDS)
        });
        report(result)
    })
}

/// Like [`apply`], for a spread `(rg/req/apply apply procedure args-list)` call where `args_list` holds the leading
/// arguments followed by the final argument list. Unpacks the final element onto the leading arguments, charging work
/// and memory, and writes an apply record. Raises `improper-list` or `arity` on a malformed `args_list`.
pub fn apply_spread(procedure: u64, args_list: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let mut items = ScratchVec::new(mc);
            let mut at = Value::from_bits(args_list);
            while let Some(cell) = Pair::of(at) {
                mc.spend_work(1).map_err(code)?;
                items.push(cell.head(mc)).map_err(code)?;
                at = cell.tail(mc);
            }
            if at != Value::NULL {
                let jump = make_raise(mc, fault_condition(mc, Fault::ImproperList)?)?;
                return stacks.jump(mc, jump);
            }
            let Some(mut combined) = items.pop() else {
                let jump = make_raise(mc, fault_condition(mc, Fault::Arity)?)?;
                return stacks.jump(mc, jump);
            };
            let pairs = Pairs::new(mc);
            note_allocated(items.len().saturating_mul(MADE));
            for value in items.iter().rev() {
                mc.spend_work(1).map_err(code)?;
                combined = pairs.cons(*value, combined).map_err(code)?.value(mc);
            }
            let values = [Value::from_bits(procedure), combined];
            let offset = stacks.push_record(mc, support(Support::Apply)?, RecordKind::Call, false, &values)?;
            stacks.window.value.set(Value::VOID.to_bits());
            i32::try_from(offset).map_err(|_| ERR_OUT_OF_BOUNDS)
        });
        report(result)
    })
}

/// Marks continuation `k` used: the call of `call/ec` or `call/1cc` that made it returned into its escape record at byte
/// offset `record`. The support module's escape function calls it. Returns `1` for a one-shot continuation that was used
/// already, whose records the return must not go on into: the escape function raises `continuation-used`.
pub fn escape_done(k: u64, record: u32) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let made = Value::from_bits(k).downcast::<WasmContinuation>(mc).ok_or(ERR_TYPE)?;
            if made.kind(mc) == ContinuationKind::OneShot as u32 {
                // The record is the running program's innermost one-shot escape record, unless it is a copy.
                if stacks.one_shot == record as usize {
                    stacks.one_shot = made.below(mc) as usize;
                }
                if made.used(mc) {
                    return Ok(USED);
                }
            }
            made.set_used(mc, true);
            Ok(OK)
        });
        report(result)
    })
}

/// Ends a run that returned `ERROR_SENTINEL` with a status other than `STATUS_PAUSED` or `STATUS_RAISED`: marks dead each
/// coroutine that the run entered and did not leave, moves back to the segment of the innermost entry record, and lowers
/// `sp` and `frame` below it, restoring the marks and winders of the code that entered. Fails with
/// [`ERR_OUT_OF_BOUNDS`] if there is no entry record.
pub fn unwind_run() -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| stacks.unwind_run(mc));
        report(result)
    })
}

/// Validates that `winders` is a proper winder chain and sets the running program's winders to it.
pub fn set_winders(winders: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| stacks.set_winders(mc, Value::from_bits(winders)));
        report(result)
    })
}

/// Sets continuation mark `key` to `value` for the running frame. See `ABI.md`, section 4.15.
pub fn set_mark(key: u64, value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| stacks.set_mark(mc, Value::from_bits(key), Value::from_bits(value)));
        report(result)
    })
}

/// Returns the value of the nearest continuation mark for `key`, or `default` if there is none.
pub fn mark_value(key: u64, default: u64) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let key = Value::from_bits(key);
            let mut at = Value::from_bits(stacks.window.marks.get());
            while let Some(cell) = Pair::of(at) {
                let mark = mark_of(cell.head(mc))?;
                if mark.head(mc) == key {
                    return Ok(mark.tail(mc).to_bits());
                }
                mc.spend_work(STEP_WORK).map_err(code)?;
                at = cell.tail(mc);
            }
            Ok(default)
        });
        report_value(result)
    })
}

/// Returns the values that `value` stands for, as a list: the window's `values` for `VALUES`, else the one value.
pub fn values_list(value: u64) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            if value == Value::VALUES.to_bits() {
                return Ok(stacks.window.values.get());
            }
            note_allocated(MADE);
            let made = Pairs::new(mc).cons(Value::from_bits(value), Value::NULL).map_err(code)?;
            Ok(made.value(mc).to_bits())
        });
        report_value(result)
    })
}

/// Returns the funcref-table index of closure `procedure` for a call with `count` arguments in Wasm parameters, `-1` for a
/// continuation called with one argument, whose call is a throw, `-3` for a call that goes through the support module's
/// `Apply` with its arguments in a list (a closure with a rest list or more than `PARAMS_MAX` parameters, or a
/// continuation called with another count), or `-2` when the call cannot happen: then [`raise_fault`] with `-1` raises its
/// fault.
pub fn call_target(procedure: u64, count: u32) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        rt.arena.mutate(|mc| {
            set_last_error(OK);
            let procedure = Value::from_bits(procedure);
            let count = count as usize;
            if let Some(closure) = procedure.downcast::<WasmClosure>(mc) {
                let takes = Takes::of(closure.arity(mc));
                if !takes.fits(count) {
                    return refuse(Fault::Arity);
                }
                if takes.through_apply() {
                    return THROUGH_APPLY;
                }
                return i32::try_from(closure.func_idx(mc)).unwrap_or(-2);
            }
            if let Some(closure) = procedure.downcast::<WasmCaseClosure>(mc) {
                let Some((func_idx, takes)) = matching_clause(mc, closure, count) else {
                    return refuse(Fault::Arity);
                };
                if takes.through_apply() {
                    return THROUGH_APPLY;
                }
                return i32::try_from(func_idx).unwrap_or(-2);
            }
            if procedure.downcast::<KeywordProcedure>(mc).is_some() {
                return THROUGH_APPLY;
            }
            if procedure.downcast::<WasmContinuation>(mc).is_some() {
                if count == 1 {
                    return -1;
                }
                return THROUGH_APPLY;
            }
            refuse(Fault::NotProcedure)
        })
    })
}

/// Like [`call_target`], for a call with the arguments in list `arguments`, of any length: for a closure or
/// `case-lambda` closure, returns its funcref-table index, with the count of arguments that it takes as parameters
/// shifted by 32, and bit 40 set when its last parameter takes the others as a list.
///
/// Negative results:
/// - `-1`: continuation throw (`procedure` with `arguments`)
/// - `-2`: refused fault (raise via `gc_raise_fault(-1)`)
/// - `-3`: custom `Condition` placed in `Window.value` (raise via `gc_raise`)
/// - `-4`: unwrapped `(procedure, arguments)` placed in `Window.value` and `Window.values` (retry `apply_target`)
pub fn apply_target(procedure: u64, arguments: u64) -> i64 {
    with_arena_mut(-i64::from(crate::ERR_NOT_INITIALIZED), |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let mut count = 0;
            let mut at = Value::from_bits(arguments);
            while let Some(cell) = Pair::of(at) {
                mc.spend_work(1).map_err(code)?;
                count += 1;
                at = cell.tail(mc);
            }
            if at != Value::NULL {
                return Ok(i64::from(refuse(Fault::ImproperList)));
            }
            let procedure = Value::from_bits(procedure);
            if let Some(closure) = procedure.downcast::<WasmClosure>(mc) {
                let takes = Takes::of(closure.arity(mc));
                if !takes.fits(count) {
                    return Ok(i64::from(refuse(Fault::Arity)));
                }
                return Ok(pack_apply_target(closure.func_idx(mc), takes));
            }
            if let Some(closure) = procedure.downcast::<WasmCaseClosure>(mc) {
                let Some((func_idx, takes)) = matching_clause(mc, closure, count) else {
                    return Ok(i64::from(refuse(Fault::Arity)));
                };
                return Ok(pack_apply_target(func_idx, takes));
            }
            if let Some(callee) = procedure.downcast::<KeywordProcedure>(mc) {
                mc.spend_work(1).map_err(code)?;
                let plain = callee.plain(mc);
                if plain != Value::FALSE {
                    if untaken(mc, plain, 0, count) {
                        let cond = keyword_arity_condition(mc, callee, count)?;
                        stacks.window.value.set(cond.to_bits());
                        return Ok(APPLY_RAISE_CONDITION);
                    }
                    stacks.window.value.set(plain.to_bits());
                    stacks.window.values.set(arguments);
                    return Ok(APPLY_FORWARD);
                }
                // `plain == #f` means at least one keyword is required; find and report the first required keyword.
                let Some(first_req) = Pair::of(callee.required(mc)).map(|p| p.head(mc)) else {
                    return Ok(i64::from(refuse(Fault::Malformed)));
                };
                let cond = keyword_error_condition(mc, "missing required keyword", first_req)?;
                stacks.window.value.set(cond.to_bits());
                return Ok(APPLY_RAISE_CONDITION);
            }
            if procedure.downcast::<WasmContinuation>(mc).is_some() {
                return Ok(-1);
            }
            Ok(i64::from(refuse(Fault::NotProcedure)))
        });
        match result {
            Ok(target) => {
                set_last_error(OK);
                target
            }
            // Running out of work while walking the list is the fault that `raise_fault` then reports.
            Err(error) => {
                set_last_error(OK);
                i64::from(refuse(status_fault(error)))
            }
        }
    })
}

/// Returns the packed `apply_target` word for `func_idx` and `takes`.
fn pack_apply_target(func_idx: u32, takes: Takes) -> i64 {
    let positional = if takes.listed() {
        takes.params() - 1
    } else {
        takes.params()
    };
    let listed = if takes.listed() {
        APPLY_LISTED
    } else {
        0
    };
    i64::from(func_idx) | (positional as i64) << APPLY_POSITIONAL_SHIFT | listed
}

/// Finds the first clause of `case-lambda` closure `closure` that accepts `count` arguments.
fn matching_clause<'gc>(mc: &Mutation<'gc>, closure: Gc<'gc, WasmCaseClosure>, count: usize) -> Option<(u32, Takes)> {
    let clauses = closure.clauses(mc)?;
    let base = closure.table_base(mc);
    let items = clauses.items(mc);
    for i in 0..items.len() {
        let entry = items.get(i);
        let rel = entry as u32;
        let arity = (entry >> 32) as u32;
        let takes = Takes::of(arity);
        if takes.fits(count) {
            return Some((base.wrapping_add(rel), takes));
        }
    }
    None
}

/// Returns whether procedure `proc` is a closure that rejects `leading + given` arguments.
fn untaken<'gc>(mc: &Mutation<'gc>, proc: Value<'gc>, leading: usize, given: usize) -> bool {
    let total = leading.saturating_add(given);
    if let Some(cl) = proc.downcast::<WasmClosure>(mc) {
        return !Takes::of(cl.arity(mc)).fits(total);
    }
    if let Some(cl) = proc.downcast::<WasmCaseClosure>(mc) {
        return matching_clause(mc, cl, total).is_none();
    }
    false
}

/// Builds a `Fault::Keyword` condition with `message` and single irritant `kw`.
fn keyword_error_condition<'gc>(mc: &Mutation<'gc>, message: &str, kw: Value<'gc>) -> Result<Value<'gc>, i32> {
    note_allocated(MADE * 2);
    let msg = string::from_str(&Strings::new(mc), message).map_err(code)?.value();
    let irritants = Pairs::new(mc).cons(kw, Value::NULL).map_err(code)?.value(mc);
    let failure = mc.frozen(Failure { fault: Fault::Keyword, operation: None }).map_err(code)?;
    let cond = Condition::new(mc, failure, msg, irritants, Value::FALSE).map_err(code)?;
    Ok(Value::object(mc, cond))
}

/// Builds a `Fault::Arity` condition naming keyword procedure `callee` and positional argument count `given`.
fn keyword_arity_condition<'gc>(mc: &Mutation<'gc>, callee: Gc<'gc, KeywordProcedure>, given: usize) -> Result<Value<'gc>, i32> {
    note_allocated(MADE * 2);
    let pairs = Pairs::new(mc);
    let count = i64::try_from(given).ok().and_then(Value::fixnum).unwrap_or(Value::VOID);
    let tail = pairs.cons(count, Value::NULL).map_err(code)?.value(mc);
    let irritants = pairs.cons(Value::object(mc, callee), tail).map_err(code)?.value(mc);
    let failure = mc.frozen(Failure { fault: Fault::Arity, operation: None }).map_err(code)?;
    let cond = Condition::new(mc, failure, Value::VOID, irritants, Value::FALSE).map_err(code)?;
    Ok(Value::object(mc, cond))
}

/// Implements `(keyword-apply callee kws vals args_list)` as a control call, matching the VM's `KeywordCalls::apply`.
pub fn keyword_apply(callee: u64, kws: u64, vals: u64, args_list: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            stacks.run_keyword_apply(
                mc,
                Value::from_bits(callee),
                Value::from_bits(kws),
                Value::from_bits(vals),
                Value::from_bits(args_list),
            )
        });
        report(result)
    })
}

/// Like [`keyword_apply`], for a spread `(rg/req/apply keyword-apply ...)` call where `all_args` is the combined
/// list `[callee, kws, vals, pos..., tail_list]`.
pub fn keyword_apply_spread(all_args: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let mut items = ScratchVec::new(mc);
            let mut at = Value::from_bits(all_args);
            while let Some(cell) = Pair::of(at) {
                mc.spend_work(1).map_err(code)?;
                items.push(cell.head(mc)).map_err(code)?;
                at = cell.tail(mc);
            }
            if at != Value::NULL {
                let jump = make_raise(mc, fault_condition(mc, Fault::ImproperList)?)?;
                return stacks.jump(mc, jump);
            }
            if items.len() < 4 {
                let jump = make_raise(mc, fault_condition(mc, Fault::Arity)?)?;
                return stacks.jump(mc, jump);
            }
            let callee = items[0];
            let kws = items[1];
            let vals = items[2];
            let mut combined = items[items.len() - 1];
            let pairs = Pairs::new(mc);
            note_allocated(items.len().saturating_mul(MADE));
            for value in items[3..items.len() - 1].iter().rev() {
                mc.spend_work(1).map_err(code)?;
                combined = pairs.cons(*value, combined).map_err(code)?.value(mc);
            }
            stacks.run_keyword_apply(mc, callee, kws, vals, combined)
        });
        report(result)
    })
}

/// Implements `(co/resume-error co err)`: resumes pending coroutine `co` by raising `err` inside it.
pub fn coroutine_resume_error(co: u64, err: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let co_val = Value::from_bits(co);
            match stacks.resume(mc, co_val) {
                Ok(_) => {
                    let jump = make_raise(mc, Value::from_bits(err))?;
                    stacks.jump(mc, jump)
                }
                Err(ERR_TYPE) => {
                    let jump = make_raise(mc, fault_condition(mc, Fault::WrongType)?)?;
                    stacks.jump(mc, jump)
                }
                Err(ERR_INVALID_ARG) => {
                    let jump = make_raise(mc, fault_condition(mc, Fault::NotPending)?)?;
                    stacks.jump(mc, jump)
                }
                Err(other) => Err(other),
            }
        });
        report(result)
    })
}

/// Implements `(co/close co)` (when `renew == #f`) and `(co/reset co renew)` (when `renew` is a procedure).
pub fn coroutine_close(co: u64, renew: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| stacks.close_coroutine(mc, Value::from_bits(co), Value::from_bits(renew)));
        report(result)
    })
}

/// Resumes coroutine `co` from the host (`Backend::resume`), accepting `CORO_NEW`, `CORO_SUSPENDED`, or `CORO_WAITING`.
pub fn coroutine_host_resume(co: u64, value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let co_val = Value::from_bits(co);
            let moved = stacks.host_enter(mc, co_val);
            stacks.switched(mc, moved, Value::from_bits(value), Fault::NotPending)
        });
        report(result)
    })
}

/// Resumes coroutine `co` from the host by raising `err` inside it (`Backend::raise_in`), accepting `CORO_NEW`,
/// `CORO_SUSPENDED`, or `CORO_WAITING`.
pub fn coroutine_host_resume_error(co: u64, err: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let co_val = Value::from_bits(co);
            match stacks.host_enter(mc, co_val) {
                Ok(_) => {
                    let jump = make_raise(mc, Value::from_bits(err))?;
                    stacks.jump(mc, jump)
                }
                Err(ERR_TYPE) => {
                    let jump = make_raise(mc, fault_condition(mc, Fault::WrongType)?)?;
                    stacks.jump(mc, jump)
                }
                Err(ERR_INVALID_ARG) => {
                    let jump = make_raise(mc, fault_condition(mc, Fault::NotPending)?)?;
                    stacks.jump(mc, jump)
                }
                Err(other) => Err(other),
            }
        });
        report(result)
    })
}

/// Parks the running coroutine chain in `CORO_WAITING` because a host call returned `Reply::HostYield(values)`,
/// returning `values` to the host through `Support::HostYieldToHost`.
pub fn coroutine_host_yield(values: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| stacks.host_yield(mc, Value::from_bits(values)));
        report(result)
    })
}

impl Stacks {
    /// Validates keyword arguments and pushes an `Apply` record for `callee` (or raises a keyword/type/arity fault).
    fn run_keyword_apply<'gc>(
        &mut self,
        mc: &Mutation<'gc>,
        callee: Value<'gc>,
        kws: Value<'gc>,
        vals: Value<'gc>,
        args_list: Value<'gc>,
    ) -> Result<i32, i32> {
        // Validate `args_list` is a proper list and count positional args.
        let mut pos_len = 0usize;
        let mut at = args_list;
        while let Some(cell) = Pair::of(at) {
            mc.spend_work(1).map_err(code)?;
            pos_len += 1;
            at = cell.tail(mc);
        }
        if at != Value::NULL {
            let jump = make_raise(mc, fault_condition(mc, Fault::ImproperList)?)?;
            return self.jump(mc, jump);
        }

        // Parse `(kws, vals)` checking sorted distinct keywords and matching proper-list lengths.
        let mut given: Vec<(Keyword<'gc>, Value<'gc>)> = Vec::new();
        let mut kw_at = kws;
        let mut val_at = vals;
        while let (Some(kp), Some(vp)) = (Pair::of(kw_at), Pair::of(val_at)) {
            mc.spend_work(1).map_err(code)?;
            let Some(kw) = Keyword::of(kp.head(mc)) else {
                let jump = make_raise(mc, fault_condition(mc, Fault::WrongType)?)?;
                return self.jump(mc, jump);
            };
            if given.last().is_some_and(|&(last, _)| Keywords(mc).order(last, kw).is_ge()) {
                let cond = keyword_error_condition(mc, "keywords must be sorted and distinct", kw.value(mc))?;
                let jump = make_raise(mc, cond)?;
                return self.jump(mc, jump);
            }
            given.push((kw, vp.head(mc)));
            kw_at = kp.tail(mc);
            val_at = vp.tail(mc);
        }
        if kw_at != Value::NULL || val_at != Value::NULL {
            let jump = make_raise(mc, fault_condition(mc, Fault::WrongType)?)?;
            return self.jump(mc, jump);
        }

        let Some(kw_proc) = callee.downcast::<KeywordProcedure>(mc) else {
            if let Some(&(kw, _)) = given.first() {
                let cond = keyword_error_condition(mc, "procedure takes no keywords", kw.value(mc))?;
                let jump = make_raise(mc, cond)?;
                return self.jump(mc, jump);
            }
            let offset = self.push_record(mc, support(Support::Apply)?, RecordKind::Call, false, &[callee, args_list])?;
            self.window.value.set(Value::VOID.to_bits());
            return i32::try_from(offset).map_err(|_| ERR_OUT_OF_BOUNDS);
        };

        let pairs = Pairs::new(mc);
        let mut accepted: Vec<Keyword<'gc>> = Vec::new();
        let mut acc_at = kw_proc.keywords(mc);
        while let Some(cell) = Pair::of(acc_at) {
            mc.spend_work(1).map_err(code)?;
            let Some(kw) = Keyword::of(cell.head(mc)) else {
                let jump = make_raise(mc, fault_condition(mc, Fault::Malformed)?)?;
                return self.jump(mc, jump);
            };
            accepted.push(kw);
            acc_at = cell.tail(mc);
        }
        if let Some(&(kw, _)) = given.iter().find(|(kw, _)| !accepted.contains(kw)) {
            let cond = keyword_error_condition(mc, "procedure doesn't take keyword", kw.value(mc))?;
            let jump = make_raise(mc, cond)?;
            return self.jump(mc, jump);
        }

        let mut required: Vec<Value<'gc>> = Vec::new();
        let mut req_at = kw_proc.required(mc);
        while let Some(cell) = Pair::of(req_at) {
            mc.spend_work(1).map_err(code)?;
            required.push(cell.head(mc));
            req_at = cell.tail(mc);
        }

        let mut given_iter = given.into_iter().peekable();
        let mut values = Vec::with_capacity(accepted.len());
        for kw in accepted {
            match given_iter.next_if(|&(g, _)| g == kw) {
                Some((_, val)) => values.push(val),
                None if required.contains(&kw.value(mc)) => {
                    let cond = keyword_error_condition(mc, "missing required keyword", kw.value(mc))?;
                    let jump = make_raise(mc, cond)?;
                    return self.jump(mc, jump);
                }
                None => values.push(Value::UNSUPPLIED),
            }
        }

        let core = kw_proc.core(mc);
        if untaken(mc, core, values.len(), pos_len) {
            let cond = keyword_arity_condition(mc, kw_proc, pos_len)?;
            let jump = make_raise(mc, cond)?;
            return self.jump(mc, jump);
        }

        note_allocated(values.len().saturating_mul(MADE));
        let mut full_args = args_list;
        for val in values.into_iter().rev() {
            mc.spend_work(1).map_err(code)?;
            full_args = pairs.cons(val, full_args).map_err(code)?.value(mc);
        }
        let offset = self.push_record(mc, support(Support::Apply)?, RecordKind::Call, false, &[core, full_args])?;
        self.window.value.set(Value::VOID.to_bits());
        i32::try_from(offset).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Re-initializes `co` as a fresh `CORO_NEW` coroutine with body `renew` on its segment.
    fn reset_coroutine_body<'gc>(&self, mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>, renew: Value<'gc>) -> Result<(), i32> {
        let segment = co.segment(mc).downcast::<Segment>(mc).ok_or(ERR_INVALID_ARG)?;
        let words = segment.item_slots::<slot::u64>(mc).words();
        Self::write_start(words, renew)?;
        co.set_proc(mc, renew);
        co.set_resumer(mc, Value::FALSE);
        co.set_winders(mc, Value::NULL);
        co.set_marks(mc, Value::NULL);
        co.set_top(mc, START_RECORD_SLOTS);
        co.set_frame(mc, 0);
        co.set_state(mc, CORO_NEW);
        co.set_one_shot(mc, 0);
        co.set_waiting(mc, Value::FALSE);
        Ok(())
    }

    /// Copies out any unused one-shot continuations still in place on suspended coroutine `co`'s segment before discarding it.
    fn keep_one_shots_of<'gc>(&self, mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>) -> Result<(), i32> {
        let mut one_shot = co.one_shot(mc) as usize;
        if one_shot == 0 {
            return Ok(());
        }
        let segment = co.segment(mc).downcast::<Segment>(mc).ok_or(ERR_INVALID_ARG)?;
        let top = co.top(mc) as usize;
        while one_shot > 0 {
            let words = segment.item_slots::<slot::u64>(mc).words();
            let k = Self::one_shot_at(mc, words, top, one_shot)?;
            one_shot = k.below(mc) as usize;
            if !k.used(mc) && k.copy(mc) == Value::FALSE {
                let copy = Self::copy_one_shot(mc, segment, k.top(mc) as usize, k)?;
                k.set_copy(mc, Value::object(mc, copy));
            }
        }
        co.set_one_shot(mc, 0);
        Ok(())
    }

    /// Closes coroutine `co_val` (`renew == #f`) or resets it to procedure `renew`.
    fn close_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, co_val: Value<'gc>, renew: Value<'gc>) -> Result<i32, i32> {
        if renew != Value::FALSE && Kind::of_in(renew, &KINDS) != Kind::Procedure {
            let jump = make_raise(mc, fault_condition(mc, Fault::WrongType)?)?;
            return self.jump(mc, jump);
        }
        let Some(co) = co_val.downcast::<WasmCoroutine>(mc) else {
            let jump = make_raise(mc, fault_condition(mc, Fault::WrongType)?)?;
            return self.jump(mc, jump);
        };
        match co.state(mc) {
            CORO_NEW | CORO_SUSPENDED | CORO_WAITING => {
                // If `co` is the outer coroutine of a nested waiting chain, clear and kill inner waiting coroutines first.
                let mut child = co.waiting(mc);
                co.set_waiting(mc, Value::FALSE);
                while let Some(inner) = child.downcast::<WasmCoroutine>(mc) {
                    mc.spend_work(1).map_err(code)?;
                    child = inner.waiting(mc);
                    self.keep_one_shots_of(mc, inner)?;
                    inner.set_waiting(mc, Value::FALSE);
                    inner.set_resumer(mc, Value::FALSE);
                    inner.set_top(mc, 0);
                    inner.set_frame(mc, 0);
                    inner.set_winders(mc, Value::NULL);
                    inner.set_marks(mc, Value::NULL);
                    inner.set_state(mc, CORO_DEAD);
                }
                if co.winders(mc) != Value::NULL {
                    // Switch onto `co` in `CORO_CLOSING`, drop its suspended body frames (keeping its winders/marks),
                    // save `renew` on `co.proc` in case an `after` thunk fails, and run a `JumpKind::Close` jump.
                    if co.state(mc) == CORO_WAITING {
                        co.set_state(mc, CORO_SUSPENDED);
                    }
                    self.enter_coroutine(mc, co_val, CORO_CLOSING)?;
                    self.keep_one_shots(mc, 0)?;
                    self.cut_to(0, START_RECORD_SLOTS as usize);
                    co.set_proc(mc, renew);
                    let jump = make_jump(mc, JumpKind::Close, co_val, renew, Value::NULL)?;
                    return self.jump(mc, jump);
                }
                self.keep_one_shots_of(mc, co)?;
                if renew != Value::FALSE {
                    self.reset_coroutine_body(mc, co, renew)?;
                } else {
                    co.set_top(mc, 0);
                    co.set_frame(mc, 0);
                    co.set_winders(mc, Value::NULL);
                    co.set_marks(mc, Value::NULL);
                    co.set_state(mc, CORO_DEAD);
                }
            }
            CORO_DEAD | CORO_FAILED => {
                if renew != Value::FALSE {
                    self.reset_coroutine_body(mc, co, renew)?;
                }
            }
            _ => {
                let jump = make_raise(mc, fault_condition(mc, Fault::NotPending)?)?;
                return self.jump(mc, jump);
            }
        }
        let returned = if renew != Value::FALSE { co_val } else { Value::VOID };
        self.window.value.set(returned.to_bits());
        i32::try_from(self.window.frame.get()).map_err(|_| ERR_OUT_OF_BOUNDS)
    }
}

/// Shift of the count of arguments passed as parameters in a result of [`apply_target`].
const APPLY_POSITIONAL_SHIFT: u32 = 32;

/// The bit of a result of [`apply_target`] that says the last parameter takes the other arguments as a list.
const APPLY_LISTED: i64 = 1 << 40;

/// Return value of [`apply_target`] meaning a custom `Condition` was placed in `Window.value` to be raised.
const APPLY_RAISE_CONDITION: i64 = -3;

/// Return value of [`apply_target`] meaning `(procedure, arguments)` was unwrapped into `Window.value` and
/// `Window.values` and `Support::Apply` should retry `apply_target`.
const APPLY_FORWARD: i64 = -4;

/// Notes `fault` as the reason a call cannot happen, and returns `-2`.
fn refuse(fault: Fault) -> i32 {
    REFUSED.set(Some(fault));
    -2
}

/// Records `fault` as the last refused fault (for [`raise_fault`] with `-1`).
pub(super) fn set_refused(fault: Fault) {
    REFUSED.set(Some(fault));
}

/// Rewrites the resume function slot in the link word of the record at byte offset `at`.
fn rewrite_resume(words: &[Cell<u64>], at: usize, resume: u32) -> Result<(), i32> {
    let link = word(words, at / SLOT + RECORD_LINK as usize / SLOT)?;
    link.set(link.get() & !(u64::from(u32::MAX) << RECORD_RESUME_SHIFT) | u64::from(resume) << RECORD_RESUME_SHIFT);
    Ok(())
}

/// How a closure takes its arguments, from its `arity` word.
#[derive(Clone, Copy)]
struct Takes {
    required: usize,
    optional: usize,
    rest: bool,
}

impl Takes {
    fn of(arity: u32) -> Takes {
        Takes {
            required: (arity & ARITY_REQUIRED_MASK) as usize,
            optional: ((arity >> ARITY_OPTIONAL_SHIFT) & ARITY_OPTIONAL_MASK) as usize,
            rest: arity & ARITY_REST != 0,
        }
    }

    /// Returns whether a call with `count` arguments fits.
    fn fits(self, count: usize) -> bool {
        if self.rest {
            count >= self.required
        } else {
            count >= self.required && count <= self.required + self.optional
        }
    }

    /// Returns the total count of positional (required + optional) parameters.
    fn total_positional(self) -> usize {
        self.required + self.optional
    }

    /// Returns whether the last parameter takes some arguments as a list: a closure with a rest list, or with more than
    /// `PARAMS_MAX` positional parameters.
    fn listed(self) -> bool {
        self.rest || self.total_positional() > PARAMS_MAX as usize
    }

    /// Returns whether an indirect call must go through `Support::Apply` (listed, or optional parameters that may need
    /// `Value::UNSUPPLIED` padding).
    fn through_apply(self) -> bool {
        self.listed() || self.optional > 0
    }

    /// Returns the closure's Wasm parameters after `this`.
    fn params(self) -> usize {
        let wanted = if self.rest {
            self.total_positional() + 1
        } else {
            self.total_positional()
        };
        wanted.min(PARAMS_MAX as usize)
    }
}

/// Records `result` as the last error and returns its value or [`ERROR_SENTINEL`].
fn report_value(result: Result<u64, i32>) -> u64 {
    match result {
        Ok(bits) => {
            set_last_error(OK);
            bits
        }
        Err(error) => {
            set_last_error(error);
            ERROR_SENTINEL
        }
    }
}

impl Stacks {
    /// Makes the result of a switch the record to return into: with `value` in the window on success, or a raise of
    /// `refused` when the switch cannot happen. A broken stack fails as it is.
    pub(super) fn switched<'gc>(&mut self, mc: &Mutation<'gc>, result: Result<i32, i32>, value: Value<'gc>, refused: Fault) -> Result<i32, i32> {
        match result {
            Ok(at) => {
                self.window.value.set(value.to_bits());
                Ok(at)
            }
            Err(error) if error == ERR_INVALID_ARG || error == ERR_TYPE => {
                let fault = if error == ERR_TYPE {
                    Fault::WrongType
                } else {
                    refused
                };
                let jump = make_raise(mc, fault_condition(mc, fault)?)?;
                self.jump(mc, jump)
            }
            Err(error) => Err(error),
        }
    }

    /// Like [`Stacks::switched`] for `co/yield`: if the resumer is the host's entry record on the main segment,
    /// converts `value` to a list and rewrites the entry record to `Support::YieldToHost`.
    pub(super) fn switched_suspend<'gc>(&mut self, mc: &Mutation<'gc>, result: Result<i32, i32>, value: Value<'gc>, refused: Fault) -> Result<i32, i32> {
        match result {
            Ok(at) => {
                if self.current == Value::FALSE.to_bits() {
                    let (words, top) = self.running(mc)?;
                    if let Ok(header) = Header::read(words, top, at as usize)
                        && header.kind == RecordKind::HostEntry
                    {
                        let list = if value == Value::VALUES {
                            Value::from_bits(self.window.values.get())
                        } else {
                            note_allocated(MADE);
                            Pairs::new(mc).cons(value, Value::NULL).map_err(code)?.value(mc)
                        };
                        let yield_to_host = support(Support::YieldToHost)?;
                        rewrite_resume(words, at as usize, yield_to_host)?;
                        self.window.value.set(list.to_bits());
                        return Ok(at);
                    }
                }
                self.window.value.set(value.to_bits());
                Ok(at)
            }
            other => self.switched(mc, other, value, refused),
        }
    }

    /// Enters coroutine `co` from the host, accepting `CORO_NEW`, `CORO_SUSPENDED`, or `CORO_WAITING` (rejoining a
    /// waiting coroutine chain down to the innermost waiting coroutine).
    fn host_enter<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>) -> Result<i32, i32> {
        let made = co.downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        if made.state(mc) != CORO_WAITING {
            return self.enter_coroutine(mc, co, CORO_RUNNING);
        }
        let used = self.used()?;
        let resumer = Value::from_bits(self.current);
        self.save_top(mc, resumer, used);
        self.save_frame(mc, resumer, self.window.frame.get());
        self.save_registers(mc, resumer);
        self.save_one_shot(mc, resumer, self.one_shot);
        made.set_resumer(mc, resumer);
        let mut curr = made;
        loop {
            mc.spend_work(1).map_err(code)?;
            curr.set_state(mc, CORO_RUNNING);
            let next = curr.waiting(mc);
            curr.set_waiting(mc, Value::FALSE);
            if let Some(child) = next.downcast::<WasmCoroutine>(mc) {
                curr = child;
            } else {
                break;
            }
        }
        let target = Value::object(mc, curr);
        let (segment, top) = self.place(mc, target).ok_or(ERR_INVALID_ARG)?;
        self.current = target.to_bits();
        self.enter(mc, target);
        self.show(mc, segment, top);
        let frame = curr.frame(mc) as usize;
        self.window.frame.set(frame);
        self.show_registers(self.registers_of(mc, target));
        self.one_shot = self.one_shot_of(mc, target);
        i32::try_from(frame).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Parks the running coroutine chain in `CORO_WAITING` and returns `values` to the host through `HostYieldToHost`.
    fn host_yield<'gc>(&mut self, mc: &Mutation<'gc>, values: Value<'gc>) -> Result<i32, i32> {
        let Some(curr) = Value::from_bits(self.current).downcast::<WasmCoroutine>(mc) else {
            let jump = make_raise(mc, fault_condition(mc, Fault::NoCoroutine)?)?;
            return self.jump(mc, jump);
        };
        if !Pairs::new(mc).is_list(values) {
            let jump = make_raise(mc, fault_condition(mc, Fault::WrongType)?)?;
            return self.jump(mc, jump);
        }
        // Verify no coroutine in the chain is closing and that the root resumer is a host `Entry` record.
        let mut scan = curr;
        loop {
            mc.spend_work(1).map_err(code)?;
            if scan.state(mc) == CORO_CLOSING {
                let jump = make_raise(mc, fault_condition(mc, Fault::NotPending)?)?;
                return self.jump(mc, jump);
            }
            match scan.resumer(mc).downcast::<WasmCoroutine>(mc) {
                Some(parent) => scan = parent,
                None => break,
            }
        }
        let (main_seg, main_top) = self.place(mc, Value::FALSE).ok_or(ERR_INVALID_ARG)?;
        let main_frame = self.frame_of(mc, Value::FALSE);
        let main_words = main_seg.item_slots::<slot::u64>(mc).words();
        let header = Header::read(main_words, main_top, main_frame)?;
        if header.kind != RecordKind::HostEntry {
            let jump = make_raise(mc, fault_condition(mc, Fault::NoCoroutine)?)?;
            return self.jump(mc, jump);
        }
        // Save current coroutine state and mark the chain `CORO_WAITING`.
        let top = self.used()?;
        let frame = self.window.frame.get();
        if !frame.is_multiple_of(SLOT) || frame >= top * SLOT {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        curr.set_top(mc, u32::try_from(top).map_err(|_| ERR_OUT_OF_BOUNDS)?);
        curr.set_frame(mc, u32::try_from(frame).map_err(|_| ERR_OUT_OF_BOUNDS)?);
        curr.set_one_shot(mc, u32::try_from(self.one_shot).map_err(|_| ERR_OUT_OF_BOUNDS)?);
        self.save_registers(mc, Value::object(mc, curr));
        curr.set_state(mc, CORO_WAITING);
        curr.set_waiting(mc, Value::FALSE);
        let mut child = curr;
        while let Some(parent) = child.resumer(mc).downcast::<WasmCoroutine>(mc) {
            parent.set_state(mc, CORO_WAITING);
            parent.set_waiting(mc, Value::object(mc, child));
            child = parent;
        }
        child.set_resumer(mc, Value::FALSE);
        // Switch back to the main segment's entry record with `HostYieldToHost`.
        let resumer_registers = self.registers_of(mc, Value::FALSE);
        let resumer_one_shot = self.one_shot_of(mc, Value::FALSE);
        self.current = Value::FALSE.to_bits();
        self.enter(mc, Value::FALSE);
        self.show(mc, main_seg, main_top);
        self.window.frame.set(main_frame);
        self.show_registers(resumer_registers);
        self.one_shot = resumer_one_shot;
        let host_yield_to_host = support(Support::HostYieldToHost)?;
        rewrite_resume(main_words, main_frame, host_yield_to_host)?;
        self.window.value.set(values.to_bits());
        i32::try_from(main_frame).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Writes a coroutine's start record at the bottom of `words`: a return into it calls the support module's start
    /// function, which calls `body`.
    pub(super) fn write_start(words: &[Cell<u64>], body: Value<'_>) -> Result<(), i32> {
        let start = support(Support::Start)?;
        word(words, RECORD_LINK as usize / SLOT)?.set(u64::from(start) << RECORD_RESUME_SHIFT);
        word(words, RECORD_SIZE as usize / SLOT)?.set(RecordKind::Start.size_word(ragwort_wasm_layout::START_RECORD_SLOTS));
        word(words, RECORD_MARKS as usize / SLOT)?.set(Value::NULL.to_bits());
        word(words, ragwort_wasm_layout::START_BODY as usize)?.set(body.to_bits());
        Ok(())
    }
}

// The apply record is written by the runtime only; its length is checked here so the support module and the runtime agree.
const _: () = assert!(APPLY_RECORD_SLOTS == RECORD_HEADER_SLOTS + 2);
