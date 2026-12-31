//! Continuation records on a segment, and the control calls that read and write them: captures, throws, raises, the
//! winders that a jump runs, continuation marks and multiple values. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
//!
//! Every control call that moves control returns the byte offset of a record, with the value to return into it in the
//! window's `value`. Compiled code then returns that value into the record, as for an ordinary return. A Scheme error in
//! the call raises instead, so the record is a guard's. Only a broken stack fails with a negative status.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;

use ragwort_common_core::Fault;
use ragwort_common_core::failure::{Failure, Operation};
use ragwort_common_core::kind::Kind;
use ragwort_common_core::objects::Condition;
use ragwort_common_types::gc::code::Returns;
use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::{Gc, Mutation, ScratchVec, Segment, Value, slot};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_compiler::lite::LiteCompiler;
use ragwort_wasm_layout::lite::{FRAME_CLOSURE, FRAME_GOES_ON, FRAME_PC_SHIFT, LiteGuard};
use ragwort_wasm_layout::{
    APPLY_RECORD_SLOTS, ARITY_OPTIONAL_MASK, ARITY_OPTIONAL_SHIFT, ARITY_REQUIRED_MASK, ARITY_REST, ContinuationKind,
    DELIMITER_LINKED, ENTRY_DELIMITER, ENTRY_WINDERS, ESCAPE_CONTINUATION, FORM_DELIMITER, HOST_CO_YIELD, HOST_YIELD, JumpKind,
    KINDS, LINK_AT, LINK_CONTINUATION, LINK_RECORD_SLOTS, LINK_RUN, PARAMS_MAX, RECORD_HEADER_SLOTS,
    RECORD_KIND_MASK, RECORD_KIND_SHIFT, RECORD_LINK, RECORD_MARKED, RECORD_MARKS, RECORD_PARENT_MASK, RECORD_RESUME_SHIFT, RECORD_SIZE,
    ENTRY_RECORD_SLOTS, RECORD_SLOTS_SHIFT, RECORD_TAIL, RUN_HOST_YIELDED, RUN_RAISED, RUN_RETURNED, RUN_YIELDED, RecordKind, START_RECORD_SLOTS, Support,
};

use super::{Away, DEFAULT_SLOTS, FRESH_SLOTS, LOW_HALF, Root, SLOT, Stacks, report};
use crate::marks::Marks;
use crate::calls::RunEnd;
use crate::support::support;
use crate::{
    CORO_CLOSING, CORO_DEAD, CORO_FAILED, CORO_NEW, CORO_RUNNING, CORO_SUSPENDED, CORO_WAITING, ERR_INVALID_ARG,
    ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERR_TYPE, ERROR_SENTINEL, ErrorCode, OK, Runtime,
    WasmCaseClosure, WasmCaseClosureFields, WasmClausesFields, WasmClosure, WasmClosureFields, WasmContinuation,
    WasmContinuationFields, WasmCoroutine, WasmCoroutineFields, WasmJump, WasmJumpFields, WasmWinder, WasmWinderFields,
    ERR_NEEDS_COLLECTION, LiteCode, LiteCodeFields, clear_error, code, note_allocated, room, set_last_error, with_arena_mut,
};

#[cfg(test)]
#[path = "tests/records.rs"]
mod tests;

#[path = "debug.rs"]
pub mod debug;

#[path = "finalizers.rs"]
pub mod finalizers;

#[path = "resumptions.rs"]
pub mod resumptions;

use finalizers::{Ended, Finalizing};

/// Bytes assumed for each object that a control call makes.
const MADE: usize = 64;

/// The most slots of records that a capture copies and leaves where they are. A return into them is then an ordinary one, which costs
/// less than a return into a link record.
const COPIED: usize = 32;

/// The most bytes of records that a return into a link record copies back at once, unless one record is longer.
const MAX_RUN: usize = 2048;

/// What [`raise_fault`] raises for code `-1`: the fault of the last [`call_target`] or [`apply_target`] that refused.
pub(super) const REFUSED_FAULT: i32 = -1;

/// What [`call_target`] returns for a call that goes through the support module's `Apply`, with its arguments in a list.
const THROUGH_APPLY: i32 = -3;

thread_local! {
    /// The guards of compiled code, by the resume function of the records they cover. See [`add_guard`].
    static GUARDS: RefCell<HashMap<u32, Guard>> = RefCell::new(HashMap::new());
    /// The fault of the last [`call_target`] or [`apply_target`] that refused its procedure.
    static REFUSED: Cell<Option<Fault>> = const { Cell::new(None) };
    /// The last refused call, for the irritants of its error object. Compiled code raises right after the refusal, with no
    /// collection between, so the bits stay valid.
    static REFUSED_CALL: Cell<Option<RefusedCall>> = const { Cell::new(None) };
}

/// A call that cannot happen.
enum RefusedCall {
    /// A call of `procedure` with `count` arguments.
    Procedure { procedure: u64, count: usize },
    /// A call of host function `number` with the arguments `leading` and the elements of the list `rest`.
    Host { number: u16, leading: Vec<u64>, rest: u64 },
}

/// The bit of [`add_guard`]'s `winders` argument that says the guard opts out of tracebacks (`#:no-traceback`).
const QUIET_GUARD: u32 = 1 << 31;

/// The bit of [`add_guard`]'s `winders` argument that says the guard's handler reads the calls that led to the raise ([`take_trace`]).
const TRACE_GUARD: u32 = 1 << 30;

/// Which raises that a guard catches record the calls that led to them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Traces {
    None,
    /// Those of error objects, which hold the calls.
    Errors,
    /// All. The guard's handler takes the calls of any other value with [`take_trace`].
    All,
}

/// The handler of the records that a guard covers.
#[derive(Clone, Copy, Debug)]
struct Guard {
    /// The resume function that a raise calls in place of the record's own.
    handler: u32,
    /// The slot of the record that holds the winders at the guard's start, if the guard saved them.
    winders: Option<u32>,
    traces: Traces,
}

/// Records that a raise reaching a record whose resume function is `resume` calls `handler` in its place, with the record
/// and the raised value. `winders` is the slot of the record that holds the winders at the guard's start, or `0` if the
/// guard did not save them. With bit 31 of `winders` set, the guard opts out of tracebacks: a value that it catches is
/// raised with no call trace. With bit 30 set, the handler takes the call trace of a value that is no error object with
/// `take_trace` before it does anything else. Forgotten together with its form.
pub fn add_guard(resume: u32, handler: u32, winders: u32) -> i32 {
    let traces = if winders & QUIET_GUARD != 0 {
        Traces::None
    } else if winders & TRACE_GUARD != 0 {
        Traces::All
    } else {
        Traces::Errors
    };
    let winders = winders & !(QUIET_GUARD | TRACE_GUARD);
    let winders = if winders == 0 {
        None
    } else {
        Some(winders)
    };
    GUARDS.with(|guards| guards.borrow_mut().insert(resume, Guard { handler, winders, traces }));
    clear_error();
    OK
}

/// Returns how many guards compiled code has registered.
#[cfg(test)]
pub(crate) fn guards() -> usize {
    GUARDS.with(|guards| guards.borrow().len())
}

/// Forgets the guards of the `len` functions from `start` on.
pub(crate) fn forget_guards(start: u32, len: u32) {
    GUARDS.with(|guards| {
        let mut guards = guards.borrow_mut();
        for resume in start..start.saturating_add(len) {
            guards.remove(&resume);
        }
    });
}

/// Reports the functions that the records of `holder`, a coroutine or a continuation, return into. The collector calls this while no run
/// is open. The records of an earlier capture are in a continuation of their own, so the walk does not go on into it.
pub(crate) fn find_returns<'gc>(mc: &Mutation<'gc>, holder: Value<'gc>, found: &mut Returns<'_, 'gc>) {
    // The main coroutine cannot be suspended, so it has no records while no run is open.
    if holder == mc.root(Root::MainCoro as usize) {
        return;
    }
    let (stretch, top, start) = if let Some(co) = holder.downcast::<WasmCoroutine>(mc) {
        // One that ended has no segment.
        let Some(segment) = co.segment(mc).downcast::<Segment>(mc) else { return };
        let words = segment.item_slots::<slot::u64>(mc).words();
        (Stretch { words, top: co.top(mc) as usize, origin: 0 }, co.frame(mc) as usize, 0)
    } else if let Some(continuation) = holder.downcast::<WasmContinuation>(mc) {
        // An escape continuation holds no records.
        if continuation.items(mc).is_empty() {
            return;
        }
        (Stretch::held(mc, continuation), continuation.top(mc) as usize, continuation.start(mc) as usize)
    } else {
        return found.lose();
    };
    let mut at = top;
    loop {
        let Ok(header) = stretch.header(at) else { return found.lose() };
        found.add(header.resume);
        if header.parent >= at || header.parent < start {
            return;
        }
        at = header.parent;
    }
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
    /// Whether tail calls replaced frames above the record ([`RECORD_TAIL`]).
    tail: bool,
    /// The operation that a bytecode function goes on with, or 0 in a record of compiled code.
    next: usize,
}

impl Header {
    /// Reads the record at byte offset `at` of a segment's `words`. See [`Stretch::header`].
    fn read(words: &[Cell<u64>], top: usize, at: usize) -> Result<Self, i32> {
        Stretch { words, top, origin: 0 }.header(at)
    }
}

/// Words that hold records: those of a segment, or those that a continuation holds.
#[derive(Clone, Copy)]
struct Stretch<'gc> {
    words: &'gc [Cell<u64>],
    /// The words in use.
    top: usize,
    /// The byte offset of the first word. A continuation's records keep the offsets they had on their segment.
    origin: usize,
}

impl<'gc> Stretch<'gc> {
    /// Returns the records that `continuation` holds.
    fn held(mc: &Mutation<'gc>, continuation: Gc<'gc, WasmContinuation>) -> Self {
        if let Some(segment) = segment_of(mc, continuation) {
            let words = segment.item_slots::<slot::u64>(mc).words();
            return Stretch { words, top: words.len(), origin: 0 };
        }
        let words = continuation.item_slots::<slot::u64>(mc).words();
        Stretch { words, top: words.len(), origin: continuation.start(mc) as usize }
    }

    /// Returns the index of the word at byte offset `at`.
    fn index(&self, at: usize) -> Result<usize, i32> {
        let from = at.checked_sub(self.origin).ok_or(ERR_OUT_OF_BOUNDS)?;
        if !from.is_multiple_of(SLOT) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(from / SLOT)
    }

    /// Returns slot `slot` of the record at byte offset `at`.
    fn slot(&self, at: usize, slot: u32) -> Result<u64, i32> {
        Ok(word(self.words, self.index(at)? + slot as usize)?.get())
    }

    /// Reads the record at byte offset `at`. Fails with [`ERR_OUT_OF_BOUNDS`] for a record that does not lie below the words in
    /// use, and for one whose parent is not below it unless it is the bottom record of a run or a coroutine. So a walk down the
    /// parents always ends.
    fn header(&self, at: usize) -> Result<Header, i32> {
        let words = self.words;
        let slot = self.index(at)?;
        let link = word(words, slot + RECORD_LINK as usize / SLOT)?.get();
        let size = word(words, slot + RECORD_SIZE as usize / SLOT)?.get();
        let slots = ((size & LOW_HALF) >> RECORD_SLOTS_SHIFT) as usize;
        let kind = RecordKind::from_number(size >> RECORD_KIND_SHIFT & RECORD_KIND_MASK).ok_or(ERR_OUT_OF_BOUNDS)?;
        let parent = (link & RECORD_PARENT_MASK) as usize;
        if slots < RECORD_HEADER_SLOTS as usize || slot + slots > self.top {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        if !kind.is_bottom() && parent >= at {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let marks = if link & RECORD_MARKED != 0 {
            Some(word(words, slot + RECORD_MARKS as usize / SLOT)?.get())
        } else {
            None
        };
        let (resume, next) = ((link >> RECORD_RESUME_SHIFT) as u32, (size >> FRAME_PC_SHIFT) as usize);
        Ok(Header { parent, resume, slots, kind, marks, tail: link & RECORD_TAIL != 0, next })
    }
}

/// Returns the segment that holds the records of `continuation`, or `None` if its items hold them.
fn segment_of<'gc>(mc: &Mutation<'gc>, continuation: Gc<'gc, WasmContinuation>) -> Option<Gc<'gc, Segment>> {
    if continuation.kind(mc) != ContinuationKind::Segment as u32 {
        return None;
    }
    continuation.items(mc).get(0).downcast::<Segment>(mc)
}

/// A record that a continuation holds, as a link record or another continuation names it.
#[derive(Clone, Copy)]
struct Held<'gc> {
    continuation: Gc<'gc, WasmContinuation>,
    /// Byte offset of the record.
    at: usize,
    /// The marks that a return into the record restores, if it does.
    marks: Option<u64>,
    /// Whether tail calls replaced frames above the record since it moved into the continuation.
    tail: bool,
}

impl<'gc> Held<'gc> {
    /// Returns the record that the link record at byte offset `at` stands for.
    fn of_link(mc: &Mutation<'gc>, stretch: &Stretch<'gc>, at: usize, link: &Header) -> Result<Self, i32> {
        let continuation = Value::from_bits(stretch.slot(at, LINK_CONTINUATION)?).downcast(mc).ok_or(ERR_OUT_OF_BOUNDS)?;
        Ok(Held { continuation, at: stretch.slot(at, LINK_AT)? as usize, marks: link.marks, tail: link.tail })
    }

    /// Returns the record below the ones that `continuation` holds, or `None` if that is the delimiter.
    fn below(mc: &Mutation<'gc>, continuation: Gc<'gc, WasmContinuation>) -> Option<Self> {
        let next = continuation.next(mc).downcast::<WasmContinuation>(mc)?;
        let word = u64::from(continuation.next_at(mc));
        let marks = if word & RECORD_MARKED != 0 {
            Some(continuation.next_marks(mc).to_bits())
        } else {
            None
        };
        Some(Held { continuation: next, at: (word & RECORD_PARENT_MASK) as usize, marks, tail: word & RECORD_TAIL != 0 })
    }

    /// Returns the record that a return into `continuation` reaches first, or `None` if that is the delimiter.
    fn top(mc: &Mutation<'gc>, continuation: Gc<'gc, WasmContinuation>) -> Option<Self> {
        if continuation.items(mc).is_empty() {
            return Held::below(mc, continuation);
        }
        Some(Held { continuation, at: continuation.top(mc) as usize, marks: None, tail: false })
    }

    /// Returns this record in a new continuation that holds only it and the records below it, if they are less than a quarter of
    /// the words that its continuation keeps alive. The returns through the other words have paid for the copy.
    #[inline(never)]
    fn trimmed(&self, mc: &Mutation<'gc>) -> Result<Option<Self>, i32> {
        let from = self.continuation;
        let start = from.start(mc) as usize;
        let held = Stretch::held(mc, from);
        let end = self.at + held.header(self.at)?.slots * SLOT;
        let count = end.saturating_sub(start) / SLOT;
        if held.words.len() <= COPIED || count > held.words.len() / 4 {
            return Ok(None);
        }
        mc.spend_work(count as u64).map_err(code)?;
        note_allocated(count * SLOT + MADE);
        let made = WasmContinuation::new(
            mc,
            Value::NULL,
            Value::NULL,
            from.next(mc),
            from.next_marks(mc),
            offset_word(self.at)?,
            offset_word(start)?,
            from.next_at(mc),
            ContinuationKind::Full as u32,
            false,
            count,
            Value::VOID,
        )
        .map_err(code)?;
        let source = match segment_of(mc, from) {
            Some(segment) => segment.slots(mc),
            None => from.items(mc),
        };
        let first = held.index(start)?;
        made.items(mc).copy_from(mc, source.slice(first..first + count).ok_or(ERR_OUT_OF_BOUNDS)?);
        Ok(Some(Held { continuation: made, at: self.at, marks: self.marks, tail: self.tail }))
    }

    /// Returns the byte offset of the record, with its flags in the low bits, as [`WasmContinuation`] holds it.
    fn word(&self) -> Result<u32, i32> {
        let mut flags = 0;
        if self.marks.is_some() {
            flags |= RECORD_MARKED;
        }
        if self.tail {
            flags |= RECORD_TAIL;
        }
        Ok(offset_word(self.at)? | flags as u32)
    }
}

/// A record that [`Frames`] reached.
struct Frame<'gc> {
    /// The record's header, which also says whether tail calls replaced frames above a link record that stood for it.
    header: Header,
    /// Byte offset of the record, on the segment or in `held`.
    at: usize,
    /// The continuation that holds the record, if it is not on the segment.
    held: Option<Gc<'gc, WasmContinuation>>,
    /// Byte offset of the delimiter below the link record that led here. It counts only with `held`.
    delimiter: usize,
    /// The marks that a return into the link record that stood for this one restores, if it does.
    marks: Option<u64>,
}

/// Walks down the records of a program. The records that a link record stands for come in its place.
struct Frames<'gc> {
    segment: Stretch<'gc>,
    /// Where the next record is, with the continuation that holds it if it is not on the segment.
    now: Stretch<'gc>,
    held: Option<Gc<'gc, WasmContinuation>>,
    at: usize,
    /// Byte offset of the delimiter that the records of `held` return into.
    delimiter: usize,
    marks: Option<u64>,
    tail: bool,
}

impl<'gc> Frames<'gc> {
    /// Starts at the record at byte offset `at` of a segment, whose first `top` `words` are in use.
    fn new(words: &'gc [Cell<u64>], top: usize, at: usize) -> Self {
        let segment = Stretch { words, top, origin: 0 };
        Frames { segment, now: segment, held: None, at, delimiter: 0, marks: None, tail: false }
    }

    fn enter(&mut self, mc: &Mutation<'gc>, record: Held<'gc>) {
        self.now = Stretch::held(mc, record.continuation);
        self.held = Some(record.continuation);
        self.at = record.at;
        self.marks = record.marks;
        self.tail = record.tail;
    }

    /// Reads the record that the walk is at.
    fn read(&mut self, mc: &Mutation<'gc>) -> Result<Frame<'gc>, i32> {
        let mut header = self.now.header(self.at)?;
        if header.kind == RecordKind::Link {
            // Links lie only on a segment.
            if self.held.is_some() {
                return Err(ERR_OUT_OF_BOUNDS);
            }
            self.delimiter = header.parent;
            let record = Held::of_link(mc, &self.now, self.at, &header)?;
            self.enter(mc, record);
            header = self.now.header(self.at)?;
        }
        header.tail |= self.tail;
        Ok(Frame { header, at: self.at, held: self.held, delimiter: self.delimiter, marks: self.marks })
    }

    /// Returns the code of the bytecode function that the record of the walk belongs to, and its operation that is in progress. `header` is that of
    /// the record. Returns `None` for a record of compiled code.
    fn bytecode(&self, mc: &Mutation<'gc>, header: &Header) -> Option<(Gc<'gc, LiteCode>, usize)> {
        if header.resume != support(Support::Interpret) {
            return None;
        }
        let closure = Value::from_bits(self.slot(FRAME_CLOSURE).ok()?);
        Some((LiteCompiler::code_of(mc, closure)?, header.next.checked_sub(1)?))
    }

    /// Returns slot `slot` of the record that the walk is at.
    fn slot(&self, slot: u32) -> Result<u64, i32> {
        self.now.slot(self.at, slot)
    }

    /// Goes to the record below `frame`, which [`Frames::read`] returned last.
    fn down(&mut self, mc: &Mutation<'gc>, frame: &Frame<'gc>) {
        self.marks = None;
        self.tail = false;
        let Some(held) = self.held else {
            self.at = frame.header.parent;
            return;
        };
        if frame.header.parent >= held.start(mc) as usize {
            self.at = frame.header.parent;
            return;
        }
        if let Some(record) = Held::below(mc, held) {
            self.enter(mc, record);
            return;
        }
        self.now = self.segment;
        self.held = None;
        self.at = self.delimiter;
    }
}

/// The nearest record below the top that is neither a call nor a link: the record of the running form, the entry record of the run, or the
/// start record of the running coroutine. Captures and throws stop at it. A raise goes on below a form.
struct Delimiter {
    /// Byte offset from `base` of the record.
    at: usize,
    header: Header,
    /// Whether a link record lies right above it.
    linked: bool,
}

/// Returns the byte offset in the delimiter word `delimiter`, without [`DELIMITER_LINKED`].
fn delimiter_at(delimiter: usize) -> usize {
    delimiter & !(DELIMITER_LINKED as usize)
}

impl Delimiter {
    /// Reads the delimiter that the delimiter word `delimiter` names in `words`, of which the first `top` are in use. Fails with
    /// [`ERR_OUT_OF_BOUNDS`] for a call or link record.
    fn read(words: &[Cell<u64>], top: usize, delimiter: usize) -> Result<Self, i32> {
        let at = delimiter_at(delimiter);
        let header = Header::read(words, top, at)?;
        if matches!(header.kind, RecordKind::Call | RecordKind::Link) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(Delimiter { at, header, linked: delimiter != at })
    }

    /// Byte offset from `base` of the first slot above the record.
    fn end(&self) -> usize {
        self.at + self.header.slots * SLOT
    }

    /// Returns the delimiter word of the delimiter below this one, which the record holds. A start record has none.
    fn below(&self, words: &[Cell<u64>]) -> Result<usize, i32> {
        let slot = match self.header.kind {
            RecordKind::Entry | RecordKind::HostEntry => ENTRY_DELIMITER,
            RecordKind::Form => FORM_DELIMITER,
            RecordKind::Call | RecordKind::Link | RecordKind::Start => return Err(ERR_OUT_OF_BOUNDS),
        };
        usize::try_from(word(words, self.at / SLOT + slot as usize)?.get()).map_err(|_| ERR_OUT_OF_BOUNDS)
    }
}

/// What a capture found. See the fields of [`WasmContinuation`].
struct Captured<'gc> {
    winders: Value<'gc>,
    marks: Value<'gc>,
    /// The continuation that holds the record below, or `#f`.
    below: Value<'gc>,
    next_marks: Value<'gc>,
    next_at: u32,
    /// Byte offset of the top record.
    frame: usize,
    start: usize,
}

impl<'gc> Captured<'gc> {
    /// Makes the continuation, with `count` items that are `fill`.
    fn make(&self, mc: &Mutation<'gc>, kind: ContinuationKind, count: usize, fill: Value<'gc>) -> Result<Gc<'gc, WasmContinuation>, i32> {
        let (top, start) = (offset_word(self.frame)?, offset_word(self.start)?);
        let kind = kind as u32;
        WasmContinuation::new(mc, self.winders, self.marks, self.below, self.next_marks, top, start, self.next_at, kind, false, count, fill)
            .map_err(code)
    }
}

/// What a guard that catches a raise runs.
#[derive(Clone, Copy)]
enum Handler {
    /// The resume function that takes the place of the record's own.
    Compiled(u32),
    /// The handler of `guard`, in a bytecode function with this many registers.
    Bytecode { guard: LiteGuard, registers: usize },
}

/// Where a jump lands once its winders have run.
enum Landing<'gc> {
    /// The record `found`, which a guard covers. A raise returns into it through `handler`, after the window shows
    /// `marks`, the marks of the frame that the record returns to, when they differ from the window's.
    Guard { found: Frame<'gc>, handler: Handler, winders: Value<'gc>, marks: Option<u64>, traces: Traces },
    /// The entry record at `at`, which a raise with no guard reaches.
    Uncaught { at: usize },
    /// The start record of the running coroutine, which a raise with no guard reaches.
    Failed,
    /// Closing (or resetting, when `renew != FALSE`) a coroutine once all its `after` winders have run.
    Closed { renew: Value<'gc> },
    /// The escape record `found` of continuation `k`.
    Escape { found: Frame<'gc>, k: Gc<'gc, WasmContinuation> },
    /// Continuation `k`'s records above `delimiter`.
    Reinstate { delimiter: Delimiter, k: Gc<'gc, WasmContinuation> },
    /// A throw that cannot happen: it raises `fault` instead.
    Refused(Fault),
}

/// What a jump that landed does next.
enum Landed<'gc> {
    /// Returns the window's `value` into the record at this byte offset.
    At(usize),
    /// Goes on as this jump, in the resumer of a coroutine that ended.
    GoesOn(Gc<'gc, WasmJump>),
}

impl<'gc> Landing<'gc> {
    /// Returns the winders that the jump runs to before it lands.
    fn winders(&self, mc: &Mutation<'gc>) -> Value<'gc> {
        match self {
            Landing::Guard { winders, .. } => *winders,
            // A run and a coroutine start with no winders.
            Landing::Uncaught { .. } | Landing::Failed | Landing::Closed { .. } | Landing::Refused(_) => Value::NULL,
            Landing::Escape { k, .. } | Landing::Reinstate { k, .. } => k.winders(mc),
        }
    }
}

/// One element of a winder chain: either a [`WasmWinder`] or a Scheme pair `(winder . parent)` built by `dynamic-wind`.
#[derive(Clone, Copy)]
pub(super) struct WinderNode<'gc> {
    node: Value<'gc>,
    before: Value<'gc>,
    pub(super) after: Value<'gc>,
    pub(super) parent: Value<'gc>,
}

/// Decodes `at` as a winder chain element: either a [`WasmWinder`] or a Scheme pair `(WasmWinder . parent)` built by `dynamic-wind`.
pub(super) fn winder_node<'gc>(mc: &Mutation<'gc>, at: Value<'gc>) -> Option<WinderNode<'gc>> {
    if let Some(w) = at.downcast::<WasmWinder>(mc) {
        return Some(WinderNode { node: at, before: w.before(mc), after: w.after(mc), parent: w.parent(mc) });
    }
    let cell = Pair::of(at)?;
    let w = cell.head(mc).downcast::<WasmWinder>(mc)?;
    Some(WinderNode { node: at, before: w.before(mc), after: w.after(mc), parent: cell.tail(mc) })
}

/// One thunk that a jump runs: `before` or `after` of a winder, called with the window's winders at `during`. When it
/// returns, the jump goes on with the winders at `after`. A finalizer is run the same way, with arguments.
struct Step<'gc> {
    thunk: Value<'gc>,
    arguments: Value<'gc>,
    during: Value<'gc>,
    after: Value<'gc>,
}

/// Makes an error object for `fault`, as the VM raises it.
fn fault_condition<'gc>(mc: &Mutation<'gc>, fault: Fault) -> Result<Value<'gc>, i32> {
    blamed_condition(mc, fault, None, Value::NULL)
}

/// Makes an error object for `fault` that blames `operation`, given `irritants`.
pub(crate) fn blamed_condition<'gc>(mc: &Mutation<'gc>, fault: Fault, operation: Option<Operation>, irritants: Value<'gc>) -> Result<Value<'gc>, i32> {
    note_allocated(MADE);
    let failure = mc.frozen(Failure { fault, operation }).map_err(code)?;
    let made = Condition::new(mc, failure, Value::VOID, irritants, Value::FALSE).map_err(code)?;
    Ok(Value::object(mc, made))
}

/// Returns whether `value` can name the operation that a fault is blamed on: a symbol, or a pair whose head is a symbol.
fn names_operation<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
    if ragwort_common_types::symbol::Symbol::of(value).is_some() {
        return true;
    }
    Pair::of(value).is_some_and(|pair| ragwort_common_types::symbol::Symbol::of(pair.head(mc)).is_some())
}

/// Makes the error object that [`raise_fault`] raises for `code`, with the operation and the values that the fault came
/// from when the runtime knows them: an intrinsic's own arguments, or the procedure and the count of a refused call.
pub(crate) fn code_condition<'gc>(mc: &Mutation<'gc>, code: i32) -> Result<Value<'gc>, i32> {
    let fault = fault_of(code)?;
    if code == REFUSED_FAULT {
        let pairs = Pairs::new(mc);
        return match REFUSED_CALL.take() {
            Some(RefusedCall::Procedure { procedure, count }) => {
                let procedure = Value::from_bits(procedure);
                let irritants = if fault == Fault::Arity {
                    let count = Value::fixnum(i64::try_from(count).unwrap_or(i64::MAX)).unwrap_or(Value::FALSE);
                    pairs.list(&[procedure, count]).map_err(crate::code)?
                } else {
                    pairs.list(&[procedure]).map_err(crate::code)?
                };
                blamed_condition(mc, fault, None, irritants)
            }
            Some(RefusedCall::Host { number, leading, rest }) => {
                let mut irritants = Value::from_bits(rest);
                for bits in leading.into_iter().rev() {
                    irritants = pairs.cons(Value::from_bits(bits), irritants).map_err(crate::code)?.value(mc);
                }
                let name = crate::control::host_name(mc, number)?;
                let irritants = pairs.cons(name, irritants).map_err(crate::code)?.value(mc);
                blamed_condition(mc, fault, Some(Operation::Host(number)), irritants)
            }
            None => fault_condition(mc, fault),
        };
    }
    if code >= 0
        && let Some((operation, arguments)) = crate::intrinsics::take_origin(fault)
    {
        let mut items = ScratchVec::new(mc);
        for bits in arguments {
            items.push(Value::from_bits(bits)).map_err(crate::code)?;
        }
        let intrinsic = ragwort_common_intrinsics::Intrinsic::from_u16(operation);
        // A script calls the procedure, whose arguments can differ from those of the intrinsic. A wrong count is one of the intrinsic's arguments, so that fault keeps its name.
        if fault != Fault::Arity
            && let Some((name, count)) = intrinsic.and_then(|intrinsic| intrinsic.procedure(&items))
        {
            let symbols = ragwort_common_types::symbol::Symbols::of_arena(mc).map_err(crate::code)?;
            let name = symbols.intern_str(&ragwort_common_types::string::Strings::new(mc), &name).map_err(crate::code)?;
            let irritants = Pairs::new(mc).list(&items[..count]).map_err(crate::code)?;
            let irritants = Pairs::new(mc).cons(name.value(mc), irritants).map_err(crate::code)?.value(mc);
            return blamed_condition(mc, fault, Some(Operation::First), irritants);
        }
        let irritants = Pairs::new(mc).list(&items).map_err(crate::code)?;
        // An operation that runs for its first argument is blamed on that argument when it names one, as on the VM.
        let for_first = intrinsic.is_some_and(|intrinsic| intrinsic.def().runs_for_first());
        if for_first && items.first().is_some_and(|&first| names_operation(mc, first)) {
            return blamed_condition(mc, fault, Some(Operation::First), irritants);
        }
        return blamed_condition(mc, fault, Some(Operation::Intrinsic(operation)), irritants);
    }
    fault_condition(mc, fault)
}

/// Makes a jump of `kind` to `target` that delivers `value`, with `list` when `value` is `VALUES`.
fn make_jump<'gc>(mc: &Mutation<'gc>, kind: JumpKind, target: Value<'gc>, value: Value<'gc>, list: Value<'gc>) -> Result<Gc<'gc, WasmJump>, i32> {
    note_allocated(MADE);
    WasmJump::new(mc, kind as u32, target, value, list, Value::FALSE).map_err(code)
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
        Fault::of_kind(kind).ok_or(ERR_INVALID_ARG)?
    } else {
        status_fault(code)
    };
    if fault.is_fatal() {
        let status = if fault == Fault::OutOfFuel {
            ERR_OUT_OF_WORK
        } else if fault == Fault::OutOfMemory {
            ERR_OUT_OF_MEMORY
        } else {
            ERR_INVALID_ARG
        };
        return Err(status);
    }
    Ok(fault)
}

/// Returns the fault of a runtime call that failed with `status`: the intrinsic's own when the call ran one.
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
    } else if status == crate::ERR_NO_FIELD {
        Fault::NoField
    } else if status == ERR_OUT_OF_MEMORY {
        Fault::OutOfMemory
    } else if status == ERR_OUT_OF_WORK {
        Fault::OutOfFuel
    } else {
        Fault::Malformed
    }
}

/// Moves `count` words from index `from` to index `to`. The two ranges may overlap.
fn move_words(words: &[Cell<u64>], from: usize, to: usize, count: usize) -> Result<(), i32> {
    if from == to {
        return Ok(());
    }
    for step in 0..count {
        let index = if to > from {
            count - 1 - step
        } else {
            step
        };
        word(words, to + index)?.set(word(words, from + index)?.get());
    }
    Ok(())
}

impl Stacks {
    /// Returns the running segment's words, the slots in use, and the running coroutine.
    fn running<'gc>(&self, mc: &Mutation<'gc>) -> Result<(&'gc [Cell<u64>], usize), i32> {
        let top = self.used()?;
        Ok((self.words(mc), top))
    }

    /// Returns the words of the running segment, which has at least `end` of them. Grows it if it is shorter.
    pub(super) fn words_up_to<'gc>(&mut self, mc: &Mutation<'gc>, end: usize) -> Result<&'gc [Cell<u64>], i32> {
        let (words, used) = self.running(mc)?;
        if end <= words.len() {
            return Ok(words);
        }
        self.grow(mc, end - used)?;
        Ok(self.words(mc))
    }

    /// Writes a record of `kind` at `sp` that returns into function `resume`, holding `values` after its header, and makes
    /// it the top record. With `marked`, a return into it restores the current marks. Grows the segment when it is full.
    /// Returns the record's offset.
    fn push_record<'gc>(&mut self, mc: &Mutation<'gc>, resume: u32, kind: RecordKind, marked: bool, values: &[Value<'gc>]) -> Result<usize, i32> {
        let slots = RECORD_HEADER_SLOTS as usize + values.len();
        let top = self.used()?;
        let words = self.words_up_to(mc, top + slots)?;
        let at = self.write_record(words, top, resume, kind, marked, values)?;
        self.window.sp.set(self.window.sp.get() + slots * SLOT);
        Ok(at)
    }

    /// Writes a record as [`Stacks::push_record`] does, at slot `top` of the running segment's `words`, and makes it the top record. The
    /// caller sets `sp`.
    fn write_record(&self, words: &[Cell<u64>], top: usize, resume: u32, kind: RecordKind, marked: bool, values: &[Value<'_>]) -> Result<usize, i32> {
        let slots = RECORD_HEADER_SLOTS as usize + values.len();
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
        Ok(at)
    }

    /// Makes the record at `at`, `slots` long, the top record, as a return into it expects.
    fn cut_to(&self, at: usize, slots: usize) {
        self.window.frame.set(at);
        self.window.sp.set(self.window.base.get() + at + slots * SLOT);
    }

    /// Captures a continuation. A full one takes the records above the delimiter, or above the link record that an earlier capture
    /// left there. A few are copied. More move into the continuation, and a link record that stands for them takes their place,
    /// so that no capture copies them again.
    pub(super) fn capture<'gc>(&mut self, mc: &Mutation<'gc>, kind: ContinuationKind) -> Result<Value<'gc>, i32> {
        note_allocated(MADE);
        let winders = Value::from_bits(self.window.winders.get());
        let marks = Value::from_bits(self.window.marks.get());
        if kind == ContinuationKind::Escape {
            let made = WasmContinuation::new(mc, winders, marks, Value::FALSE, Value::FALSE, 0, 0, 0, kind as u32, false, 0, Value::VOID)
                .map_err(code)?;
            let k = Value::object(mc, made);
            self.push_record(mc, support(Support::EscapeExit), RecordKind::Call, true, &[k])?;
            return Ok(k);
        }
        let (words, top) = self.running(mc)?;
        let found = Delimiter::read(words, top, self.window.delimiter.get())?;
        let frame = self.window.frame.get();
        let header = Header::read(words, top, frame)?;
        let start = found.end();
        // The caller calls the procedure next as a tail call, so what lies above the top record is not needed.
        let count = (frame + header.slots * SLOT).saturating_sub(start) / SLOT;
        if found.linked || count > COPIED {
            return self.capture_many(mc);
        }
        // A return into the top record restores these marks.
        let marks = header.marks.map_or(marks, Value::from_bits);
        let captured = Captured { winders, marks, below: Value::FALSE, next_marks: Value::NULL, next_at: 0, frame, start };
        Ok(Value::object(mc, self.copied(mc, &captured, count)?))
    }

    /// Captures a full continuation over many records, or over a link record. See [`Stacks::capture`].
    #[inline(never)]
    fn capture_many<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<Value<'gc>, i32> {
        let (words, top) = self.running(mc)?;
        let segment = Stretch { words, top, origin: 0 };
        let found = Delimiter::read(words, top, self.window.delimiter.get())?;
        let frame = self.window.frame.get();
        let header = segment.header(frame)?;
        let mut captured = Captured {
            winders: Value::from_bits(self.window.winders.get()),
            marks: Value::from_bits(header.marks.unwrap_or(self.window.marks.get())),
            below: Value::FALSE,
            next_marks: Value::NULL,
            next_at: 0,
            frame,
            start: found.end(),
        };
        if found.linked {
            let link = segment.header(captured.start)?;
            let mut record = Held::of_link(mc, &segment, captured.start, &link)?;
            if record.at != record.continuation.top(mc) as usize
                && let Some(trimmed) = record.trimmed(mc)?
            {
                word(words, captured.start / SLOT + LINK_CONTINUATION as usize)?.set(Value::object(mc, trimmed.continuation).to_bits());
                record = trimmed;
            }
            captured.next_at = record.word()?;
            captured.next_marks = record.marks.map_or(Value::NULL, Value::from_bits);
            captured.below = Value::object(mc, record.continuation);
            captured.start += link.slots * SLOT;
        }
        let first = captured.start / SLOT;
        let end = frame / SLOT + header.slots;
        let count = end.saturating_sub(first);
        let made = if count > first + FRESH_SLOTS {
            // The continuation takes over the segment, which costs less than a copy of the records.
            let (old, _) = self.place(mc, Value::from_bits(self.current)).ok_or(ERR_INVALID_ARG)?;
            let made = captured.make(mc, ContinuationKind::Segment, 1, Value::object(mc, old))?;
            self.hand_over(mc, first, end)?;
            made
        } else {
            let room = LINK_RECORD_SLOTS as usize;
            if count > COPIED && !found.linked && first + room > words.len() {
                self.grow(mc, room)?;
            }
            self.copied(mc, &captured, count)?
        };
        if count > COPIED {
            self.leave_link(mc, &found, Held { continuation: made, at: frame, marks: header.marks, tail: false })?;
        }
        Ok(Value::object(mc, made))
    }

    /// Returns a continuation with a copy of `count` slots of records.
    fn copied<'gc>(&self, mc: &Mutation<'gc>, captured: &Captured<'gc>, count: usize) -> Result<Gc<'gc, WasmContinuation>, i32> {
        // Copying costs one unit a slot.
        mc.spend_work(count as u64).map_err(code)?;
        note_allocated(count * SLOT);
        let made = captured.make(mc, ContinuationKind::Full, count, Value::VOID)?;
        if count > 0 {
            let (segment, _) = self.place(mc, Value::from_bits(self.current)).ok_or(ERR_INVALID_ARG)?;
            let first = captured.start / SLOT;
            made.items(mc).copy_from(mc, segment.slots(mc).slice(first..first + count).ok_or(ERR_OUT_OF_BOUNDS)?);
        }
        Ok(made)
    }

    /// Cuts the records above `delimiter` and makes a link record that stands for `record`, which a continuation took, the top
    /// record in their place.
    #[inline(never)]
    fn leave_link<'gc>(&mut self, mc: &Mutation<'gc>, delimiter: &Delimiter, record: Held<'gc>) -> Result<(), i32> {
        self.write_link(mc, self.words(mc), delimiter, record, 0)?;
        self.cut_to(delimiter.end(), LINK_RECORD_SLOTS as usize);
        Ok(())
    }

    /// Writes the link record that stands for `record` above `delimiter`, and says so in the window. The next return into it may copy
    /// back `run` bytes.
    fn write_link<'gc>(&self, mc: &Mutation<'gc>, words: &[Cell<u64>], delimiter: &Delimiter, record: Held<'gc>, run: usize) -> Result<(), i32> {
        let first = delimiter.end() / SLOT;
        let slots = words.get(first..first + LINK_RECORD_SLOTS as usize).ok_or(ERR_OUT_OF_BOUNDS)?;
        let mut link = delimiter.at as u64 | u64::from(support(Support::Underflow)) << RECORD_RESUME_SHIFT;
        if record.marks.is_some() {
            link |= RECORD_MARKED;
        }
        if record.tail {
            link |= RECORD_TAIL;
        }
        let held = [
            link,
            RecordKind::Link.size_word(LINK_RECORD_SLOTS),
            record.marks.unwrap_or(Value::NULL.to_bits()),
            Value::object(mc, record.continuation).to_bits(),
            record.at as u64,
            run as u64,
        ];
        for (slot, bits) in slots.iter().zip(held) {
            slot.set(bits);
        }
        self.window.delimiter.set(delimiter.at | DELIMITER_LINKED as usize);
        Ok(())
    }

    /// Copies `record` back from its continuation, and the records below it that fit in `run` bytes with it, to right above
    /// `delimiter`, where nothing is left but `values` slots on top of the stack. Those stay on top. A link record below the copies
    /// stands for the records that are left. Makes the copy of `record` the top record and returns its offset.
    fn bring_back<'gc>(&mut self, mc: &Mutation<'gc>, delimiter: &Delimiter, record: Held<'gc>, run: usize, values: usize) -> Result<usize, i32> {
        let start = record.continuation.start(mc) as usize;
        let held = Stretch::held(mc, record.continuation);
        let mut bottom = record.at;
        let mut header = held.header(bottom)?;
        let end = bottom + header.slots * SLOT;
        while header.parent >= start && end - header.parent <= run {
            bottom = header.parent;
            header = held.header(bottom)?;
        }
        let mut left = Held::below(mc, record.continuation);
        if header.parent >= start {
            let marks = held.header(header.parent)?.marks;
            left = Some(Held { continuation: record.continuation, at: header.parent, marks, tail: false });
        }
        let count = (end - bottom) / SLOT;
        // Copying costs one unit a slot.
        mc.spend_work((count + values) as u64).map_err(code)?;
        let first = delimiter.end() / SLOT;
        let mut to = first;
        if left.is_some() {
            to += LINK_RECORD_SLOTS as usize;
        }
        let top = self.used()?;
        let used = to + count + values;
        let (words, _) = self.running(mc)?;
        if used > words.len() {
            self.grow(mc, used - top)?;
        }
        let (words, _) = self.running(mc)?;
        move_words(words, top - values, to + count, values)?;
        let copies = words.get(to..to + count).ok_or(ERR_OUT_OF_BOUNDS)?;
        let source = held.index(bottom)?;
        for (copy, original) in copies.iter().zip(held.words.get(source..source + count).ok_or(ERR_OUT_OF_BOUNDS)?) {
            copy.set(original.get());
        }
        // The parents move with their records, and the bottom one is what lies below the copies.
        let mut at = record.at;
        loop {
            let link = word(words, to + (at - bottom) / SLOT + RECORD_LINK as usize / SLOT)?;
            let parent = (link.get() & RECORD_PARENT_MASK) as usize;
            if at == bottom {
                let below = if left.is_some() {
                    delimiter.end()
                } else {
                    delimiter.at
                };
                link.set(link.get() & !RECORD_PARENT_MASK | below as u64);
                break;
            }
            link.set(link.get() & !RECORD_PARENT_MASK | (to * SLOT + (parent - bottom)) as u64);
            at = parent;
        }
        if let Some(left) = left {
            // Each return doubles what the next one copies, so that a deep return calls the runtime seldom.
            self.write_link(mc, words, delimiter, left, (2 * count * SLOT).min(MAX_RUN))?;
        } else {
            self.window.delimiter.set(delimiter.at);
        }
        let frame = to * SLOT + (record.at - bottom);
        self.window.frame.set(frame);
        self.window.sp.set(self.window.base.get() + used * SLOT);
        Ok(frame)
    }

    /// Makes `found` the top record, and copies it back first if a continuation holds it. Returns its offset.
    fn cut_to_found<'gc>(&mut self, mc: &Mutation<'gc>, found: &Frame<'gc>) -> Result<usize, i32> {
        let Some(continuation) = found.held else {
            self.cut_to(found.at, found.header.slots);
            return Ok(found.at);
        };
        let (words, top) = self.running(mc)?;
        let delimiter = Delimiter::read(words, top, found.delimiter)?;
        self.cut_to(delimiter.at, delimiter.header.slots);
        let record = Held { continuation, at: found.at, marks: None, tail: false };
        self.bring_back(mc, &delimiter, record, 0, 0)
    }

    /// Does the work of [`underflow`].
    fn underflow<'gc>(&mut self, mc: &Mutation<'gc>, record: usize) -> Result<i32, i32> {
        let (words, top) = self.running(mc)?;
        let delimiter = Delimiter::read(words, top, self.window.delimiter.get())?;
        if !delimiter.linked || record != delimiter.end() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        let segment = Stretch { words, top, origin: 0 };
        let link = segment.header(record)?;
        let held = Held::of_link(mc, &segment, record, &link)?;
        let run = segment.slot(record, LINK_RUN)? as usize;
        let values = top - record / SLOT - link.slots;
        let at = self.bring_back(mc, &delimiter, held, run, values)?;
        i32::try_from(at).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Returns the delimiter word of the innermost delimiter at or below byte offset `at` of the running segment.
    fn delimiter_below(&self, mc: &Mutation<'_>, at: usize) -> Result<usize, i32> {
        let mut delimiter = self.window.delimiter.get();
        while delimiter_at(delimiter) > at {
            let (words, top) = self.running(mc)?;
            let below = Delimiter::read(words, top, delimiter)?.below(words)?;
            if below >= delimiter {
                return Err(ERR_OUT_OF_BOUNDS);
            }
            mc.spend_work(1).map_err(code)?;
            delimiter = below;
        }
        Ok(delimiter)
    }

    /// Runs `jump` until it lands, or until it needs to call a winder's thunk. Returns the record to return the window's
    /// `value` into.
    fn jump<'gc>(&mut self, mc: &Mutation<'gc>, jump: Gc<'gc, WasmJump>) -> Result<i32, i32> {
        let mut jump = jump;
        loop {
            if jump.kind(mc) >= JumpKind::Finalize as u32 {
                match self.finalize(mc, jump)? {
                    Finalizing::At(at) => return Ok(at),
                    Finalizing::GoesOn(raise) => jump = raise,
                }
                continue;
            }
            let landing = if jump.kind(mc) == JumpKind::Throw as u32 {
                self.throw_landing(mc, jump)?
            } else if jump.kind(mc) == JumpKind::Close as u32 {
                Landing::Closed { renew: jump.delivered(mc) }
            } else {
                let landing = self.raise_landing(mc)?;
                self.trace_raise(mc, jump, &landing)?;
                landing
            };
            if let Landing::Refused(fault) = landing {
                jump = make_raise(mc, fault_condition(mc, fault)?)?;
                continue;
            }
            if let Some(step) = self.wind_step(mc, landing.winders(mc))? {
                return self.run_thunk(mc, jump, step);
            }
            match self.land(mc, jump, landing)? {
                Landed::At(at) => return i32::try_from(at).map_err(|_| ERR_OUT_OF_BOUNDS),
                Landed::GoesOn(next) => jump = next,
            }
        }
    }

    fn throw_landing<'gc>(&self, mc: &Mutation<'gc>, jump: Gc<'gc, WasmJump>) -> Result<Landing<'gc>, i32> {
        let Some(k) = jump.target(mc).downcast::<WasmContinuation>(mc) else {
            return Ok(Landing::Refused(Fault::NotProcedure));
        };
        let (words, top) = self.running(mc)?;
        if k.kind(mc) != ContinuationKind::Escape as u32 {
            let delimiter = Delimiter::read(words, top, self.window.delimiter.get())?;
            return Ok(Landing::Reinstate { delimiter, k });
        }
        // While the call of `call/ec` has not returned, its escape record is among those of this run. A capture may have moved it. The
        // record decides, and not whether `k` was used: a stack that was entered again or copied can use its own record once more.
        let escape = support(Support::EscapeExit);
        let wanted = Value::object(mc, k).to_bits();
        let mut frames = Frames::new(words, top, self.window.frame.get());
        loop {
            let found = frames.read(mc)?;
            mc.spend_work(1).map_err(code)?;
            if found.header.kind.is_bottom() {
                return Ok(Landing::Refused(Fault::ContinuationUsed));
            }
            if found.header.resume == escape && frames.slot(ESCAPE_CONTINUATION)? == wanted {
                return Ok(Landing::Escape { found, k });
            }
            frames.down(mc, &found);
        }
    }

    fn raise_landing<'gc>(&self, mc: &Mutation<'gc>) -> Result<Landing<'gc>, i32> {
        let (words, top) = self.running(mc)?;
        let winders = Value::from_bits(self.window.winders.get());
        let mut frames = Frames::new(words, top, self.window.frame.get());
        let mut marks = None;
        loop {
            let found = frames.read(mc)?;
            // Searching costs one unit a record, as in the VM.
            mc.spend_work(1).map_err(code)?;
            if found.header.kind.is_entry() {
                return Ok(Landing::Uncaught { at: found.at });
            }
            if found.header.kind == RecordKind::Start {
                return Ok(Landing::Failed);
            }
            if found.marks.is_some() {
                marks = found.marks;
            }
            if let Some((code, at)) = frames.bytecode(mc, &found.header)
                && let Some(body) = code.body(mc)
            {
                mc.spend_work(body.guards.len() as u64).map_err(crate::code)?;
                // An inner guard comes before those around it.
                for guard in &body.guards {
                    if !(guard.start as usize..guard.end as usize).contains(&at) {
                        continue;
                    }
                    let saved = match guard.winders {
                        Some(register) => Value::from_bits(frames.slot(FRAME_CLOSURE + 1 + u32::from(register))?),
                        None => winders,
                    };
                    if !Self::is_tail(mc, saved, winders)? {
                        continue;
                    }
                    let traces = if guard.takes_trace {
                        Traces::All
                    } else if guard.traced {
                        Traces::Errors
                    } else {
                        Traces::None
                    };
                    let handler = Handler::Bytecode { guard: *guard, registers: body.registers as usize };
                    return Ok(Landing::Guard { found, handler, winders: saved, marks, traces });
                }
            }
            let guard = GUARDS.with(|guards| guards.borrow().get(&found.header.resume).copied());
            if let Some(guard) = guard {
                let saved = match guard.winders {
                    Some(slot) => Value::from_bits(frames.slot(slot)?),
                    None => winders,
                };
                // A guard inside a winder that the raise leaves is passed over, as in the VM.
                if Self::is_tail(mc, saved, winders)? {
                    return Ok(Landing::Guard { found, handler: Handler::Compiled(guard.handler), winders: saved, marks, traces: guard.traces });
                }
            }
            if found.header.marks.is_some() {
                marks = found.header.marks;
            }
            frames.down(mc, &found);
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
            return Ok(Some(Step { thunk: winder.after, arguments: Value::NULL, during: winder.parent, after: winder.parent }));
        }
        let winder = to[to.len() - 1 - common];
        Ok(Some(Step { thunk: winder.before, arguments: Value::NULL, during: winder.parent, after: winder.node }))
    }

    /// Validates that `winders` is a proper winder chain (accepting both `WasmWinder` and Scheme lists of `Winder`s) and
    /// installs it as the running program's winders.
    pub(super) fn set_winders<'gc>(&self, mc: &Mutation<'gc>, winders: Value<'gc>) -> Result<i32, i32> {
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
        self.push_record(mc, support(Support::Wind), RecordKind::Call, false, &[Value::object(mc, jump), step.after])?;
        self.window.winders.set(step.during.to_bits());
        let at = self.push_record(mc, support(Support::Apply), RecordKind::Call, false, &[step.thunk, step.arguments])?;
        self.window.value.set(Value::VOID.to_bits());
        i32::try_from(at).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Lands `jump`: cuts the stack to its record and leaves the value to deliver in the window. Returns the record, or the jump
    /// that goes on in the resumer of a coroutine that `jump` ended.
    fn land<'gc>(&mut self, mc: &Mutation<'gc>, jump: Gc<'gc, WasmJump>, landing: Landing<'gc>) -> Result<Landed<'gc>, i32> {
        // Every landing cuts the records above the one it keeps.
        let keep = match &landing {
            Landing::Guard { found, .. } | Landing::Escape { found, .. } => {
                if found.held.is_some() {
                    found.delimiter
                } else {
                    found.at
                }
            }
            Landing::Uncaught { at } => *at,
            Landing::Reinstate { delimiter, .. } => delimiter.at,
            Landing::Failed | Landing::Closed { .. } => 0,
            Landing::Refused(_) => return Err(ERR_INVALID_ARG),
        };
        let mut delimiter = self.delimiter_below(mc, keep)?;
        if delimiter_at(delimiter) == keep {
            // A link record above it is cut too.
            delimiter = keep;
        }
        self.window.delimiter.set(delimiter);
        let (words, top) = self.running(mc)?;
        let at = match landing {
            Landing::Guard { found, handler, marks, traces, .. } => {
                let at = self.cut_to_found(mc, &found)?;
                if traces == Traces::All {
                    self.raise_trace = jump.trace(mc).to_bits();
                }
                match handler {
                    Handler::Compiled(handler) => rewrite_resume(self.words(mc), at, handler)?,
                    Handler::Bytecode { guard, registers } => self.enter_handler(mc, at, &guard, registers, jump.delivered(mc))?,
                }
                if let Some(marks) = marks {
                    self.window.marks.set(marks);
                }
                at
            }
            Landing::Uncaught { at } => {
                let header = Header::read(words, top, at)?;
                let link = word(words, at / SLOT + RECORD_LINK as usize / SLOT)?;
                let resume = support(Support::RaiseToHost);
                link.set(link.get() & !(u64::from(u32::MAX) << RECORD_RESUME_SHIFT) | u64::from(resume) << RECORD_RESUME_SHIFT);
                self.cut_to(at, header.slots);
                self.raise_trace = jump.trace(mc).to_bits();
                at
            }
            Landing::Failed => {
                // If an `after` thunk failed while `co/reset` was closing this coroutine, still reset its body.
                let co = Value::from_bits(self.current).downcast::<WasmCoroutine>(mc);
                let renew = co.filter(|c| c.state(mc) == CORO_CLOSING).map_or(Value::FALSE, |c| c.proc(mc));
                let mut next = jump;
                if let Some(co) = co
                    && let Some(finalize) = Self::take_finalizers(mc, co, Ended::Error(jump.target(mc)))?
                {
                    finalize.set_trace(mc, jump.trace(mc));
                    next = finalize;
                }
                self.leave(mc, CORO_FAILED)?;
                if let Some(co) = co
                    && renew != Value::FALSE
                {
                    self.reset_coroutine_body(mc, co, renew, self.running_marks())?;
                }
                return Ok(Landed::GoesOn(next));
            }
            Landing::Closed { renew } => {
                let co_val = Value::from_bits(self.current);
                let co = co_val.downcast::<WasmCoroutine>(mc).ok_or(ERR_INVALID_ARG)?;
                let returned = if renew != Value::FALSE {
                    co_val
                } else {
                    Value::VOID
                };
                let finalize = Self::take_finalizers(mc, co, Ended::Cancelled { returned })?;
                let resumer_frame = self.leave(mc, CORO_DEAD)? as usize;
                if renew != Value::FALSE {
                    self.reset_coroutine_body(mc, co, renew, self.running_marks())?;
                }
                if let Some(finalize) = finalize {
                    return Ok(Landed::GoesOn(finalize));
                }
                self.window.value.set(returned.to_bits());
                return Ok(Landed::At(resumer_frame));
            }
            Landing::Escape { found, k } => {
                k.set_used(mc, true);
                self.cut_to_found(mc, &found)?
            }
            Landing::Reinstate { delimiter, k } => self.install(mc, &delimiter, k)?,
            Landing::Refused(_) => return Err(ERR_INVALID_ARG),
        };
        self.window.value.set(jump.delivered(mc).to_bits());
        if jump.delivered(mc) == Value::VALUES {
            self.put_list(mc, jump.list(mc))?;
        }
        Ok(Landed::At(at))
    }

    /// Has the bytecode function whose record is the top one, at byte offset `at`, go on in the handler of `guard`, which caught `raised`.
    fn enter_handler<'gc>(&mut self, mc: &Mutation<'gc>, at: usize, guard: &LiteGuard, registers: usize, raised: Value<'gc>) -> Result<(), i32> {
        let (record, end) = (at / SLOT, self.used()?);
        let first = record + FRAME_CLOSURE as usize + 1;
        let words = self.words_up_to(mc, first + registers)?;
        // The registers above the call that was in progress are not in use.
        for slot in words.get(end..first + registers).unwrap_or(&[]) {
            slot.set(Value::VOID.to_bits());
        }
        word(words, first + guard.caught as usize)?.set(raised.to_bits());
        let slots = first + registers - record;
        let size = RecordKind::Call.size_word(slots as u32) | FRAME_GOES_ON | u64::from(guard.handler) << FRAME_PC_SHIFT;
        word(words, record + RECORD_SIZE as usize / SLOT)?.set(size);
        self.cut_to(at, slots);
        Ok(())
    }

    /// Replaces the records above `delimiter` with those of continuation `k`, which come back as returns reach them, and shows its
    /// marks. Returns its top record.
    fn install<'gc>(&mut self, mc: &Mutation<'gc>, delimiter: &Delimiter, k: Gc<'gc, WasmContinuation>) -> Result<usize, i32> {
        self.cut_to(delimiter.at, delimiter.header.slots);
        self.window.marks.set(k.marks(mc).to_bits());
        let Some(record) = Held::top(mc, k) else {
            return Ok(delimiter.at);
        };
        self.bring_back(mc, delimiter, record, 0, 0)
    }

    fn unwind_run<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<i32, i32> {
        loop {
            let (words, top) = self.running(mc)?;
            let found = Delimiter::read(words, top, self.window.delimiter.get())?;
            if found.header.kind == RecordKind::Form {
                // The run may have no work left, so this charges none.
                self.window.delimiter.set(found.below(words)?);
                continue;
            }
            if found.header.kind.is_entry() {
                let winders = word(words, found.at / SLOT + ENTRY_WINDERS as usize)?.get();
                self.window.sp.set(self.window.base.get() + found.at);
                self.window.frame.set(found.header.parent);
                if let Some(marks) = found.header.marks {
                    self.window.marks.set(marks);
                }
                self.window.winders.set(winders);
                self.window.delimiter.set(found.below(words)?);
                return Ok(OK);
            }
            // A start record: the coroutine's body did not return, and it cannot go on. After a fatal status nothing may run, so
            // its finalizers do not either.
            if let Some(co) = Value::from_bits(self.current).downcast::<WasmCoroutine>(mc) {
                co.set_finalizers(mc, Value::NULL);
            }
            self.leave(mc, CORO_DEAD)?;
        }
    }

    /// Sets mark `key` to `value` for the running frame, whose own marks lie above those of its top record. Replaces the
    /// frame's own mark for `key` if it has one, so a loop that sets a mark in tail position runs in constant space.
    pub(super) fn set_mark<'gc>(&mut self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<i32, i32> {
        let (words, top) = self.running(mc)?;
        let frame = self.window.frame.get();
        let header = Header::read(words, top, frame)?;
        let returns = matches!(header.kind, RecordKind::Call | RecordKind::Link);
        let marks = Marks::from_bits(self.window.marks.get());
        // A record without saved marks has seen no mark change while on top: the frame has none of its own yet. Code
        // above an entry or start record starts with no marks, so all of them are its own. A form counts the marks of the
        // code that called it as its own too: a return into its record restores them.
        let under = if returns {
            header.marks.map_or(marks, Marks::from_bits)
        } else {
            Marks::NONE
        };
        let made = marks.set(mc, under, key, value)?;
        if returns && header.marks.is_none() {
            word(words, frame / SLOT + RECORD_MARKS as usize / SLOT)?.set(marks.value().to_bits());
            let link = word(words, frame / SLOT + RECORD_LINK as usize / SLOT)?;
            link.set(link.get() | RECORD_MARKED);
        }
        self.window.marks.set(made.value().to_bits());
        Ok(OK)
    }
}

/// How a control call starts a jump.
#[derive(Clone, Copy)]
pub(super) enum Begin {
    /// Throws value `value` to continuation `k`. With `VALUES`, `list` holds the values.
    Throw { k: u64, value: u64, list: u64 },
    /// Raises `value`.
    Raise(u64),
    /// Raises `value` again, with the calls `trace` that [`take_trace`] gave when a guard caught it.
    RaiseAgain { value: u64, trace: u64 },
    /// Raises an error object for a fault. See [`raise_fault`].
    Fault(i32),
    /// Goes on with a `WasmJump` after a winder's thunk returned.
    Resume(u64),
}

impl Begin {
    /// Makes the jump.
    fn jump<'gc>(self, mc: &Mutation<'gc>) -> Result<Gc<'gc, WasmJump>, i32> {
        match self {
            Begin::Throw { k, value, list } => {
                make_jump(mc, JumpKind::Throw, Value::from_bits(k), Value::from_bits(value), Value::from_bits(list))
            }
            Begin::Raise(value) => make_raise(mc, Value::from_bits(value)),
            Begin::RaiseAgain { value, trace } => {
                let raise = make_raise(mc, Value::from_bits(value))?;
                raise.set_trace(mc, Value::from_bits(trace));
                Ok(raise)
            }
            Begin::Fault(code) => make_raise(mc, code_condition(mc, code)?),
            Begin::Resume(jump) => Value::from_bits(jump).downcast::<WasmJump>(mc).ok_or(ERR_TYPE),
        }
    }
}

impl Runtime {
    /// Pops the values that go with a returned `VALUES` and returns them as a list. They stay on the stack during a collection
    /// that the list needs. Nothing roots the list, so no collection may run before it has a place.
    fn listed_values(&mut self) -> Result<u64, i32> {
        let count = usize::try_from(self.stacks.window.count.get()).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        let first = self.arena.mutate(|mc| {
            room(mc, Pairs::room(count))?;
            self.stacks.listed_values(mc).map(Value::to_bits)
        });
        let again = match first {
            Err(ERR_NEEDS_COLLECTION) => {
                self.collect_for_call()?;
                true
            }
            Err(ERR_OUT_OF_MEMORY) => self.collect_for_retry()?,
            _ => false,
        };
        let mut listed = first;
        if again {
            listed = self.arena.mutate(|mc| self.stacks.listed_values(mc).map(Value::to_bits));
        }
        let list = listed?;
        self.stacks.pop(count);
        self.pause_if_due();
        Ok(list)
    }

    /// Makes the jump that `begin` describes and runs it, and reports the record to return into.
    fn run_jump(&mut self, begin: Begin) -> i32 {
        let Runtime { arena, stacks, .. } = self;
        let result = arena.mutate(|mc| stacks.begin_jump(mc, begin));
        self.pause_if_due();
        report(result)
    }
}

/// Throws `value` to continuation `k`: runs the winders between here and `k`, then returns `value` to `k`'s top record,
/// or to the record below an escape continuation's escape record. A used escape continuation raises
/// `continuation-used`. With `value` `VALUES`, the values on top of the stack go along.
pub fn throw(k: u64, value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let mut list = Value::NULL.to_bits();
        // The jump cuts the stack, so it takes the values along in a list.
        if value == Value::VALUES.to_bits() {
            list = match rt.listed_values() {
                Ok(list) => list,
                Err(status) => return report(Err(status)),
            };
        }
        rt.run_jump(Begin::Throw { k, value, list })
    })
}

/// Raises `value`: runs the winders between here and the nearest guard, then returns `value` into the guard's record
/// through its handler. With no guard in the run, the entry record returns to the host with `STATUS_RAISED`; with none in
/// a coroutine, the coroutine dies and the raise goes on in its resumer.
pub fn raise(value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| rt.run_jump(Begin::Raise(value)))
}

/// Raises `value` as [`raise`] does, with the calls `trace` that `take_trace` gave when a guard caught it.
pub fn raise_again(value: u64, trace: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| rt.run_jump(Begin::RaiseAgain { value, trace }))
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
/// - `Full` takes the records above the delimiter: the form's record, the run's entry record or the coroutine's start record. A few
///   are copied; more move into the continuation, and a link record takes their place.
/// - `Escape` moves nothing and writes an escape record, which marks it used when `call/ec` returns.
///
/// The caller then calls the procedure with the continuation as a tail call, so it returns into the top record.
pub fn capture(kind: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let kind = if kind == ContinuationKind::Full as u32 {
                ContinuationKind::Full
            } else if kind == ContinuationKind::Escape as u32 {
                ContinuationKind::Escape
            } else {
                return Err(ERR_INVALID_ARG);
            };
            stacks.capture(mc, kind).map(Value::to_bits)
        });
        rt.pause_if_due();
        report_value(result)
    })
}

/// Copies records back from the continuation that the link record at `record` names, and returns the offset of the top one. A
/// return into the link record goes on into that one, with the same value. The values that go with a returned `VALUES` stay on
/// top of the stack. The support module's underflow function calls it.
pub fn underflow(record: u32) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| stacks.underflow(mc, record as usize));
        report(result)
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
            let at = stacks.push_record(mc, support(Support::Apply), RecordKind::Call, false, &values)?;
            stacks.window.value.set(Value::VOID.to_bits());
            i32::try_from(at).map_err(|_| ERR_OUT_OF_BOUNDS)
        });
        report(result)
    })
}

/// Marks escape continuation `k` used: the call of `call/ec` that made it returned into its escape record. The support module's
/// escape function calls it.
pub fn escape_done(k: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let result = rt.arena.mutate(|mc| {
            let made = Value::from_bits(k).downcast::<WasmContinuation>(mc).ok_or(ERR_TYPE)?;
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

/// Sets continuation mark `key` to `value` for the running frame. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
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
            let found = Marks::from_bits(stacks.window.marks.get()).get(mc, Value::from_bits(key))?;
            Ok(found.map_or(default, Value::to_bits))
        });
        report_value(result)
    })
}

/// Returns the values that `value` stands for, as a list: for `VALUES` the ones on top of the stack, which it pops, else the one
/// value.
pub fn values_list(value: u64) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        if value == Value::VALUES.to_bits() {
            let result = rt.listed_values();
            return report_value(result);
        }
        let Runtime { arena, .. } = rt;
        let result = arena.mutate(|mc| {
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
            match resolve_target(mc, Value::from_bits(procedure), count as usize) {
                Target::Function(_, takes) if takes.through_apply() => THROUGH_APPLY,
                Target::Function(func_idx, _) => i32::try_from(func_idx).unwrap_or(-2),
                Target::Continuation if count == 1 => -1,
                Target::Continuation => THROUGH_APPLY,
                Target::Refused(fault) => refuse_call(fault, procedure, count as usize),
            }
        })
    })
}

/// Like [`call_target`], for a call with the arguments in list `arguments`, of any length: for a closure or
/// `case-lambda` closure, returns its funcref-table index, with the count of arguments that it takes as parameters
/// shifted by 32, and bit 40 set when its last parameter takes the others as a list.
///
/// Negative results:
/// - `-1`: continuation throw (`procedure` with `arguments`)
/// - `-2`: refused fault (raise via `gcc_raise_fault(-1)`)
pub fn apply_target(procedure: u64, arguments: u64) -> i64 {
    with_arena_mut(-i64::from(crate::ERR_NOT_INITIALIZED), |rt| {
        rt.arena.mutate(|mc| {
            set_last_error(OK);
            let Some(length) = Pairs::new(mc).list_len(Value::from_bits(arguments)) else {
                return i64::from(refuse(Fault::ImproperList));
            };
            let count = usize::try_from(length).unwrap_or(usize::MAX);
            match resolve_target(mc, Value::from_bits(procedure), count) {
                Target::Function(func_idx, takes) => pack_apply_target(func_idx, takes),
                Target::Continuation => -1,
                Target::Refused(fault) => i64::from(refuse_call(fault, procedure, count)),
            }
        })
    })
}

/// What a call of a procedure with some number of arguments reaches.
enum Target {
    /// The function at this funcref-table index, which takes the arguments as `Takes` says.
    Function(u32, Takes),
    /// A continuation, whose call is a throw.
    Continuation,
    /// No call can happen, for this fault.
    Refused(Fault),
}

/// Returns what a call of `procedure` with `count` arguments reaches: a closure's function, or the clause of a `case-lambda`
/// closure that takes them, or a continuation.
fn resolve_target<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>, count: usize) -> Target {
    if let Some(closure) = procedure.downcast::<WasmClosure>(mc) {
        let takes = Takes::of(closure.arity(mc));
        if !takes.fits(count) {
            return Target::Refused(Fault::Arity);
        }
        return Target::Function(closure.func_idx(mc), takes);
    }
    if let Some(closure) = procedure.downcast::<WasmCaseClosure>(mc) {
        return match matching_clause(mc, closure, count) {
            Some((func_idx, takes)) => Target::Function(func_idx, takes),
            None => Target::Refused(Fault::Arity),
        };
    }
    if procedure.downcast::<WasmContinuation>(mc).is_some() {
        return Target::Continuation;
    }
    Target::Refused(Fault::NotProcedure)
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

/// Implements `(co/resume-error co err)`: resumes pending coroutine `co` by raising `err` inside it.
pub fn coroutine_resume_error(co: u64, err: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            stacks.resume_error(mc, Value::from_bits(co), Value::from_bits(err))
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

/// Resumes coroutine `co` from the host (`Wasm::resume` on the host), accepting `CORO_NEW`, `CORO_SUSPENDED`, or `CORO_WAITING`.
pub fn coroutine_host_resume(co: u64, value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let co_val = Value::from_bits(co);
            let value = Value::from_bits(value);
            let taken = stacks.take_values(mc, value)?;
            let moved = stacks.host_enter(mc, co_val);
            stacks.put_taken(mc, taken, moved)?;
            stacks.switched(mc, moved, value, Fault::NotPending)
        });
        report(result)
    })
}

/// Resumes coroutine `co` from the host by raising `err` inside it (`Wasm::raise_in` on the host), accepting `CORO_NEW`,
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

/// Yields the values that a host call left on top of the stack, the window's `count` of them. With status `HOST_YIELD` they go to the
/// host through `Support::HostYieldToHost`, and the running coroutine chain waits in `CORO_WAITING`. With `HOST_CO_YIELD` they go to
/// whoever resumed the coroutine, as in `co/yield`.
pub fn coroutine_host_yield(status: i32) -> i32 {
    if status != HOST_YIELD && status != HOST_CO_YIELD {
        return raise_fault(-(Fault::Malformed.kind() as i32 + 2));
    }
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| {
            let value = stacks.counted_value(mc)?;
            if status == HOST_CO_YIELD {
                stacks.suspend(mc, value)
            } else {
                stacks.host_yield(mc, value)
            }
        });
        report(result)
    })
}

/// Returns the procedure that runs `forms`, a list of closures that take no arguments. See [`Support::RunForms`].
pub(crate) fn forms_procedure<'gc>(mc: &Mutation<'gc>, forms: Value<'gc>) -> Result<Value<'gc>, i32> {
    let made = WasmClosure::new(mc, support(Support::RunForms), 0, 1, forms).map_err(code)?;
    Ok(Value::object(mc, made))
}

/// Returns the calls that led to the raise that ended the last run or that a guard with [`Traces::All`] has just caught, as
/// [`WasmJump`] holds them, and forgets them. Returns `#f` for an error object, which holds its own.
pub(crate) fn take_trace() -> u64 {
    let none = Value::FALSE.to_bits();
    with_arena_mut(none, |rt| std::mem::replace(&mut rt.stacks.raise_trace, none))
}

/// Writes the entry record of a run that starts with `entry` at slot `first`, and puts the values from slot `from` on above it. The run has
/// no marks and no winders. Returns what the entry takes as its second parameter to stand for the values.
pub(crate) fn open_run(entry: Support, first: usize, from: usize) -> Result<u64, i32> {
    with_arena_mut(Err(crate::ERR_NOT_INITIALIZED), |rt| {
        let Runtime { arena, stacks, .. } = rt;
        arena.mutate(|mc| {
            let (words, count) = stacks.make_head(mc, first, from, ENTRY_RECORD_SLOTS as usize)?;
            let kind = if matches!(entry, Support::EnterResume | Support::EnterRaiseIn) {
                RecordKind::HostEntry
            } else {
                RecordKind::Entry
            };
            let held = [stacks.window.winders.get(), stacks.window.delimiter.get() as u64].map(Value::from_bits);
            let at = stacks.write_record(words, first, support(Support::ReturnToHost), kind, true, &held)?;
            stacks.window.delimiter.set(at);
            stacks.window.marks.set(Value::NULL.to_bits());
            stacks.window.winders.set(Value::NULL.to_bits());
            if entry == Support::EnterCall {
                // The procedure is below its arguments and is none of them.
                stacks.window.count.set(count.saturating_sub(1) as u64);
            }
            if entry == Support::EnterResume && count == 1 {
                // One value goes along as itself.
                let value = word(words, end_slot(first))?.get();
                stacks.pop(1);
                return Ok(value);
            }
            Ok(Value::VALUES.to_bits())
        })
    })
}

/// Returns the first slot after an entry record at slot `first`.
fn end_slot(first: usize) -> usize {
    first + ENTRY_RECORD_SLOTS as usize
}

/// Puts the results of a run that ended on the stack from slot `first` on, where the values that it took were, with their number at the
/// window's `count`. Returns how it ended, for the host.
pub(crate) fn leave_run(first: usize, ended: Result<RunEnd, i32>) -> i32 {
    let trace = match ended {
        Ok(RunEnd::Raised(_)) => take_trace(),
        _ => Value::FALSE.to_bits(),
    };
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = ended.and_then(|ended| arena.mutate(|mc| stacks.put_results(mc, ended, trace)));
        if result.is_err() && stacks.used().is_ok_and(|used| used > first) {
            stacks.window.sp.set(stacks.window.base.get() + first * SLOT);
        }
        report(result)
    })
}

impl Stacks {
    /// Does the work of [`leave_run`] for a run that did not fail.
    fn put_results(&mut self, mc: &Mutation<'_>, ended: RunEnd, trace: u64) -> Result<i32, i32> {
        let (how, value) = match ended {
            RunEnd::Returned(value) => (RUN_RETURNED, value),
            RunEnd::Yielded(value) => (RUN_YIELDED, value),
            RunEnd::HostYielded(value) => (RUN_HOST_YIELDED, value),
            RunEnd::Raised(raised) => {
                self.put(mc, 2, [raised, trace].map(Value::from_bits).into_iter())?;
                return Ok(RUN_RAISED);
            }
        };
        if value == Value::VALUES.to_bits() {
            // They are above `sp`, one after the other.
            let count = self.left_values(mc)?.len();
            self.window.sp.set(self.window.sp.get() + count * SLOT);
        } else {
            self.put(mc, 1, std::iter::once(Value::from_bits(value)))?;
        }
        Ok(how)
    }
}

impl Stacks {
    /// Returns the marks of the running program.
    pub(super) fn running_marks<'gc>(&self) -> Marks<'gc> {
        Marks::from_bits(self.window.marks.get())
    }

    /// Re-initializes `co` as a fresh `CORO_NEW` coroutine with body `renew` on a new segment. It starts with those of `marks` that are
    /// inherited.
    pub(super) fn reset_coroutine_body<'gc>(
        &mut self,
        mc: &Mutation<'gc>,
        co: Gc<'gc, WasmCoroutine>,
        renew: Value<'gc>,
        marks: Marks<'gc>,
    ) -> Result<(), i32> {
        let segment = Self::start_segment(mc, DEFAULT_SLOTS)?;
        crate::note_allocated(DEFAULT_SLOTS as usize * SLOT);
        let marks = marks.inherited(mc)?;
        self.drop_segment(mc, co);
        co.set_segment(mc, Value::object(mc, segment));
        co.set_proc(mc, renew);
        co.set_resumer(mc, Value::FALSE);
        co.set_winders(mc, Value::NULL);
        co.set_marks(mc, marks.value());
        co.set_top(mc, START_RECORD_SLOTS);
        co.set_frame(mc, 0);
        co.set_state(mc, CORO_NEW);
        co.set_delimiter(mc, 0);
        co.set_waiting(mc, Value::FALSE);
        co.set_branch(mc, Value::NULL);
        Ok(())
    }

    /// Makes the paused coroutine `co` the running one, to be closed or to be reset to `renew`. Drops the frames of its body, and keeps
    /// its winders. Returns the jump that runs the `after` thunks and ends it.
    fn enter_closing<'gc>(&mut self, mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>, renew: Value<'gc>) -> Result<Gc<'gc, WasmJump>, i32> {
        if co.state(mc) == CORO_WAITING {
            co.set_state(mc, CORO_SUSPENDED);
        }
        self.enter_coroutine(mc, co, CORO_CLOSING)?;
        self.window.delimiter.set(0);
        self.cut_to(0, START_RECORD_SLOTS as usize);
        // An `after` thunk that raises still leaves the coroutine with its new body.
        co.set_proc(mc, renew);
        make_jump(mc, JumpKind::Close, Value::object(mc, co), renew, Value::NULL)
    }

    /// Closes coroutine `co_val` (`renew == #f`) or resets it to procedure `renew`.
    pub(super) fn close_coroutine<'gc>(&mut self, mc: &Mutation<'gc>, co_val: Value<'gc>, renew: Value<'gc>) -> Result<i32, i32> {
        if renew != Value::FALSE && Kind::of_in(renew, &KINDS) != Kind::Procedure {
            let jump = make_raise(mc, fault_condition(mc, Fault::WrongType)?)?;
            return self.jump(mc, jump);
        }
        let Some(co) = co_val.downcast::<WasmCoroutine>(mc) else {
            return self.close_resumption(mc, co_val, renew);
        };
        if Self::waits_inside(mc, co) {
            return self.raise_fault(mc, Fault::NotPending);
        }
        let (mut co, mut renew) = (co, renew);
        // A coroutine that waits for another one ends after it. The innermost one ends first, and returns to or raises in the next one.
        while let Some(inner) = co.waiting(mc).downcast::<WasmCoroutine>(mc) {
            mc.spend_work(1).map_err(code)?;
            inner.set_resumer(mc, Value::FALSE);
            co.set_waiting(mc, Value::FALSE);
            let jump = self.enter_closing(mc, co, renew)?;
            let winders = Value::from_bits(self.window.winders.get());
            self.push_record(mc, support(Support::Wind), RecordKind::Call, false, &[Value::object(mc, jump), winders])?;
            (co, renew) = (inner, Value::FALSE);
        }
        let returned = if renew != Value::FALSE {
            Value::object(mc, co)
        } else {
            Value::VOID
        };
        match co.state(mc) {
            CORO_NEW | CORO_SUSPENDED | CORO_WAITING => {
                if co.winders(mc) != Value::NULL {
                    let jump = self.enter_closing(mc, co, renew)?;
                    return self.jump(mc, jump);
                }
                let finalize = Self::take_finalizers(mc, co, Ended::Cancelled { returned })?;
                if renew != Value::FALSE {
                    self.reset_coroutine_body(mc, co, renew, self.running_marks())?;
                } else {
                    co.set_proc(mc, Value::FALSE);
                    self.kill(mc, co);
                }
                if let Some(finalize) = finalize {
                    return self.jump(mc, finalize);
                }
            }
            CORO_DEAD | CORO_FAILED => {
                if renew != Value::FALSE {
                    self.reset_coroutine_body(mc, co, renew, self.running_marks())?;
                }
            }
            _ => {
                let jump = make_raise(mc, fault_condition(mc, Fault::NotPending)?)?;
                return self.jump(mc, jump);
            }
        }
        self.window.value.set(returned.to_bits());
        i32::try_from(self.window.frame.get()).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Makes `co`, which does not run, dead.
    pub(super) fn kill<'gc>(&mut self, mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>) {
        co.set_top(mc, 0);
        co.set_frame(mc, 0);
        co.set_winders(mc, Value::NULL);
        co.set_marks(mc, Value::NULL);
        co.set_state(mc, CORO_DEAD);
        co.set_resumer(mc, Value::FALSE);
        self.drop_segment(mc, co);
    }
}

/// Shift of the count of arguments passed as parameters in a result of [`apply_target`].
const APPLY_POSITIONAL_SHIFT: u32 = 32;

/// The bit of a result of [`apply_target`] that says the last parameter takes the other arguments as a list.
const APPLY_LISTED: i64 = 1 << 40;

/// Notes `fault` as the reason a call cannot happen, and returns `-2`.
fn refuse(fault: Fault) -> i32 {
    REFUSED.set(Some(fault));
    REFUSED_CALL.set(None);
    -2
}

/// Notes `fault` as the reason a call of `procedure` with `count` arguments cannot happen, and returns `-2`.
fn refuse_call(fault: Fault, procedure: u64, count: usize) -> i32 {
    REFUSED.set(Some(fault));
    REFUSED_CALL.set(Some(RefusedCall::Procedure { procedure, count }));
    -2
}

/// Records `fault` as the last refused fault (for [`raise_fault`] with `-1`).
pub(super) fn set_refused(fault: Fault) {
    REFUSED.set(Some(fault));
    REFUSED_CALL.set(None);
}

/// Notes that host function `number` does not take the arguments `leading` and the elements of the list `rest`, for
/// [`raise_fault`] with `-1`.
pub(super) fn refuse_host_call(number: u16, leading: Vec<u64>, rest: u64) {
    REFUSED.set(Some(Fault::Arity));
    REFUSED_CALL.set(Some(RefusedCall::Host { number, leading, rest }));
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
            Err(error) if error == ERR_INVALID_ARG || error == ERR_TYPE || error == resumptions::USED => {
                let fault = if error == ERR_TYPE {
                    Fault::WrongType
                } else if error == resumptions::USED {
                    Fault::ContinuationUsed
                } else {
                    refused
                };
                let jump = make_raise(mc, fault_condition(mc, fault)?)?;
                self.jump(mc, jump)
            }
            Err(error) => Err(error),
        }
    }

    /// Like [`Stacks::switched`] for `co/yield`: if the resumer is the host's entry record, rewrites the entry
    /// record to `Support::YieldToHost`.
    #[inline(always)]
    pub(super) fn switched_suspend<'gc>(&mut self, mc: &Mutation<'gc>, result: Result<i32, i32>, value: Value<'gc>, refused: Fault) -> Result<i32, i32> {
        if let Ok(at) = result {
            let words = self.words(mc);
            let size = word(words, (at as usize + RECORD_SIZE as usize) / SLOT)?.get();
            if size >> RECORD_KIND_SHIFT & RECORD_KIND_MASK == RecordKind::HostEntry as u64 {
                rewrite_resume(words, at as usize, support(Support::YieldToHost))?;
            }
        }
        self.switched(mc, result, value, refused)
    }

    /// Returns whether the waiting coroutine `co` is inside another one, which goes on or ends only as a whole.
    pub(super) fn waits_inside<'gc>(mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>) -> bool {
        co.state(mc) == CORO_WAITING && co.resumer(mc).downcast::<WasmCoroutine>(mc).is_some()
    }

    /// Enters coroutine `co` from the host, accepting `CORO_NEW`, `CORO_SUSPENDED`, or `CORO_WAITING` (rejoining a
    /// waiting coroutine chain down to the innermost waiting coroutine).
    pub(super) fn host_enter<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>) -> Result<i32, i32> {
        let made = co.downcast::<WasmCoroutine>(mc).ok_or(ERR_TYPE)?;
        if made.state(mc) != CORO_WAITING {
            return self.enter_coroutine(mc, made, CORO_RUNNING);
        }
        // It is inside another coroutine that waits, or it waits for a handler and not for the host.
        if made.resumer(mc) != Value::FALSE {
            return Err(ERR_INVALID_ARG);
        }
        self.rejoin(mc, made)
    }

    /// Makes `outermost`, whose last yield came from a coroutine inside it, and all coroutines down to that one run again. Returns the
    /// top record of the innermost one.
    #[cold]
    #[inline(never)]
    pub(super) fn rejoin<'gc>(&mut self, mc: &Mutation<'gc>, outermost: Gc<'gc, WasmCoroutine>) -> Result<i32, i32> {
        let used = self.used()?;
        let resumer = Value::from_bits(self.current);
        self.save(mc, resumer, used, self.window.frame.get());
        outermost.set_resumer(mc, resumer);
        let mut curr = outermost;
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
        let away = self.away(mc, target).ok_or(ERR_INVALID_ARG)?;
        self.go_on(mc, target, away);
        i32::try_from(away.frame).map_err(|_| ERR_OUT_OF_BOUNDS)
    }

    /// Raises an error object for `fault` in the running program.
    fn raise_fault<'gc>(&mut self, mc: &Mutation<'gc>, fault: Fault) -> Result<i32, i32> {
        let jump = make_raise(mc, fault_condition(mc, fault)?)?;
        self.jump(mc, jump)
    }

    /// Resumes pending coroutine `co` by raising `err` inside it. Returns the record to return into.
    pub(super) fn resume_error<'gc>(&mut self, mc: &Mutation<'gc>, co: Value<'gc>, err: Value<'gc>) -> Result<i32, i32> {
        let refused = match self.resume(mc, co) {
            Ok(_) => {
                let jump = make_raise(mc, err)?;
                return self.jump(mc, jump);
            }
            Err(ERR_TYPE) => Fault::WrongType,
            Err(ERR_INVALID_ARG) => Fault::NotPending,
            Err(resumptions::USED) => Fault::ContinuationUsed,
            Err(status) => return Err(status),
        };
        self.raise_fault(mc, refused)
    }

    /// Makes the jump that `begin` describes and runs it. Returns the record to return into.
    pub(super) fn begin_jump<'gc>(&mut self, mc: &Mutation<'gc>, begin: Begin) -> Result<i32, i32> {
        let jump = begin.jump(mc)?;
        self.jump(mc, jump)
    }

    /// Parks the running coroutine, and every one that waits for it up to the one that the host resumed, in `CORO_WAITING`. Returns
    /// `value` to the host through `HostYieldToHost`.
    ///
    /// The host resumed a coroutine if the top record of its resumer is a [`RecordKind::HostEntry`]. The resumer is the main program, or
    /// a coroutine whose host call runs code of its own.
    pub(super) fn host_yield<'gc>(&mut self, mc: &Mutation<'gc>, value: Value<'gc>) -> Result<i32, i32> {
        let taken = self.take_values(mc, value)?;
        let Some(curr) = Value::from_bits(self.current).downcast::<WasmCoroutine>(mc) else {
            return self.raise_fault(mc, Fault::NoCoroutine);
        };
        let mut outermost = curr;
        let (owner, segment, resumed) = loop {
            mc.spend_work(1).map_err(code)?;
            if let Some(fault) = self.refuses_yield(mc, outermost) {
                return self.raise_fault(mc, fault);
            }
            let owner = outermost.resumer(mc);
            let Away { segment, top, frame: resumed, .. } = self.away(mc, owner).ok_or(ERR_INVALID_ARG)?;
            if Header::read(segment.item_slots::<slot::u64>(mc).words(), top, resumed)?.kind == RecordKind::HostEntry {
                break (owner, segment, resumed);
            }
            let Some(parent) = owner.downcast::<WasmCoroutine>(mc) else {
                return self.raise_fault(mc, Fault::NoCoroutine);
            };
            outermost = parent;
        };
        self.park(mc, curr, outermost)?;
        // Switch back to the host's entry record with `HostYieldToHost`.
        self.back_to(mc, owner)?;
        rewrite_resume(segment.item_slots::<slot::u64>(mc).words(), resumed, support(Support::HostYieldToHost))?;
        let at = i32::try_from(resumed).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        self.put_taken(mc, taken, Ok(at))?;
        self.window.value.set(value.to_bits());
        Ok(at)
    }

    /// Marks the running coroutine `curr`, and every one that waits for it up to `outermost`, as `CORO_WAITING`. The caller then goes
    /// [back to](Stacks::back_to) the program that resumed `outermost`.
    pub(super) fn park<'gc>(&mut self, mc: &Mutation<'gc>, curr: Gc<'gc, WasmCoroutine>, outermost: Gc<'gc, WasmCoroutine>) -> Result<(), i32> {
        let used = self.used()?;
        let frame = self.window.frame.get();
        if !frame.is_multiple_of(SLOT) || frame >= used * SLOT {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        self.save(mc, Value::object(mc, curr), used, frame);
        curr.set_state(mc, CORO_WAITING);
        curr.set_waiting(mc, Value::FALSE);
        let mut child = curr;
        while Value::object(mc, child) != Value::object(mc, outermost) {
            let parent = child.resumer(mc).downcast::<WasmCoroutine>(mc).ok_or(ERR_INVALID_ARG)?;
            parent.set_state(mc, CORO_WAITING);
            parent.set_waiting(mc, Value::object(mc, child));
            child = parent;
        }
        outermost.set_resumer(mc, Value::FALSE);
        Ok(())
    }

    /// Makes `owner`, a coroutine or `#f` for the main program, the running program again. What ran before has been saved.
    pub(super) fn back_to<'gc>(&mut self, mc: &Mutation<'gc>, owner: Value<'gc>) -> Result<(), i32> {
        let away = self.away(mc, owner).ok_or(ERR_INVALID_ARG)?;
        self.go_on(mc, owner, away);
        Ok(())
    }

    /// Writes a coroutine's start record at the bottom of `words`: a return into it calls the support module's start
    /// function, which calls the body that [`Stacks::write_body`] wrote.
    pub(super) fn write_start(words: &[Cell<u64>]) -> Result<(), i32> {
        let start = support(Support::Start);
        word(words, RECORD_LINK as usize / SLOT)?.set(u64::from(start) << RECORD_RESUME_SHIFT);
        word(words, RECORD_SIZE as usize / SLOT)?.set(RecordKind::Start.size_word(ragwort_wasm_layout::START_RECORD_SLOTS));
        word(words, RECORD_MARKS as usize / SLOT)?.set(Value::NULL.to_bits());
        Ok(())
    }

    /// Writes `body` to the start record at the bottom of `words`. The first resume does this, because a collection before it
    /// does not see the record, and may move the body.
    pub(super) fn write_body(words: &[Cell<u64>], body: Value<'_>) -> Result<(), i32> {
        word(words, ragwort_wasm_layout::START_BODY as usize)?.set(body.to_bits());
        Ok(())
    }
}

// The apply record is written by the runtime only; its length is checked here so the support module and the runtime agree.
const _: () = assert!(APPLY_RECORD_SLOTS == RECORD_HEADER_SLOTS + 2);
