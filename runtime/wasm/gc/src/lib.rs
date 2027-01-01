//! Standalone WebAssembly GC/runtime module (`ragwort_wasm_gc.wasm`) exposing Ragwort's
//! collector, core data structures, Direct+Resume control objects, and host
//! external handles to AOT-compiled Wasm modules over a flat `extern "C"` ABI.
//!
//! All `Value` arguments and return values cross the ABI as raw `u64` bit patterns
//! (`Value::to_bits` / `Value::from_bits`). Fallible `u64`-returning functions return
//! [`ERROR_SENTINEL`] (`1`, an impossible `Value` bit pattern because object index `0` never
//! exists) and record a status code readable via [`last_error`].
//!
//! On any other target the crate is empty, except for its own unit tests. A linker there cannot export names such as `gci_<`.

#![cfg(any(target_arch = "wasm32", test))]

mod abi;
#[cfg(any(target_arch = "wasm32", test))]
mod allocator;
pub mod calls;
pub mod collections;
pub mod compile;
pub mod control;
pub mod coroutines;
pub mod hints;
pub mod intrinsics;
mod marks;
pub mod modules;
pub mod nums;
pub mod print;
pub mod support;

pub use abi::{EXPORTS, Returns, Signature};

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use ragwort_common_types::Error;
use ragwort_common_types::gc::{Arena, Mutation, OutOfMemory, OutOfWork, Value};
use ragwort_common_types::table::TableError;
use ragwort_common_core::Fault;
use ragwort_common_types::string::{self, Str, Strings};
use ragwort_common_types::symbol::{Symbol, Symbols};

pub use ragwort_wasm_layout::{
    ERR_BUSY, ERR_DUPLICATE, ERR_IMMUTABLE, ERR_INVALID_ARG, ERR_NO_FIELD, ERR_NOT_FOUND, ERR_NOT_INITIALIZED, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK,
    ERR_TYPE, ERROR_SENTINEL, OK,
};

/// Status inside the runtime: the operation would draw on the reserve and changed nothing. Its export collects
/// and runs it again, so no export returns it.
pub(crate) const ERR_NEEDS_COLLECTION: i32 = 9;

/// The most value arguments that an export takes. `gch_load_module` takes four.
const HELD_MAX: usize = 8;

/// Bytes assumed for an allocation of a small object.
pub(crate) const SMALL: usize = 64;

/// The arena's root slot that holds the frames of the loads that are running their forms, newest first. See
/// [`compile::load_module`].
pub(crate) const LOADS: usize = coroutines::STACK_ROOTS;

/// The most value arguments of an export that runs compiled code. The root slots after [`LOADS`] hold them while [`begin_run`]
/// collects.
const RUN_ARGS: usize = 4;

/// The arena's root slot with the list of the bytecode functions that the host gets to compile next. See [`lite::hot_code`].
pub(crate) const HOT_CODE: usize = LOADS + 1 + RUN_ARGS;

/// Returns the most bytes that an arena may charge for memory outside its pages: a fifth of the Rust heap that the module's
/// memory has room for past the arena (`RAGWORT_WASM_HEAP_MB`), or no limit off wasm. The rest of the heap covers what
/// nothing charges: a compile of deeply nested code peaks at about four times the bytes of its charged syntax tree.
fn outside_limit() -> usize {
    let heap = option_env!("RAGWORT_WASM_HEAP_BYTES").and_then(|bytes| bytes.parse::<usize>().ok());
    match heap {
        Some(bytes) => bytes / 5,
        None => usize::MAX,
    }
}

pub use ragwort_wasm_layout::{CORO_CLOSING, CORO_DEAD, CORO_FAILED, CORO_NEW, CORO_RUNNING, CORO_SUSPENDED, CORO_WAITING};

pub(crate) use ragwort_wasm_layout::objects::*;

pub use ragwort_wasm_layout::KINDS;

pub(crate) struct Runtime {
    /// Shared only while an export that calls the host runs ([`calls`]): then what needs it alone fails with [`ERR_BUSY`].
    pub(crate) arena: Rc<Arena>,
    /// Where the host finds the root slots. Boxed so that its address stays the same while the runtime moves.
    pub(crate) root_window: Box<RootWindow>,
    pub(crate) stacks: coroutines::Stacks,
    /// Reusable byte buffer for zero-unsafe string/symbol literal loading from Wasm data segments.
    pub(crate) scratch: ScratchBuffer,
}

/// The scratch buffer, with the window that shows the host where it is.
pub(crate) struct ScratchBuffer {
    pub(crate) bytes: Vec<u8>,
    /// Boxed so that its address stays the same while the runtime moves.
    window: Box<ScratchWindow>,
}

/// Where the host finds the scratch buffer: in wasm32 two `u32`s, `base` at 0 and `len` at 4. The host writes text to the buffer
/// in place, and calls [`scratch_reserve`] only if the text is longer than `len`.
#[repr(C)]
struct ScratchWindow {
    base: Cell<usize>,
    len: Cell<usize>,
}

// The offsets that the host reads the scratch window by. Only wasm32 has them: `usize` is wider elsewhere.
#[cfg(target_arch = "wasm32")]
const _: () = {
    assert!(std::mem::offset_of!(ScratchWindow, base) == ragwort_wasm_layout::SCRATCH_BASE as usize);
    assert!(std::mem::offset_of!(ScratchWindow, len) == ragwort_wasm_layout::SCRATCH_LEN as usize);
};

impl ScratchBuffer {
    fn new() -> Self {
        Self { bytes: Vec::new(), window: Box::new(ScratchWindow { base: Cell::new(0), len: Cell::new(0) }) }
    }

    /// Makes the buffer at least `len` bytes long. The buffer moves when it grows. Fails with [`ERR_OUT_OF_MEMORY`], and keeps the
    /// buffer as it is, if the heap has no room.
    pub(crate) fn reserve(&mut self, len: usize) -> Result<(), i32> {
        if self.bytes.len() < len {
            self.bytes.try_reserve(len - self.bytes.len()).map_err(|_| ERR_OUT_OF_MEMORY)?;
            self.bytes.resize(len, 0);
            // The host can use the spare capacity too, so texts that get longer bit by bit rarely grow the buffer.
            self.bytes.resize(self.bytes.capacity(), 0);
            self.window.base.set(self.bytes.as_ptr() as usize);
            self.window.len.set(self.bytes.len());
        }
        Ok(())
    }

    /// Copies `text` to the start of the buffer and returns its length in bytes, after spending a unit of work for each byte.
    fn copy<'gc>(&mut self, mc: &Mutation<'gc>, text: Str<'gc>) -> Result<i32, i32> {
        let strings = Strings::new(mc);
        let len = string::byte_len(&strings, text);
        mc.spend_work(len as u64).map_err(code)?;
        let copied = i32::try_from(len).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        self.reserve(len)?;
        string::copy_utf8(&strings, text, &mut self.bytes).ok_or(ERR_OUT_OF_BOUNDS)?;
        Ok(copied)
    }
}

/// The record that [`unused_memory`] fills.
#[repr(C)]
struct UnusedMemory {
    heap: Cell<u32>,
    heap_end: Cell<u32>,
    records: Cell<u32>,
    records_end: Cell<u32>,
}

const _: () = {
    use ragwort_wasm_layout::UnusedMemory as Described;
    assert!(std::mem::offset_of!(UnusedMemory, heap) == std::mem::offset_of!(Described, heap));
    assert!(std::mem::offset_of!(UnusedMemory, heap_end) == std::mem::offset_of!(Described, heap_end));
    assert!(std::mem::offset_of!(UnusedMemory, records) == std::mem::offset_of!(Described, records));
    assert!(std::mem::offset_of!(UnusedMemory, records_end) == std::mem::offset_of!(Described, records_end));
};

/// Where the host finds the root slots: in wasm32 two `u32`s, `base` at 0 and `len` at 4. Slot `index` is the value at
/// `base + index * 8`. The host reads and writes the slots in place, with no call and no write barrier: every collection
/// scans them all and fixes them when objects move. Only [`grow_roots`], `gch_init` and `gch_reset` move them.
#[repr(C)]
pub(crate) struct RootWindow {
    base: Cell<usize>,
    len: Cell<usize>,
}

// The offsets that the host reads the root window by. Only wasm32 has them: `usize` is wider elsewhere.
#[cfg(target_arch = "wasm32")]
const _: () = {
    assert!(std::mem::offset_of!(RootWindow, base) == ragwort_wasm_layout::ROOTS_BASE as usize);
    assert!(std::mem::offset_of!(RootWindow, len) == ragwort_wasm_layout::ROOTS_LEN as usize);
};

// The offsets that the host reads the `MarkWindow` by. Only wasm32 has them: `usize` is wider elsewhere.
#[cfg(target_arch = "wasm32")]
const _: () = {
    use ragwort_common_types::gc::host_marks::MarkWindow;
    assert!(std::mem::offset_of!(MarkWindow, base) == ragwort_wasm_layout::EXTERNAL_MARKS_BASE as usize);
    assert!(std::mem::offset_of!(MarkWindow, len) == ragwort_wasm_layout::EXTERNAL_MARKS_LEN as usize);
    assert!(std::mem::offset_of!(MarkWindow, cycles) == ragwort_wasm_layout::EXTERNAL_MARKS_CYCLES as usize);
};

// The last-error word is a `Cell<u32>` that compiled code and hosts read as an `i32`.
const _: () = assert!(size_of::<Cell<u32>>() == ragwort_wasm_layout::LAST_ERROR_BYTES as usize);

impl Runtime {
    /// Returns the arena alone, or `None` while an export that calls the host shares it.
    pub(crate) fn alone(&mut self) -> Option<&mut Arena> {
        Rc::get_mut(&mut self.arena)
    }

    /// Returns whether an export runs compiled code, or shares the arena to do so.
    fn busy(&self) -> bool {
        calls::running() || Rc::strong_count(&self.arena) > 1
    }

    /// Fails with [`ERR_BUSY`] while an export runs compiled code, or shares the arena to do so.
    pub(crate) fn not_busy(&self) -> Result<(), i32> {
        if self.busy() {
            set_last_error(ERR_BUSY);
            return Err(-ERR_BUSY);
        }
        Ok(())
    }

    /// Points the root window at the arena's host root slots, which move when they grow.
    pub(crate) fn show_roots(&self) {
        let (base, len) = self.arena.host_roots();
        self.root_window.base.set(base);
        self.root_window.len.set(len);
    }

    /// Asks compiled code to pause at its next charge when the collector owes work. Its inline allocations are not counted
    /// by [`room`], so a collection for a call may not come in time for them; the pause brings them to
    /// [`maybe_collect`] instead. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
    pub(crate) fn pause_if_due(&mut self) {
        if self.arena.mutate(|mc| mc.should_collect()) {
            self.stacks.pause_now();
        }
    }

    /// Returns whether the collector has work to do between two runs. In a stress build, always.
    fn owes_work(&self) -> bool {
        cfg!(feature = "stress") || self.arena.should_collect()
    }

    /// Does the collector's work that is due while no compiled code runs, so objects may move.
    /// In a stress build, every object that can move does.
    ///
    /// Fails with [`ERR_OUT_OF_MEMORY`] if live data nearly fills the arena.
    fn collect_between_runs(&mut self) -> Result<(), i32> {
        let settled = self.settle_stacks();
        // Moving everything needs room for a second copy.
        if cfg!(feature = "stress") && self.arena.used() < self.arena.limit() / 2 {
            self.evacuate();
        }
        // The bits of a noted failure go stale.
        intrinsics::forget_failure();
        let paced = match self.alone() {
            Some(arena) => arena.maybe_collect(),
            None => Ok(()),
        };
        let status = self.collected(settled, OK);
        if paced.is_err() {
            return Err(ERR_OUT_OF_MEMORY);
        }
        if status < 0 {
            return Err(-status);
        }
        Ok(())
    }

    /// Runs a full collection that moves every object that it can.
    fn evacuate(&mut self) {
        intrinsics::forget_failure();
        if let Some(arena) = self.alone() {
            arena.set_evacuate_all(true);
            arena.collect();
            arena.set_evacuate_all(false);
        }
    }

    /// Collects for an operation that [`room`] stopped, moving nothing, and keeps the value arguments that the export
    /// recorded. The export then runs the operation again. The values that the host holds are below `sp` of the running segment or in root slots, so the
    /// collection keeps them with the stacks and the roots.
    pub(crate) fn collect_for_call(&mut self) -> Result<(), i32> {
        self.collect_keeping(Work::Full)
    }

    /// Collects for an operation that ran out of memory, moving nothing, and returns whether the operation may run again.
    /// It may not if no collection can run.
    ///
    /// The collection is charged as work. On a heap that live data fills, every small allocation could bring one.
    fn collect_for_retry(&mut self) -> Result<bool, i32> {
        if !self.arena.mutate(|mc| mc.may_collect_nonmoving()) {
            return Ok(false);
        }
        // The collector's work until now is not this operation's.
        self.arena.mutate(|mc| {
            mc.forget_failure();
            mc.take_collector_work(1);
        });
        self.collect_for_call()?;
        self.arena.mutate(|mc| mc.spend_work(mc.take_collector_work(1) as u64)).map_err(code)?;
        Ok(true)
    }

    /// Runs `f` in a mutation. If [`room`] stops it or the arena runs out of memory, collects and runs it once more. So `f`
    /// must have the same effect when it runs again after it ran out of memory.
    fn run_collecting<T>(&mut self, f: impl for<'gc> Fn(&Mutation<'gc>) -> Result<T, i32>) -> Result<T, i32> {
        let first = self.arena.mutate(&f);
        let again = match first {
            Err(ERR_NEEDS_COLLECTION) => {
                self.collect_for_call()?;
                true
            }
            Err(ERR_OUT_OF_MEMORY) => self.collect_for_retry()?,
            _ => false,
        };
        if !again {
            return first;
        }
        self.arena.mutate(f)
    }

    /// Does the collector's work that is due, moving nothing, for a pause of
    /// compiled code that runs from inside an export. Keeps what [`Runtime::collect_for_call`] keeps.
    pub(crate) fn pace_for_pause(&mut self) -> Result<(), i32> {
        self.collect_keeping(Work::Due)
    }

    /// Does `work`, moving nothing, and keeps the value arguments that the export recorded.
    fn collect_keeping(&mut self, work: Work) -> Result<(), i32> {
        let settled = self.settle_stacks();
        let count = HELD_COUNT.get();
        self.arena.mutate(|mc| {
            let mut kept = Vec::with_capacity(count);
            for index in 0..count {
                let bits = HELD.with(|held| held[index].get());
                kept.push(mc.keep(Value::from_bits(bits)));
            }
            for bits in intrinsics::origin_arguments() {
                kept.push(mc.keep(Value::from_bits(bits)));
            }
            match work {
                Work::Full => mc.collect_nonmoving(),
                Work::Due => mc.maybe_collect_nonmoving(),
            };
        });
        if let Some(arena) = self.alone() {
            arena.free_refunded();
        }
        let status = self.collected(settled, OK);
        if status < 0 {
            return Err(-status);
        }
        Ok(())
    }
}

/// What the collector does while code runs.
#[derive(Clone, Copy)]
enum Work {
    /// A full collection, for an operation that the reserve stopped.
    Full,
    /// The work that is due, for a pause.
    Due,
}

thread_local! {
    /// The bytes allocated since the last collection, by the estimates passed to [`room`]. `usize::MAX` after `gch_init`,
    /// when nothing is known of what a collection would free, so the first allocation into the reserve asks.
    static ASK: Cell<usize> = const { Cell::new(usize::MAX) };
    static RUNTIME: RefCell<Option<Runtime>> = const { RefCell::new(None) };
    /// The last-error word, which the host and compiled code read at [`last_error_addr`].
    static LAST_ERROR: Cell<u32> = const { Cell::new(0) };
    static UNUSED_MEMORY: UnusedMemory =
        const { UnusedMemory { heap: Cell::new(0), heap_end: Cell::new(0), records: Cell::new(0), records_end: Cell::new(0) } };
    /// The value arguments of the running export, which a collection inside it keeps. See [`hold_argument`].
    static HELD: [Cell<u64>; HELD_MAX] = const { [const { Cell::new(0) }; HELD_MAX] };
    /// How many entries of `HELD` the running export recorded.
    static HELD_COUNT: Cell<usize> = const { Cell::new(0) };
    /// Makes every call that reaches [`room`] collect first, so a test finds arguments that a call does not keep.
    #[cfg(test)]
    static STRESS: Cell<bool> = const { Cell::new(false) };
    /// The calls to [`room`] since the last one that a stress build stopped for a collection. See [`stress_due`].
    #[cfg(feature = "stress")]
    static STRESS_CALLS: Cell<u32> = const { Cell::new(0) };
    /// Whether a stress build already collected in the running export call. See [`stress_due`].
    #[cfg(feature = "stress")]
    static STRESS_FIRED: Cell<bool> = const { Cell::new(false) };
}

/// How often a stress build collects: at every `STRESS_EVERY`th call to [`room`] that comes after some allocation.
#[cfg(feature = "stress")]
const STRESS_EVERY: u32 = stress_every(option_env!("RAGWORT_STRESS_EVERY"));

/// Reads `RAGWORT_STRESS_EVERY` as a positive decimal number. Without it, or with anything else, it is 1: every call.
#[cfg(feature = "stress")]
const fn stress_every(text: Option<&str>) -> u32 {
    let Some(text) = text else { return 1 };
    let bytes = text.as_bytes();
    let mut index = 0;
    let mut every: u32 = 0;
    while index < bytes.len() {
        let digit = bytes[index];
        if digit < b'0' || digit > b'9' {
            return 1;
        }
        every = every.saturating_mul(10).saturating_add((digit - b'0') as u32);
        index += 1;
    }
    if every == 0 {
        1
    } else {
        every
    }
}

/// Counts a call to [`room`] in a stress build, and returns whether it is the one that collects. An export call collects at
/// most once: an operation that asks [`room`] again after the collection would otherwise be stopped again, and fail, where
/// a real run goes ahead.
#[cfg(feature = "stress")]
fn stress_due() -> bool {
    if STRESS_FIRED.get() {
        return false;
    }
    let calls = STRESS_CALLS.get() + 1;
    if calls >= STRESS_EVERY {
        STRESS_CALLS.set(0);
        STRESS_FIRED.set(true);
        true
    } else {
        STRESS_CALLS.set(calls);
        false
    }
}

/// Starts an export call: it has recorded no value arguments yet. Every export shim calls it first. It clears the
/// last-error word.
#[inline]
pub(crate) fn start_call() {
    clear_error();
    HELD_COUNT.set(0);
    #[cfg(feature = "stress")]
    STRESS_FIRED.set(false);
}

/// Records `bits`, a value argument of the running export, so that a collection inside the call keeps it. The shims
/// that `abi.rs` declares call it for each parameter of kind `value`.
#[inline]
pub(crate) fn hold_argument(bits: u64) {
    let count = HELD_COUNT.get();
    // An export declares at most `HELD_MAX` values, so `count` is in bounds.
    HELD.with(|held| held[count].set(bits));
    HELD_COUNT.set(count + 1);
}

/// Turns on or off a collection before every allocating call. See [`room`].
#[cfg(test)]
pub(crate) fn stress_collections(on: bool) {
    STRESS.set(on);
}

/// An error of the types crate that has a status code.
pub(crate) trait ErrorCode {
    fn code(self) -> i32;
}

impl ErrorCode for OutOfMemory {
    fn code(self) -> i32 {
        ERR_OUT_OF_MEMORY
    }
}

impl ErrorCode for OutOfWork {
    fn code(self) -> i32 {
        ERR_OUT_OF_WORK
    }
}

impl ErrorCode for Error {
    fn code(self) -> i32 {
        match self {
            Error::OutOfMemory => ERR_OUT_OF_MEMORY,
            Error::OutOfWork => ERR_OUT_OF_WORK,
            Error::Num(_) | Error::Str(_) => ERR_INVALID_ARG,
        }
    }
}

impl ErrorCode for Fault {
    fn code(self) -> i32 {
        match self {
            Fault::OutOfMemory => ERR_OUT_OF_MEMORY,
            Fault::OutOfFuel => ERR_OUT_OF_WORK,
            Fault::WrongType => ERR_TYPE,
            Fault::OutOfRange => ERR_OUT_OF_BOUNDS,
            Fault::Immutable => ERR_IMMUTABLE,
            Fault::NoField => ERR_NO_FIELD,
            _ => ERR_INVALID_ARG,
        }
    }
}

impl ErrorCode for TableError {
    fn code(self) -> i32 {
        match self {
            TableError::Immutable => ERR_IMMUTABLE,
            TableError::Absent => ERR_NO_FIELD,
            TableError::Arena(error) => error.code(),
        }
    }
}

/// Fails with [`ERR_NEEDS_COLLECTION`] when an operation that is about to allocate `bytes` should wait for a
/// collection. The operation calls it before it changes anything or spends work, and its export collects and runs it
/// again.
///
/// It asks only once an eighth of the limit was allocated since the last collection. A collection does not lower the
/// bytes in use, because freed pages stay charged for reuse, so that count is what shows that the collection can help.
/// Right after a collection the count is zero, so the operation runs again without asking. It goes ahead into the
/// reserve, or fails with [`ERR_OUT_OF_MEMORY`].
pub(crate) fn room(mc: &Mutation<'_>, bytes: usize) -> Result<(), i32> {
    let since = ASK.get();
    #[cfg(test)]
    if STRESS.get() && since > 0 {
        return Err(ERR_NEEDS_COLLECTION);
    }
    #[cfg(feature = "stress")]
    if since > 0 && mc.may_collect_nonmoving() && stress_due() {
        return Err(ERR_NEEDS_COLLECTION);
    }
    if mc.fits_before_reserve(bytes) || since < mc.limit() / 8 {
        ASK.set(since.saturating_add(bytes));
        return Ok(());
    }
    Err(ERR_NEEDS_COLLECTION)
}

/// Records `bytes` that an operation allocated without asking [`room`], so that a later call asks for a collection in
/// time.
pub(crate) fn note_allocated(bytes: usize) {
    ASK.set(ASK.get().saturating_add(bytes));
}

/// Records that a collection may have run, for [`room`].
pub(crate) fn note_collection() {
    ASK.set(0);
}

/// Returns the status code of `error`.
pub(crate) fn code<E: ErrorCode>(error: E) -> i32 {
    error.code()
}

pub(crate) fn set_last_error(code: i32) {
    LAST_ERROR.set(code as u32);
}

pub(crate) fn set_error(code: i32) {
    set_last_error(code);
}

pub(crate) fn clear_error() {
    set_last_error(OK);
}

pub(crate) fn with_arena_mut<R>(on_uninit: R, f: impl FnOnce(&mut Runtime) -> R) -> R {
    RUNTIME.with(|cell| {
        let mut guard = cell.borrow_mut();
        match guard.as_mut() {
            Some(rt) => f(rt),
            None => {
                set_last_error(ERR_NOT_INITIALIZED);
                on_uninit
            }
        }
    })
}

/// Runs `f` as [`Runtime::run_collecting`] does and reports its result.
pub(crate) fn with_mutation_u64(f: impl for<'gc> Fn(&Mutation<'gc>) -> Result<Value<'gc>, i32>) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let res = rt.run_collecting(|mc| f(mc).map(Value::to_bits));
        rt.pause_if_due();
        report_u64(res)
    })
}

/// Records the error of `res`, if any, and returns its value or [`ERROR_SENTINEL`].
fn report_u64(res: Result<u64, i32>) -> u64 {
    match res {
        Ok(bits) => {
            set_last_error(OK);
            bits
        }
        Err(code) => {
            set_last_error(code);
            ERROR_SENTINEL
        }
    }
}

/// Like [`with_mutation_u64`] for an operation on the top `count` slots below `sp` of the running segment, deepest first. Pops them
/// afterwards, also if the operation failed.
///
/// Fails with [`ERR_OUT_OF_BOUNDS`] if `count` is more than `MOST`, or if fewer slots are in use. The latter pops nothing.
pub(crate) fn with_slots<const MOST: usize>(count: u32, f: impl for<'gc> Fn(&Mutation<'gc>, &[u64]) -> Result<Value<'gc>, i32>) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let count = count as usize;
        let mut copied = [0; MOST];
        // The slots keep the values alive if the operation collects, and nothing moves while code runs. So the copies stay valid.
        let made = match rt.stacks.copy_top(&rt.arena, count, &mut copied) {
            Err(status) => return report_u64(Err(status)),
            Ok(None) => Err(ERR_OUT_OF_BOUNDS),
            Ok(Some(words)) => rt.run_collecting(|mc| f(mc, words).map(Value::to_bits)),
        };
        rt.stacks.pop(count);
        rt.pause_if_due();
        report_u64(made)
    })
}

/// Like [`with_mutation_u64`] for an operation that returns a status.
pub(crate) fn with_mutation_i32(f: impl for<'gc> Fn(&Mutation<'gc>) -> Result<i32, i32>) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let res = rt.run_collecting(f);
        report_i32(res)
    })
}

/// Records the error of `res`, if any, and returns its value or the negated error.
pub(crate) fn report_i32(res: Result<i32, i32>) -> i32 {
    match res {
        Ok(val) => {
            set_last_error(OK);
            val
        }
        Err(code) => {
            set_last_error(code);
            -code
        }
    }
}

/// Initializes (or re-initializes) the Wasm GC arena with a `limit_bytes` budget and `roots` root slots to start with. The
/// root slots grow on demand with [`grow_roots`]. Returns [`OK`] on success or a negative error code on failure.
///
/// Every hash of the arena depends on `seed`. The host must choose it at random, since bare Wasm has no source of randomness: with a
/// known seed, a script or its input could pick keys that all hash to the same slots.
pub fn init(limit_bytes: u32, roots: u32, seed: u64) -> i32 {
    if let Err(status) = with_arena_mut(Ok(()), |rt| rt.not_busy()) {
        return status;
    }
    ASK.set(usize::MAX);
    // The old arena goes first, so its memory is free for the new one under the module's memory maximum.
    drop_runtime();
    // The arena's own roots hold the main program's segment, the running coroutine, and the values of the stack window.
    match Arena::try_new(limit_bytes as usize, HOT_CODE + 1) {
        Ok(mut arena) => {
            // Pre-register every type that compiled Wasm may allocate inline, so the collector knows its descriptor
            // even before Rust ever allocates one.
            let registered = ragwort_common_types::pair::Pairs::register(&mut arena)
                .and_then(|()| ragwort_common_types::vector::Vectors::register(&mut arena))
                .and_then(|()| arena.register::<ragwort_common_core::objects::Box>())
                .and_then(|()| ragwort_common_types::external::ExternalRefs::register(&mut arena))
                .and_then(|()| ragwort_common_types::table::Tables::register(&mut arena))
                .and_then(|()| arena.register::<WasmWinder>())
                .and_then(|()| arena.register::<WasmClosure>())
                .and_then(|()| arena.register::<WasmCaseClosure>())
                .and_then(|()| arena.register::<LiteCode>());
            if registered.is_err() {
                set_error(ERR_OUT_OF_MEMORY);
                return -ERR_OUT_OF_MEMORY;
            }
            let made = arena.mutate(|mc| {
                // This comes first, since the first use of the symbols fixes the seed.
                ragwort_common_types::symbol::Symbols::with_seed(mc, seed)?;
                mc.grow_host_roots(roots as usize)?;
                for index in LOADS..=HOT_CODE {
                    mc.set_root(index, Value::NULL);
                }
                // `to-string` and interpolated strings write values with the arena's printer.
                ragwort_common_core::printer::Printers(mc).set_arena(&print::PRINTER)?;
                mc.set_return_finder(coroutines::records::find_returns);
                // The most that a host can set. See `set_work`.
                let _replaced = mc.begin_work(ragwort_wasm_layout::PAUSE_NOW);
                Ok::<_, ragwort_common_types::Error>(coroutines::Stacks::new(mc)?)
            });
            let Ok(stacks) = made else {
                set_error(ERR_OUT_OF_MEMORY);
                return -ERR_OUT_OF_MEMORY;
            };
            arena.set_outside_limit(outside_limit());
            // The cells of compiled code stay through `gch_init`, so each arena counts them.
            if arena.charge_kept(hints::cell_bytes()).is_err() {
                set_error(ERR_OUT_OF_MEMORY);
                return -ERR_OUT_OF_MEMORY;
            }
            let root_window = Box::new(RootWindow { base: Cell::new(0), len: Cell::new(0) });
            hints::new_arena(seed);
            compile::reset_compiler_options();
            let runtime = Runtime { arena: Rc::new(arena), root_window, stacks, scratch: ScratchBuffer::new() };
            runtime.show_roots();
            RUNTIME.with(|cell| {
                *cell.borrow_mut() = Some(runtime);
            });
            clear_error();
            OK
        }
        Err(_) => {
            set_error(ERR_OUT_OF_MEMORY);
            -ERR_OUT_OF_MEMORY
        }
    }
}

/// Returns the byte offset of the arena's object-word array in Wasm linear memory (`0` if
/// uninitialized). Emitted Wasm accesses word `idx` at `heap_base() + (idx << 3)`.
pub fn heap_base() -> u32 {
    with_arena_mut(0, |rt| rt.arena.words_addr() as u32)
}

/// Returns the byte offset of the arena's page records in linear memory (`0` if uninitialized). Compiled code reads the
/// mark bits there to skip the write barrier for young objects. It moves only with `gch_init` and `gch_reset`.
pub fn records_base() -> u32 {
    with_arena_mut(0, |rt| rt.arena.records_addr() as u32)
}

/// Writes the record `unused_memory` and returns its address (`0` if uninitialized): the parts of the arena that were never written, which
/// a host that copies the linear memory leaves out. The next allocation may use them.
pub fn unused_memory() -> u32 {
    with_arena_mut(0, |rt| {
        let [heap, records] = rt.arena.never_written();
        UNUSED_MEMORY.with(|record| {
            record.heap.set(heap.start as u32);
            record.heap_end.set(heap.end as u32);
            record.records.set(records.start as u32);
            record.records_end.set(records.end as u32);
            record.heap.as_ptr() as usize as u32
        })
    })
}

/// Returns the byte address of a `u64` that is 1 while a major collection marks, else 0 (`0` if uninitialized).
/// Compiled code skips `gcc_write_barrier` when it is 0 and the card is already dirty. Stable until `gch_init` or `gch_reset`.
pub fn marking_addr() -> u32 {
    #[cfg(feature = "stress")]
    if option_env!("RAGWORT_STRESS_INLINE").is_some() {
        return &raw const ALWAYS_MARKING as usize as u32;
    }
    with_arena_mut(0, |rt| rt.arena.marking_addr() as u32)
}

/// What [`marking_addr`] points at in a stress build made with `RAGWORT_STRESS_INLINE`. Compiled code then allocates only through the runtime, where each
/// allocation can start a collection. The host reads the word too, so tests of what it does between two collections fail in such a build.
#[cfg(feature = "stress")]
static ALWAYS_MARKING: u64 = 1;

/// Returns the byte address of the bump-allocation window (`cursor`, `end`, `young`, three `u32`s on wasm32; `0` if
/// uninitialized). Compiled code bumps `cursor` up to `end` and adds `size * 8` to `young` to allocate fixed-size
/// objects inline. Stable until `gch_init` or `gch_reset`.
pub fn alloc_window() -> u32 {
    with_arena_mut(0, |rt| rt.arena.alloc_window() as u32)
}

#[cfg(target_arch = "wasm32")]
const _: () = {
    // Compiled Wasm reads `Arena::alloc_window()` as three consecutive `u32`s at `ALLOC_*` offsets.
    assert!(size_of::<usize>() == 4);
    assert!(ragwort_wasm_layout::ALLOC_CURSOR as usize == ragwort_common_types::gc::ALLOC_WINDOW_CURSOR);
    assert!(ragwort_wasm_layout::ALLOC_END as usize == ragwort_common_types::gc::ALLOC_WINDOW_END);
    assert!(ragwort_wasm_layout::ALLOC_YOUNG as usize == ragwort_common_types::gc::ALLOC_WINDOW_YOUNG);
    assert!(ragwort_wasm_layout::ALLOC_BYTES as usize == ragwort_common_types::gc::ALLOC_WINDOW_BYTES);
};

/// Returns the stamp of this build's layout ([`ragwort_wasm_layout::stamp`]). A compiled module compares it with the stamp
/// it was built with before it reads any object, and the host does before it uses the runtime.
pub fn layout_stamp() -> u64 {
    ragwort_wasm_layout::stamp()
}

/// Drops the current GC arena, releasing its backing memory. Fails with [`ERR_BUSY`] while an export that calls the host
/// shares it.
pub fn reset() {
    if with_arena_mut(Ok(()), |rt| rt.not_busy()).is_err() {
        return;
    }
    ASK.set(usize::MAX);
    drop_runtime();
    hints::new_arena(0);
    clear_error();
}

/// Drops the runtime with its arena, if there is one, and what the module keeps for the forms of its programs.
fn drop_runtime() {
    let Some(runtime) = RUNTIME.with(|cell| cell.borrow_mut().take()) else { return };
    for form in runtime.arena.all_forms() {
        coroutines::records::forget_guards(form.start, form.len);
        hints::free_cells(form.cells);
    }
}

/// Returns the last error code (`0` means no error).
pub fn last_error() -> u32 {
    LAST_ERROR.get()
}

/// Returns the byte address of the last-error word: the `i32` status of the last export, `0` after a success. Every
/// export clears it when it starts. It is a static, so its address never changes and works before `gch_init`.
pub fn last_error_addr() -> u32 {
    LAST_ERROR.with(|cell| cell.as_ptr() as usize as u32)
}

/// Returns the number of bytes currently used in the arena (`0` if uninitialized).
pub fn used_bytes() -> u32 {
    with_arena_mut(0, |rt| rt.arena.used() as u32)
}

/// Returns the configured byte limit of the arena (`0` if uninitialized).
pub fn limit_bytes() -> u32 {
    with_arena_mut(0, |rt| rt.arena.limit() as u32)
}

/// Returns the number of major collections completed so far.
pub fn majors() -> u64 {
    with_arena_mut(0, |rt| rt.arena.collections().0)
}

/// Returns the number of minor collections completed so far.
pub fn minors() -> u64 {
    with_arena_mut(0, |rt| rt.arena.collections().1)
}

/// Runs a full major collection.
pub fn collect() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        let synced = rt.settle_stacks();
        intrinsics::forget_failure();
        if let Some(arena) = rt.alone() {
            arena.collect();
        }
        set_last_error(OK);
        rt.collected(synced, OK)
    })
}

/// Runs a full major collection that evacuates every page it can, so every object that it can move moves. Hosts and
/// tests use it to find raw addresses kept across a collection that moves objects.
pub fn collect_evacuating() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        let synced = rt.settle_stacks();
        rt.evacuate();
        set_last_error(OK);
        rt.collected(synced, OK)
    })
}

/// Runs a minor collection.
pub fn collect_minor() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        let synced = rt.settle_stacks();
        intrinsics::forget_failure();
        if let Some(arena) = rt.alone() {
            arena.collect_minor();
        }
        set_last_error(OK);
        rt.collected(synced, OK)
    })
}

/// Does the collector's work that is due: a minor collection, a slice of a major cycle, or a full collection once the budget is
/// due. Clears a pause that an allocation asked for.
///
/// Objects may move, unless an export runs compiled code: the export and the code hold raw values, so
/// nothing moves then. The exports that run code do this work themselves when they start and at each pause.
pub fn maybe_collect() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let collected = if rt.busy() {
            rt.pace_for_pause()
        } else if rt.owes_work() {
            rt.collect_between_runs()
        } else {
            Ok(())
        };
        rt.stacks.forget_pause_now();
        report_i32(collected.map(|()| OK))
    })
}

/// Starts an export that runs compiled code with the value arguments `args`. Does the collector's work that is due. If no other export
/// runs code, that may move objects. Returns `args`, which moved with it. The export must not collect after this, except through
/// the exports that its code calls: nothing keeps the moved arguments for it.
///
/// Fails with [`ERR_OUT_OF_MEMORY`] if live data nearly fills the arena, so that the code does not run from one collection to the
/// next.
pub(crate) fn begin_run<const N: usize>(args: [u64; N]) -> Result<[u64; N], i32> {
    const { assert!(N <= RUN_ARGS) };
    with_arena_mut(Err(ERR_NOT_INITIALIZED), |rt| {
        if rt.busy() {
            // A host function may start any number of runs before other code collects.
            if rt.owes_work() {
                rt.pace_for_pause()?;
            }
            return Ok(args);
        }
        rt.stacks.forget_pause_now();
        coroutines::records::debug::forget_raise_site();
        intrinsics::forget_failure();
        if !rt.owes_work() {
            return Ok(args);
        }
        rt.arena.mutate(|mc| {
            for (index, bits) in args.into_iter().enumerate() {
                mc.set_root(LOADS + 1 + index, Value::from_bits(bits));
            }
        });
        let collected = rt.collect_between_runs();
        let moved = rt.arena.mutate(|mc| {
            std::array::from_fn(|index| {
                let moved = mc.root(LOADS + 1 + index).to_bits();
                mc.set_root(LOADS + 1 + index, Value::NULL);
                moved
            })
        });
        collected.map(|()| moved)
    })
}

/// Advances an incremental major collection by `work` units.
pub fn collect_slice(work: u32) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        let synced = rt.settle_stacks();
        intrinsics::forget_failure();
        if let Some(arena) = rt.alone() {
            arena.collect_slice(work as usize);
        }
        set_last_error(OK);
        rt.collected(synced, OK)
    })
}

/// Starts a work allowance of `limit` units for the runtime's operations, replacing the one before. Until it is called,
/// operations on untrusted data, such as `equal`, comparisons of long strings and bignum arithmetic, are not bounded.
/// An operation that spends the allowance fails with [`ERR_OUT_OF_WORK`].
pub fn set_work(limit: u64) -> i32 {
    with_mutation_i32(|mc| {
        // The allowance before is dropped, not restored: the host sets a new one for each slice of work. With more than `PAUSE_NOW` left,
        // compiled code would not see a request to pause.
        let _replaced = mc.begin_work(limit.min(ragwort_wasm_layout::PAUSE_NOW));
        Ok(OK)
    })
}

/// Returns the address of the `u64` that holds the work left (`0` if uninitialized). Compiled code counts its own work
/// down there, so it shares one allowance with the runtime's operations. The address is fixed until `gch_init` or
/// `gch_reset`.
pub fn work_addr() -> u32 {
    with_arena_mut(0, |rt| rt.arena.work_addr() as u32)
}

/// Returns the units of work left of the allowance (`0` if uninitialized).
pub fn work_left() -> u64 {
    with_arena_mut(0, |rt| rt.arena.mutate(|mc| mc.work_left()))
}

/// Trims unused pages after a minor collection.
pub fn trim() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        intrinsics::forget_failure();
        if let Some(arena) = rt.alone() {
            arena.trim();
        }
        hints::saw_changes(rt.arena.hint_changes());
        set_last_error(OK);
        OK
    })
}

/// Returns the address of the `RootWindow` (`0` if uninitialized). It stays the same until `gch_init` or `gch_reset`; the
/// slots it shows move when they grow.
pub fn root_window() -> u32 {
    // `base` is the window's first field, so its address is the window's.
    with_arena_mut(0, |rt| rt.root_window.base.as_ptr() as usize as u32)
}

/// Grows the root slots to at least `len`, and to twice as many as before, so a host that takes one slot at a time grows
/// them rarely. The new slots hold `()`. The slots move, and the `RootWindow` shows where to.
pub fn grow_roots(len: u32) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let (_, old) = rt.arena.host_roots();
        let wanted = (len as usize).max(old.saturating_mul(2)).max(16);
        // Growing copies every slot.
        let grown = rt.arena.mutate(|mc| {
            mc.spend_work(old as u64).map_err(code)?;
            mc.grow_host_roots(wanted).map_err(code)
        });
        rt.show_roots();
        report_i32(grown.map(|()| OK))
    })
}

/// Ensures the scratch buffer has at least `len` bytes and returns its byte address in Wasm
/// linear memory (`0` if uninitialized, or with `ERR_OUT_OF_MEMORY` if the heap has no room).
pub fn scratch_reserve(len: u32) -> u32 {
    with_arena_mut(0, |rt| {
        if let Err(status) = rt.scratch.reserve(len as usize) {
            set_last_error(status);
            return 0;
        }
        set_last_error(OK);
        rt.scratch.bytes.as_ptr() as usize as u32
    })
}

/// Returns the address of the `ScratchWindow` (`0` if uninitialized). It stays the same until `gch_init` or `gch_reset`; the
/// buffer it shows moves when it grows.
pub fn scratch_window() -> u32 {
    // `base` is the window's first field, so its address is the window's.
    with_arena_mut(0, |rt| rt.scratch.window.base.as_ptr() as usize as u32)
}

/// Copies the UTF-8 bytes of the string `s` to the start of the scratch buffer and returns their count. It spends a unit of work
/// for each byte, before it copies. The buffer grows if it is shorter, and the scratch window gives its address after.
pub fn string_to_scratch(s: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let copied = rt.arena.mutate(|mc| {
            let text = Strings::new(mc).string(Value::from_bits(s)).ok_or(ERR_TYPE)?;
            rt.scratch.copy(mc, text)
        });
        report_len(copied)
    })
}

/// Copies the UTF-8 bytes of the name of the symbol `sym` to the start of the scratch buffer and returns their count, as
/// [`string_to_scratch`] does for a string.
pub fn symbol_to_scratch(sym: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let copied = rt.arena.mutate(|mc| {
            let symbol = Symbol::of(Value::from_bits(sym)).ok_or(ERR_TYPE)?;
            rt.scratch.copy(mc, symbol.name(mc))
        });
        report_len(copied)
    })
}

/// Records the error of `copied`, if any, and returns the length or the negated status.
fn report_len(copied: Result<i32, i32>) -> i32 {
    match copied {
        Ok(len) => {
            set_last_error(OK);
            len
        }
        Err(status) => {
            set_last_error(status);
            -status
        }
    }
}

/// Decodes the first `len` bytes of the scratch buffer as UTF-8 into a Ragwort string.
pub fn string_from_scratch(len: u32) -> u64 {
    let Some(scratch) = Scratch::take(len) else { return ERROR_SENTINEL };
    let made = with_mutation_u64(|mc| {
        let text = scratch.text(mc)?;
        Ok(string::from_str(&Strings::new(mc), text).map_err(code)?.value())
    });
    scratch.give_back();
    made
}

/// Pushes a string for each of the `count` texts in the first `len` bytes of the scratch buffer, in order, and returns the slot of
/// the first one. See `Texts`. It pushes nothing if it fails.
pub fn strings_from_scratch(count: u32, len: u32) -> i32 {
    let Some(scratch) = Scratch::take(len) else { return -ERR_OUT_OF_BOUNDS };
    let pushed = with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let made = rt.run_collecting(|mc| {
            let texts = scratch.texts(mc, count, SMALL)?;
            let strings = Strings::new(mc);
            let mut made = Vec::new();
            made.try_reserve_exact(count as usize).map_err(|_| ERR_OUT_OF_MEMORY)?;
            for text in texts {
                made.push(string::from_str(&strings, text?).map_err(code)?.value().to_bits());
            }
            Ok(made)
        });
        // Nothing collects before the slots keep the strings alive.
        let pushed = made.and_then(|made| rt.push_words(&made));
        rt.pause_if_due();
        report_i32(pushed)
    });
    scratch.give_back();
    pushed
}

/// Decodes the first `len` bytes of the scratch buffer as UTF-8 and interns it as a symbol.
pub fn intern_from_scratch(len: u32) -> u64 {
    let Some(scratch) = Scratch::take(len) else { return ERROR_SENTINEL };
    let made = with_mutation_u64(|mc| {
        let text = scratch.text(mc)?;
        let symbols = Symbols::of_arena(mc).map_err(code)?;
        Ok(symbols.intern_str(&Strings::new(mc), text).map_err(code)?.value(mc))
    });
    scratch.give_back();
    made
}

/// Makes a bytevector (immutable when `immutable != 0`, mutable otherwise) from the first `len` bytes of the scratch
/// buffer.
pub fn bytevector_from_scratch(len: u32, immutable: u32) -> u64 {
    let Some(scratch) = Scratch::take(len) else { return ERROR_SENTINEL };
    let made = with_mutation_u64(|mc| {
        let bytes = scratch.bytes(mc)?;
        let bvs = ragwort_common_types::bytevector::Bytevectors::new(mc);
        if immutable != 0 {
            Ok(bvs.immutable_from_slice(bytes).map_err(code)?.value(mc))
        } else {
            Ok(bvs.from_slice(bytes).map_err(code)?.value(mc))
        }
    });
    scratch.give_back();
    made
}

/// The scratch buffer, taken out of the runtime while an export reads it, so that a collection can run in between. Its
/// address stays the same.
struct Scratch {
    buffer: Vec<u8>,
    len: usize,
}

impl Scratch {
    /// Takes the buffer to read its first `len` bytes. Sets the last error and returns `None` if it is shorter.
    fn take(len: u32) -> Option<Self> {
        let len = len as usize;
        with_arena_mut(None, |rt| {
            if len > rt.scratch.bytes.len() {
                set_last_error(ERR_OUT_OF_BOUNDS);
                return None;
            }
            Some(Self { buffer: std::mem::take(&mut rt.scratch.bytes), len })
        })
    }

    /// Asks for room for a copy of the bytes, charges for reading them, and returns them.
    fn bytes(&self, mc: &Mutation<'_>) -> Result<&[u8], i32> {
        room(mc, self.len + SMALL)?;
        mc.spend_work(self.len as u64).map_err(code)?;
        self.buffer.get(..self.len).ok_or(ERR_OUT_OF_BOUNDS)
    }

    /// Asks for room for a copy of the bytes, and returns them as UTF-8 text. Whatever makes a string or a symbol of the text
    /// charges for its bytes.
    fn text(&self, mc: &Mutation<'_>) -> Result<&str, i32> {
        room(mc, self.len + SMALL)?;
        let bytes = self.buffer.get(..self.len).ok_or(ERR_OUT_OF_BOUNDS)?;
        std::str::from_utf8(bytes).map_err(|_| ERR_INVALID_ARG)
    }

    /// Asks for room for the bytes and `each` more for each of the `count` texts, charges for reading the lengths, and returns the
    /// texts. Whatever makes a string or a symbol of a text charges for its bytes.
    fn texts(&self, mc: &Mutation<'_>, count: u32, each: usize) -> Result<Texts<'_>, i32> {
        let count = count as usize;
        let bytes = self.buffer.get(..self.len).ok_or(ERR_OUT_OF_BOUNDS)?;
        let (lengths, texts) = count.checked_mul(4).and_then(|end| bytes.split_at_checked(end)).ok_or(ERR_OUT_OF_BOUNDS)?;
        // One question for all: an operation that is asked to collect a second time fails.
        room(mc, self.len.saturating_add(count.saturating_mul(each)).saturating_add(SMALL))?;
        mc.spend_work(lengths.len() as u64).map_err(code)?;
        Ok(Texts { lengths: lengths.as_chunks().0.iter(), texts })
    }

    fn give_back(self) {
        with_arena_mut((), |rt| rt.scratch.bytes = self.buffer);
    }
}

/// Several texts that the host wrote to the scratch buffer: the length of each in bytes, as a little-endian `u32`, and then the
/// texts themselves, one directly after the other.
struct Texts<'s> {
    lengths: std::slice::Iter<'s, [u8; 4]>,
    /// The texts that were not read yet, and whatever follows them.
    texts: &'s [u8],
}

impl<'s> Texts<'s> {
    /// Splits off the first `len` bytes of the texts. Fails if the buffer has fewer, or if they are not UTF-8.
    fn take(&mut self, len: usize) -> Result<&'s str, i32> {
        let (text, rest) = self.texts.split_at_checked(len).ok_or(ERR_OUT_OF_BOUNDS)?;
        self.texts = rest;
        std::str::from_utf8(text).map_err(|_| ERR_INVALID_ARG)
    }
}

impl<'s> Iterator for Texts<'s> {
    type Item = Result<&'s str, i32>;

    fn next(&mut self) -> Option<Self::Item> {
        let len = u32::from_le_bytes(*self.lengths.next()?);
        Some(self.take(len as usize))
    }
}

/// Applies the GC write barrier after emitted Wasm directly stores `value` at word
/// `owner_index + slot_offset` inside `owner`.
pub fn write_barrier(owner: u64, slot_offset: u32, value: u64) -> i32 {
    with_mutation_i32(|mc| {
        mc.write_barrier(Value::from_bits(owner), slot_offset as usize, Value::from_bits(value));
        Ok(OK)
    })
}

#[cfg(test)]
#[path = "tests/abi.rs"]
mod test_abi;

#[cfg(test)]
#[path = "tests/gc.rs"]
mod tests;

#[cfg(test)]
#[path = "tests/ops.rs"]
pub(crate) mod test_ops;
