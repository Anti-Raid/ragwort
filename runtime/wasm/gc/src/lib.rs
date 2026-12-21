//! Standalone WebAssembly GC/runtime module (`ragwort_wasm_gc.wasm`) exposing Ragwort's
//! collector, core data structures, structs/subtypes, Direct+Resume control objects, and host
//! external handles to AOT-compiled Wasm modules over a flat `extern "C"` ABI.
//!
//! All `Value` arguments and return values cross the ABI as raw `u64` bit patterns
//! (`Value::to_bits` / `Value::from_bits`). Fallible `u64`-returning functions return
//! [`ERROR_SENTINEL`] (`1`, an impossible `Value` bit pattern because object index `0` never
//! exists) and record a status code readable via [`last_error`].

mod abi;
pub mod builders;
pub mod calls;
pub mod collections;
pub mod compile;
pub mod control;
pub mod coroutines;
pub mod hints;
mod hosted;
pub mod intrinsics;
pub mod modules;
pub mod nums;
pub mod print;
pub mod syntax;
pub mod weak;

pub use abi::{EXPORTS, Returns, Signature};

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use ragwort_common_types::Error;
use ragwort_common_types::gc::{Arena, Mutation, OutOfMemory, OutOfWork, Value};
use ragwort_common_types::table::TableError;
use ragwort_common_core::Fault;
use ragwort_common_core::kind::Kind;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::{Symbol, Symbols};

pub use ragwort_wasm_layout::{
    ERR_BUSY, ERR_IMMUTABLE, ERR_INVALID_ARG, ERR_NOT_FOUND, ERR_NOT_INITIALIZED, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK,
    ERR_TYPE, ERROR_SENTINEL, OK,
};

/// Status inside the runtime: the operation would draw on the reserve and changed nothing. Its export collects inside the
/// step and runs it again, so no export returns it.
pub(crate) const ERR_NEEDS_COLLECTION: i32 = 9;

/// The most value arguments that an export takes. `gc_make_struct_type` takes six.
const HELD_MAX: usize = 8;

/// Bytes assumed for an allocation of a small object.
pub(crate) const SMALL: usize = 64;

/// The arena's root slot that holds the frames of the loads that are running their forms, newest first. See
/// [`compile::load_module`].
pub(crate) const LOADS: usize = coroutines::STACK_ROOTS;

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

/// Coroutine states for `WasmCoroutine`.
pub const CORO_NEW: u32 = 0;
pub const CORO_RUNNING: u32 = 1;
pub const CORO_SUSPENDED: u32 = 2;
pub const CORO_DEAD: u32 = 3;
pub const CORO_FAILED: u32 = 4;
pub const CORO_CLOSING: u32 = 5;
pub const CORO_WAITING: u32 = 6;

pub(crate) use ragwort_wasm_layout::objects::*;

pub use ragwort_wasm_layout::KINDS;

pub(crate) struct Runtime {
    /// Shared only while an export that calls the host runs ([`calls`]): then what needs it alone fails with [`ERR_BUSY`].
    pub(crate) arena: Rc<Arena>,
    /// Where the host finds the root slots. Boxed so that its address stays the same while the runtime moves.
    pub(crate) root_window: Box<RootWindow>,
    pub(crate) stacks: coroutines::Stacks,
    /// True between `gc_begin_step` and `gc_end_step`, while the arena holds the step open. Every call in it then skips
    /// the setup of a step.
    pub(crate) in_step: bool,
    /// Reusable byte buffer for zero-unsafe string/symbol literal loading from Wasm data segments.
    pub(crate) scratch: Vec<u8>,
}

/// Where the host finds the root slots: in wasm32 two `u32`s, `base` at 0 and `len` at 4. Slot `index` is the value at
/// `base + index * 8`. The host reads and writes the slots in place, with no call and no write barrier: every collection
/// scans them all and fixes them when objects move. Only [`grow_roots`], `gc_init` and `gc_reset` move them.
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

// The last-error word is a `Cell<u32>` that compiled code and hosts read as an `i32`.
const _: () = assert!(size_of::<Cell<u32>>() == ragwort_wasm_layout::LAST_ERROR_BYTES as usize);

impl Runtime {
    /// Returns the arena alone, or `None` while an export that calls the host shares it.
    pub(crate) fn alone(&mut self) -> Option<&mut Arena> {
        Rc::get_mut(&mut self.arena)
    }

    /// Fails with [`ERR_BUSY`] while an export that calls the host shares the arena.
    pub(crate) fn not_busy(&self) -> Result<(), i32> {
        if Rc::strong_count(&self.arena) > 1 {
            set_last_error(ERR_BUSY);
            return Err(-ERR_BUSY);
        }
        Ok(())
    }

    /// Holds the step open again after a collection that ran inside it.
    pub(crate) fn reopen_step(&self) {
        if self.in_step {
            self.arena.open_step();
        }
    }

    /// Points the root window at the arena's host root slots, which move when they grow.
    pub(crate) fn show_roots(&self) {
        let (base, len) = self.arena.host_roots();
        self.root_window.base.set(base);
        self.root_window.len.set(len);
    }

    /// Charges for decoding `len` bytes of the scratch buffer into a string.
    fn ready_scratch(&self, len: usize) -> Result<(), i32> {
        self.arena.mutate(|mc| {
            room(mc, len + SMALL)?;
            // Decoding reads every byte.
            mc.spend_work(len as u64).map_err(code)
        })
    }

    /// Asks compiled code to pause at its next charge when the step is due to end. Its inline allocations are not counted
    /// by [`room`], so a collection inside the step may not come in time for them; the pause brings them to a step
    /// boundary instead. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
    pub(crate) fn pause_if_due(&mut self) {
        if self.arena.mutate(|mc| mc.step_due()) {
            self.stacks.pause_now();
        }
    }

    /// Collects inside the held step for an operation that [`room`] stopped, keeping the value arguments that the export
    /// recorded. The export then runs the operation again. Outside a held step nothing collects, and the operation goes
    /// ahead. The values that the host holds inside the step are below `sp` of the running segment or in root slots, so the
    /// collection keeps them with the stacks and the roots.
    pub(crate) fn collect_for_call(&mut self) -> Result<(), i32> {
        self.collect_held(InStep::Full)
    }

    /// Does inside the held step the collector's work that the end of a step would do, moving nothing, for a pause of
    /// compiled code that runs from inside an export. Keeps what [`Runtime::collect_for_call`] keeps.
    pub(crate) fn pace_for_pause(&mut self) -> Result<(), i32> {
        self.collect_held(InStep::Paced)
    }

    /// Collects inside the held step as `how` says, keeping the value arguments that the export recorded.
    fn collect_held(&mut self, how: InStep) -> Result<(), i32> {
        let settled = self.settle_stacks();
        let count = HELD_COUNT.get();
        let collected: Result<(), i32> = self.arena.mutate(|mc| {
            let mut kept = Vec::with_capacity(count);
            for index in 0..count {
                let bits = HELD.with(|held| held[index].get());
                kept.push(mc.keep(Value::from_bits(bits)).map_err(code)?);
            }
            match how {
                InStep::Full => mc.collect_in_held_step(),
                InStep::Paced => mc.pace_in_held_step(),
            };
            Ok(())
        });
        if let Some(arena) = self.alone() {
            arena.free_refunded();
        }
        let status = self.collected(settled, OK);
        collected?;
        if status < 0 {
            return Err(-status);
        }
        Ok(())
    }
}

/// How [`Runtime`] collects inside a held step.
#[derive(Clone, Copy)]
enum InStep {
    /// A full collection, for an operation that the reserve stopped.
    Full,
    /// The work that the end of a step would do, for a pause.
    Paced,
}

thread_local! {
    /// The bytes allocated since the last collection, by the estimates passed to [`room`]. `usize::MAX` after `gc_init`,
    /// when nothing is known of what a collection would free, so the first allocation into the reserve asks.
    static ASK: Cell<usize> = const { Cell::new(usize::MAX) };
    static RUNTIME: RefCell<Option<Runtime>> = const { RefCell::new(None) };
    /// The last-error word, which the host and compiled code read at [`last_error_addr`].
    static LAST_ERROR: Cell<u32> = const { Cell::new(0) };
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
    hosted::begin();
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
            Fault::OutOfMemory | Fault::NeedsCollection => ERR_OUT_OF_MEMORY,
            Fault::OutOfFuel => ERR_OUT_OF_WORK,
            Fault::WrongType | Fault::WrongArgument(_) => ERR_TYPE,
            Fault::OutOfRange | Fault::ArgumentOutOfRange(_) => ERR_OUT_OF_BOUNDS,
            Fault::Immutable => ERR_IMMUTABLE,
            _ => ERR_INVALID_ARG,
        }
    }
}

impl ErrorCode for TableError {
    fn code(self) -> i32 {
        match self {
            TableError::Immutable => ERR_IMMUTABLE,
            // The VM refuses a value that the host cannot keep as a wrong type.
            TableError::Refused => ERR_TYPE,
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
    if since > 0 && mc.may_collect_in_held_step() && stress_due() {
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

/// Runs `f` in a mutation and reports its result. If [`room`] stops it, collects and runs it again.
pub(crate) fn with_mutation_u64(f: impl for<'gc> Fn(&Mutation<'gc>) -> Result<Value<'gc>, i32>) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let mut res = rt.arena.mutate(|mc| paid(mc, f(mc).map(Value::to_bits)));
        if res == Err(ERR_NEEDS_COLLECTION) {
            res = rt.collect_for_call().and_then(|()| rt.arena.mutate(|mc| paid(mc, f(mc).map(Value::to_bits))));
        }
        rt.pause_if_due();
        report_u64(res)
    })
}

/// Runs `f` on the first `len` bytes of the scratch buffer, as [`with_mutation_u64`] runs an operation. The bytes are copied
/// first, so a run again after a collection reads the same ones.
pub(crate) fn with_scratch_u64(len: u32, f: impl for<'gc> Fn(&Mutation<'gc>, &[u8]) -> Result<Value<'gc>, i32>) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let Some(bytes) = rt.scratch.get(..len as usize).map(<[u8]>::to_vec) else {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        };
        let mut res = rt.arena.mutate(|mc| paid(mc, f(mc, &bytes).map(Value::to_bits)));
        if res == Err(ERR_NEEDS_COLLECTION) {
            res = rt.collect_for_call().and_then(|()| rt.arena.mutate(|mc| paid(mc, f(mc, &bytes).map(Value::to_bits))));
        }
        rt.pause_if_due();
        report_u64(res)
    })
}

/// Returns `res` once the host texts that the operation read are paid for. See [`hosted::settle_work`].
pub(crate) fn paid<T>(mc: &Mutation<'_>, res: Result<T, i32>) -> Result<T, i32> {
    hosted::settle_work(mc)?;
    res
}

/// Records the error of `res`, if any, and returns its value or [`ERROR_SENTINEL`].
fn report_u64(res: Result<u64, i32>) -> u64 {
    // A question to the host that failed fails the export, whatever the operation made of the answer.
    let res = hosted::failure().map_or(res, Err);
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

/// Like [`with_mutation_u64`] for an operation that returns a status.
pub(crate) fn with_mutation_i32(f: impl for<'gc> Fn(&Mutation<'gc>) -> Result<i32, i32>) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let mut res = rt.arena.mutate(|mc| paid(mc, f(mc)));
        if res == Err(ERR_NEEDS_COLLECTION) {
            res = rt.collect_for_call().and_then(|()| rt.arena.mutate(|mc| paid(mc, f(mc))));
        }
        report_i32(res)
    })
}

/// Records the error of `res`, if any, and returns its value or the negated error.
pub(crate) fn report_i32(res: Result<i32, i32>) -> i32 {
    let res = hosted::failure().map_or(res, Err);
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
pub fn init(limit_bytes: u32, roots: u32) -> i32 {
    if let Err(status) = with_arena_mut(Ok(()), |rt| rt.not_busy()) {
        return status;
    }
    ASK.set(usize::MAX);
    // The old arena goes first, so its memory is free for the new one under the module's memory maximum.
    RUNTIME.with(|cell| drop(cell.borrow_mut().take()));
    // The arena's own roots hold the main program's segment, the running coroutine, and the values of the stack window.
    match Arena::try_new(limit_bytes as usize, LOADS + 1) {
        Ok(mut arena) => {
            // Pre-register every type that compiled Wasm may allocate inline, so the collector knows its descriptor
            // even before Rust ever allocates one.
            let registered = ragwort_common_types::pair::Pairs::register(&mut arena)
                .and_then(|()| arena.register::<ragwort_common_core::objects::Box>())
                .and_then(|()| arena.register::<WasmWinder>())
                .and_then(|()| arena.register::<WasmClosure>());
            if registered.is_err() {
                set_error(ERR_OUT_OF_MEMORY);
                return -ERR_OUT_OF_MEMORY;
            }
            let made = arena.mutate(|mc| {
                mc.grow_host_roots(roots as usize)?;
                mc.set_root(LOADS, Value::NULL);
                // `to-string` and interpolated strings write values with the arena's printer.
                ragwort_common_core::printer::Printers(mc).set_arena(&print::PRINTER)?;
                coroutines::Stacks::new(mc)
            });
            let Ok(stacks) = made else {
                set_error(ERR_OUT_OF_MEMORY);
                return -ERR_OUT_OF_MEMORY;
            };
            arena.set_outside_limit(outside_limit());
            // The cells of compiled code stay through `gc_init`, so each arena counts them.
            if arena.charge_kept(hints::cell_bytes()).is_err() {
                set_error(ERR_OUT_OF_MEMORY);
                return -ERR_OUT_OF_MEMORY;
            }
            let root_window = Box::new(RootWindow { base: Cell::new(0), len: Cell::new(0) });
            hints::new_arena();
            compile::reset_compiler_options();
            let runtime = Runtime { arena: Rc::new(arena), root_window, stacks, in_step: false, scratch: Vec::new() };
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
/// mark bits there to skip the write barrier for young objects. It moves only with `gc_init` and `gc_reset`.
pub fn records_base() -> u32 {
    with_arena_mut(0, |rt| rt.arena.records_addr() as u32)
}

/// Returns the byte address of a `u64` that is 1 while a major collection marks, else 0 (`0` if uninitialized).
/// Compiled code skips `gc_write_barrier` when it is 0 and the card is already dirty. Stable until `gc_init` or `gc_reset`.
pub fn marking_addr() -> u32 {
    with_arena_mut(0, |rt| rt.arena.marking_addr() as u32)
}

/// Returns the byte address of the bump-allocation window (`cursor`, `end`, `young`, three `u32`s on wasm32; `0` if
/// uninitialized). Compiled code bumps `cursor` up to `end` and adds `size * 8` to `young` to allocate fixed-size
/// objects inline. Stable until `gc_init` or `gc_reset`.
pub fn alloc_window() -> u32 {
    with_arena_mut(0, |rt| rt.arena.alloc_window() as u32)
}

#[cfg(target_arch = "wasm32")]
const _: () = {
    // Compiled Wasm reads `Arena::alloc_window()` as three consecutive `u32`s at `ALLOC_*` offsets.
    assert!(size_of::<usize>() == 4);
    assert!(ragwort_wasm_layout::ALLOC_CURSOR == 0);
    assert!(ragwort_wasm_layout::ALLOC_END == 4);
    assert!(ragwort_wasm_layout::ALLOC_YOUNG == 8);
    assert!(ragwort_wasm_layout::ALLOC_BYTES == 12);
};

static INDEX: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();

fn index() -> &'static [u8] {
    INDEX.get_or_init(|| ragwort_common_intrinsics::index().to_bytes())
}

/// Returns the byte address of the index of the intrinsics ([`ragwort_common_intrinsics::IntrinsicIndex`]).
/// Works before `gc_init`.
pub fn intrinsic_index() -> u32 {
    index().as_ptr() as usize as u32
}

/// Returns the length in bytes of the index of the intrinsics.
pub fn intrinsic_index_len() -> u32 {
    index().len() as u32
}

static SUPPORT: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();

/// The host instantiates these bytes, so it needs no code generator of its own.
fn support_bytes() -> &'static [u8] {
    SUPPORT.get_or_init(ragwort_wasm_compiler::support::SupportModule::bytes)
}

/// Returns the byte address of the support module's bytes (`docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15).
/// Works before `gc_init`.
pub fn support_module() -> u32 {
    support_bytes().as_ptr() as usize as u32
}

/// Returns the length in bytes of the support module.
pub fn support_module_len() -> u32 {
    support_bytes().len() as u32
}

/// Returns the stamp of this build's layout ([`ragwort_wasm_layout::stamp`]). A compiled module compares it with the stamp
/// it was built with before it reads any object, and the host does before it uses the runtime.
pub fn layout_stamp() -> u64 {
    ragwort_wasm_layout::stamp()
}

/// Returns the number of the kind of `bits` ([`ragwort_common_core::kind::Kind::of_in`]). Reads only the bits, so it works
/// before `gc_init` and sets no error.
/// Object kinds come from [`KINDS`].
pub fn kind_of(bits: u64) -> i32 {
    i32::from(Kind::of_in(Value::from_bits(bits), &KINDS).number())
}

/// Drops the current GC arena, releasing its backing memory. Fails with [`ERR_BUSY`] while an export that calls the host
/// shares it.
pub fn reset() {
    if with_arena_mut(Ok(()), |rt| rt.not_busy()).is_err() {
        return;
    }
    ASK.set(usize::MAX);
    RUNTIME.with(|cell| {
        *cell.borrow_mut() = None;
    });
    hints::new_arena();
    clear_error();
}

/// Returns the last error code (`0` means no error).
pub fn last_error() -> u32 {
    LAST_ERROR.get()
}

/// Returns the byte address of the last-error word: the `i32` status of the last export, `0` after a success. Every
/// export clears it when it starts. It is a static, so its address never changes and works before `gc_init`.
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

/// Begins a GC step (mirroring `Arena::begin_step`).
pub fn begin_step() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        let begun = rt.alone().map_or(Ok(()), Arena::begin_step);
        let status = match begun {
            Ok(()) => {
                rt.arena.open_step();
                rt.in_step = true;
                rt.stacks.forget_pause_now();
                coroutines::records::debug::forget_raise_site();
                set_last_error(OK);
                OK
            }
            Err(_) => {
                set_last_error(ERR_OUT_OF_MEMORY);
                -ERR_OUT_OF_MEMORY
            }
        };
        rt.collected(synced, status)
    })
}

/// Ends a GC step (mirroring `Arena::end_step`).
pub fn end_step() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        rt.in_step = false;
        let ended = rt.alone().map_or(Ok(()), Arena::end_step);
        let status = match ended {
            Ok(()) => {
                set_last_error(OK);
                OK
            }
            Err(_) => {
                set_last_error(ERR_OUT_OF_MEMORY);
                -ERR_OUT_OF_MEMORY
            }
        };
        rt.collected(synced, status)
    })
}

/// Runs a full major collection.
pub fn collect() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        if let Some(arena) = rt.alone() {
            arena.collect();
        }
        rt.reopen_step();
        set_last_error(OK);
        rt.collected(synced, OK)
    })
}

/// Runs a full major collection that evacuates every page it can, so every object that it can move moves. Hosts and
/// tests use it to find raw addresses kept across a step boundary.
pub fn collect_evacuating() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        if let Some(arena) = rt.alone() {
            arena.set_evacuate_all(true);
            arena.collect();
            arena.set_evacuate_all(false);
        }
        rt.reopen_step();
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
        rt.arena.close_step();
        if let Some(arena) = rt.alone() {
            arena.collect_minor();
        }
        rt.reopen_step();
        set_last_error(OK);
        rt.collected(synced, OK)
    })
}

/// Does inside the held step the collector's work that the end of a step would do (a minor collection, a slice of a major
/// cycle, or a full collection once the budget is due), without moving anything, keeping the stacks and the roots, and clears
/// a pause that an allocation asked for. A host that runs compiled code from inside an export, through `ragwort.host_code`, cannot end the
/// step at a pause, so it collects with this. Nothing collects in a nested mutation, or outside a held step.
pub fn collect_in_step() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let collected = rt.pace_for_pause();
        rt.stacks.forget_pause_now();
        report_i32(collected.map(|()| OK))
    })
}

/// Advances an incremental major collection by `work` units.
pub fn collect_slice(work: u32) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if let Err(status) = rt.not_busy() {
            return status;
        }
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        if let Some(arena) = rt.alone() {
            arena.collect_slice(work as usize);
        }
        rt.reopen_step();
        set_last_error(OK);
        rt.collected(synced, OK)
    })
}

/// Starts a work allowance of `limit` units for the runtime's operations, replacing the one before. Until it is called,
/// operations on untrusted data, such as `equal`, comparisons of long strings and bignum arithmetic, are not bounded.
/// An operation that spends the allowance fails with [`ERR_OUT_OF_WORK`].
pub fn set_work(limit: u64) -> i32 {
    with_mutation_i32(|mc| {
        // The allowance before is dropped, not restored: the host sets a new one for each slice of work.
        let _replaced = mc.begin_work(limit);
        Ok(OK)
    })
}

/// Returns the address of the `u64` that holds the work left (`0` if uninitialized). Compiled code counts its own work
/// down there, so it shares one allowance with the runtime's operations. The address is fixed until `gc_init` or
/// `gc_reset`.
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
        rt.arena.close_step();
        if let Some(arena) = rt.alone() {
            arena.trim();
        }
        hints::saw_changes(rt.arena.hint_changes());
        rt.reopen_step();
        set_last_error(OK);
        OK
    })
}

/// Reads root slot `index`. Returns [`ERROR_SENTINEL`] if uninitialized or out of bounds. The host reads the slots in
/// place through [`root_window`]; this call is for code that has no view of the memory.
pub fn get_root(index: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let found = rt.arena.mutate(|mc| mc.host_root(index as usize).map(Value::to_bits));
        let Some(bits) = found else {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        };
        set_last_error(OK);
        bits
    })
}

/// Writes `bits` into root slot `index`.
pub fn set_root(index: u32, bits: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        if !rt.arena.mutate(|mc| mc.set_host_root(index as usize, Value::from_bits(bits))) {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return -ERR_OUT_OF_BOUNDS;
        }
        set_last_error(OK);
        OK
    })
}

/// Returns the address of the `RootWindow` (`0` if uninitialized). It stays the same until `gc_init` or `gc_reset`; the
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
/// linear memory (`0` if uninitialized).
pub fn scratch_reserve(len: u32) -> u32 {
    with_arena_mut(0, |rt| {
        let len = len as usize;
        if rt.scratch.len() < len {
            rt.scratch.resize(len, 0);
        }
        set_last_error(OK);
        rt.scratch.as_ptr() as usize as u32
    })
}

/// Copies the UTF-8 bytes of the string `s` to the start of the scratch buffer and returns their count. It spends a unit of work
/// for each byte, before it copies. The buffer grows if it is shorter, so `gc_scratch_reserve(0)` gives its address after.
pub fn string_to_scratch(s: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let copied = rt.arena.mutate(|mc| {
            let strings = Strings::new(mc);
            let text = strings.string(Value::from_bits(s)).ok_or(ERR_TYPE)?;
            let len = string::byte_len(&strings, text);
            mc.spend_work(len as u64).map_err(code)?;
            let mut bytes = String::with_capacity(len);
            bytes.extend(string::chars(&strings, text));
            // A host's text that failed to read is not copied out.
            paid(mc, hosted::failure().map_or(Ok(bytes), Err))
        });
        let text = match copied {
            Ok(text) => text,
            Err(status) => {
                set_last_error(status);
                return -status;
            }
        };
        let Ok(len) = i32::try_from(text.len()) else {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return -ERR_OUT_OF_BOUNDS;
        };
        if rt.scratch.len() < text.len() {
            rt.scratch.resize(text.len(), 0);
        }
        rt.scratch[..text.len()].copy_from_slice(text.as_bytes());
        set_last_error(OK);
        len
    })
}

/// Copies the UTF-8 bytes of the name of the symbol `sym` to the start of the scratch buffer and returns their count, as
/// [`string_to_scratch`] does for a string.
pub fn symbol_to_scratch(sym: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let copied = rt.arena.mutate(|mc| {
            let strings = Strings::new(mc);
            let symbol = Symbol::of(Value::from_bits(sym)).ok_or(ERR_TYPE)?;
            let name = symbol.name(mc);
            mc.spend_work(string::byte_len(&strings, name) as u64).map_err(code)?;
            let text = string::to_string(&strings, name);
            paid(mc, hosted::failure().map_or(Ok(text), Err))
        });
        let text = match copied {
            Ok(text) => text,
            Err(status) => {
                set_last_error(status);
                return -status;
            }
        };
        let Ok(len) = i32::try_from(text.len()) else {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return -ERR_OUT_OF_BOUNDS;
        };
        if rt.scratch.len() < text.len() {
            rt.scratch.resize(text.len(), 0);
        }
        rt.scratch[..text.len()].copy_from_slice(text.as_bytes());
        set_last_error(OK);
        len
    })
}

/// Decodes the first `len` bytes of the scratch buffer as UTF-8 into a Ragwort string.
pub fn string_from_scratch(len: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let len = len as usize;
        if len > rt.scratch.len() {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        }
        let mut ready = rt.ready_scratch(len);
        if ready == Err(ERR_NEEDS_COLLECTION) {
            ready = rt.collect_for_call().and_then(|()| rt.ready_scratch(len));
        }
        if let Err(status) = ready {
            set_last_error(status);
            return ERROR_SENTINEL;
        }
        let Ok(text) = std::str::from_utf8(&rt.scratch[..len]) else {
            set_last_error(ERR_INVALID_ARG);
            return ERROR_SENTINEL;
        };
        let res = rt.arena.mutate(|mc| string::from_str(&Strings::new(mc), text).map(|s| s.value().to_bits()));
        match res {
            Ok(bits) => {
                set_last_error(OK);
                bits
            }
            Err(error) => {
                let status = code(error);
                set_last_error(status);
                ERROR_SENTINEL
            }
        }
    })
}

/// Decodes the first `len` bytes of the scratch buffer as UTF-8 and interns it as a symbol.
pub fn intern_from_scratch(len: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let len = len as usize;
        if len > rt.scratch.len() {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        }
        let mut ready = rt.ready_scratch(len);
        if ready == Err(ERR_NEEDS_COLLECTION) {
            ready = rt.collect_for_call().and_then(|()| rt.ready_scratch(len));
        }
        if let Err(status) = ready {
            set_last_error(status);
            return ERROR_SENTINEL;
        }
        let Ok(text) = std::str::from_utf8(&rt.scratch[..len]) else {
            set_last_error(ERR_INVALID_ARG);
            return ERROR_SENTINEL;
        };
        let res = rt.arena.mutate(|mc| {
            let symbols = Symbols::of_arena(mc).map_err(code)?;
            let sym = symbols.intern_str(&Strings::new(mc), text).map_err(code)?;
            Ok::<u64, i32>(sym.value(mc).to_bits())
        });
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
    })
}

/// Interns the UTF-8 keyword name currently in the first `len` bytes of the scratch buffer and
/// returns its tagged `Keyword` value.
pub fn keyword_from_scratch(len: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let len = len as usize;
        if len > rt.scratch.len() {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        }
        let mut ready = rt.ready_scratch(len);
        if ready == Err(ERR_NEEDS_COLLECTION) {
            ready = rt.collect_for_call().and_then(|()| rt.ready_scratch(len));
        }
        if let Err(status) = ready {
            set_last_error(status);
            return ERROR_SENTINEL;
        }
        let Ok(text) = std::str::from_utf8(&rt.scratch[..len]) else {
            set_last_error(ERR_INVALID_ARG);
            return ERROR_SENTINEL;
        };
        let res = rt.arena.mutate(|mc| {
            let symbols = Symbols::of_arena(mc).map_err(code)?;
            let sym = symbols.intern_str(&Strings::new(mc), text).map_err(code)?;
            let kw = symbols.keyword(mc, sym).map_err(code)?;
            Ok::<u64, i32>(kw.value(mc).to_bits())
        });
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
    })
}

/// Makes an uninterned symbol whose name is the UTF-8 text in the first `len` bytes of the scratch buffer.
pub fn uninterned_from_scratch(len: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let len = len as usize;
        if len > rt.scratch.len() {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        }
        let mut ready = rt.ready_scratch(len);
        if ready == Err(ERR_NEEDS_COLLECTION) {
            ready = rt.collect_for_call().and_then(|()| rt.ready_scratch(len));
        }
        if let Err(status) = ready {
            set_last_error(status);
            return ERROR_SENTINEL;
        }
        let Ok(text) = std::str::from_utf8(&rt.scratch[..len]) else {
            set_last_error(ERR_INVALID_ARG);
            return ERROR_SENTINEL;
        };
        let res = rt.arena.mutate(|mc| {
            let symbols = Symbols::of_arena(mc).map_err(code)?;
            let sym = symbols.unique_str(&Strings::new(mc), text).map_err(code)?;
            Ok::<u64, i32>(sym.value(mc).to_bits())
        });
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
    })
}

/// Makes a bytevector (immutable when `immutable != 0`, mutable otherwise) from the first `len` bytes of the scratch
/// buffer.
pub fn bytevector_from_scratch(len: u32, immutable: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let len = len as usize;
        if len > rt.scratch.len() {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        }
        let mut ready = rt.ready_scratch(len);
        if ready == Err(ERR_NEEDS_COLLECTION) {
            ready = rt.collect_for_call().and_then(|()| rt.ready_scratch(len));
        }
        if let Err(status) = ready {
            set_last_error(status);
            return ERROR_SENTINEL;
        }
        let bytes = &rt.scratch[..len];
        let res = rt.arena.mutate(|mc| {
            let bvs = ragwort_common_types::bytevector::Bytevectors::new(mc);
            let value = if immutable != 0 {
                bvs.immutable_from_slice(bytes).map_err(code)?.value(mc)
            } else {
                bvs.from_slice(bytes).map_err(code)?.value(mc)
            };
            Ok::<u64, i32>(value.to_bits())
        });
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
    })
}

/// Makes an exact integer from `limbs` little-endian `u64` magnitude limbs in the scratch buffer (negative when
/// `negative != 0`). Normalizes leading zero limbs and returns a fixnum if it fits.
pub fn big_from_scratch(limbs: u32, negative: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let Some(bytes_len) = (limbs as usize).checked_mul(8) else {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        };
        if bytes_len > rt.scratch.len() {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        }
        let mut ready = rt.ready_scratch(bytes_len);
        if ready == Err(ERR_NEEDS_COLLECTION) {
            ready = rt.collect_for_call().and_then(|()| rt.ready_scratch(bytes_len));
        }
        if let Err(status) = ready {
            set_last_error(status);
            return ERROR_SENTINEL;
        }
        let (chunks, _) = rt.scratch[..bytes_len].as_chunks::<8>();
        let cells: Vec<std::cell::Cell<u64>> = chunks.iter().map(|chunk| std::cell::Cell::new(u64::from_le_bytes(*chunk))).collect();
        let res = rt.arena.mutate(|mc| {
            let nums = ragwort_common_types::num::Nums::new(mc);
            let digits = ragwort_common_types::num::bigint::Digits::new(&cells);
            let made = ragwort_common_types::num::Ints(&nums).from_digits(negative != 0, digits).map_err(code)?;
            Ok::<u64, i32>(made.value().to_bits())
        });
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
    })
}

/// Applies the GC write barrier after emitted Wasm directly stores `value` at word
/// `owner_index + slot_offset` inside `owner`.
pub fn write_barrier(owner: u64, slot_offset: u32, value: u64) -> i32 {
    with_mutation_i32(|mc| {
        mc.write_barrier(Value::from_bits(owner), slot_offset as usize, Value::from_bits(value));
        Ok(OK)
    })
}

/// Returns the object type tag embedded in `bits` (`0..=65535`), or `-1` if `bits` is not an
/// object reference. Useful for emitted Wasm inline header/tag checks.
pub fn object_tag(bits: u64) -> i32 {
    match Value::from_bits(bits).object_parts() {
        Some((tag, _)) => i32::from(tag),
        None => -1,
    }
}

#[cfg(test)]
#[path = "tests/gc.rs"]
mod tests;

#[cfg(test)]
#[path = "tests/ops.rs"]
pub(crate) mod test_ops;
