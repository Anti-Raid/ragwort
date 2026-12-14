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
pub mod collections;
pub mod control;
pub mod coroutines;
mod hosted;
pub mod intrinsics;
pub mod nums;
pub mod weak;

use std::cell::{Cell, RefCell};

use ragwort_common_types::Error;
use ragwort_common_types::gc::{Arena, Mutation, OutOfMemory, OutOfWork, Value};
use ragwort_common_types::table::TableError;
use ragwort_common_core::Fault;
use ragwort_common_core::kind::Kind;
use ragwort_common_core::layout::Descriptor;
use ragwort_common_core::objects::Common;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_types::vector::{AnyVector, Vectors};

/// Success status code returned by `i32`-returning ABI functions.
pub const OK: i32 = 0;
/// Error: `gc_init` has not been called yet.
pub const ERR_NOT_INITIALIZED: i32 = 1;
/// Error: allocation or step failed with out-of-memory.
pub const ERR_OUT_OF_MEMORY: i32 = 2;
/// Error: argument had the wrong Ragwort value type.
pub const ERR_TYPE: i32 = 3;
/// Error: index out of bounds.
pub const ERR_OUT_OF_BOUNDS: i32 = 4;
/// Error: attempted to mutate an immutable/frozen/sealed object or field.
pub const ERR_IMMUTABLE: i32 = 5;
/// Error: invalid numeric or structural argument (e.g. byte > 255, division by zero, bad UTF-8).
pub const ERR_INVALID_ARG: i32 = 6;
/// Error: key not found in table.
pub const ERR_NOT_FOUND: i32 = 7;
/// Error: the work allowance that [`set_work`] started is spent.
pub const ERR_OUT_OF_WORK: i32 = 8;

/// Status inside the runtime: the operation would draw on the reserve and changed nothing. Its export collects inside the
/// step and runs it again, so no export returns it.
pub(crate) const ERR_NEEDS_COLLECTION: i32 = 9;

/// The most value arguments that an export takes. `gc_make_struct_type` takes six.
const HELD_MAX: usize = 8;

/// Bytes assumed for an allocation of a small object.
pub(crate) const SMALL: usize = 64;

/// Impossible `Value` bit pattern (object tag `0b0001` with word index `0`, which page 0 never
/// allocates) returned by `u64`-returning ABI functions on error.
pub const ERROR_SENTINEL: u64 = 1;

/// Coroutine states for `WasmCoroutine`.
pub const CORO_NEW: u32 = 0;
pub const CORO_RUNNING: u32 = 1;
pub const CORO_SUSPENDED: u32 = 2;
pub const CORO_DEAD: u32 = 3;

/// Initial capacity of the GC-rooted shadow stack vector.
const INITIAL_SHADOW_CAP: usize = 64;

#[allow(clippy::enum_variant_names)]
mod objs {
    use ragwort_common_types::gc::objects;

    objects! {
    // Numbered after the VM's objects. The runtime uses the common ones for boxes, structs and conditions. The shared
    // intrinsics still make some bytecode objects, such as winders, so these numbers must not overlap theirs.
    pub(crate) kind WasmObj after ragwort_bytecode_core::objects::Vm;

    /// AOT-compiled Wasm closure: `func_idx` indexes the shared Wasm `funcref` table, `arity`
    /// carries encoded parameter arity, and `items` holds captured upvalues.
    pub(crate) struct WasmClosure {
        func_idx: u32,
        arity: u32,
    } items Value

    /// Heap-materialized activation frame for Direct+Resume (`call/cc`, coroutines, fuel pauses).
    pub(crate) struct WasmFrame {
        func_idx: u32,
        resume_pc: u32,
        parent: Value,
        marks: Value,
    } items Value

    /// `dynamic-wind` entry linking `before`/`after` thunks to the enclosing winder chain.
    pub(crate) struct WasmWinder {
        before: Value,
        after: Value,
        parent: Value,
    }

    /// Captured continuation (`call/cc`, `call/1cc`, `call/ec`).
    pub(crate) struct WasmContinuation {
        frame: Value,
        winders: Value,
        one_shot: bool,
        used: bool,
    }

    /// Coroutine whose frames live on its own segment. See [`crate::coroutines`].
    pub(crate) struct WasmCoroutine {
        proc: Value,
        /// The coroutine's segment, replaced when it grows.
        segment: Value,
        /// The coroutine that resumed it while it runs, `#f` for the main program or while it is away.
        resumer: Value,
        winders: Value,
        /// Slots of the segment in use while it is away.
        top: u32,
        /// Byte offset of its innermost frame while it is suspended.
        frame: u32,
        state: u32,
        /// The settle in which it was last entered. See [`crate::coroutines::Stacks`].
        seen: u64,
    }
    }
}
pub(crate) use objs::*;

/// The kinds of the runtime's object types, from [`Common::BASE`] up. The bytecode back end's own types in between are objects.
pub static KINDS: [Kind; (WasmObj::END - Common::BASE) as usize] = wasm_kinds();

const fn wasm_kinds<const N: usize>() -> [Kind; N] {
    let mut table = Kind::object_table::<N>();
    table = Kind::set_object::<WasmClosure, N>(table, Kind::Procedure);
    table = Kind::set_object::<WasmContinuation, N>(table, Kind::Procedure);
    table = Kind::set_object::<WasmCoroutine, N>(table, Kind::Coroutine);
    table
}

/// Returns the layout descriptor of the runtime: [`ragwort_common_intrinsics::descriptor`] with the runtime's [`KINDS`].
pub fn layout() -> Descriptor {
    ragwort_common_intrinsics::descriptor(&KINDS)
}

pub(crate) struct Runtime {
    pub(crate) arena: Arena,
    /// Number of user-visible root slots (`0..roots`); slot `roots` is reserved for the shadow stack.
    pub(crate) roots: usize,
    pub(crate) shadow_depth: usize,
    pub(crate) stacks: coroutines::Stacks,
    /// True between `gc_begin_step` and `gc_end_step`, while the arena holds the step open. Every call in it then skips
    /// the setup of a step.
    pub(crate) in_step: bool,
    /// Reusable byte buffer for zero-unsafe string/symbol literal loading from Wasm data segments.
    pub(crate) scratch: Vec<u8>,
}

impl Runtime {
    /// Holds the step open again after a collection that ran inside it.
    pub(crate) fn reopen_step(&self) {
        if self.in_step {
            self.arena.open_step();
        }
    }

    /// Stores `bits` on the shadow stack, growing it when full. It does not change the depth.
    fn push_shadow(&self, bits: u64) -> Result<(), i32> {
        let shadow_root = self.roots;
        let depth = self.shadow_depth;
        self.arena.mutate(|mc| {
            let root_val = mc.root(shadow_root);
            let Some(AnyVector::Mutable(vec)) = AnyVector::of(root_val) else {
                return Err(ERR_TYPE);
            };
            let items = vec.items(mc);
            if depth < items.len() {
                items.set(mc, depth, Value::from_bits(bits));
                return Ok(());
            }
            let new_cap = items.len().checked_mul(2).ok_or(ERR_OUT_OF_MEMORY)?;
            room(mc, new_cap * 8 + SMALL)?;
            // Growing copies every slot.
            mc.spend_work(depth as u64).map_err(code)?;
            let grown = Vectors::new(mc).make(new_cap, Value::NULL).map_err(|_| ERR_OUT_OF_MEMORY)?;
            let new_items = grown.items(mc);
            for i in 0..depth {
                new_items.set(mc, i, items.get(i));
            }
            new_items.set(mc, depth, Value::from_bits(bits));
            mc.set_root(shadow_root, grown.value(mc));
            Ok(())
        })
    }

    /// Pops `count` slots from the shadow stack, clearing them to `NULL` so dead values can be collected.
    pub(crate) fn pop_shadow(&mut self, count: usize) -> Result<(), i32> {
        if count > self.shadow_depth {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        self.arena.mutate(|mc| mc.spend_work(count as u64)).map_err(code::<OutOfWork>)?;
        self.clear_shadow(count);
        Ok(())
    }

    /// Pops the top `count` slots of the shadow stack without charging for it, as cleanup. The caller checked `count`.
    pub(crate) fn clear_shadow(&mut self, count: usize) {
        let new_depth = self.shadow_depth - count;
        let shadow_root = self.roots;
        let old_depth = self.shadow_depth;
        self.arena.mutate(|mc| {
            if let Some(AnyVector::Mutable(vec)) = AnyVector::of(mc.root(shadow_root)) {
                let items = vec.items(mc);
                for i in new_depth..old_depth {
                    items.set(mc, i, Value::NULL);
                }
            }
        });
        self.shadow_depth = new_depth;
    }

    /// Charges for decoding `len` bytes of the scratch buffer into a string.
    fn ready_scratch(&self, len: usize) -> Result<(), i32> {
        self.arena.mutate(|mc| {
            room(mc, len + SMALL)?;
            // Decoding reads every byte.
            mc.spend_work(len as u64).map_err(code)
        })
    }

    /// Collects inside the held step for an operation that [`room`] stopped, keeping the value arguments that the export
    /// recorded. The export then runs the operation again. Outside a held step nothing collects, and the operation goes
    /// ahead.
    pub(crate) fn collect_for_call(&mut self) -> Result<(), i32> {
        let settled = self.settle_stacks();
        let count = HELD_COUNT.get();
        let collected: Result<(), i32> = self.arena.mutate(|mc| {
            let mut kept = Vec::with_capacity(count);
            for index in 0..count {
                let bits = HELD.with(|held| held[index].get());
                kept.push(mc.keep(Value::from_bits(bits)).map_err(code)?);
            }
            mc.collect_in_held_step();
            Ok(())
        });
        let status = self.collected(settled, OK);
        collected?;
        if status < 0 {
            return Err(-status);
        }
        Ok(())
    }
}

thread_local! {
    /// `None` until [`collect_inside_steps`] turns collections on. Then the bytes allocated since the last collection,
    /// by the estimates passed to [`room`].
    static ASK: Cell<Option<usize>> = const { Cell::new(None) };
    static RUNTIME: RefCell<Option<Runtime>> = const { RefCell::new(None) };
    static LAST_ERROR: Cell<u32> = const { Cell::new(0) };
    /// The value arguments of the running export, which a collection inside it keeps. See [`hold_argument`].
    static HELD: [Cell<u64>; HELD_MAX] = const { [const { Cell::new(0) }; HELD_MAX] };
    /// How many entries of `HELD` the running export recorded.
    static HELD_COUNT: Cell<usize> = const { Cell::new(0) };
    /// Makes every call that reaches [`room`] collect first, so a test finds arguments that a call does not keep.
    #[cfg(test)]
    static STRESS: Cell<bool> = const { Cell::new(false) };
}

/// Starts an export call: it has recorded no value arguments yet. Every export shim calls it first.
#[inline]
pub(crate) fn start_call() {
    HELD_COUNT.set(0);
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
            TableError::Refused => ERR_INVALID_ARG,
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
    let Some(since) = ASK.get() else {
        return Ok(());
    };
    #[cfg(test)]
    if STRESS.get() && since > 0 {
        return Err(ERR_NEEDS_COLLECTION);
    }
    if mc.fits_before_reserve(bytes) || since < mc.limit() / 8 {
        ASK.set(Some(since.saturating_add(bytes)));
        return Ok(());
    }
    Err(ERR_NEEDS_COLLECTION)
}

/// Records `bytes` that an operation allocated without asking [`room`], so that a later call asks for a collection in
/// time.
pub(crate) fn note_allocated(bytes: usize) {
    if let Some(since) = ASK.get() {
        ASK.set(Some(since.saturating_add(bytes)));
    }
}

/// Records that a collection may have run, for [`room`].
pub(crate) fn note_collection() {
    if ASK.get().is_some() {
        ASK.set(Some(0));
    }
}

/// Turns collections inside a step on (`on != 0`) or off. With them on, a call that would allocate into the reserve
/// first runs a collection that moves nothing, keeping its own arguments. The caller promises that between calls every
/// value it still needs is in a root, in an object, or in a segment slot below `sp`. Calls that only read never
/// collect. `gc_init` and `gc_reset` turn them off.
pub fn collect_inside_steps(on: u32) -> i32 {
    // Nothing is known of what the last collection freed, so the first allocation into the reserve asks.
    let ask = if on != 0 {
        Some(usize::MAX)
    } else {
        None
    };
    ASK.set(ask);
    clear_error();
    OK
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
        let mut res = rt.arena.mutate(|mc| f(mc).map(Value::to_bits));
        if res == Err(ERR_NEEDS_COLLECTION) {
            res = rt.collect_for_call().and_then(|()| rt.arena.mutate(|mc| f(mc).map(Value::to_bits)));
        }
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

/// Like [`with_mutation_u64`] for an operation that returns a status.
pub(crate) fn with_mutation_i32(f: impl for<'gc> Fn(&Mutation<'gc>) -> Result<i32, i32>) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let mut res = rt.arena.mutate(&f);
        if res == Err(ERR_NEEDS_COLLECTION) {
            res = rt.collect_for_call().and_then(|()| rt.arena.mutate(&f));
        }
        report_i32(res)
    })
}

/// Records the error of `res`, if any, and returns its value or the negated error.
fn report_i32(res: Result<i32, i32>) -> i32 {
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

/// Initializes (or re-initializes) the Wasm GC arena with a `limit_bytes` budget and `roots`
/// root slots (plus one internal root slot for the shadow stack). Returns [`OK`] on success or a
/// negative error code on failure.
pub fn init(limit_bytes: u32, roots: u32) -> i32 {
    ASK.set(None);
    let user_roots = roots as usize;
    // The shadow stack, the main program's segment and the running coroutine follow the user's roots.
    let total_roots = match user_roots.checked_add(3) {
        Some(n) => n,
        None => {
            set_error(ERR_INVALID_ARG);
            return -ERR_INVALID_ARG;
        }
    };
    // The old arena goes first, so its memory is free for the new one under the module's memory maximum.
    RUNTIME.with(|cell| drop(cell.borrow_mut().take()));
    match Arena::try_new(limit_bytes as usize, total_roots) {
        Ok(arena) => {
            let made = arena.mutate(|mc| {
                let vec = Vectors::new(mc).make(INITIAL_SHADOW_CAP, Value::NULL)?;
                mc.set_root(user_roots, vec.value(mc));
                coroutines::Stacks::new(mc, user_roots + 1, user_roots + 2)
            });
            let Ok(stacks) = made else {
                set_error(ERR_OUT_OF_MEMORY);
                return -ERR_OUT_OF_MEMORY;
            };
            RUNTIME.with(|cell| {
                *cell.borrow_mut() = Some(Runtime {
                    arena,
                    roots: user_roots,
                    shadow_depth: 0,
                    stacks,
                    in_step: false,
                    scratch: Vec::new(),
                });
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

/// The bytes of this build's layout descriptor, made on first use. They stay at one address for the instance's life.
static DESCRIPTOR: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();

fn descriptor() -> &'static [u8] {
    DESCRIPTOR.get_or_init(|| layout().to_bytes())
}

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

/// Returns the byte address of the layout descriptor ([`ragwort_common_core::layout::Descriptor`]). Works before `gc_init`.
pub fn layout_descriptor() -> u32 {
    descriptor().as_ptr() as usize as u32
}

/// Returns the length in bytes of the layout descriptor.
pub fn layout_descriptor_len() -> u32 {
    descriptor().len() as u32
}

/// Returns the stamp of the layout descriptor. A compiled module compares it with the stamp of the descriptor it was
/// built from before it reads any object.
pub fn layout_stamp() -> u64 {
    ragwort_common_core::layout::Descriptor::hash(descriptor())
}

/// Returns the number of the kind of `bits` ([`ragwort_common_core::kind::Kind::of_in`]). Reads only the bits, so it works
/// before `gc_init` and leaves `gc_last_error` alone. Compiled code calls it when the descriptor lacks the kind map.
/// Object kinds come from [`KINDS`].
pub fn kind_of(bits: u64) -> i32 {
    i32::from(Kind::of_in(Value::from_bits(bits), &KINDS).number())
}

/// Drops the current GC arena, releasing its backing memory.
pub fn reset() {
    ASK.set(None);
    RUNTIME.with(|cell| {
        *cell.borrow_mut() = None;
    });
    clear_error();
}

/// Returns the last error code (`0` means no error).
pub fn last_error() -> u32 {
    LAST_ERROR.get()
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
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        let status = match rt.arena.begin_step() {
            Ok(()) => {
                rt.arena.open_step();
                rt.in_step = true;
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
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        rt.in_step = false;
        let status = match rt.arena.end_step() {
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
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        rt.arena.collect();
        rt.reopen_step();
        set_last_error(OK);
        rt.collected(synced, OK)
    })
}

/// Runs a minor collection.
pub fn collect_minor() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        rt.arena.collect_minor();
        rt.reopen_step();
        set_last_error(OK);
        rt.collected(synced, OK)
    })
}

/// Advances an incremental major collection by `work` units.
pub fn collect_slice(work: u32) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let synced = rt.settle_stacks();
        rt.arena.close_step();
        rt.arena.collect_slice(work as usize);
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
        rt.arena.close_step();
        rt.arena.trim();
        rt.reopen_step();
        set_last_error(OK);
        OK
    })
}

/// Reads root slot `index`. Returns [`ERROR_SENTINEL`] if uninitialized or out of bounds.
pub fn get_root(index: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let idx = index as usize;
        if idx >= rt.roots {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        }
        set_last_error(OK);
        rt.arena.mutate(|mc| mc.root(idx).to_bits())
    })
}

/// Writes `bits` into root slot `index`.
pub fn set_root(index: u32, bits: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let idx = index as usize;
        if idx >= rt.roots {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return -ERR_OUT_OF_BOUNDS;
        }
        rt.arena.mutate(|mc| mc.set_root(idx, Value::from_bits(bits)));
        set_last_error(OK);
        OK
    })
}

/// Pushes `bits` onto the GC-rooted shadow stack, returning its slot index (`>= 0`) or a negative
/// error code.
pub fn shadow_push(bits: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let depth = rt.shadow_depth;
        let mut res = rt.push_shadow(bits);
        if res == Err(ERR_NEEDS_COLLECTION) {
            res = rt.collect_for_call().and_then(|()| rt.push_shadow(bits));
        }
        match res {
            Ok(()) => {
                rt.shadow_depth = depth + 1;
                set_last_error(OK);
                depth as i32
            }
            Err(code) => {
                set_last_error(code);
                -code
            }
        }
    })
}

/// Pops `count` slots from the shadow stack, clearing them to `NULL` so dead values can be
/// collected.
pub fn shadow_pop(count: u32) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| match rt.pop_shadow(count as usize) {
        Ok(()) => {
            set_last_error(OK);
            OK
        }
        Err(status) => {
            set_last_error(status);
            -status
        }
    })
}

/// Reads shadow-stack slot `index` (returns the updated bit pattern after any moving GC).
pub fn shadow_get(index: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let idx = index as usize;
        if idx >= rt.shadow_depth {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return ERROR_SENTINEL;
        }
        let shadow_root = rt.roots;
        set_last_error(OK);
        rt.arena.mutate(|mc| {
            let Some(AnyVector::Mutable(vec)) = AnyVector::of(mc.root(shadow_root)) else {
                return ERROR_SENTINEL;
            };
            vec.items(mc).get(idx).to_bits()
        })
    })
}

/// Overwrites shadow-stack slot `index` with `bits`.
pub fn shadow_set(index: u32, bits: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let idx = index as usize;
        if idx >= rt.shadow_depth {
            set_last_error(ERR_OUT_OF_BOUNDS);
            return -ERR_OUT_OF_BOUNDS;
        }
        let shadow_root = rt.roots;
        rt.arena.mutate(|mc| {
            if let Some(AnyVector::Mutable(vec)) = AnyVector::of(mc.root(shadow_root)) {
                vec.items(mc).set(mc, idx, Value::from_bits(bits));
            }
        });
        set_last_error(OK);
        OK
    })
}

/// Returns the current number of active slots on the shadow stack.
pub fn shadow_depth() -> u32 {
    with_arena_mut(0, |rt| rt.shadow_depth as u32)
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
            Ok::<String, i32>(bytes)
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
            Ok::<String, i32>(string::to_string(&strings, name))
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
