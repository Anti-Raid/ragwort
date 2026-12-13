//! Standalone WebAssembly GC/runtime module (`ragwort_wasm_gc.wasm`) exposing Ragwort's
//! collector, core data structures, structs/subtypes, Direct+Resume control objects, and host
//! external handles to AOT-compiled Wasm modules over a flat `extern "C"` ABI.
//!
//! All `Value` arguments and return values cross the ABI as raw `u64` bit patterns
//! (`Value::to_bits` / `Value::from_bits`). Fallible `u64`-returning functions return
//! [`ERROR_SENTINEL`] (`1`, an impossible `Value` bit pattern because object index `0` never
//! exists) and record a status code readable via [`last_error`].

mod abi;
pub mod collections;
pub mod control;
pub mod nums;

use std::cell::RefCell;

use ragwort_types::Error;
use ragwort_types::gc::{Arena, Mutation, OutOfMemory, OutOfWork, Value};
use ragwort_types::table::TableError;
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbols;
use ragwort_types::vector::{AnyVector, Vectors};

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
    use ragwort_types::gc::objects;

    objects! {
    pub(crate) kind WasmObj;

    /// Single-slot mutable box for assigned/captured variables.
    pub(crate) struct WasmBox {
        val: Value,
    }

    /// AOT-compiled Wasm closure: `func_idx` indexes the shared Wasm `funcref` table, `arity`
    /// carries encoded parameter arity, and `items` holds captured upvalues.
    pub(crate) struct WasmClosure {
        func_idx: u32,
        arity: u32,
    } items Value

    /// Struct type descriptor supporting single inheritance, sealed types, per-field mutability
    /// (up to 64 fields in `mutable_mask`), and an optional metadata table.
    pub(crate) struct WasmStructType {
        name: Value,
        parent: Value,
        meta: Value,
        field_count: u32,
        total_fields: u32,
        sealed: bool,
        mutable_mask: u64,
    }

    /// Struct instance with its [`WasmStructType`] and `total_fields` GC-traced field slots.
    pub(crate) struct WasmStruct {
        ty: Value,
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

    /// Stackful coroutine backed by Direct+Resume heap frames.
    pub(crate) struct WasmCoroutine {
        proc: Value,
        frame: Value,
        winders: Value,
        state: u32,
    }

    /// Structured Ragwort error object (`kind`, `message`, `irritants`, `traceback`).
    pub(crate) struct WasmError {
        kind: Value,
        message: Value,
        irritants: Value,
        traceback: Value,
    }

    /// Opaque host-owned external value handle (`kind_id` + host `handle`).
    pub(crate) struct WasmExternal {
        kind_id: u32,
        handle: u64,
    }
    }
}
pub(crate) use objs::*;

pub(crate) struct Runtime {
    pub(crate) arena: Arena,
    /// Number of user-visible root slots (`0..roots`); slot `roots` is reserved for the shadow stack.
    pub(crate) roots: usize,
    pub(crate) shadow_depth: usize,
    /// Reusable byte buffer for zero-unsafe string/symbol literal loading from Wasm data segments.
    pub(crate) scratch: Vec<u8>,
    pub(crate) last_error: u32,
}

thread_local! {
    static RUNTIME: RefCell<Option<Runtime>> = const { RefCell::new(None) };
    static LAST_ERROR: RefCell<u32> = const { RefCell::new(0) };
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

impl ErrorCode for TableError {
    fn code(self) -> i32 {
        match self {
            TableError::Immutable => ERR_IMMUTABLE,
            TableError::Refused => ERR_INVALID_ARG,
            TableError::Arena(error) => error.code(),
        }
    }
}

/// Returns the status code of `error`.
pub(crate) fn code<E: ErrorCode>(error: E) -> i32 {
    error.code()
}

pub(crate) fn set_last_error(code: i32) {
    LAST_ERROR.with(|slot| *slot.borrow_mut() = code as u32);
}

pub(crate) fn set_error(code: i32) {
    set_last_error(code);
    RUNTIME.with(|rt| {
        if let Some(rt) = rt.borrow_mut().as_mut() {
            rt.last_error = code as u32;
        }
    });
}

pub(crate) fn clear_error() {
    set_error(OK);
}

pub(crate) fn with_arena_mut<R>(on_uninit: R, f: impl FnOnce(&mut Runtime) -> R) -> R {
    RUNTIME.with(|cell| {
        let mut guard = cell.borrow_mut();
        match guard.as_mut() {
            Some(rt) => f(rt),
            None => {
                LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_NOT_INITIALIZED as u32);
                on_uninit
            }
        }
    })
}

pub(crate) fn with_mutation_u64(f: impl for<'gc> FnOnce(&Mutation<'gc>) -> Result<Value<'gc>, i32>) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let res = rt.arena.mutate(|mc| f(mc).map(Value::to_bits));
        match res {
            Ok(bits) => {
                rt.last_error = 0;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
                bits
            }
            Err(code) => {
                rt.last_error = code as u32;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = code as u32);
                ERROR_SENTINEL
            }
        }
    })
}

pub(crate) fn with_mutation_i32(f: impl for<'gc> FnOnce(&Mutation<'gc>) -> Result<i32, i32>) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let res = rt.arena.mutate(f);
        match res {
            Ok(val) => {
                rt.last_error = 0;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
                val
            }
            Err(code) => {
                rt.last_error = code as u32;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = code as u32);
                -code
            }
        }
    })
}

/// Initializes (or re-initializes) the Wasm GC arena with a `limit_bytes` budget and `roots`
/// root slots (plus one internal root slot for the shadow stack). Returns [`OK`] on success or a
/// negative error code on failure.
pub fn init(limit_bytes: u32, roots: u32) -> i32 {
    let user_roots = roots as usize;
    let total_roots = match user_roots.checked_add(1) {
        Some(n) => n,
        None => {
            set_error(ERR_INVALID_ARG);
            return -ERR_INVALID_ARG;
        }
    };
    match Arena::try_new(limit_bytes as usize, total_roots) {
        Ok(arena) => {
            let ok = arena.mutate(|mc| {
                let vec = Vectors::new(mc).make(INITIAL_SHADOW_CAP, Value::NULL)?;
                mc.set_root(user_roots, vec.value(mc));
                Ok::<(), ragwort_types::gc::OutOfMemory>(())
            });
            if ok.is_err() {
                set_error(ERR_OUT_OF_MEMORY);
                return -ERR_OUT_OF_MEMORY;
            }
            RUNTIME.with(|cell| {
                *cell.borrow_mut() = Some(Runtime {
                    arena,
                    roots: user_roots,
                    shadow_depth: 0,
                    scratch: Vec::new(),
                    last_error: 0,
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

/// Drops the current GC arena, releasing its backing memory.
pub fn reset() {
    RUNTIME.with(|cell| {
        *cell.borrow_mut() = None;
    });
    clear_error();
}

/// Returns the last error code (`0` means no error).
pub fn last_error() -> u32 {
    LAST_ERROR.with(|slot| *slot.borrow())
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
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| match rt.arena.begin_step() {
        Ok(()) => {
            rt.last_error = 0;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
            OK
        }
        Err(_) => {
            rt.last_error = ERR_OUT_OF_MEMORY as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_OUT_OF_MEMORY as u32);
            -ERR_OUT_OF_MEMORY
        }
    })
}

/// Ends a GC step (mirroring `Arena::end_step`).
pub fn end_step() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| match rt.arena.end_step() {
        Ok(()) => {
            rt.last_error = 0;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
            OK
        }
        Err(_) => {
            rt.last_error = ERR_OUT_OF_MEMORY as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_OUT_OF_MEMORY as u32);
            -ERR_OUT_OF_MEMORY
        }
    })
}

/// Runs a full major collection.
pub fn collect() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        rt.arena.collect();
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
        OK
    })
}

/// Runs a minor collection.
pub fn collect_minor() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        rt.arena.collect_minor();
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
        OK
    })
}

/// Advances an incremental major collection by `work` units.
pub fn collect_slice(work: u32) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        rt.arena.collect_slice(work as usize);
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
        OK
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

/// Returns the units of work left of the allowance (`0` if uninitialized).
pub fn work_left() -> u64 {
    with_arena_mut(0, |rt| rt.arena.mutate(|mc| mc.work_left()))
}

/// Trims unused pages after a minor collection.
pub fn trim() -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        rt.arena.trim();
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
        OK
    })
}

/// Reads root slot `index`. Returns [`ERROR_SENTINEL`] if uninitialized or out of bounds.
pub fn get_root(index: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let idx = index as usize;
        if idx >= rt.roots {
            rt.last_error = ERR_OUT_OF_BOUNDS as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_OUT_OF_BOUNDS as u32);
            return ERROR_SENTINEL;
        }
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
        rt.arena.mutate(|mc| mc.root(idx).to_bits())
    })
}

/// Writes `bits` into root slot `index`.
pub fn set_root(index: u32, bits: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let idx = index as usize;
        if idx >= rt.roots {
            rt.last_error = ERR_OUT_OF_BOUNDS as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_OUT_OF_BOUNDS as u32);
            return -ERR_OUT_OF_BOUNDS;
        }
        rt.arena.mutate(|mc| mc.set_root(idx, Value::from_bits(bits)));
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
        OK
    })
}

/// Pushes `bits` onto the GC-rooted shadow stack, returning its slot index (`>= 0`) or a negative
/// error code.
pub fn shadow_push(bits: u64) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let shadow_root = rt.roots;
        let depth = rt.shadow_depth;
        let res = rt.arena.mutate(|mc| {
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
            let grown = Vectors::new(mc).make(new_cap, Value::NULL).map_err(|_| ERR_OUT_OF_MEMORY)?;
            let new_items = grown.items(mc);
            for i in 0..depth {
                new_items.set(mc, i, items.get(i));
            }
            new_items.set(mc, depth, Value::from_bits(bits));
            mc.set_root(shadow_root, grown.value(mc));
            Ok(())
        });
        match res {
            Ok(()) => {
                rt.shadow_depth = depth + 1;
                rt.last_error = 0;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
                depth as i32
            }
            Err(code) => {
                rt.last_error = code as u32;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = code as u32);
                -code
            }
        }
    })
}

/// Pops `count` slots from the shadow stack, clearing them to `NULL` so dead values can be
/// collected.
pub fn shadow_pop(count: u32) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let count = count as usize;
        if count > rt.shadow_depth {
            rt.last_error = ERR_OUT_OF_BOUNDS as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_OUT_OF_BOUNDS as u32);
            return -ERR_OUT_OF_BOUNDS;
        }
        let new_depth = rt.shadow_depth - count;
        let shadow_root = rt.roots;
        let old_depth = rt.shadow_depth;
        rt.arena.mutate(|mc| {
            if let Some(AnyVector::Mutable(vec)) = AnyVector::of(mc.root(shadow_root)) {
                let items = vec.items(mc);
                for i in new_depth..old_depth {
                    items.set(mc, i, Value::NULL);
                }
            }
        });
        rt.shadow_depth = new_depth;
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
        OK
    })
}

/// Reads shadow-stack slot `index` (returns the updated bit pattern after any moving GC).
pub fn shadow_get(index: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let idx = index as usize;
        if idx >= rt.shadow_depth {
            rt.last_error = ERR_OUT_OF_BOUNDS as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_OUT_OF_BOUNDS as u32);
            return ERROR_SENTINEL;
        }
        let shadow_root = rt.roots;
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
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
            rt.last_error = ERR_OUT_OF_BOUNDS as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_OUT_OF_BOUNDS as u32);
            return -ERR_OUT_OF_BOUNDS;
        }
        let shadow_root = rt.roots;
        rt.arena.mutate(|mc| {
            if let Some(AnyVector::Mutable(vec)) = AnyVector::of(mc.root(shadow_root)) {
                vec.items(mc).set(mc, idx, Value::from_bits(bits));
            }
        });
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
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
        rt.last_error = 0;
        LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
        rt.scratch.as_ptr() as usize as u32
    })
}

/// Decodes the first `len` bytes of the scratch buffer as UTF-8 into a Ragwort string.
pub fn string_from_scratch(len: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let len = len as usize;
        if len > rt.scratch.len() {
            rt.last_error = ERR_OUT_OF_BOUNDS as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_OUT_OF_BOUNDS as u32);
            return ERROR_SENTINEL;
        }
        let Ok(text) = std::str::from_utf8(&rt.scratch[..len]) else {
            rt.last_error = ERR_INVALID_ARG as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_INVALID_ARG as u32);
            return ERROR_SENTINEL;
        };
        let res = rt.arena.mutate(|mc| string::from_str(&Strings::new(mc), text).map(|s| s.value().to_bits()));
        match res {
            Ok(bits) => {
                rt.last_error = 0;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
                bits
            }
            Err(error) => {
                let status = code(error);
                rt.last_error = status as u32;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = status as u32);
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
            rt.last_error = ERR_OUT_OF_BOUNDS as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_OUT_OF_BOUNDS as u32);
            return ERROR_SENTINEL;
        }
        let Ok(text) = std::str::from_utf8(&rt.scratch[..len]) else {
            rt.last_error = ERR_INVALID_ARG as u32;
            LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_INVALID_ARG as u32);
            return ERROR_SENTINEL;
        };
        let res = rt.arena.mutate(|mc| {
            let symbols = Symbols::of_arena(mc).map_err(code)?;
            let sym = symbols.intern_str(&Strings::new(mc), text).map_err(code)?;
            Ok::<u64, i32>(sym.value(mc).to_bits())
        });
        match res {
            Ok(bits) => {
                rt.last_error = 0;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
                bits
            }
            Err(code) => {
                rt.last_error = code as u32;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = code as u32);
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
