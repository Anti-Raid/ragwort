//! Standalone WebAssembly GC/runtime module (`ragwort_wasm_gc.wasm`) exposing Ragwort's
//! collector and core object operations to AOT-compiled Wasm modules over a flat `extern "C"` ABI.
//!
//! All `Value` arguments and return values cross the ABI as raw `u64` bit patterns
//! (`Value::to_bits` / `Value::from_bits`). Fallible `u64`-returning functions return
//! [`ERROR_SENTINEL`] (`1`, an impossible `Value` bit pattern because object index `0` never
//! exists) and record a status code readable via [`last_error`].

mod abi;

use std::cell::RefCell;

use ragwort_types::bytevector::{AnyBytevector, Bytevectors};
use ragwort_types::gc::{Arena, Mutation, Value};
use ragwort_types::pair::{Pair, Pairs};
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
/// Error: attempted to mutate an immutable vector or bytevector.
pub const ERR_IMMUTABLE: i32 = 5;
/// Error: invalid numeric or structural argument (e.g. byte > 255).
pub const ERR_INVALID_ARG: i32 = 6;

/// Impossible `Value` bit pattern (object tag `0b0001` with word index `0`, which page 0 never
/// allocates) returned by `u64`-returning ABI functions on error.
pub const ERROR_SENTINEL: u64 = 1;

struct Runtime {
    arena: Arena,
    roots: usize,
    last_error: u32,
}

thread_local! {
    static RUNTIME: RefCell<Option<Runtime>> = const { RefCell::new(None) };
    static LAST_ERROR: RefCell<u32> = const { RefCell::new(0) };
}

fn set_error(code: i32) {
    LAST_ERROR.with(|slot| *slot.borrow_mut() = code as u32);
    RUNTIME.with(|rt| {
        if let Some(rt) = rt.borrow_mut().as_mut() {
            rt.last_error = code as u32;
        }
    });
}

fn clear_error() {
    set_error(OK);
}

fn with_arena_mut<R>(on_uninit: R, f: impl FnOnce(&mut Runtime) -> R) -> R {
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

fn with_mutation_u64(f: impl for<'gc> FnOnce(&Mutation<'gc>) -> Result<Value<'gc>, i32>) -> u64 {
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

fn with_mutation_i32(f: impl for<'gc> FnOnce(&Mutation<'gc>) -> Result<i32, i32>) -> i32 {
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
/// root slots. Returns [`OK`] on success or a negative error code on failure.
pub fn init(limit_bytes: u32, roots: u32) -> i32 {
    match Arena::try_new(limit_bytes as usize, roots as usize) {
        Ok(arena) => {
            RUNTIME.with(|cell| {
                *cell.borrow_mut() = Some(Runtime { arena, roots: roots as usize, last_error: 0 });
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

/// Allocates an immutable pair `(head . tail)`.
pub fn cons(head: u64, tail: u64) -> u64 {
    with_mutation_u64(|mc| {
        let pair = Pairs::new(mc)
            .cons(Value::from_bits(head), Value::from_bits(tail))
            .map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(pair.value(mc))
    })
}

/// Returns the `car` (head) of a pair.
pub fn car(pair: u64) -> u64 {
    with_mutation_u64(|mc| {
        let pair = Pair::of(Value::from_bits(pair)).ok_or(ERR_TYPE)?;
        Ok(pair.head(mc))
    })
}

/// Returns the `cdr` (tail) of a pair.
pub fn cdr(pair: u64) -> u64 {
    with_mutation_u64(|mc| {
        let pair = Pair::of(Value::from_bits(pair)).ok_or(ERR_TYPE)?;
        Ok(pair.tail(mc))
    })
}

/// Allocates a mutable vector of `len` elements initialized to `fill`.
pub fn make_vector(len: u32, fill: u64) -> u64 {
    with_mutation_u64(|mc| {
        let vec = Vectors::new(mc)
            .make(len as usize, Value::from_bits(fill))
            .map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(vec.value(mc))
    })
}

/// Returns the length of a vector, or a negative error code.
pub fn vector_len(vec: u64) -> i32 {
    with_mutation_i32(|mc| {
        let vec = AnyVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        i32::try_from(vec.len(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Reads element `index` of a vector.
pub fn vector_ref(vec: u64, index: u32) -> u64 {
    with_mutation_u64(|mc| {
        let vec = AnyVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        vec.get(mc, index as usize).ok_or(ERR_OUT_OF_BOUNDS)
    })
}

/// Writes `val` to element `index` of a mutable vector.
pub fn vector_set(vec: u64, index: u32, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let any = AnyVector::of(Value::from_bits(vec)).ok_or(ERR_TYPE)?;
        let AnyVector::Mutable(mutable) = any else {
            return Err(ERR_IMMUTABLE);
        };
        let items = mutable.items(mc);
        if index as usize >= items.len() {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        items.set(mc, index as usize, Value::from_bits(val));
        Ok(OK)
    })
}

/// Allocates a mutable bytevector of `len` bytes initialized to `fill` (`0..=255`).
pub fn make_bytevector(len: u32, fill: u32) -> u64 {
    with_mutation_u64(|mc| {
        let byte = u8::try_from(fill).map_err(|_| ERR_INVALID_ARG)?;
        let bv = Bytevectors::new(mc).make(len as usize, byte).map_err(|_| ERR_OUT_OF_MEMORY)?;
        Ok(bv.value(mc))
    })
}

/// Returns the length of a bytevector, or a negative error code.
pub fn bytevector_len(bv: u64) -> i32 {
    with_mutation_i32(|mc| {
        let bv = AnyBytevector::of(Value::from_bits(bv)).ok_or(ERR_TYPE)?;
        i32::try_from(bv.len(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Reads byte `index` of a bytevector (`0..=255`), or returns a negative error code.
pub fn bytevector_ref(bv: u64, index: u32) -> i32 {
    with_mutation_i32(|mc| {
        let bv = AnyBytevector::of(Value::from_bits(bv)).ok_or(ERR_TYPE)?;
        let byte = bv.get(mc, index as usize).ok_or(ERR_OUT_OF_BOUNDS)?;
        Ok(i32::from(byte))
    })
}

/// Writes `byte` (`0..=255`) to index `index` of a mutable bytevector.
pub fn bytevector_set(bv: u64, index: u32, byte: u32) -> i32 {
    with_mutation_i32(|mc| {
        let byte = u8::try_from(byte).map_err(|_| ERR_INVALID_ARG)?;
        let val = Value::from_bits(bv);
        let _any = AnyBytevector::of(val).ok_or(ERR_TYPE)?;
        let mutable = Bytevectors::new(mc).mutable(val).ok_or(ERR_IMMUTABLE)?;
        if !mutable.set(mc, index as usize, byte) {
            return Err(ERR_OUT_OF_BOUNDS);
        }
        Ok(OK)
    })
}

/// Encodes `val` as a Ragwort flonum (inline when possible, boxed in the arena otherwise).
pub fn flonum(val: f64) -> u64 {
    with_mutation_u64(|mc| Value::flonum(mc, val).map_err(|_| ERR_OUT_OF_MEMORY))
}

/// Decodes a Ragwort flonum into `f64` (returns `NaN` and sets `ERR_TYPE` if not a flonum).
pub fn as_flonum(val: u64) -> f64 {
    with_arena_mut(f64::NAN, |rt| {
        let decoded = rt.arena.mutate(|mc| Value::from_bits(val).as_flonum(mc));
        match decoded {
            Some(num) => {
                rt.last_error = 0;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = 0);
                num
            }
            None => {
                rt.last_error = ERR_TYPE as u32;
                LAST_ERROR.with(|slot| *slot.borrow_mut() = ERR_TYPE as u32);
                f64::NAN
            }
        }
    })
}

#[cfg(test)]
#[path = "tests/gc.rs"]
mod tests;
