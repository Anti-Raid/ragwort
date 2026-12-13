//! Low-level `unsafe` bridge between a Ragwort `&[Cell<u64>]` arena slice and Wasmtime's
//! [`LinearMemory`] + host-callback trampoline.
//!
//! Every `unsafe` invariant in `ragwort-wasm-memory` lives in this module; the rest of the crate
//! is `#![deny(unsafe_code)]`.

#![allow(unsafe_code, clippy::disallowed_methods, clippy::disallowed_types)]

use std::cell::Cell;
use std::marker::PhantomData;
use std::rc::Rc;

use wasmtime::{Caller, LinearMemory, Linker, MemoryCreator, MemoryKind, MemoryRequest, Result as WasmResult, WasmRet, WasmTy};

use crate::{Host, HostCall, StoreData};

/// Standard WebAssembly linear memory page size (64 KiB).
pub(crate) const WASM_PAGE_BYTES: usize = 65_536;

/// Maximum wasm32 linear memory size in bytes (4 GiB).
pub(crate) const MAX_WASM32_BYTES: usize = 1usize << 32;

/// A raw pointer and byte length to a borrowed `&[Cell<u64>]` arena backing.
///
/// Only constructed by [`arm_memory`] while an [`ArenaStore`](crate::ArenaStore) is being
/// created, and only consumed once by [`ArenaMemoryCreator::new_memory`].
#[derive(Clone, Copy)]
struct RawArena {
    ptr: *mut u8,
    byte_len: usize,
    reserved_bytes: usize,
    guard_bytes: usize,
}

thread_local! {
    /// Per-thread handoff slot used to pass a borrowed `&[Cell<u64>]` slice synchronously from
    /// [`ArenaStore::new`](crate::ArenaStore::new) into [`ArenaMemoryCreator::new_memory`].
    ///
    /// Only populated for the single synchronous `Memory::new` call, so any number of
    /// [`ArenaStore`](crate::ArenaStore)s can coexist on the same thread, and multiple threads
    /// sharing one [`ArenaEngine`](crate::ArenaEngine) never contend or race.
    static PENDING_MEMORY: Cell<Option<RawArena>> = const { Cell::new(None) };
}

/// Arms the current thread's handoff slot with `words` (truncated to `byte_len`, which must be
/// `<= words.len() * 8` and a multiple of [`WASM_PAGE_BYTES`]) and its virtual reservation/guard
/// sizes (`0, 0` for unguarded slices), returning a guard that restores the previous slot value on
/// drop even if `Memory::new` fails or panics.
pub(crate) fn arm_memory<'a>(words: &'a [Cell<u64>], byte_len: usize, reserved_bytes: usize, guard_bytes: usize) -> ArmedMemory<'a> {
    debug_assert!(byte_len <= words.len().saturating_mul(8));
    debug_assert!(byte_len.is_multiple_of(WASM_PAGE_BYTES));
    // `words.as_ptr()` carries provenance over the entire `&[Cell<u64>]` slice (not just
    // element 0). Casting `*const Cell<u64>` to `*mut u8` is sound because `Cell<u64>` is
    // `#[repr(transparent)]` over `UnsafeCell<u64>`, permitting interior mutation when accessed
    // single-threaded.
    let ptr = words.as_ptr().cast::<u8>().cast_mut();
    let prev = PENDING_MEMORY.with(|slot| slot.replace(Some(RawArena { ptr, byte_len, reserved_bytes, guard_bytes })));
    ArmedMemory { prev, _words: PhantomData }
}

/// RAII guard that restores the thread-local handoff slot on drop.
pub(crate) struct ArmedMemory<'a> {
    prev: Option<RawArena>,
    _words: PhantomData<&'a [Cell<u64>]>,
}

impl Drop for ArmedMemory<'_> {
    fn drop(&mut self) {
        PENDING_MEMORY.with(|slot| slot.set(self.prev));
    }
}

/// Custom Wasmtime [`MemoryCreator`] that hands Wasmtime Ragwort's pre-reserved `&[Cell<u64>]`
/// arena memory instead of allocating a separate linear memory.
pub(crate) struct ArenaMemoryCreator;

// SAFETY: `ArenaLinearMemory` is only instantiated inside an `!Send + !Sync` `ArenaStore` that
// borrows `&'a [Cell<u64>]` and drops its `Store` before `'a` ends. Wasmtime only accesses the
// memory while executing on that store's thread, and shared/threaded memories are rejected.
unsafe impl MemoryCreator for ArenaMemoryCreator {
    fn new_memory(&self, request: &MemoryRequest<'_>) -> WasmResult<Box<dyn LinearMemory>> {
        let Some(raw) = PENDING_MEMORY.with(Cell::take) else {
            wasmtime::bail!("ragwort-wasm-memory: attempted to create a Wasm memory outside `ArenaStore::new`");
        };
        if request.kind() != MemoryKind::LinearMemory {
            wasmtime::bail!("ragwort-wasm-memory: only standard linear memories are supported");
        }
        let ty = request.ty();
        if ty.is_64() {
            wasmtime::bail!("ragwort-wasm-memory: memory64 is not supported");
        }
        if ty.is_shared() {
            wasmtime::bail!("ragwort-wasm-memory: shared/threaded memory is not supported");
        }
        if request.reserved_size_in_bytes() > raw.reserved_bytes || request.guard_size_in_bytes() > raw.guard_bytes {
            wasmtime::bail!(
                "ragwort-wasm-memory: engine requires {} B reservation + {} B guard, but backing only provides {} B + {} B",
                request.reserved_size_in_bytes(),
                request.guard_size_in_bytes(),
                raw.reserved_bytes,
                raw.guard_bytes,
            );
        }
        let minimum = request.minimum();
        if minimum > raw.byte_len {
            wasmtime::bail!("ragwort-wasm-memory: requested minimum ({minimum} B) exceeds arena size ({} B)", raw.byte_len);
        }
        if let Some(max) = request.maximum()
            && max < minimum
        {
            wasmtime::bail!("ragwort-wasm-memory: invalid memory maximum ({max} < {minimum})");
        }
        Ok(Box::new(ArenaLinearMemory { raw, exposed_len: minimum }))
    }
}

/// Fixed-backing [`LinearMemory`] pointing directly at Ragwort's `&[Cell<u64>]` arena.
struct ArenaLinearMemory {
    raw: RawArena,
    /// Current logical Wasm byte length (`<= raw.byte_len`, multiple of [`WASM_PAGE_BYTES`]).
    exposed_len: usize,
}

// SAFETY: `ArenaLinearMemory` lives inside a `wasmtime::Store` owned by an `!Send + !Sync`
// `ArenaStore<'a, H>`, which drops the `Store` before `'a` ends. No `&u64` or `&mut u64` references
// to the underlying `Cell<u64>` slice are held while Wasm executes, and shared memory is rejected.
unsafe impl Send for ArenaLinearMemory {}
// SAFETY: Same as `Send` above; Wasmtime does not share an unshared `LinearMemory` across threads.
unsafe impl Sync for ArenaLinearMemory {}

// SAFETY: `as_ptr` returns a valid pointer to `raw.byte_len` bytes of interior-mutable
// `Cell<u64>` memory that outlives the `Store`, `byte_size` never exceeds `byte_capacity`, and
// `grow_to` never relocates the base pointer.
unsafe impl LinearMemory for ArenaLinearMemory {
    fn byte_size(&self) -> usize {
        self.exposed_len
    }

    fn byte_capacity(&self) -> usize {
        self.raw.byte_len
    }

    fn grow_to(&mut self, new_size: usize) -> WasmResult<()> {
        if new_size > self.raw.byte_len {
            wasmtime::bail!("ragwort-wasm-memory: cannot grow past arena size ({} B)", self.raw.byte_len);
        }
        self.exposed_len = new_size;
        Ok(())
    }

    fn as_ptr(&self) -> *mut u8 {
        self.raw.ptr
    }
}

/// Type-erased, single-threaded slot shared between [`ArenaStore`](crate::ArenaStore) and
/// `wasmtime::Store<StoreData<H>>` to carry a non-`'static` `&mut H::Context<'gc>` across the
/// Wasm → Rust host-callback boundary.
///
/// Safety relies on three invariants enforced by this module:
/// 1. `StoreData<H>`, `ArenaStore<'a, H>`, and `ArenaLinker<H>` statically tie the store to `H`,
///    guaranteeing the pointee type is `H::Context<'gc>` for the same `H`.
/// 2. [`HostSlot::install`] uses an RAII [`HostGuard`] that restores the previous pointer before
///    the borrow of `H::Context<'gc>` ends (even on panic).
/// 3. [`HostSlot::with_borrowed`] temporarily swaps the pointer to null while invoking the Rust
///    callback and restores it on drop, preventing aliased `&mut H::Context<'gc>` references.
pub(crate) struct HostSlot {
    ptr: Cell<*mut ()>,
}

impl HostSlot {
    pub(crate) fn empty() -> Rc<Self> {
        Rc::new(Self { ptr: Cell::new(std::ptr::null_mut()) })
    }

    /// Installs `context` into `self` for the lifetime of the returned [`HostGuard`].
    ///
    /// Panics if another host context is already installed (which should be impossible through the
    /// safe API, since [`HostSlot::with_borrowed`] clears the slot while running a callback).
    pub(crate) fn install<'h, C>(&'h self, context: &'h mut C) -> HostGuard<'h> {
        let prev = self.ptr.replace(std::ptr::from_mut(context).cast::<()>());
        assert!(prev.is_null(), "ragwort-wasm-memory: host context already installed");
        HostGuard { slot: self, prev }
    }

    /// Temporarily takes exclusive access to the installed `&mut C` and passes it to `f`, along
    /// with a `&HostSlot` so `f` can re-install `context` if it needs to call back into Wasm.
    ///
    /// # Safety
    ///
    /// The caller must guarantee that whatever non-null pointer is installed in `self` points to a
    /// live `C`.
    unsafe fn with_borrowed<C, R>(&self, f: impl FnOnce(&mut C, &Self) -> R) -> Option<R> {
        let raw = self.ptr.replace(std::ptr::null_mut());
        if raw.is_null() {
            return None;
        }
        struct Restore<'a> {
            slot: &'a HostSlot,
            raw: *mut (),
        }
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                self.slot.ptr.set(self.raw);
            }
        }
        let _restore = Restore { slot: self, raw };
        // SAFETY: `raw` was installed from a valid `&mut C` by `HostSlot::install`, and we just
        // swapped `self.ptr` to null so no other `&mut C` can be derived while `f` runs.
        let context = unsafe { &mut *raw.cast::<C>() };
        Some(f(context, self))
    }
}

/// Helper invoked by each [`IntoHostFunc`] impl to borrow `&mut H::Context<'_>` from `caller` and
/// run `f`.
fn invoke_host<H, R>(
    mut caller: Caller<'_, StoreData<H>>,
    module: &str,
    name: &str,
    f: impl for<'c, 's, 'gc> FnOnce(HostCall<'c, 's, H>, &mut H::Context<'gc>) -> WasmResult<R>,
) -> WasmResult<R>
where
    H: Host,
{
    let host = Rc::clone(&caller.data().host);
    // SAFETY: `StoreData<H>` is `!Send + !Sync` and statically tied to `H`, so `StoreData::host`
    // only ever holds a pointer to `&mut H::Context<'_>` installed on this thread by
    // `ArenaStore<'_, H>` or `HostCall<'_, '_, H>`.
    let result = unsafe {
        host.with_borrowed::<H::Context<'_>, WasmResult<R>>(|ctx, slot| f(HostCall::new(slot, &mut caller), ctx))
    };
    match result {
        Some(res) => res,
        None => wasmtime::bail!("ragwort-wasm-memory: host function `{module}.{name}` called outside `ArenaStore::enter`"),
    }
}

/// Unconstructible token preventing external crates from calling [`SealedHostFunc::register`]
/// even through a generic `F: IntoHostFunc<...>` bound.
pub struct RegisterToken(());

pub(crate) const REGISTER_TOKEN: RegisterToken = RegisterToken(());

/// Private supertrait sealing [`IntoHostFunc`] and preventing external calls to `register`.
pub trait SealedHostFunc<H: Host, Params, Results> {
    fn register(self, _token: RegisterToken, linker: &mut Linker<StoreData<H>>, module: &str, name: &str) -> WasmResult<()>;
}

/// Sealed trait implemented for Rust closures that can be registered as Wasm → Rust host
/// trampolines via [`ArenaLinker::func_wrap`](crate::ArenaLinker::func_wrap).
pub trait IntoHostFunc<H: Host, Params, Results>: SealedHostFunc<H, Params, Results> + Send + Sync + 'static {}

macro_rules! impl_into_host_func {
    ($($param:ident : $ty:ident),*) => {
        impl<H, $($ty,)* Results, F> SealedHostFunc<H, ($($ty,)*), Results> for F
        where
            H: Host,
            $($ty: WasmTy + 'static,)*
            WasmResult<Results>: WasmRet + 'static,
            F: for<'c, 's, 'gc> Fn(HostCall<'c, 's, H>, &mut H::Context<'gc>, $($ty,)*) -> WasmResult<Results> + Send + Sync + 'static,
        {
            fn register(self, _token: RegisterToken, linker: &mut Linker<StoreData<H>>, module: &str, name: &str) -> WasmResult<()> {
                let mod_name = module.to_owned();
                let fn_name = name.to_owned();
                linker.func_wrap(module, name, move |caller: Caller<'_, StoreData<H>>, $($param: $ty,)*| -> WasmResult<Results> {
                    invoke_host::<H, Results>(caller, &mod_name, &fn_name, |call, ctx| (self)(call, ctx, $($param,)*))
                })?;
                Ok(())
            }
        }

        impl<H, $($ty,)* Results, F> IntoHostFunc<H, ($($ty,)*), Results> for F
        where
            H: Host,
            $($ty: WasmTy + 'static,)*
            WasmResult<Results>: WasmRet + 'static,
            F: for<'c, 's, 'gc> Fn(HostCall<'c, 's, H>, &mut H::Context<'gc>, $($ty,)*) -> WasmResult<Results> + Send + Sync + 'static,
        {}
    };
}

impl_into_host_func!();
impl_into_host_func!(a: A);
impl_into_host_func!(a: A, b: B);
impl_into_host_func!(a: A, b: B, c: C);
impl_into_host_func!(a: A, b: B, c: C, d: D);
impl_into_host_func!(a: A, b: B, c: C, d: D, e: E);
impl_into_host_func!(a: A, b: B, c: C, d: D, e: E, f: F0);
impl_into_host_func!(a: A, b: B, c: C, d: D, e: E, f: F0, g: G);
impl_into_host_func!(a: A, b: B, c: C, d: D, e: E, f: F0, g: G, h: H0);

/// RAII guard that restores [`HostSlot`] back to its previous pointer on drop.
pub(crate) struct HostGuard<'h> {
    slot: &'h HostSlot,
    prev: *mut (),
}

impl Drop for HostGuard<'_> {
    fn drop(&mut self) {
        self.slot.ptr.set(self.prev);
    }
}

/// Marker ensuring a type is `!Send` and `!Sync`.
pub(crate) type LocalMarker = PhantomData<*const ()>;

#[cfg(test)]
#[path = "tests/raw.rs"]
mod tests;
