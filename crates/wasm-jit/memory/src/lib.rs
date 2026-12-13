//! Safe bridge between a Ragwort `&[Cell<u64>]` GC arena and Wasmtime.
//!
//! This crate solves two problems for `ragwort-wasm`:
//! 1. **Zero-copy arena sharing:** Exposes Ragwort's `&[Cell<u64>]` word array directly to Wasmtime
//!    as a fixed-backing wasm32 linear memory (via a custom [`wasmtime::MemoryCreator`]). The
//!    [`ArenaStore`] borrows `&'a [Cell<u64>]` and drops its Wasmtime [`wasmtime::Store`] before
//!    `'a` ends, so the linear memory pointer can never dangle. Wasm threads / shared memories are
//!    explicitly disabled so `&[Cell<u64>]` is only ever accessed on one thread.
//! 2. **Safe Wasm → Rust trampolining with non-`'static` context:** A host callback from Wasm
//!    typically needs `&Mutation<'gc>` (which is non-`'static`). [`Host`] uses a higher-ranked
//!    associated type (`type Context<'gc>`) so `'static` Wasmtime imports registered on
//!    [`ArenaLinker`] can safely borrow `&mut H::Context<'_>` whenever Wasm calls back into Rust,
//!    with automatic re-entrancy protection and panic safety.
//!
//! All `unsafe` code is isolated in the private `raw` module; this module and all public APIs are
//! `#![deny(unsafe_code)]`.

mod raw;

use std::cell::Cell;
use std::fmt;
use std::marker::PhantomData;
use std::rc::Rc;
use std::sync::Arc;

use raw::{ArenaMemoryCreator, HostSlot, LocalMarker, MAX_WASM32_BYTES, REGISTER_TOKEN, WASM_PAGE_BYTES, arm_memory};
use wasmtime::{AsContext, AsContextMut, Caller, Config, Engine, Linker, Memory, MemoryType, Store, StoreContext, StoreContextMut};

pub use raw::IntoHostFunc;
#[cfg(all(feature = "guard-pages", unix, not(miri)))]
pub use ragwort_gc_region::{GUARD_RESERVATION_BYTES, GUARD_SIZE_BYTES, GuardedRegion};
pub use wasmtime;

/// Standard WebAssembly linear memory page size in bytes (64 KiB).
pub const PAGE_BYTES: usize = WASM_PAGE_BYTES;

/// Standard WebAssembly linear memory page size in 64-bit arena words (8,192 words).
pub const PAGE_WORDS: usize = WASM_PAGE_BYTES / 8;

/// Declares the non-`'static` Rust context passed across Wasm → Rust host callbacks.
///
/// Implement this on a zero-sized marker type (e.g. `struct RagwortHost;`) so [`ArenaLinker`] and
/// [`ArenaStore`] can match host callbacks to the right context type without requiring `'static` on
/// the context itself (allowing `&Mutation<'gc>` inside `Context<'gc>`).
pub trait Host: 'static {
    /// The Rust context made available as `&mut Self::Context<'_>` inside host callbacks.
    type Context<'gc>;
}

/// Errors returned when constructing or using [`ArenaEngine`] / [`ArenaStore`].
#[derive(Debug)]
pub enum Error {
    /// The `&[Cell<u64>]` slice is smaller than one WebAssembly page ([`PAGE_WORDS`] words).
    ArenaTooSmall { words: usize },
    /// The `&[Cell<u64>]` slice exceeds the wasm32 4 GiB linear memory limit.
    ArenaTooLarge { bytes: usize },
    /// Tried to attach a plain `&[Cell<u64>]` slice to a guard-page [`ArenaEngine`], which elides
    /// software bounds checks and therefore requires a `GuardedRegion`.
    GuardedRegionRequired,
    /// A `GuardedRegion`'s length is not a whole multiple of [`PAGE_WORDS`], so its `PROT_NONE`
    /// guard would not start at the exact end of the exposed Wasm linear memory.
    UnalignedGuardedRegion { words: usize },
    /// An error returned by Wasmtime.
    Wasmtime(wasmtime::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::ArenaTooSmall { words } => write!(f, "arena slice has {words} words, need at least {PAGE_WORDS} (one 64 KiB Wasm page)"),
            Error::ArenaTooLarge { bytes } => write!(f, "arena slice is {bytes} bytes, exceeding the 4 GiB wasm32 limit"),
            Error::GuardedRegionRequired => write!(f, "guard-page engine requires `ArenaStore::new_guarded` with a `GuardedRegion`"),
            Error::UnalignedGuardedRegion { words } => {
                write!(f, "guarded region has {words} words, which must be a multiple of {PAGE_WORDS} (one 64 KiB Wasm page)")
            }
            Error::Wasmtime(err) => write!(f, "{err}"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Wasmtime(err) => Some(err.as_ref()),
            _ => None,
        }
    }
}

impl From<wasmtime::Error> for Error {
    fn from(err: wasmtime::Error) -> Self {
        Error::Wasmtime(err)
    }
}

/// Internal per-store state owned by Wasmtime, statically tied to host marker `H`.
///
/// `!Send` and `!Sync` (via `Rc<HostSlot>`), so `StoreContextMut<'_, StoreData<H>>` and
/// `Caller<'_, StoreData<H>>` cannot cross threads.
pub struct StoreData<H: Host> {
    pub(crate) host: Rc<HostSlot>,
    _host: PhantomData<fn(&mut H)>,
}

/// Fails to compile if `T` is `Send`.
trait NotSend<Marker> {
    fn check() {}
}
impl<T: ?Sized> NotSend<()> for T {}
impl<T: ?Sized + Send> NotSend<u8> for T {}

/// Fails to compile if `T` is `Sync`.
trait NotSync<Marker> {
    fn check() {}
}
impl<T: ?Sized> NotSync<()> for T {}
impl<T: ?Sized + Sync> NotSync<u8> for T {}

struct DummyHost;
impl Host for DummyHost {
    type Context<'gc> = ();
}
const _: fn() = <StoreData<DummyHost> as NotSend<_>>::check;
const _: fn() = <StoreData<DummyHost> as NotSync<_>>::check;
const _: fn() = <StoreContextMut<'static, StoreData<DummyHost>> as NotSend<_>>::check;
const _: fn() = <StoreContextMut<'static, StoreData<DummyHost>> as NotSync<_>>::check;
const _: fn() = <ArenaStore<'static, DummyHost> as NotSend<_>>::check;
const _: fn() = <ArenaStore<'static, DummyHost> as NotSync<_>>::check;

/// A Wasmtime [`Engine`] configured to back linear memories with Ragwort's `&[Cell<u64>]` arena.
///
/// Build one `ArenaEngine` and reuse it across modules and [`ArenaStore`]s.
pub struct ArenaEngine {
    engine: Engine,
    guarded: bool,
}

impl ArenaEngine {
    /// Creates an [`ArenaEngine`] from `config`, installing Ragwort's custom arena memory creator.
    ///
    /// Sets static-memory reservation and guard size to `0` so Wasmtime bounds-checks every access
    /// against the arena's exact backing (compatible with any `&[Cell<u64>]`). Shared/threaded Wasm
    /// memories are always rejected by the memory creator.
    pub fn new(mut config: Config) -> Result<Self, Error> {
        config.with_host_memory(Arc::new(ArenaMemoryCreator));
        config.memory_reservation(0);
        config.memory_guard_size(0);
        config.memory_reservation_for_growth(0);
        config.memory_may_move(false);
        config.guard_before_linear_memory(false);
        let engine = Engine::new(&config)?;
        Ok(Self { engine, guarded: false })
    }

    /// Creates an [`ArenaEngine`] with default Wasmtime settings (software bounds checks).
    pub fn default_engine() -> Result<Self, Error> {
        Self::new(Config::new())
    }

    /// Creates an [`ArenaEngine`] configured for hardware guard-page bounds-check elision.
    ///
    /// Configures Wasmtime with a 4 GiB reservation and 32 MiB trailing guard matching
    /// [`GuardedRegion`]. Stores created on this engine must use [`ArenaStore::new_guarded`].
    #[cfg(all(feature = "guard-pages", unix, not(miri)))]
    pub fn new_guarded(mut config: Config) -> Result<Self, Error> {
        config.with_host_memory(Arc::new(ArenaMemoryCreator));
        config.memory_reservation(GUARD_RESERVATION_BYTES as u64);
        config.memory_guard_size(GUARD_SIZE_BYTES as u64);
        config.memory_reservation_for_growth(0);
        config.memory_may_move(false);
        config.guard_before_linear_memory(false);
        let engine = Engine::new(&config)?;
        Ok(Self { engine, guarded: true })
    }

    /// Creates a guard-page [`ArenaEngine`] with default Wasmtime settings.
    #[cfg(all(feature = "guard-pages", unix, not(miri)))]
    pub fn default_guarded() -> Result<Self, Error> {
        Self::new_guarded(Config::new())
    }

    /// Returns whether this engine elides software bounds checks using hardware guard pages.
    pub fn is_guarded(&self) -> bool {
        self.guarded
    }

    /// Returns the underlying Wasmtime [`Engine`] (for compiling [`wasmtime::Module`]s).
    pub fn engine(&self) -> &Engine {
        &self.engine
    }

    /// Creates a typed [`ArenaLinker`] for registering host functions that receive `&mut H::Context<'_>`.
    pub fn linker<H: Host>(&self) -> ArenaLinker<H> {
        ArenaLinker { linker: Linker::new(&self.engine), _host: PhantomData }
    }
}

/// Typed wrapper over [`wasmtime::Linker`] for registering safe Rust host callbacks that receive
/// `&mut H::Context<'_>` when called from Wasm.
pub struct ArenaLinker<H: Host> {
    linker: Linker<StoreData<H>>,
    _host: PhantomData<fn(&mut H)>,
}

impl<H: Host> ArenaLinker<H> {
    /// Defines the arena memory import `(module, name)` from `store` so compiled Wasm modules can
    /// import Ragwort's GC arena directly as their linear memory.
    pub fn define_memory(&mut self, store: &ArenaStore<'_, H>, module: &str, name: &str) -> Result<&mut Self, Error> {
        self.linker.define(&store.store, module, name, store.memory)?;
        Ok(self)
    }

    /// Registers a host function `(module, name)` that Wasm can call to trampoline back into Rust.
    ///
    /// Inside `func`, the callback receives a [`HostCall`] handle (for calling back into Wasm),
    /// `&mut H::Context<'_>` (the Rust context installed by [`ArenaStore::enter`]), followed by
    /// up to 8 Wasm parameters.
    ///
    /// If Wasm invokes this import when no host context is installed, Wasmtime traps with an error.
    pub fn func_wrap<Params, Results>(&mut self, module: &str, name: &str, func: impl IntoHostFunc<H, Params, Results>) -> Result<&mut Self, Error> {
        func.register(REGISTER_TOKEN, &mut self.linker, module, name)?;
        Ok(self)
    }

    /// Instantiates `module` against `store`, linking all registered host functions and the arena
    /// memory.
    ///
    /// Pass the context given by [`ArenaStore::enter`] so a start function can call host functions.
    /// Passing the `ArenaStore` itself works too, but host calls made during instantiation then fail.
    /// Only an `ArenaStore` holds `StoreData<H>`, so every store accepted here is backed by an arena.
    pub fn instantiate(&self, store: impl AsContextMut<Data = StoreData<H>>, module: &wasmtime::Module) -> Result<wasmtime::Instance, Error> {
        Ok(self.linker.instantiate(store, module)?)
    }
}

/// Handle passed to a Rust host callback invoked from Wasm.
///
/// The host context `&mut H::Context<'_>` is temporarily un-installed while the callback runs (to
/// prevent aliasing). If the callback needs to call back into Wasm (Wasm → Rust → Wasm), use
/// [`HostCall::reenter`] to re-install the context for the nested Wasm invocation.
pub struct HostCall<'c, 's, H: Host> {
    slot: &'c HostSlot,
    caller: &'c mut Caller<'s, StoreData<H>>,
    _host: PhantomData<fn(&mut H)>,
}

impl<'c, 's, H: Host> HostCall<'c, 's, H> {
    pub(crate) fn new(slot: &'c HostSlot, caller: &'c mut Caller<'s, StoreData<H>>) -> Self {
        Self { slot, caller, _host: PhantomData }
    }

    /// Re-installs `context` for a nested Wasm call (Wasm → Rust → Wasm) and clears it again on
    /// return or panic.
    pub fn reenter<'gc, R>(&mut self, context: &mut H::Context<'gc>, f: impl FnOnce(&mut Caller<'s, StoreData<H>>) -> R) -> R {
        let _guard = self.slot.install(context);
        f(self.caller)
    }
}

/// A Wasmtime [`Store`] whose linear memory is directly backed by a borrowed Ragwort
/// `&'a [Cell<u64>]` arena slice.
///
/// `ArenaStore` is `!Send` and `!Sync` and drops its Wasmtime [`Store`] when dropped, guaranteeing
/// the underlying `&'a [Cell<u64>]` outlives all Wasm execution.
pub struct ArenaStore<'a, H: Host> {
    store: Store<StoreData<H>>,
    host: Rc<HostSlot>,
    memory: Memory,
    byte_len: usize,
    _arena: PhantomData<&'a [Cell<u64>]>,
    _host: PhantomData<fn(&mut H)>,
    _local: LocalMarker,
}

impl<'a, H: Host> ArenaStore<'a, H> {
    /// Creates a new [`ArenaStore`] backed by `words`.
    ///
    /// The exposed linear memory length is `words.len() * 8` rounded down to a whole multiple of
    /// [`PAGE_BYTES`] (64 KiB). Fails with [`Error::GuardedRegionRequired`] if `engine` uses
    /// guard pages, [`Error::ArenaTooSmall`] if fewer than [`PAGE_WORDS`] words are provided, or
    /// [`Error::ArenaTooLarge`] if `words` exceeds 4 GiB.
    pub fn new(engine: &ArenaEngine, words: &'a [Cell<u64>]) -> Result<Self, Error> {
        if engine.is_guarded() {
            return Err(Error::GuardedRegionRequired);
        }
        let raw_bytes = words.len().checked_mul(8).ok_or(Error::ArenaTooLarge { bytes: usize::MAX })?;
        if raw_bytes < WASM_PAGE_BYTES {
            return Err(Error::ArenaTooSmall { words: words.len() });
        }
        if raw_bytes > MAX_WASM32_BYTES {
            return Err(Error::ArenaTooLarge { bytes: raw_bytes });
        }
        let byte_len = raw_bytes & !(WASM_PAGE_BYTES - 1);
        let pages = (byte_len / WASM_PAGE_BYTES) as u32;
        let host = HostSlot::empty();
        let mut store = Store::new(engine.engine(), StoreData { host: Rc::clone(&host), _host: PhantomData });
        let memory = {
            let _armed = arm_memory(words, byte_len, 0, 0);
            Memory::new(&mut store, MemoryType::new(pages, Some(pages))?)?
        };
        Ok(Self { store, host, memory, byte_len, _arena: PhantomData, _host: PhantomData, _local: PhantomData })
    }

    /// Creates a new [`ArenaStore`] backed by a [`GuardedRegion`] (compatible with both guarded
    /// and unguarded [`ArenaEngine`]s).
    ///
    /// Requires `region.len()` to be a non-zero whole multiple of [`PAGE_WORDS`] so that the
    /// `PROT_NONE` guard begins at the exact end of the exposed Wasm linear memory.
    #[cfg(all(feature = "guard-pages", unix, not(miri)))]
    pub fn new_guarded(engine: &ArenaEngine, region: &'a GuardedRegion) -> Result<Self, Error> {
        let words = region.words();
        let raw_bytes = words.len().checked_mul(8).ok_or(Error::ArenaTooLarge { bytes: usize::MAX })?;
        if raw_bytes < WASM_PAGE_BYTES {
            return Err(Error::ArenaTooSmall { words: words.len() });
        }
        if raw_bytes > MAX_WASM32_BYTES {
            return Err(Error::ArenaTooLarge { bytes: raw_bytes });
        }
        if !raw_bytes.is_multiple_of(WASM_PAGE_BYTES) {
            return Err(Error::UnalignedGuardedRegion { words: words.len() });
        }
        let pages = (raw_bytes / WASM_PAGE_BYTES) as u32;
        let host = HostSlot::empty();
        let mut store = Store::new(engine.engine(), StoreData { host: Rc::clone(&host), _host: PhantomData });
        let memory = {
            let _armed = arm_memory(words, raw_bytes, region.reservation_bytes(), region.guard_bytes());
            Memory::new(&mut store, MemoryType::new(pages, Some(pages))?)?
        };
        Ok(Self { store, host, memory, byte_len: raw_bytes, _arena: PhantomData, _host: PhantomData, _local: PhantomData })
    }

    /// Returns the Wasm linear memory handle backed by the arena.
    pub fn memory(&self) -> Memory {
        self.memory
    }

    /// Returns the number of bytes exposed to Wasm (a multiple of [`PAGE_BYTES`]).
    pub fn byte_len(&self) -> usize {
        self.byte_len
    }

    /// Returns the number of 64-bit arena words exposed to Wasm.
    pub fn word_len(&self) -> usize {
        self.byte_len / 8
    }

    /// Installs `context` for the duration of `f` so any Wasm → Rust host callback invoked during
    /// `f` safely receives `&mut H::Context<'gc>`.
    ///
    /// Passes [`StoreContextMut`] by value rather than `&mut Store` so callers cannot swap two
    /// stores across different arena lifetimes. An RAII guard clears the installed pointer on
    /// normal return or panic, ensuring `context` can never dangle after `enter` returns.
    pub fn enter<'gc, R>(&mut self, context: &mut H::Context<'gc>, f: impl FnOnce(StoreContextMut<'_, StoreData<H>>) -> R) -> R {
        let _guard = self.host.install(context);
        f(self.store.as_context_mut())
    }
}

impl<H: Host> AsContext for ArenaStore<'_, H> {
    type Data = StoreData<H>;

    fn as_context(&self) -> StoreContext<'_, Self::Data> {
        self.store.as_context()
    }
}

impl<H: Host> AsContextMut for ArenaStore<'_, H> {
    fn as_context_mut(&mut self) -> StoreContextMut<'_, Self::Data> {
        self.store.as_context_mut()
    }
}

#[cfg(all(test, not(miri)))]
#[path = "tests/memory.rs"]
mod tests;
