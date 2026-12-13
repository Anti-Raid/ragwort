//! The memory region that backs a word heap. It is an array of zeroed `u64` words. A page is
//! committed when it is first touched, and pages can be returned to the system.
//!
//! With the `mmap` feature on Unix, the region is an anonymous mapping, and [`Region::release`]
//! returns pages to the system. It uses `madvise` on Linux, and maps fresh pages over the old
//! pages elsewhere. Otherwise the region is a plain allocation, and `release` does nothing.
//! On wasm32 the region is memory taken with `memory.grow`, which costs memory only once touched, and `release` does
//! nothing either.
//!
//! With the `guard-pages` feature on Unix (outside Miri), [`GuardedRegion`] reserves a
//! `PROT_NONE` virtual range of [`GUARD_RESERVATION_BYTES`] + [`GUARD_SIZE_BYTES`] bytes around
//! its read/write prefix so a Wasm JIT can elide software bounds checks on linear memory accesses.
//!
//! With `mmap` on Unix (outside Miri), [`SharedRegion`] wraps a plain or guarded mapping in an
//! `Rc` so an arena and a long-lived Wasm store can share the same fixed-address backing across
//! collections.

use std::cell::Cell;
use std::ops::Range;

#[cfg(all(feature = "mmap", unix))]
mod mmap;
#[cfg(all(feature = "mmap", unix))]
use mmap::Backing;

#[cfg(all(feature = "guard-pages", unix, not(miri)))]
mod guarded;
#[cfg(all(feature = "guard-pages", unix, not(miri)))]
pub use guarded::{GUARD_RESERVATION_BYTES, GUARD_SIZE_BYTES, GuardedRegion};

#[cfg(all(feature = "mmap", unix, not(miri)))]
mod shared;
#[cfg(all(feature = "mmap", unix, not(miri)))]
pub use shared::{ActiveGuard, SharedRegion};

#[cfg(all(target_arch = "wasm32", not(all(feature = "mmap", unix))))]
mod wasm;
#[cfg(all(target_arch = "wasm32", not(all(feature = "mmap", unix))))]
use wasm::Backing;

#[cfg(not(any(all(feature = "mmap", unix), target_arch = "wasm32")))]
mod boxed;
#[cfg(not(any(all(feature = "mmap", unix), target_arch = "wasm32")))]
use boxed::Backing;

/// A region is `Send` but not `Sync`. [`Region::words`] gives out `Cell`s through `&self`, so
/// two threads must never reach the same region. The backing itself is `!Sync`, so the unsafe
/// code that relies on this holds even for code inside this crate.
pub struct Region(Backing);

/// Fails to compile if the type is `Send`: both impls then apply, and the path is ambiguous.
#[cfg(all(feature = "mmap", unix, not(miri)))]
trait NotSend<Marker> {
    fn check() {}
}
#[cfg(all(feature = "mmap", unix, not(miri)))]
impl<T: ?Sized> NotSend<()> for T {}
#[cfg(all(feature = "mmap", unix, not(miri)))]
impl<T: ?Sized + Send> NotSend<u8> for T {}

/// Fails to compile if the type is `Sync`: both impls then apply, and the path is ambiguous.
trait NotSync<Marker> {
    fn check() {}
}
impl<T: ?Sized> NotSync<()> for T {}
impl<T: ?Sized + Sync> NotSync<u8> for T {}
const _: fn() = <Backing as NotSync<_>>::check;
const _: fn() = <Region as NotSync<_>>::check;
#[cfg(all(feature = "guard-pages", unix, not(miri)))]
const _: fn() = <GuardedRegion as NotSync<_>>::check;
#[cfg(all(feature = "mmap", unix, not(miri)))]
const _: fn() = <SharedRegion as NotSend<_>>::check;
#[cfg(all(feature = "mmap", unix, not(miri)))]
const _: fn() = <SharedRegion as NotSync<_>>::check;

/// Fails to compile if `Region` is not `Send`.
const _: fn() = sendable::<Region>;
#[cfg(all(feature = "guard-pages", unix, not(miri)))]
const _: fn() = sendable::<GuardedRegion>;
fn sendable<T: Send>() {}

impl Region {
    /// Returns a region of `len` zeroed words, or `None` if the system cannot reserve the memory.
    pub fn new(len: usize) -> Option<Self> {
        Backing::new(len).map(Self)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the words. They are `Cell`s, so they can be written through a shared reference.
    /// Any number of views can be alive at once, on one thread. [`Region::release`] takes `&mut self`, so no
    /// view is alive while pages are released.
    #[inline]
    pub fn words(&self) -> &[Cell<u64>] {
        self.0.words()
    }

    /// Returns the memory of the words in `range` to the system. The range is rounded inward to
    /// whole OS pages. The words stay usable. Afterwards each word reads as zero or as its
    /// previous value. Returns the range of words that was released, which is empty if none were.
    /// So a caller can count only the memory that was actually released.
    pub fn release(&mut self, range: Range<usize>) -> Range<usize> {
        self.0.release(range)
    }

    /// Tells the region that no word at or past `words` was written. On wasm, memory reused from a dropped region is then
    /// zeroed only below `words`. Other backings get fresh zeroed memory for every region and ignore it.
    pub fn written_below(&mut self, words: usize) {
        #[cfg(all(target_arch = "wasm32", not(all(feature = "mmap", unix))))]
        self.0.written_below(words);
        #[cfg(not(all(target_arch = "wasm32", not(all(feature = "mmap", unix)))))]
        let _ = words;
    }

    /// Returns whether [`Region::release`] can return memory to the system at all.
    pub fn releases() -> bool {
        Backing::releases()
    }
}

#[cfg(test)]
#[path = "tests/region.rs"]
mod tests;

#[cfg(all(test, feature = "guard-pages", unix, not(miri)))]
#[path = "tests/guarded.rs"]
mod guarded_tests;

#[cfg(all(test, feature = "mmap", unix, not(miri)))]
#[path = "tests/shared.rs"]
mod shared_tests;
