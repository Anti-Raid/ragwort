//! The memory region that backs a word heap. It is an array of zeroed `u64` words. A page is
//! committed when it is first touched, and stays committed while the region lives.
//!
//! On wasm32 the region is memory taken with `memory.grow`, which costs memory only once touched. Elsewhere, for native
//! tests, it is a plain allocation.

use std::cell::Cell;

#[cfg(target_arch = "wasm32")]
mod wasm;
#[cfg(target_arch = "wasm32")]
use wasm::Backing;

#[cfg(not(target_arch = "wasm32"))]
mod boxed;
#[cfg(not(target_arch = "wasm32"))]
use boxed::Backing;

/// A region is `Send` but not `Sync`. [`Region::words`] gives out `Cell`s through `&self`, so
/// two threads must never reach the same region. The backing itself is `!Sync`, so the unsafe
/// code that relies on this holds even for code inside this crate.
pub struct Region(Backing);

/// Fails to compile if the type is `Sync`: both impls then apply, and the path is ambiguous.
trait NotSync<Marker> {
    fn check() {}
}
impl<T: ?Sized> NotSync<()> for T {}
impl<T: ?Sized + Sync> NotSync<u8> for T {}
const _: fn() = <Backing as NotSync<_>>::check;
const _: fn() = <Region as NotSync<_>>::check;

/// Fails to compile if `Region` is not `Send`.
const _: fn() = sendable::<Region>;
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
    /// Any number of views can be alive at once, on one thread.
    #[inline]
    pub fn words(&self) -> &[Cell<u64>] {
        self.0.words()
    }

    /// Tells the region that no word at or past `words` was written. On wasm, memory reused from a dropped region is then
    /// zeroed only below `words`. Other backings get fresh zeroed memory for every region and ignore it.
    pub fn written_below(&mut self, words: usize) {
        #[cfg(target_arch = "wasm32")]
        self.0.written_below(words);
        #[cfg(not(target_arch = "wasm32"))]
        let _ = words;
    }
}

#[cfg(test)]
#[path = "tests/region.rs"]
mod tests;
