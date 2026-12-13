//! Region memory on wasm32, taken from the module's linear memory with `memory.grow`.
//!
//! New wasm pages read as zero, and engines give them physical memory only once they are touched. So a region costs memory
//! for the pages its arena uses, not for its whole length. Wasm memory never shrinks, so a dropped region's memory goes on a
//! free list. A later region reuses it and zeroes only the bytes that the last owner may have written.

#![allow(unsafe_code)]

use std::cell::{Cell, RefCell};
use std::marker::PhantomData;
use std::ops::Range;

/// The size of a wasm page in bytes.
const WASM_PAGE: usize = 65536;

/// Memory taken with `memory.grow` that no region uses.
struct Block {
    /// The address of the first byte, a multiple of [`WASM_PAGE`].
    start: usize,
    /// The size in bytes, whole wasm pages.
    bytes: usize,
    /// The bytes from `start` that may hold something other than zero.
    written: usize,
}

thread_local! {
    /// Blocks of dropped regions. The allocator never sees them, so only a region can reuse them.
    static FREE: RefCell<Vec<Block>> = const { RefCell::new(Vec::new()) };
}

pub(crate) struct Backing {
    /// The address of the first word. Linear memory never moves, so the address stays valid while the backing lives.
    start: usize,
    len: usize,
    /// The size of the block in bytes. It is 0 for an empty region, which has no block.
    bytes: usize,
    /// The bytes from `start` that the region's owner may have written.
    written: usize,
    /// The bytes of the block that a former owner may have written past this region's words.
    stale: usize,
    /// Makes the backing `!Sync` but keeps it `Send`.
    _not_sync: PhantomData<Cell<()>>,
}

impl Backing {
    pub(crate) fn new(len: usize) -> Option<Self> {
        let words = len.checked_mul(8)?;
        if words == 0 {
            // An empty slice needs an aligned address but no memory.
            return Some(Self { start: 8, len, bytes: 0, written: 0, stale: 0, _not_sync: PhantomData });
        }
        let bytes = words.checked_next_multiple_of(WASM_PAGE)?;
        let block = match Self::reuse(bytes) {
            Some(block) => block,
            None => {
                let first = core::arch::wasm32::memory_grow(0, bytes / WASM_PAGE);
                if first == usize::MAX {
                    return None;
                }
                Block { start: first.checked_mul(WASM_PAGE)?, bytes, written: 0 }
            }
        };
        let stale = if block.written > words {
            block.written
        } else {
            0
        };
        let backing = Self { start: block.start, len, bytes: block.bytes, written: words, stale, _not_sync: PhantomData };
        for word in &backing.words()[..block.written.div_ceil(8).min(len)] {
            word.set(0);
        }
        Some(backing)
    }

    /// Takes the smallest free block of at least `bytes` bytes.
    fn reuse(bytes: usize) -> Option<Block> {
        FREE.try_with(|free| {
            let mut free = free.borrow_mut();
            let mut best: Option<usize> = None;
            for (index, block) in free.iter().enumerate() {
                if block.bytes >= bytes && best.is_none_or(|best| block.bytes < free[best].bytes) {
                    best = Some(index);
                }
            }
            best.map(|index| free.swap_remove(index))
        })
        .ok()
        .flatten()
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn words(&self) -> &[Cell<u64>] {
        // SAFETY: `start` is a multiple of 8. A non-empty region's words lie in a block that only this backing uses: memory
        // taken with `memory.grow` or from the free list, never from the allocator. Linear memory never moves or shrinks,
        // and every bit pattern is a valid `u64`. The slice borrows `self`, so it cannot outlive the backing, whose block
        // only returns to the free list on drop. `Backing` is `!Sync`, so all views are on one thread.
        unsafe { std::slice::from_raw_parts(self.start as *const Cell<u64>, self.len) }
    }

    pub(crate) fn release(&mut self, _range: Range<usize>) -> Range<usize> {
        0..0
    }

    pub(crate) fn releases() -> bool {
        false
    }

    /// Records that no word at or past `words` was written.
    pub(crate) fn written_below(&mut self, words: usize) {
        self.written = self.written.min(words.saturating_mul(8));
    }
}

impl Drop for Backing {
    fn drop(&mut self) {
        if self.bytes == 0 {
            return;
        }
        let block = Block { start: self.start, bytes: self.bytes, written: self.written.max(self.stale) };
        // The list is gone only while the thread exits. The block is then lost, as the rest of the thread's memory is.
        let _ = FREE.try_with(|free| free.borrow_mut().push(block));
    }
}
