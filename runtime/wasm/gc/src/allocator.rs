//! The global allocator of the wasm runtime, for all memory outside the arena.
//!
//! Most allocations are small and short-lived, since the compiler makes many small vectors and maps. Blocks of up to [`MOST`] bytes
//! come from chunks of [`CHUNK`] bytes, and all blocks of a chunk have the same size. So allocating a block takes the first one of a
//! list, and freeing it puts it back. Larger blocks come from another allocator, talc, as the chunks do.
//!
//! A chunk goes back to talc once none of its blocks is in use. Without that, a script that uses blocks of one size after another
//! would run out of memory, as free blocks of one size cannot serve another.

#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout};
use std::cell::Cell;
use std::ptr;

/// The size in bytes of the largest block that comes from a chunk.
const MOST: usize = 1024;

/// The size and alignment of a chunk. The address of a block without its low bits is the address of its chunk.
const CHUNK: usize = 8 << 10;

/// The bytes of a chunk that are used. The rest is room for what talc keeps with each block, so that chunks can lie next to each other.
const CHUNK_BYTES: usize = CHUNK - 16;

/// Every block is a multiple of this size and aligned to it.
const UNIT: usize = 16;

/// The offset of the first block of a chunk.
const FIRST: usize = size_of::<Chunk>().next_multiple_of(UNIT);

/// The number of block sizes.
const CLASSES: usize = 20;

/// The block sizes: steps of 16 bytes up to 128, then four steps for each power of two.
const SIZES: [usize; CLASSES] = [16, 32, 48, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384, 448, 512, 640, 768, 896, MOST];

/// The index in [`SIZES`] for a size, by the number of units that it takes.
const CLASS_OF: [u8; MOST / UNIT + 1] = {
    let mut classes = [0; MOST / UNIT + 1];
    let mut units = 0;
    let mut class = 0;
    while units < classes.len() {
        if units * UNIT > SIZES[class] {
            class += 1;
        }
        classes[units] = class as u8;
        units += 1;
    }
    classes
};

/// The start of a chunk. Addresses are 0 for none.
struct Chunk {
    /// The first free block. Each free block starts with the address of the next one.
    free: Cell<usize>,
    /// The address after the last block that was ever used.
    fresh: Cell<usize>,
    /// The number of blocks in use.
    used: Cell<usize>,
    /// The index of the block size in [`SIZES`].
    class: Cell<usize>,
    /// Whether the chunk had no free block when it was last asked for one. It is then in no list.
    full: Cell<bool>,
    /// The neighbors in the list of chunks with free blocks.
    next: Cell<usize>,
    previous: Cell<usize>,
}

/// The allocator. `large` gives it chunks and the blocks that do not come from one.
pub struct Blocks<L> {
    /// For each block size, the chunk that blocks are taken from.
    current: [Cell<usize>; CLASSES],
    /// For each block size, the first of the other chunks that have free blocks.
    others: [Cell<usize>; CLASSES],
    large: L,
}

// SAFETY: the wasm runtime has one thread. It is built without the atomics feature, and talc's constructor fails to compile with it.
#[cfg(target_arch = "wasm32")]
unsafe impl<L> Sync for Blocks<L> {}

#[cfg(target_arch = "wasm32")]
#[global_allocator]
static ALLOCATOR: Blocks<talc::wasm::WasmDynamicTalc> = Blocks::new(talc::wasm::new_wasm_dynamic_allocator());

impl<L: GlobalAlloc> Blocks<L> {
    /// The layout of a chunk.
    const LAYOUT: Layout = match Layout::from_size_align(CHUNK_BYTES, CHUNK) {
        Ok(layout) => layout,
        Err(_) => panic!("a chunk has a valid layout"),
    };

    pub const fn new(large: L) -> Self {
        Self { current: [const { Cell::new(0) }; CLASSES], others: [const { Cell::new(0) }; CLASSES], large }
    }

    /// Returns whether a block of `layout` comes from a chunk.
    #[inline]
    fn is_small(layout: Layout) -> bool {
        layout.size() <= MOST && layout.align() <= UNIT
    }

    /// Returns the index in [`SIZES`] for a block of `size` bytes, which is at most [`MOST`].
    #[inline]
    fn class_of(size: usize) -> usize {
        CLASS_OF[size.div_ceil(UNIT)] as usize
    }

    /// Returns the chunk at `address`.
    ///
    /// # Safety
    ///
    /// `address` must be that of a chunk that `large` gave out and did not get back, and must not be used after it did.
    #[inline]
    unsafe fn chunk<'a>(address: usize) -> &'a Chunk {
        // SAFETY: the chunk starts with a `Chunk`, which `add_chunk` wrote, and only its cells ever change.
        unsafe { &*(address as *const Chunk) }
    }

    /// Takes a free block from `chunk`, if it has one.
    #[inline]
    fn take(chunk: &Chunk, class: usize) -> Option<usize> {
        let block = chunk.free.get();
        if block != 0 {
            // SAFETY: the block is free, and `free_small` wrote the address of the next one to its start.
            chunk.free.set(unsafe { ptr::read(block as *const usize) });
            chunk.used.set(chunk.used.get() + 1);
            return Some(block);
        }
        let block = chunk.fresh.get();
        let end = (block & !(CHUNK - 1)) + CHUNK_BYTES;
        let next = block + SIZES[class];
        if next > end {
            return None;
        }
        chunk.fresh.set(next);
        chunk.used.set(chunk.used.get() + 1);
        Some(block)
    }

    /// Makes another chunk with free blocks the current one of `class` and takes a block from it. Returns 0 if there is no memory.
    #[cold]
    #[inline(never)]
    fn take_elsewhere(&self, class: usize) -> usize {
        let mut address = self.others[class].get();
        if address == 0 {
            address = self.add_chunk(class);
            if address == 0 {
                return 0;
            }
        } else {
            self.unlink(address, class);
        }
        let before = self.current[class].replace(address);
        if before != 0 {
            // SAFETY: a current chunk is one that `large` did not get back.
            unsafe { Self::chunk(before) }.full.set(true);
        }
        // SAFETY: the chunk is new or was in the list.
        Self::take(unsafe { Self::chunk(address) }, class).unwrap_or(0)
    }

    /// Gets a chunk for blocks of `class` from `large`. Returns 0 if there is no memory.
    fn add_chunk(&self, class: usize) -> usize {
        // SAFETY: the layout is not empty.
        let start = unsafe { self.large.alloc(Self::LAYOUT) };
        if start.is_null() {
            return 0;
        }
        let address = start as usize;
        let chunk = Chunk {
            free: Cell::new(0),
            fresh: Cell::new(address + FIRST),
            used: Cell::new(0),
            class: Cell::new(class),
            full: Cell::new(false),
            next: Cell::new(0),
            previous: Cell::new(0),
        };
        // SAFETY: the memory is new, long enough and aligned, and nothing else refers to it.
        unsafe { ptr::write(address as *mut Chunk, chunk) };
        address
    }

    /// Takes the chunk at `address` out of the list of chunks with free blocks.
    fn unlink(&self, address: usize, class: usize) {
        // SAFETY: only chunks that `large` did not get back are in a list.
        let chunk = unsafe { Self::chunk(address) };
        let (previous, next) = (chunk.previous.get(), chunk.next.get());
        if previous == 0 {
            self.others[class].set(next);
        } else {
            // SAFETY: as above.
            unsafe { Self::chunk(previous) }.next.set(next);
        }
        if next != 0 {
            // SAFETY: as above.
            unsafe { Self::chunk(next) }.previous.set(previous);
        }
    }

    /// Frees the block at `block`.
    ///
    /// # Safety
    ///
    /// The block must come from a chunk of this allocator and be in use. It must not be used any more.
    #[inline]
    unsafe fn free_small(&self, block: usize) {
        let address = block & !(CHUNK - 1);
        // SAFETY: a chunk with a block in use is not given back.
        let chunk = unsafe { Self::chunk(address) };
        // SAFETY: the caller no longer uses the block, which is at least 16 bytes long and aligned to them.
        unsafe { ptr::write(block as *mut usize, chunk.free.get()) };
        chunk.free.set(block);
        let used = chunk.used.get() - 1;
        chunk.used.set(used);
        if used == 0 || chunk.full.get() {
            self.changed(address);
        }
    }

    /// Puts the chunk at `address`, which was full, into the list of chunks with free blocks, or gives it back if all its blocks are
    /// free. The current chunk of a block size stays, so that a program that frees and allocates one block does not go to `large`.
    #[cold]
    #[inline(never)]
    fn changed(&self, address: usize) {
        // SAFETY: `free_small` just used the chunk.
        let chunk = unsafe { Self::chunk(address) };
        let class = chunk.class.get();
        let was_full = chunk.full.replace(false);
        if chunk.used.get() == 0 {
            if self.current[class].get() == address {
                return;
            }
            if !was_full {
                self.unlink(address, class);
            }
            // SAFETY: `add_chunk` got the chunk with this layout. No block of it is in use, and no list has it.
            unsafe { self.large.dealloc(address as *mut u8, Self::LAYOUT) };
            return;
        }
        let first = self.others[class].replace(address);
        chunk.previous.set(0);
        chunk.next.set(first);
        if first != 0 {
            // SAFETY: only chunks that `large` did not get back are in a list.
            unsafe { Self::chunk(first) }.previous.set(address);
        }
    }
}

// SAFETY: a block is given out again only after it was freed. It is at least as long as its layout and aligned to `UNIT`, and layouts
// that need more come from `large`. No method panics or allocates through the global allocator.
unsafe impl<L: GlobalAlloc> GlobalAlloc for Blocks<L> {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if !Self::is_small(layout) {
            // SAFETY: the caller's contract.
            return unsafe { self.large.alloc(layout) };
        }
        let class = Self::class_of(layout.size());
        let current = self.current[class].get();
        if current != 0 {
            // SAFETY: a current chunk is one that `large` did not get back.
            if let Some(block) = Self::take(unsafe { Self::chunk(current) }, class) {
                return block as *mut u8;
            }
        }
        self.take_elsewhere(class) as *mut u8
    }

    #[inline]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if Self::is_small(layout) {
            // SAFETY: the caller's contract. `alloc` took the block from a chunk, as its layout is small.
            unsafe { self.free_small(block as usize) };
        } else {
            // SAFETY: the caller's contract. `alloc` got the block from `large`.
            unsafe { self.large.dealloc(block, layout) };
        }
    }

    #[inline]
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: the caller passes a size that is valid for the alignment.
        let wanted = unsafe { Layout::from_size_align_unchecked(size, layout.align()) };
        match (Self::is_small(layout), Self::is_small(wanted)) {
            // SAFETY: the caller's contract. `alloc` got the block from `large`.
            (false, false) => return unsafe { self.large.realloc(block, layout, size) },
            (true, true) if Self::class_of(layout.size()) == Self::class_of(size) => return block,
            _ => {}
        }
        // SAFETY: the caller's contract. The new block is apart from the old one, which is freed after the copy.
        unsafe {
            let made = self.alloc(wanted);
            if !made.is_null() {
                ptr::copy_nonoverlapping(block, made, layout.size().min(size));
                self.dealloc(block, layout);
            }
            made
        }
    }
}

#[cfg(test)]
#[path = "tests/allocator.rs"]
mod tests;
