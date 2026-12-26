// The tests follow the contract of `GlobalAlloc`, which `Held` keeps in one place.
#![allow(clippy::undocumented_unsafe_blocks)]

use std::alloc::System;

use super::*;

/// Gives out at most `limit` bytes at a time.
struct Limited {
    limit: usize,
    used: Cell<usize>,
}

// SAFETY: passes every call on to the system's allocator.
unsafe impl GlobalAlloc for Limited {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if self.used.get() + layout.size() > self.limit {
            return ptr::null_mut();
        }
        self.used.set(self.used.get() + layout.size());
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        self.used.set(self.used.get() - layout.size());
        unsafe { System.dealloc(block, layout) }
    }
}

fn blocks(limit: usize) -> Blocks<Limited> {
    Blocks::new(Limited { limit, used: Cell::new(0) })
}

/// A block in use, whose bytes all hold `mark`.
struct Held {
    block: *mut u8,
    layout: Layout,
    mark: u8,
}

impl Held {
    fn new(blocks: &Blocks<Limited>, size: usize, align: usize, mark: u8) -> Option<Self> {
        let layout = Layout::from_size_align(size, align).unwrap();
        let block = unsafe { blocks.alloc(layout) };
        if block.is_null() {
            return None;
        }
        assert_eq!(block as usize % align, 0, "{layout:?}");
        let mut held = Self { block, layout, mark };
        held.bytes().fill(mark);
        Some(held)
    }

    fn bytes(&mut self) -> &mut [u8] {
        unsafe { std::slice::from_raw_parts_mut(self.block, self.layout.size()) }
    }

    fn check(&mut self) {
        let (mark, layout) = (self.mark, self.layout);
        assert!(self.bytes().iter().all(|byte| *byte == mark), "{layout:?} was overwritten");
    }

    fn resize(&mut self, blocks: &Blocks<Limited>, size: usize) -> bool {
        self.check();
        let block = unsafe { blocks.realloc(self.block, self.layout, size) };
        if block.is_null() {
            self.check();
            return false;
        }
        let kept = self.layout.size().min(size);
        self.block = block;
        self.layout = Layout::from_size_align(size, self.layout.align()).unwrap();
        assert_eq!(block as usize % self.layout.align(), 0);
        let mark = self.mark;
        assert!(self.bytes()[..kept].iter().all(|byte| *byte == mark), "{kept} bytes are kept");
        self.bytes().fill(mark);
        true
    }

    fn free(mut self, blocks: &Blocks<Limited>) {
        self.check();
        unsafe { blocks.dealloc(self.block, self.layout) };
    }
}

/// Numbers that are the same in every run.
struct Random(u64);

impl Random {
    /// Returns a number below `limit`.
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % limit
    }
}

#[test]
fn a_size_gets_the_smallest_block_that_holds_it() {
    for size in 1..=MOST {
        let class = Blocks::<Limited>::class_of(size);
        assert!(SIZES[class] >= size && SIZES[class].is_multiple_of(UNIT), "{size}");
        assert!(class == 0 || SIZES[class - 1] < size, "{size}");
    }
}

#[test]
fn blocks_do_not_overlap_and_keep_their_bytes() {
    let blocks = blocks(usize::MAX);
    let mut random = Random(1);
    let mut held: Vec<Held> = Vec::new();
    for step in 0..200_000 {
        // The number of blocks in use grows and shrinks by turns, so that chunks fill up and become empty.
        let mut most = 100;
        if step / 20_000 % 2 == 0 {
            most = 3_000;
        }
        let most_bytes = [24, 200, MOST, 3 * MOST][random.below(4)];
        let size = 1 + random.below(most_bytes);
        if held.len() < most && random.below(3) > 0 {
            let mut aligns = 5;
            if random.below(20) == 0 {
                aligns = 9;
            }
            held.push(Held::new(&blocks, size, 1 << random.below(aligns), step as u8).unwrap());
        } else if !held.is_empty() {
            let index = random.below(held.len());
            if random.below(4) == 0 {
                assert!(held[index].resize(&blocks, size));
            } else {
                held.swap_remove(index).free(&blocks);
            }
        }
        if held.len() > most {
            held.pop().unwrap().free(&blocks);
        }
    }
    for block in held {
        block.free(&blocks);
    }
    // Only the current chunk of each size stays.
    assert_eq!(blocks.large.used.get(), CLASSES * CHUNK_BYTES);
    assert!(blocks.others.iter().all(|first| first.get() == 0));
}

/// Memory that one size used serves the next one.
#[test]
fn a_program_can_use_one_size_after_another() {
    let blocks = blocks(2 << 20);
    for size in (16..=2 * MOST).step_by(16) {
        let mut held = Vec::new();
        for _ in 0..(1 << 20) / size {
            held.push(Held::new(&blocks, size, 8, size as u8).expect("room"));
        }
        for block in held {
            block.free(&blocks);
        }
    }
}

#[test]
fn a_failed_request_changes_nothing() {
    let blocks = blocks(20 * CHUNK);
    let mut held = Vec::new();
    while let Some(block) = Held::new(&blocks, 100, 8, held.len() as u8) {
        held.push(block);
    }
    assert_eq!(held.len(), 20 * ((CHUNK_BYTES - FIRST) / 112));
    assert!(Held::new(&blocks, 500, 8, 0).is_none() && Held::new(&blocks, 5_000, 8, 0).is_none());
    assert!(!held[7].resize(&blocks, 500) && !held[7].resize(&blocks, 5_000));
    // The room of one block serves one block of its size.
    held.swap_remove(3).free(&blocks);
    held.push(Held::new(&blocks, 100, 8, 9).expect("the freed block"));
    assert!(Held::new(&blocks, 100, 8, 0).is_none());
    // The room of all serves the others.
    for block in held {
        block.free(&blocks);
    }
    Held::new(&blocks, 500, 8, 1).expect("room").free(&blocks);
    Held::new(&blocks, 100_000, 8, 1).expect("room").free(&blocks);
}
