//! One bit for each index in a list that the host keeps, such as its table of `Rc`s. An object names an index through a field of the
//! kind [`slot::Indexed`](super::slot::Indexed), and the bits tell the host which indexes no live object names.
//!
//! A full collection clears the bits when it starts, and sets the bit of each index that it finds named. Whoever makes an object
//! sets the bit of its index too. A minor collection clears no bits. So once a full collection has marked, an index whose bit is
//! not set is free.

use std::cell::{Cell, RefCell};

use super::OutOfMemory;
use super::budget::Budget;

/// The bit of a [`slot::Indexed`](super::slot::Indexed) word which says that the next word is an index.
pub const INDEXED: u32 = 1 << 31;

/// Where the host finds the bits: in wasm32 three `u32`s. The bit of index `n` is bit `n % 8` of the byte at `base + n / 8`.
#[repr(C)]
pub struct MarkWindow {
    pub base: Cell<usize>,
    /// The number of indexes that have a bit.
    pub len: Cell<usize>,
    /// Counts the full collections that have marked. It wraps around.
    pub cycles: Cell<usize>,
}

pub(crate) struct HostMarks {
    /// Boxed so that its address stays the same while the arena moves.
    window: Box<MarkWindow>,
    words: RefCell<Box<[Cell<u64>]>>,
}

impl HostMarks {
    pub(super) fn new() -> Self {
        let window = MarkWindow { base: Cell::new(0), len: Cell::new(0), cycles: Cell::new(0) };
        Self { window: Box::new(window), words: RefCell::new(Box::new([])) }
    }

    pub(super) fn window(&self) -> &MarkWindow {
        &self.window
    }

    /// Sets the bit of `index`. Returns `false` if it has none.
    pub(super) fn mark(&self, index: u64) -> bool {
        let words = self.words.borrow();
        let Some(word) = usize::try_from(index / 64).ok().and_then(|position| words.get(position)) else { return false };
        word.set(word.get() | 1 << (index % 64));
        true
    }

    pub(super) fn is_marked(&self, index: u64) -> bool {
        let Ok(position) = usize::try_from(index / 64) else { return false };
        self.words.borrow().get(position).is_some_and(|word| word.get() >> (index % 64) & 1 != 0)
    }

    /// Clears every bit, at the start of a full collection.
    pub(super) fn clear(&self) {
        for word in self.words.borrow().iter() {
            word.set(0);
        }
    }

    /// Tells the host that a full collection has set the bits.
    pub(super) fn finish(&self) {
        self.window.cycles.set(self.window.cycles.get().wrapping_add(1));
    }

    /// Makes room for the bits of at least `count` indexes. The bits move, and `budget` pays for the new ones.
    pub(super) fn grow(&self, budget: &Budget, count: usize) -> Result<(), OutOfMemory> {
        let mut words = self.words.borrow_mut();
        let old = words.len();
        let len = count.div_ceil(64);
        if len <= old {
            return Ok(());
        }
        let bytes = len.checked_mul(8).ok_or(OutOfMemory)?;
        budget.charge(bytes)?;
        let mut grown = Vec::new();
        if grown.try_reserve_exact(len).is_err() {
            budget.refund(bytes);
            return Err(OutOfMemory);
        }
        for word in words.iter() {
            grown.push(Cell::new(word.get()));
        }
        grown.resize_with(len, || Cell::new(0));
        *words = grown.into_boxed_slice();
        budget.refund(old * 8);
        self.window.base.set(words.as_ptr() as usize);
        self.window.len.set(len * 64);
        Ok(())
    }
}
