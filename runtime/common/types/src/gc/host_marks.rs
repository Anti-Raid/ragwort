//! One bit for each index in a list that the host keeps, such as its table of `Rc`s. An object names an index in its
//! header (see [`Desc::indexed`](super::Desc::indexed)), and the bits tell the host which indexes no live object names.
//!
//! A full collection clears the bits when it starts, and sets the bit of each index that it finds named. Whoever makes an object
//! sets the bit of its index too. A minor collection clears only the bits that were set since the last collection, because it does not
//! trace the old objects again. So once a collection has marked, an index whose bit is not set is free.

use std::cell::{Cell, RefCell};

use super::OutOfMemory;
use super::budget::Budget;

/// The bit of the field in [`HeaderPart::Bits`](super::slot::HeaderPart::Bits) which says that the header holds an index: the highest.
pub const INDEXED: u32 = 1 << (super::slot::HeaderPart::Bits.bits() - 1);

/// Where the host finds the bits: in wasm32 three `u32`s. The bit of index `n` is bit `n % 8` of the byte at `base + n / 8`.
#[repr(C)]
pub struct MarkWindow {
    pub base: Cell<usize>,
    /// The number of indexes that have a bit.
    pub len: Cell<usize>,
    /// Counts the collections that have marked, minor and full ones. It wraps around.
    pub cycles: Cell<usize>,
}

pub(crate) struct HostMarks {
    /// Boxed so that its address stays the same while the arena moves.
    window: Box<MarkWindow>,
    words: RefCell<Box<[Cell<u64>]>>,
    /// The bits as the last collection left them, as many as `words` has: the indexes that old objects name.
    old: RefCell<Box<[Cell<u64>]>>,
}

impl HostMarks {
    pub(super) fn new() -> Self {
        let window = MarkWindow { base: Cell::new(0), len: Cell::new(0), cycles: Cell::new(0) };
        Self { window: Box::new(window), words: RefCell::new(Box::new([])), old: RefCell::new(Box::new([])) }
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

    /// Clears the bits that were set since the last collection, at the start of a minor one.
    pub(super) fn clear_young(&self) {
        for (word, old) in self.words.borrow().iter().zip(self.old.borrow().iter()) {
            word.set(old.get());
        }
    }

    /// Tells the host that a collection has set the bits, and keeps them for [`HostMarks::clear_young`]. Objects made from here on
    /// are young.
    pub(super) fn finish(&self) {
        for (word, old) in self.words.borrow().iter().zip(self.old.borrow().iter()) {
            old.set(word.get());
        }
        self.window.cycles.set(self.window.cycles.get().wrapping_add(1));
    }

    /// Makes room for the bits of at least `count` indexes. The bits move, and `budget` pays for the new ones.
    pub(super) fn grow(&self, budget: &Budget, count: usize) -> Result<(), OutOfMemory> {
        let mut words = self.words.borrow_mut();
        let mut old = self.old.borrow_mut();
        let before = words.len();
        let len = count.div_ceil(64);
        if len <= before {
            return Ok(());
        }
        // Two tables of 8 bytes a word.
        let bytes = len.checked_mul(16).ok_or(OutOfMemory)?;
        budget.charge(bytes)?;
        let (Some(grown), Some(grown_old)) = (Self::longer(&words, len), Self::longer(&old, len)) else {
            budget.refund(bytes);
            return Err(OutOfMemory);
        };
        *words = grown;
        *old = grown_old;
        budget.refund(before * 16);
        self.window.base.set(words.as_ptr() as usize);
        self.window.len.set(len * 64);
        Ok(())
    }

    /// Returns a copy of `words` with zeros up to `len` words, or `None` if there is no memory for it.
    fn longer(words: &[Cell<u64>], len: usize) -> Option<Box<[Cell<u64>]>> {
        let mut grown = Vec::new();
        grown.try_reserve_exact(len).ok()?;
        for word in words {
            grown.push(Cell::new(word.get()));
        }
        grown.resize_with(len, || Cell::new(0));
        Some(grown.into_boxed_slice())
    }
}
