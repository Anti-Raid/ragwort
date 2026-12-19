//! What a sweep does with the lines it frees. With the test-only `poison` feature, it overwrites them with [`POISON`], so a
//! value read after its object died fails at once instead of finding the dead object intact.

use super::{Heap, Page};
#[cfg(feature = "poison")]
use super::{LINE, PAGE};

/// The word that the `poison` feature writes over every line a sweep frees. As a value it is a reference to an object at an
/// index past every region. As a header it gives a type number that only a program with over 30,000 types would reach (they
/// count down from `TYPES - 1`) and an item count of `u32::MAX`, so an object with it would end past every region.
#[cfg(feature = "poison")]
pub(crate) const POISON: u64 = 0xFFFF_FFFF_BAD0_7EA1;

impl<'a> Heap<'a> {
    /// Makes `lines`, the lines of page `index` that hold marked objects, the only ones the allocator skips. With `poison`,
    /// the lines that were in use until now and hold no marked object are overwritten first. A line that was already free and
    /// not claimed since was poisoned by an earlier sweep.
    #[inline]
    pub(super) fn settle_lines(self, index: usize, page: Page<'a>, lines: u128) {
        #[cfg(feature = "poison")]
        self.poison_lines(index, page.used().get() & !lines);
        #[cfg(not(feature = "poison"))]
        let _ = index;
        page.used().set(lines);
    }

    /// Writes [`POISON`] over each word of the lines `freed` of page `index`. Page 0 holds no object and stays as it is.
    #[cfg(feature = "poison")]
    fn poison_lines(self, index: usize, freed: u128) {
        if index == 0 {
            return;
        }
        let mut lines = freed;
        while lines != 0 {
            let line = lines.trailing_zeros() as usize;
            let start = index * PAGE + line * LINE;
            for word in self.words().get(start..start + LINE).unwrap_or(&[]) {
                word.set(POISON);
            }
            lines &= lines - 1;
        }
    }
}
