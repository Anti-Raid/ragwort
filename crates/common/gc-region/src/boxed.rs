// The cast in `Backing::new` is the only unsafe code here.
#![allow(unsafe_code)]

use std::cell::Cell;
use std::ops::Range;

pub(crate) struct Backing(Box<[Cell<u64>]>);

impl Backing {
    pub(crate) fn new(len: usize) -> Option<Self> {
        // Safe Rust has no fallible zeroed allocation, and zero-filling a reserved allocation
        // would commit all of its pages. So this first checks that an allocation of this size
        // succeeds, and then makes a zeroed allocation. The system supplies zeroed memory
        // untouched and commits it lazily. If another thread takes the memory between the two
        // steps, the second allocation can still abort the process.
        Vec::<u64>::new().try_reserve_exact(len).ok()?;
        let zeroed: Box<[u64]> = vec![0; len].into_boxed_slice();
        // SAFETY: `Cell<u64>` is `repr(transparent)` over `u64`, so the slice has the same
        // layout, and the allocation is freed with the layout it was made with.
        Some(Self(unsafe { Box::from_raw(Box::into_raw(zeroed) as *mut [Cell<u64>]) }))
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    pub(crate) fn words(&self) -> &[Cell<u64>] {
        &self.0
    }

    pub(crate) fn release(&mut self, _range: Range<usize>) -> Range<usize> {
        0..0
    }

    pub(crate) fn releases() -> bool {
        false
    }
}
