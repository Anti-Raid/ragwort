//! Virtual-memory guarded word region for Wasm JIT linear memory bounds-check elision.
//!
//! Reserves `GUARD_RESERVATION_BYTES + GUARD_SIZE_BYTES` of `PROT_NONE` virtual address space and
//! enables `PROT_READ | PROT_WRITE` on only the leading `[0 .. len * 8)` bytes. Every byte past
//! `len * 8` up to the end of the reservation + guard stays `PROT_NONE`, so an out-of-bounds Wasm
//! load/store faults into Wasmtime's signal handler instead of needing a software bounds check.

#![allow(unsafe_code)]

use std::cell::Cell;
use std::marker::PhantomData;
use std::ops::Range;

use crate::mmap::os_page;

/// Virtual reservation size for a wasm32 linear memory (4 GiB).
pub const GUARD_RESERVATION_BYTES: usize = 1usize << 32;

/// Trailing `PROT_NONE` guard size past the 4 GiB reservation (32 MiB).
pub const GUARD_SIZE_BYTES: usize = 32 << 20;

/// A word region backed by a `PROT_READ | PROT_WRITE` prefix inside a `PROT_NONE` virtual
/// reservation of [`GUARD_RESERVATION_BYTES`] + [`GUARD_SIZE_BYTES`] bytes.
///
/// Like [`Region`](crate::Region), `GuardedRegion` is `Send` and `!Sync`.
pub struct GuardedRegion {
    base: *mut u8,
    /// Accessible word count (`len * 8` is a non-zero multiple of the OS page size and
    /// `<= reservation_bytes`).
    len: usize,
    reservation_bytes: usize,
    guard_bytes: usize,
    /// Makes the region `!Sync`, because [`GuardedRegion::words`] hands out `&[Cell<u64>]` through
    /// `&self`.
    _not_sync: PhantomData<Cell<()>>,
}

// SAFETY: `GuardedRegion` exclusively owns its anonymous mapping and is `!Sync`, so moving it to
// another thread cannot race with any view of its words.
unsafe impl Send for GuardedRegion {}

impl GuardedRegion {
    /// Creates a guarded region of `len` zeroed `u64` words.
    ///
    /// Returns `None` if `usize` is narrower than 64 bits, `len` is `0`, `len * 8` exceeds
    /// [`GUARD_RESERVATION_BYTES`], `len * 8` is not a whole multiple of the OS page size, or the
    /// OS rejects the mapping.
    pub fn new(len: usize) -> Option<Self> {
        if usize::BITS < 64 {
            return None;
        }
        let page = os_page()?;
        let rw_bytes = len.checked_mul(8)?;
        if rw_bytes == 0 || rw_bytes > GUARD_RESERVATION_BYTES || !rw_bytes.is_multiple_of(page) {
            return None;
        }
        let total_bytes = GUARD_RESERVATION_BYTES.checked_add(GUARD_SIZE_BYTES)?;
        let flags = libc::MAP_PRIVATE | libc::MAP_ANON | MAP_NORESERVE;
        #[allow(clippy::zero_ptr)]
        let hint = 0 as *mut libc::c_void;
        // SAFETY: `total_bytes > 0`; anonymous private `PROT_NONE` mapping reserves virtual address
        // space without committing physical memory or touching any existing mapping.
        let mapped = unsafe { libc::mmap(hint, total_bytes, libc::PROT_NONE, flags, -1, 0) };
        if mapped == libc::MAP_FAILED {
            return None;
        }
        // SAFETY: `mapped` is page-aligned and `[mapped, mapped + rw_bytes)` lies strictly within
        // the `total_bytes` mapping just created above.
        if unsafe { libc::mprotect(mapped, rw_bytes, libc::PROT_READ | libc::PROT_WRITE) } != 0 {
            // SAFETY: `mapped` and `total_bytes` are the exact mapping created by `mmap` above.
            let _ = unsafe { libc::munmap(mapped, total_bytes) };
            return None;
        }
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            // SAFETY: `[mapped, mapped + rw_bytes)` is a page-aligned range inside our mapping.
            let _ = unsafe { libc::madvise(mapped, rw_bytes, libc::MADV_NOHUGEPAGE) };
        }
        Some(Self {
            base: mapped.cast::<u8>(),
            len,
            reservation_bytes: GUARD_RESERVATION_BYTES,
            guard_bytes: GUARD_SIZE_BYTES,
            _not_sync: PhantomData,
        })
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Virtual reservation size in bytes (always [`GUARD_RESERVATION_BYTES`]).
    pub fn reservation_bytes(&self) -> usize {
        self.reservation_bytes
    }

    /// Trailing `PROT_NONE` guard size in bytes past the reservation (always [`GUARD_SIZE_BYTES`]).
    pub fn guard_bytes(&self) -> usize {
        self.guard_bytes
    }

    /// Returns the accessible `u64` words as `Cell`s.
    #[inline]
    pub fn words(&self) -> &[Cell<u64>] {
        // SAFETY: `[self.base, self.base + self.len * 8)` is page-aligned, zeroed, mapped
        // `PROT_READ | PROT_WRITE`, and lives as long as `self`. Every bit pattern is a valid
        // `u64`. `GuardedRegion` is `!Sync`, so views only alias on one thread, and `release`
        // requires `&mut self`.
        unsafe { std::slice::from_raw_parts(self.base.cast::<Cell<u64>>(), self.len) }
    }

    /// Returns the physical memory of the words in `range` to the system, keeping the words
    /// mapped `PROT_READ | PROT_WRITE` and leaving the trailing `PROT_NONE` guard untouched.
    pub fn release(&mut self, range: Range<usize>) -> Range<usize> {
        let Some(page) = os_page() else { return 0..0 };
        let lo = (range.start.min(self.len) * 8).next_multiple_of(page);
        let hi = range.end.min(self.len) * 8 / page * page;
        if lo >= hi {
            return 0..0;
        }
        // SAFETY: `lo` and `hi` are multiples of the OS page size, `lo < hi <= self.len * 8`,
        // and `&mut self` guarantees no view of `self.words()` is alive.
        let freed = unsafe { self.free_pages(lo, hi - lo) };
        if !freed {
            return 0..0;
        }
        lo / 8..hi / 8
    }

    /// # Safety
    ///
    /// `offset..offset + len` must be whole OS pages inside the `PROT_READ | PROT_WRITE` prefix
    /// `[0 .. self.len * 8)`, and no view of the words may be alive.
    #[cfg(any(target_os = "linux", target_os = "android"))]
    unsafe fn free_pages(&mut self, offset: usize, len: usize) -> bool {
        let at = self.base.wrapping_add(offset).cast::<libc::c_void>();
        // SAFETY: caller guarantees `at..at + len` is whole OS pages inside the RW prefix and no
        // view is alive. Pages stay mapped RW and read back as zero (or previous bytes on failure).
        unsafe { libc::madvise(at, len, libc::MADV_DONTNEED) == 0 }
    }

    /// # Safety
    ///
    /// `offset..offset + len` must be whole OS pages inside the `PROT_READ | PROT_WRITE` prefix
    /// `[0 .. self.len * 8)`, and no view of the words may be alive.
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    unsafe fn free_pages(&mut self, offset: usize, len: usize) -> bool {
        let at = self.base.wrapping_add(offset).cast::<libc::c_void>();
        let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_FIXED | MAP_NORESERVE;
        // SAFETY: caller guarantees `at..at + len` is whole OS pages inside the RW prefix and no
        // view is alive; replaced with fresh zeroed RW pages leaving the `PROT_NONE` tail intact.
        let mapped = unsafe { libc::mmap(at, len, libc::PROT_READ | libc::PROT_WRITE, flags, -1, 0) };
        if mapped != at {
            std::process::abort();
        }
        true
    }
}

impl Drop for GuardedRegion {
    fn drop(&mut self) {
        let total = self.reservation_bytes + self.guard_bytes;
        // SAFETY: `self.base` and `total` are the exact mapping created by `GuardedRegion::new`,
        // and no view of the words can outlive `&mut self` in `drop`.
        let _ = unsafe { libc::munmap(self.base.cast::<libc::c_void>(), total) };
    }
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "netbsd",
    target_os = "solaris",
    target_os = "illumos"
))]
const MAP_NORESERVE: libc::c_int = libc::MAP_NORESERVE;
#[cfg(not(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "netbsd",
    target_os = "solaris",
    target_os = "illumos"
)))]
const MAP_NORESERVE: libc::c_int = 0;
