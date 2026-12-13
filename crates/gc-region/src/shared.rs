//! Reference-counted, single-threaded word region that can be shared between Ragwort's GC arena
//! and a long-lived Wasmtime linear memory without re-instantiating on every step.
//!
//! Only available with the `mmap` feature on Unix (outside Miri), because the mapping stays at a
//! fixed virtual address across [`SharedRegion::release`] and uses raw `mmap` memory rather than
//! `Box<[Cell<u64>]>`.

#![allow(unsafe_code)]

use std::cell::Cell;
use std::ops::Range;
use std::rc::Rc;

#[cfg(feature = "guard-pages")]
use crate::guarded::{GUARD_RESERVATION_BYTES, GUARD_SIZE_BYTES};
use crate::mmap::os_page;

struct SharedInner {
    base: *mut u8,
    len: usize,
    reservation_bytes: usize,
    guard_bytes: usize,
    total_bytes: usize,
    /// Number of active external scopes (e.g. Wasm calls) currently accessing the mapping.
    active: Cell<usize>,
}

impl Drop for SharedInner {
    fn drop(&mut self) {
        // SAFETY: `self.base` and `self.total_bytes` are the exact anonymous mapping created by
        // `SharedRegion::new` / `SharedRegion::new_guarded`, and `Rc` guarantees no handle or
        // `words()` view can outlive `SharedInner`.
        let _ = unsafe { libc::munmap(self.base.cast::<libc::c_void>(), self.total_bytes) };
    }
}

/// Reference-counted (`!Send`, `!Sync`) word region backed by an anonymous `mmap`.
///
/// Cloning a `SharedRegion` keeps the underlying mapping alive until every owner (both the GC
/// arena and any long-lived Wasm store) is dropped. [`SharedRegion::release`] returns unused
/// physical pages to the OS without moving the base address, and refuses to run while any
/// [`ActiveGuard`] is alive.
#[derive(Clone)]
pub struct SharedRegion(Rc<SharedInner>);

/// RAII guard marking a [`SharedRegion`] as actively accessed by an external runtime (such as a
/// running Wasm call) so [`SharedRegion::release`] cannot run concurrently with it.
pub struct ActiveGuard<'a> {
    inner: &'a SharedInner,
}

impl Drop for ActiveGuard<'_> {
    fn drop(&mut self) {
        self.inner.active.set(self.inner.active.get() - 1);
    }
}

impl SharedRegion {
    /// Creates an unguarded shared region of `len` zeroed `u64` words.
    pub fn new(len: usize) -> Option<Self> {
        let rw_bytes = len.checked_mul(8)?.max(8);
        let flags = libc::MAP_PRIVATE | libc::MAP_ANON | MAP_NORESERVE;
        #[allow(clippy::zero_ptr)]
        let hint = 0 as *mut libc::c_void;
        // SAFETY: `rw_bytes >= 8`; anonymous private mapping does not touch existing mappings.
        let mapped = unsafe { libc::mmap(hint, rw_bytes, libc::PROT_READ | libc::PROT_WRITE, flags, -1, 0) };
        if mapped == libc::MAP_FAILED {
            return None;
        }
        #[cfg(any(target_os = "linux", target_os = "android"))]
        {
            // SAFETY: `[mapped, mapped + rw_bytes)` is the mapping just created above.
            let _ = unsafe { libc::madvise(mapped, rw_bytes, libc::MADV_NOHUGEPAGE) };
        }
        Some(Self(Rc::new(SharedInner {
            base: mapped.cast::<u8>(),
            len,
            reservation_bytes: 0,
            guard_bytes: 0,
            total_bytes: rw_bytes,
            active: Cell::new(0),
        })))
    }

    /// Creates a guard-paged shared region of `len` zeroed `u64` words inside a
    /// [`GUARD_RESERVATION_BYTES`] + [`GUARD_SIZE_BYTES`] `PROT_NONE` virtual reservation.
    ///
    /// Returns `None` if `usize` is narrower than 64 bits, `len` is `0`, `len * 8` exceeds
    /// [`GUARD_RESERVATION_BYTES`], `len * 8` is not a whole multiple of the OS page size, or the
    /// OS rejects the mapping.
    #[cfg(feature = "guard-pages")]
    pub fn new_guarded(len: usize) -> Option<Self> {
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
        Some(Self(Rc::new(SharedInner {
            base: mapped.cast::<u8>(),
            len,
            reservation_bytes: GUARD_RESERVATION_BYTES,
            guard_bytes: GUARD_SIZE_BYTES,
            total_bytes,
            active: Cell::new(0),
        })))
    }

    pub fn len(&self) -> usize {
        self.0.len
    }

    pub fn is_empty(&self) -> bool {
        self.0.len == 0
    }

    /// Virtual reservation size in bytes (`0` for unguarded, `4 GiB` for guarded).
    pub fn reservation_bytes(&self) -> usize {
        self.0.reservation_bytes
    }

    /// Trailing `PROT_NONE` guard size in bytes (`0` for unguarded, `32 MiB` for guarded).
    pub fn guard_bytes(&self) -> usize {
        self.0.guard_bytes
    }

    /// Returns whether this region has a trailing `PROT_NONE` guard reservation.
    pub fn is_guarded(&self) -> bool {
        self.0.guard_bytes > 0
    }

    /// Marks the region as actively accessed by an external runtime until the guard drops.
    pub fn enter_active(&self) -> ActiveGuard<'_> {
        let next = self.0.active.get().checked_add(1).expect("active guard count overflow");
        self.0.active.set(next);
        ActiveGuard { inner: &self.0 }
    }

    /// Returns the accessible `u64` words as `Cell`s.
    #[inline]
    pub fn words(&self) -> &[Cell<u64>] {
        // SAFETY: `[base, base + len * 8)` is page-aligned, zeroed, mapped `PROT_READ | PROT_WRITE`,
        // and lives as long as `self`. Every bit pattern is a valid `u64`. `SharedRegion` is
        // `!Send + !Sync`, so all views are single-threaded.
        unsafe { std::slice::from_raw_parts(self.0.base.cast::<Cell<u64>>(), self.0.len) }
    }

    /// Returns the physical memory of the words in `range` to the system, keeping the words
    /// mapped `PROT_READ | PROT_WRITE` at the same virtual addresses.
    ///
    /// Does nothing (and asserts in debug builds) if any [`ActiveGuard`] is currently alive.
    pub fn release(&self, range: Range<usize>) -> Range<usize> {
        if self.0.active.get() != 0 {
            debug_assert_eq!(self.0.active.get(), 0, "ragwort-gc-region: release called while SharedRegion is active");
            return 0..0;
        }
        let Some(page) = os_page() else { return 0..0 };
        let lo = (range.start.min(self.0.len) * 8).next_multiple_of(page);
        let hi = range.end.min(self.0.len) * 8 / page * page;
        if lo >= hi {
            return 0..0;
        }
        // SAFETY: `lo` and `hi` are multiples of the OS page size, `lo < hi <= self.0.len * 8`,
        // `SharedRegion` is single-threaded, and no `ActiveGuard` is active.
        let freed = unsafe { self.free_pages(lo, hi - lo) };
        if !freed {
            return 0..0;
        }
        lo / 8..hi / 8
    }

    /// # Safety
    ///
    /// `offset..offset + len` must be whole OS pages inside the `PROT_READ | PROT_WRITE` prefix
    /// `[0 .. self.0.len * 8)`, and no external runtime may be concurrently accessing the pages.
    #[cfg(any(target_os = "linux", target_os = "android"))]
    unsafe fn free_pages(&self, offset: usize, len: usize) -> bool {
        let at = self.0.base.wrapping_add(offset).cast::<libc::c_void>();
        // SAFETY: caller guarantees `at..at + len` is whole OS pages inside the RW prefix. Pages
        // stay mapped RW and read back as zero (or previous bytes on failure).
        unsafe { libc::madvise(at, len, libc::MADV_DONTNEED) == 0 }
    }

    /// # Safety
    ///
    /// `offset..offset + len` must be whole OS pages inside the `PROT_READ | PROT_WRITE` prefix
    /// `[0 .. self.0.len * 8)`, and no external runtime may be concurrently accessing the pages.
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    unsafe fn free_pages(&self, offset: usize, len: usize) -> bool {
        let at = self.0.base.wrapping_add(offset).cast::<libc::c_void>();
        let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_FIXED | MAP_NORESERVE;
        // SAFETY: caller guarantees `at..at + len` is whole OS pages inside the RW prefix; replaced
        // with fresh zeroed RW pages at the same virtual address, leaving any `PROT_NONE` tail intact.
        let mapped = unsafe { libc::mmap(at, len, libc::PROT_READ | libc::PROT_WRITE, flags, -1, 0) };
        if mapped != at {
            std::process::abort();
        }
        true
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
