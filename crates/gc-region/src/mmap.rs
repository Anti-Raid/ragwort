#![allow(unsafe_code)]

use std::cell::Cell;
use std::ops::Range;
use std::sync::OnceLock;

use memmap2::{MmapOptions, MmapRaw};

pub(crate) struct Backing {
    map: MmapRaw,
    len: usize,
}

impl Backing {
    pub(crate) fn new(len: usize) -> Option<Self> {
        let bytes = len.checked_mul(8)?.max(8);
        // Most of the region is never touched, so the mapping reserves no swap. Many regions
        // can then exist on a system that limits committed memory.
        let map = MmapRaw::from(MmapOptions::new().len(bytes).no_reserve_swap().map_anon().ok()?);
        // With transparent huge pages, Linux can back a touched part of the region with a 2 MB page. An arena uses its region a few
        // pages at a time, so that would multiply its memory. The advice only affects memory use, so a failure is ignored.
        #[cfg(any(target_os = "linux", target_os = "android"))]
        let _ = map.advise(memmap2::Advice::NoHugePage);
        Some(Self { map, len })
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn words(&mut self) -> &[Cell<u64>] {
        // SAFETY: the mapping is `len` words, aligned to an OS page, zeroed, readable and
        // writable, and lives as long as `self`. Every bit pattern is a valid `u64`, and `Cell`
        // makes writes through the shared view sound.
        unsafe { std::slice::from_raw_parts(self.map.as_mut_ptr().cast::<Cell<u64>>(), self.len) }
    }

    pub(crate) fn release(&mut self, range: Range<usize>) -> Range<usize> {
        let Some(page) = os_page() else { return 0..0 };
        let lo = (range.start.min(self.len) * 8).next_multiple_of(page);
        let hi = range.end.min(self.len) * 8 / page * page;
        if lo >= hi || !self.free_pages(lo, hi - lo) {
            return 0..0;
        }
        lo / 8..hi / 8
    }

    /// Frees the pages immediately and leaves zeroed pages in their place. Returns whether the pages were freed.
    #[cfg(any(target_os = "linux", target_os = "android"))]
    fn free_pages(&mut self, offset: usize, len: usize) -> bool {
        // SAFETY: `&mut self` means that no view of the words is alive. The pages stay mapped.
        // They read back as zero, or as their previous contents if the advice fails. Both are valid `u64`s.
        unsafe { self.map.unchecked_advise_range(memmap2::UncheckedAdvice::DontNeed, offset, len) }.is_ok()
    }

    /// Outside Linux, `DontNeed` needn't free the pages: macOS and the BSDs keep anonymous
    /// pages after it. So fresh zeroed pages are mapped over them instead, as wasmtime does.
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    fn free_pages(&mut self, offset: usize, len: usize) -> bool {
        let at = self.map.as_mut_ptr().wrapping_add(offset);
        let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_FIXED | MAP_NORESERVE;
        // SAFETY: `&mut self` means no view of the words is alive, and the range is whole OS
        // pages inside the mapping, replaced by zeroed pages with the same access.
        let mapped = unsafe { libc::mmap(at.cast(), len, libc::PROT_READ | libc::PROT_WRITE, flags, -1, 0) };
        if mapped != at.cast() {
            // A failed fixed mapping may have unmapped the range, and the words must stay
            // readable.
            std::process::abort();
        }
        true
    }

    pub(crate) fn releases() -> bool {
        os_page().is_some()
    }
}

/// The `MAP_NORESERVE` flag, on the systems that have it. With it, the pages that are mapped over
/// released pages reserve no swap either, like the rest of the region.
#[cfg(any(target_vendor = "apple", target_os = "netbsd", target_os = "solaris", target_os = "illumos"))]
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

fn os_page() -> Option<usize> {
    static PAGE: OnceLock<Option<usize>> = OnceLock::new();
    *PAGE.get_or_init(|| {
        // SAFETY: `sysconf` only reads a system setting.
        let size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        usize::try_from(size).ok().filter(|bytes| bytes.is_power_of_two() && *bytes >= 8)
    })
}

/// Returns the number of bytes that the system counts as held by the process. On macOS this is
/// the physical footprint, which excludes pages marked reusable. Elsewhere it is the resident set
/// size. Systems other than Linux, such as the BSDs, read it through `ps`, because they do not
/// always mount `/proc`.
#[cfg(test)]
pub(crate) fn held_bytes() -> usize {
    #[cfg(target_vendor = "apple")]
    {
        let mut info = std::mem::MaybeUninit::<libc::rusage_info_v2>::zeroed();
        // SAFETY: the buffer is a `rusage_info_v2`, the struct this flavor fills in.
        let ok = unsafe {
            libc::proc_pid_rusage(std::process::id() as i32, libc::RUSAGE_INFO_V2, info.as_mut_ptr().cast())
        };
        assert_eq!(ok, 0, "proc_pid_rusage failed");
        // SAFETY: the call succeeded, so it filled the struct in, and it was zeroed before.
        unsafe { info.assume_init() }.ri_phys_footprint as usize
    }
    #[cfg(any(target_os = "linux", target_os = "android"))]
    {
        let statm = std::fs::read_to_string("/proc/self/statm").expect("read statm");
        let pages: usize = statm.split_whitespace().nth(1).and_then(|field| field.parse().ok()).expect("statm");
        pages * os_page().expect("page size")
    }
    #[cfg(not(any(target_os = "linux", target_os = "android", target_vendor = "apple")))]
    {
        let pid = std::process::id().to_string();
        let ps = std::process::Command::new("ps").args(["-o", "rss=", "-p", &pid]).output().expect("run ps");
        let kib: usize = String::from_utf8_lossy(&ps.stdout).trim().parse().expect("ps rss");
        kib << 10
    }
}
