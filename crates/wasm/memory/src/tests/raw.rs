use std::panic::{AssertUnwindSafe, catch_unwind};

use super::*;

#[test]
fn arena_pointer_provenance_spans_entire_cell_slice() {
    let page: Vec<Cell<u64>> = (0..(WASM_PAGE_BYTES / 8)).map(|i| Cell::new(i as u64)).collect();
    let _armed = arm_memory(&page, WASM_PAGE_BYTES, 0, 0);
    let raw = PENDING_MEMORY.with(Cell::take).expect("armed");

    // Interleave raw pointer reads/writes (as Wasmtime's `LinearMemory` does) with safe `Cell`
    // reads/writes on the first, middle, and last words of the slice.
    for idx in [0usize, 17, page.len() - 1] {
        // SAFETY: `idx * 8 + 8 <= raw.byte_len`, 8-byte aligned, single-threaded `Cell<u64>`.
        unsafe {
            let word_ptr = raw.ptr.add(idx * 8).cast::<u64>();
            assert_eq!(word_ptr.read(), idx as u64);
            word_ptr.write(idx as u64 + 100);
        }
        assert_eq!(page[idx].get(), idx as u64 + 100);
        page[idx].set(idx as u64 + 200);
        // SAFETY: same bounds/alignment as above.
        unsafe {
            let word_ptr = raw.ptr.add(idx * 8).cast::<u64>();
            assert_eq!(word_ptr.read(), idx as u64 + 200);
        }
    }
}

#[test]
fn armed_slot_clears_on_drop_and_unwind() {
    let page: Vec<Cell<u64>> = vec![Cell::new(0); WASM_PAGE_BYTES / 8];
    let _ = catch_unwind(AssertUnwindSafe(|| {
        let _armed = arm_memory(&page, WASM_PAGE_BYTES, 0, 0);
        panic!("boom before take");
    }));
    assert!(PENDING_MEMORY.with(Cell::take).is_none());
}

#[test]
fn host_slot_borrows_non_static_context_and_reenters_safely() {
    struct Ctx<'a> {
        words: &'a [Cell<u64>],
        depth: Cell<usize>,
    }

    let words = [Cell::new(10u64), Cell::new(20u64)];
    let slot = HostSlot::empty();
    let ctx = Ctx { words: &words, depth: Cell::new(0) };

    {
        let _guard = slot.install(&ctx);
        // SAFETY: `slot` holds `&Ctx<'_>`.
        let out = unsafe {
            slot.with_borrowed::<Ctx<'_>, u64>(|c, s| {
                c.depth.set(c.depth.get() + 1);
                // While borrowed, a second borrow must see `None`.
                assert!(s.with_borrowed::<Ctx<'_>, ()>(|_, _| ()).is_none());
                c.words[0].set(c.words[0].get() + 5);
                // Re-enter by re-installing `c` for a nested call.
                let _inner = s.install(c);
                s.with_borrowed::<Ctx<'_>, u64>(|c2, _| {
                    c2.depth.set(c2.depth.get() + 1);
                    c2.words[1].set(c2.words[1].get() + c2.words[0].get());
                    c2.words[1].get()
                })
                .expect("inner borrow")
            })
        };
        assert_eq!(out, Some(35));
    }

    assert_eq!(ctx.depth.get(), 2);
    assert_eq!(words[0].get(), 15);
    assert_eq!(words[1].get(), 35);
    // After `_guard` drops, the slot must be empty again.
    // SAFETY: slot is null, so `with_borrowed` returns `None` without dereferencing.
    assert!(unsafe { slot.with_borrowed::<Ctx<'_>, ()>(|_, _| ()) }.is_none());
}

#[test]
fn host_slot_clears_cleanly_on_panic_inside_callback() {
    let slot = HostSlot::empty();
    let value = Cell::new(1u64);
    let _ = catch_unwind(AssertUnwindSafe(|| {
        let _guard = slot.install(&value);
        // SAFETY: `slot` holds `&Cell<u64>`.
        unsafe {
            let _ = slot.with_borrowed::<Cell<u64>, ()>(|v, _| {
                v.set(v.get() + 1);
                panic!("callback panic");
            });
        }
    }));
    assert_eq!(value.get(), 2);
    // SAFETY: `_guard` cleared `slot` during unwind.
    assert!(unsafe { slot.with_borrowed::<Cell<u64>, ()>(|_, _| ()) }.is_none());
}
