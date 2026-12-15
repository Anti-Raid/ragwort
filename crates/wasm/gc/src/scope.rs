//! The host's scope: slots where the host keeps the values that it holds inside a step, such as a host call's arguments and
//! the values that it makes or reads. A collection inside the step keeps them. See `ABI.md`, section 4.13.

use std::cell::Cell;

use ragwort_common_types::gc::{Kept, Mutation, OutOfMemory, Value};

use crate::{ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, OK, code, report_i32, with_arena_mut};

/// Where the host finds the scope's slots: in wasm32 three `u32`s, `base` at 0, `len` at 4 and `top` at 8. Slot `index` is
/// the value at `base + index * 8`. The host writes the slots below `len` and `top` in place, with no call. Only
/// [`grow_scope`], `gc_init` and `gc_reset` move the slots.
#[repr(C)]
pub(crate) struct ScopeWindow {
    base: Cell<usize>,
    len: Cell<usize>,
    /// The slots in use. Collections keep the values of slots `0..top`.
    top: Cell<usize>,
}

// The offsets that the host reads the scope window by. Only wasm32 has them: `usize` is wider elsewhere.
#[cfg(target_arch = "wasm32")]
const _: () = {
    assert!(std::mem::offset_of!(ScopeWindow, base) == ragwort_wasm_layout::SCOPE_BASE as usize);
    assert!(std::mem::offset_of!(ScopeWindow, len) == ragwort_wasm_layout::SCOPE_LEN as usize);
    assert!(std::mem::offset_of!(ScopeWindow, top) == ragwort_wasm_layout::SCOPE_TOP as usize);
};

/// The scope's slots and the window that shows them to the host.
pub(crate) struct Scope {
    /// Boxed so that its address stays the same while the runtime moves.
    window: Box<ScopeWindow>,
    slots: Box<[Cell<u64>]>,
}

impl Scope {
    pub(crate) fn new() -> Self {
        let scope = Self { window: Box::new(ScopeWindow { base: Cell::new(0), len: Cell::new(0), top: Cell::new(0) }), slots: Box::new([]) };
        scope.show();
        scope
    }

    /// Points the window at the slots, which move when they grow.
    fn show(&self) {
        self.window.base.set(self.slots.as_ptr() as usize);
        self.window.len.set(self.slots.len());
    }

    /// Empties the scope. A step's values are of no use after it, so the step's start and end call it.
    pub(crate) fn clear(&self) {
        self.window.top.set(0);
    }

    /// Keeps the values of the slots in use through the collections of this mutation. A `top` past the slots counts as
    /// all of them.
    pub(crate) fn keep<'gc>(&self, mc: &Mutation<'gc>, kept: &mut Vec<Kept<'gc>>) -> Result<(), OutOfMemory> {
        let top = self.window.top.get().min(self.slots.len());
        kept.reserve(top);
        for slot in &self.slots[..top] {
            kept.push(mc.keep(Value::from_bits(slot.get()))?);
        }
        Ok(())
    }
}

/// Returns the address of the `ScopeWindow` (`0` if uninitialized). It stays the same until `gc_init` or `gc_reset`; the
/// slots it shows move when they grow.
pub fn scope_window() -> u32 {
    // `base` is the window's first field, so its address is the window's.
    with_arena_mut(0, |rt| rt.scope.window.base.as_ptr() as usize as u32)
}

/// Grows the scope's slots to at least `len`, and to twice as many as before. The slots in use keep their values, and the
/// `ScopeWindow` shows where they moved. It never collects, so a value that the host holds while it grows the slots stays.
pub fn grow_scope(len: u32) -> i32 {
    with_arena_mut(-ERR_NOT_INITIALIZED, |rt| {
        let old = rt.scope.slots.len();
        let wanted = (len as usize).max(old.saturating_mul(2)).max(64);
        if wanted <= old {
            return report_i32(Ok(OK));
        }
        let mut grown = Vec::new();
        if grown.try_reserve_exact(wanted).is_err() {
            return report_i32(Err(ERR_OUT_OF_MEMORY));
        }
        // Growing copies every slot.
        if let Err(status) = rt.arena.mutate(|mc| mc.spend_work(old as u64).map_err(code)) {
            return report_i32(Err(status));
        }
        // The slots stay charged as long as the arena lives.
        if let Err(error) = rt.arena.charge_kept((wanted - old).saturating_mul(8)) {
            return report_i32(Err(code(error)));
        }
        for slot in rt.scope.slots.iter() {
            grown.push(Cell::new(slot.get()));
        }
        grown.resize(wanted, Cell::new(Value::FALSE.to_bits()));
        rt.scope.slots = grown.into_boxed_slice();
        rt.scope.show();
        report_i32(Ok(OK))
    })
}
