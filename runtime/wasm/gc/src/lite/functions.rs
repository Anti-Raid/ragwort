//! The slots of the function table that belong to bytecode functions. A slot holds the generated function that enters the loop with the
//! arguments that the function takes ([`Support::call`]), so compiled code calls a bytecode function as any other one.

use std::ptr::NonNull;

use ragwort_common_types::gc::{Arena, OutOfMemory};
use ragwort_wasm_layout::Support;
use ragwort_wasm_layout::lite::{LiteBody, LiteSlots};

use crate::support::{support, table_copy, table_grow};

/// The slots that the table grows by at least.
const CHUNK: u32 = 64;

/// What the runtime knows about the slots, by their numbers.
#[derive(Default)]
pub(crate) struct Functions {
    bodies: Vec<Option<NonNull<LiteBody>>>,
    /// What each slot holds. [`Functions::fill`] needs it.
    entries: Vec<Option<Entry>>,
    /// The slot of the native variant of the function in each slot, or 0. Compiled code reads it, so it covers the slot of every closure.
    natives: Vec<u32>,
    /// Whether the loop notes which functions run the most.
    pub(super) watch: bool,
    /// The calls and loop rounds of the visits to the loop since the loop last looked. Visits that compiled code makes can all be too
    /// short for a look.
    pub(super) short: u32,
}

/// What a slot of a bytecode function holds.
#[derive(Clone, Copy)]
enum Entry {
    /// The generated function that enters the loop.
    Loop(Support),
    /// The compiled function of this slot, which runs in place of the bytecode.
    Compiled(u32),
}

impl Entry {
    fn slot(self) -> u32 {
        match self {
            Entry::Loop(entry) => support(entry),
            Entry::Compiled(slot) => slot,
        }
    }
}

impl Functions {
    /// Returns `count` slots that follow each other and that no function has, or `None` if the table cannot grow.
    pub(crate) fn take(count: u32) -> Option<LiteSlots> {
        if let Some(slots) = LiteSlots::take(count) {
            return Some(slots);
        }
        let wanted = count.max(CHUNK);
        let first = u32::try_from(table_grow(wanted)).ok()?;
        // The slots that are left over are free once `grown` is dropped.
        let mut grown = LiteSlots::grown(first, wanted);
        Some(grown.split(count))
    }

    /// Makes calls through the slots of `body` run it.
    pub(crate) fn publish(&mut self, body: &LiteBody) {
        let first = body.slots.first();
        let end = (first + body.slots.count()) as usize;
        if self.bodies.len() < end {
            self.bodies.resize(end, None);
            self.entries.resize(end, None);
        }
        if self.natives.len() < end {
            self.natives.resize(end, 0);
        }
        self.natives[first as usize..end].fill(0);
        self.bodies[first as usize..end].fill(Some(NonNull::from(body)));
        self.entries[first as usize..end].fill(None);
        for (slot, clause) in (first..).zip(&body.clauses) {
            self.enter(slot, Entry::Loop(clause.entered_through()));
        }
    }

    fn enter(&mut self, slot: u32, entry: Entry) {
        self.entries[slot as usize] = Some(entry);
        table_copy(slot, entry.slot());
    }

    /// Makes calls through the slots of `body` run compiled code. Slot `first` of the table has its first clause, and the later ones come before it.
    pub(super) fn replace(&mut self, body: &LiteBody, first: u32) {
        body.exact.set(u32::MAX);
        body.replaced.set(true);
        for (slot, from) in (body.slots.first()..).zip((0..=first).rev()).take(body.clauses.len()) {
            self.enter(slot, Entry::Compiled(from));
            // The closures that the function already has get the variant with it.
            self.natives[slot as usize] = self.natives.get(from as usize).copied().unwrap_or(0);
        }
    }

    /// Returns the address of the list of native variants.
    pub(crate) fn natives(&self) -> usize {
        self.natives.as_ptr() as usize
    }

    #[cfg(test)]
    pub(crate) fn native(&self, slot: u32) -> u32 {
        self.natives[slot as usize]
    }

    /// See [`Stacks::reserve_natives`](crate::coroutines::Stacks::reserve_natives).
    pub(crate) fn reserve_natives(&mut self, arena: &Arena, slots: usize) -> Result<(), OutOfMemory> {
        let len = self.natives.len();
        if slots <= len {
            return Ok(());
        }
        let grown = slots.max(len.saturating_mul(2));
        let bytes = (grown - len).checked_mul(size_of::<u32>()).ok_or(OutOfMemory)?;
        arena.charge_kept(bytes)?;
        if self.natives.try_reserve_exact(grown - len).is_err() {
            arena.refund_kept(bytes);
            return Err(OutOfMemory);
        }
        self.natives.resize(grown, 0);
        Ok(())
    }

    /// See [`Stacks::add_natives`](crate::coroutines::Stacks::add_natives).
    pub(crate) fn add_natives(&mut self, start: u32, len: u32, variants: &[(u32, u32)]) {
        // An earlier form may have had these slots.
        self.natives[start as usize..(start + len) as usize].fill(0);
        for &(function, native) in variants {
            self.natives[function as usize] = native;
        }
    }

    /// Returns the body of the function with slot `slot`, or `None` if that is a slot of compiled code. A closure of the function must be at
    /// hand.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) fn body<'gc>(&self, slot: u32) -> Option<&'gc LiteBody> {
        // SAFETY: the closure holds the code of the function, which owns the body. So the body is alive, and it has an allocation of its own
        // that never moves. A slot gets another function only once the body that had it is dropped, and `publish` runs for that one before
        // it has a closure. Compiled code never gets a slot that a bytecode function had, so a compiled closure finds no dropped body here.
        self.bodies.get(slot as usize)?.map(|body| unsafe { body.as_ref() })
    }

    /// Returns the body of the bytecode function with slot `slot`, one that has a frame.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) fn running<'gc>(&self, slot: u32) -> &'gc LiteBody {
        debug_assert!(self.body(slot).is_some());
        // SAFETY: as in `body`. Only a bytecode function has a frame of the loop, and `publish` gave its slot a body.
        unsafe { self.bodies.get_unchecked(slot as usize).unwrap_unchecked().as_ref() }
    }

    /// Fills the slots again, in a new table.
    pub(crate) fn fill(&self) {
        for (slot, entry) in (0..).zip(&self.entries) {
            if let Some(entry) = entry {
                table_copy(slot, entry.slot());
            }
        }
    }
}
