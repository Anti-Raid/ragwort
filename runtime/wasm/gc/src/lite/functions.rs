//! The slots of the function table that belong to bytecode functions. A slot holds the generated function that enters the loop with the
//! arguments that the function takes ([`Support::call`]), so compiled code calls a bytecode function as any other one.

use std::ptr::NonNull;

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
    entries: Vec<Option<Support>>,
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
        self.bodies[first as usize..end].fill(Some(NonNull::from(body)));
        self.entries[first as usize..end].fill(None);
        for (slot, clause) in (first..).zip(&body.clauses) {
            let entry = clause.entered_through();
            self.entries[slot as usize] = Some(entry);
            table_copy(slot, support(entry));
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

    /// Fills the slots again, in a new table.
    pub(crate) fn fill(&self) {
        for (slot, entry) in (0..).zip(&self.entries) {
            if let Some(entry) = entry {
                table_copy(slot, support(*entry));
            }
        }
    }
}
