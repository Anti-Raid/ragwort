//! Which root slots of a runtime hold a value for the host.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::host::Fault;

use crate::host::base::RootSlot;

/// The root slots of one runtime that [`Host::root_slot`](crate::host::Host::root_slot) gives out.
///
/// Make one after `gc_init`, and pass it to every [`Host`](crate::host::Host) of that runtime.
#[derive(Debug)]
pub struct Roots {
    runtime: u64,
    slots: Rc<RefCell<Slots>>,
}

#[derive(Debug)]
struct Slots {
    /// The first slot that [`Roots`] gives out.
    first: u32,
    /// How many [`Root`]s share each slot from `first` on that was ever taken.
    counts: Vec<u64>,
    /// The slots that hold no value.
    free: Vec<u32>,
    /// The slots whose last [`Root`] was dropped. Each still holds its value, since a drop cannot reach the runtime's memory.
    dropped: Vec<u32>,
}

impl Slots {
    /// Returns the first slot that was never taken.
    fn next(&self) -> Option<u32> {
        self.first.checked_add(u32::try_from(self.counts.len()).ok()?)
    }

    fn count_of(&mut self, slot: RootSlot) -> Option<&mut u64> {
        self.counts.get_mut(slot.index().checked_sub(self.first)? as usize)
    }
}

impl Roots {
    /// Creates a `Roots` that gives out the slots from `first` on. The slots below it are for other uses.
    pub fn new(first: RootSlot) -> Self {
        static RUNTIMES: AtomicU64 = AtomicU64::new(0);
        let slots = Slots { first: first.index(), counts: Vec::new(), free: Vec::new(), dropped: Vec::new() };
        Self { runtime: RUNTIMES.fetch_add(1, Ordering::Relaxed), slots: Rc::new(RefCell::new(slots)) }
    }

    /// Takes a slot of a table of `count` slots, or returns `None` if they are all taken. The caller stores the value.
    pub fn take(&self, count: u32) -> Option<Root> {
        let mut slots = self.slots.borrow_mut();
        let reused = match slots.dropped.pop() {
            Some(index) => Some(index),
            None => slots.free.pop(),
        };
        let slot = match reused {
            Some(index) => RootSlot::new(index),
            None => {
                let next = slots.next()?;
                if next >= count {
                    return None;
                }
                slots.counts.push(0);
                RootSlot::new(next)
            }
        };
        *slots.count_of(slot)? = 1;
        Some(Root { runtime: self.runtime, slot, slots: Rc::clone(&self.slots) })
    }

    /// Returns the table size that a new slot needs when all are taken.
    pub fn wanted(&self) -> Result<u32, Fault> {
        self.slots.borrow().next().and_then(|next| next.checked_add(1)).ok_or(Fault::OutOfMemory)
    }

    /// Returns a slot whose last [`Root`] was dropped, if there is one. The caller clears it and then calls [`Roots::cleared`].
    #[inline]
    pub fn dropped(&self) -> Option<RootSlot> {
        self.slots.borrow().dropped.last().copied().map(RootSlot::new)
    }

    /// Makes the slot that [`Roots::dropped`] returned free to take again. It must hold no value now.
    pub fn cleared(&self) {
        let mut slots = self.slots.borrow_mut();
        if let Some(index) = slots.dropped.pop() {
            slots.free.push(index);
        }
    }

    /// Returns the slot of `root`, or [`Fault::WrongType`] if it belongs to another runtime.
    pub fn slot(&self, root: &Root) -> Result<RootSlot, Fault> {
        if root.runtime != self.runtime {
            return Err(Fault::WrongType);
        }
        Ok(root.slot)
    }
}

/// A value that a root slot keeps alive across steps and collections, until this handle and its clones are dropped.
///
/// The value can be collected once they are dropped and [`Host::clear_roots`](crate::host::Host::clear_roots) has run. A clone shares
/// the root slot, so making one needs no [`Host`](crate::host::Host) and costs the runtime nothing.
#[derive(Debug)]
pub struct Root {
    runtime: u64,
    slot: RootSlot,
    slots: Rc<RefCell<Slots>>,
}

impl Clone for Root {
    fn clone(&self) -> Self {
        if let Some(count) = self.slots.borrow_mut().count_of(self.slot) {
            *count += 1;
        }
        Self { runtime: self.runtime, slot: self.slot, slots: Rc::clone(&self.slots) }
    }
}

impl Drop for Root {
    fn drop(&mut self) {
        // No method of `Roots` keeps its borrow while a handle can be dropped, so this always succeeds.
        let Ok(mut slots) = self.slots.try_borrow_mut() else { return };
        let Some(count) = slots.count_of(self.slot) else { return };
        *count -= 1;
        if *count == 0 {
            slots.dropped.push(self.slot.index());
        }
    }
}
