//! Which compiled modules a runtime has linked ([`LinkedModules`]), and how much code of them is dead ([`DeadCode`]).

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;


use crate::host::base::{BaseHost, RootSlot, records};
use crate::host::{Fault, Root, Roots};

/// Compiled code of scripts that nothing can run any more, which the engine still holds. See [`Host::dead_code`](crate::host::Host::dead_code).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct DeadCode {
    pub modules: usize,
    /// The bytes of their machine code. The engine's own tables for a module come on top.
    pub bytes: usize,
}

impl DeadCode {
    fn add(&mut self, module: &LinkedModule) {
        self.modules += 1;
        self.bytes += module.bytes;
    }
}

/// A form of a linked module.
#[derive(Clone, Debug)]
pub struct LinkedForm {
    /// The number of the form in its module, or `program_code.none` if the module has one form.
    pub init: u32,
    /// The form's program vector. The form's closures read it by its root slot, which the runtime sets to 0 once nothing can run the form.
    pub program: Root,
}

/// A linked module.
#[derive(Clone, Debug)]
pub struct LinkedModule {
    /// Its first slot of the shared function table.
    pub base: u32,
    /// How many slots it has.
    pub size: u32,
    /// The bytes of its machine code.
    pub bytes: usize,
    /// Its forms that are linked.
    pub forms: Vec<LinkedForm>,
}

impl LinkedModule {
    /// Returns the forms that something can still run, as their numbers and root slots.
    pub fn live(&self, host: &BaseHost<'_>, roots: &Roots) -> Result<Vec<(u32, RootSlot)>, Fault> {
        let mut live = Vec::new();
        for form in &self.forms {
            let slot = roots.slot(&form.program)?;
            if host.read_root(slot)?.word().bits() != 0 {
                live.push((form.init, slot));
            }
        }
        Ok(live)
    }
}

/// The slots of a function table that modules had and that are free again.
#[derive(Default)]
pub struct FreeSlots {
    /// Each range is a first slot and a count. They are in order, and no range touches the next one.
    ranges: Vec<(u32, u32)>,
}

impl FreeSlots {
    /// Takes `size` slots that follow each other, and returns the first one. `end` is the current size of the table: without a free range
    /// that is long enough, the slots start there, and the caller grows the table.
    pub fn take(&mut self, size: u32, end: u32) -> Result<u32, Fault> {
        if let Some(index) = self.ranges.iter().position(|&(_, free)| free >= size) {
            let (base, free) = self.ranges[index];
            if free == size {
                self.ranges.remove(index);
            } else {
                self.ranges[index] = (base + size, free - size);
            }
            return Ok(base);
        }
        end.checked_add(size).ok_or(Fault::OutOfMemory)?;
        Ok(end)
    }

    /// Gives back the `size` slots from `base` on, which [`FreeSlots::take`] returned. The table must have all of them.
    pub fn give_back(&mut self, base: u32, size: u32) {
        if size == 0 {
            return;
        }
        let index = self.ranges.partition_point(|&(other, _)| other < base);
        self.ranges.insert(index, (base, size));
        self.join(index);
        if index > 0 {
            self.join(index - 1);
        }
    }

    /// Joins the range at `index` with the one after it if they touch.
    fn join(&mut self, index: usize) {
        if let Some(&(next, more)) = self.ranges.get(index + 1)
            && self.ranges[index].0 + self.ranges[index].1 == next
        {
            self.ranges[index].1 += more;
            self.ranges.remove(index + 1);
        }
    }
}

/// The modules that a runtime has linked. It is part of the runtime's [`State`](crate::host::State).
pub struct LinkedModules {
    /// The slots of the shared function table that dead modules had.
    slots: RefCell<FreeSlots>,
    /// The linked modules that something can still run, by link number. No number is given out twice.
    known: RefCell<BTreeMap<u32, LinkedModule>>,
    next_link: Cell<u32>,
    /// What the runtime's count of collections was when [`LinkedModules::free_dead`] last looked for dead modules.
    collections: Cell<u32>,
    /// The code of the modules that [`LinkedModules::free_dead`] found and the engine still holds.
    dead: Cell<DeadCode>,
}

impl Default for LinkedModules {
    /// Creates the list of a runtime that has linked nothing.
    fn default() -> Self {
        Self {
            slots: RefCell::new(FreeSlots::default()),
            known: RefCell::new(BTreeMap::new()),
            next_link: Cell::new(0),
            collections: Cell::new(0),
            dead: Cell::new(DeadCode::default()),
        }
    }
}

impl LinkedModules {
    /// Returns how many modules are linked, without those that were found dead.
    pub fn count(&self) -> usize {
        self.known.borrow().len()
    }

    /// Returns the link numbers of the modules.
    pub fn numbers(&self) -> Vec<u32> {
        self.known.borrow().keys().copied().collect()
    }

    /// Returns a copy of what is known of module `link`.
    pub fn get(&self, link: u32) -> Result<LinkedModule, Fault> {
        self.known.borrow().get(&link).cloned().ok_or(Fault::Malformed)
    }

    /// Returns the first table slot of module `link`.
    pub fn base(&self, link: u32) -> Result<u32, Fault> {
        self.known.borrow().get(&link).map(|module| module.base).ok_or(Fault::Malformed)
    }

    /// Takes `size` table slots that follow each other for a module, and returns the first one. `end` is the current size of the table.
    ///
    /// The runtime grows the table for functions of its own, so the size must be read right before this. The caller then links the module
    /// before anything else runs.
    pub fn take_slots(&self, size: u32, end: u32) -> Result<u32, Fault> {
        self.slots.borrow_mut().take(size, end)
    }

    /// Gives back slots of [`LinkedModules::take_slots`] whose module was not linked. The table must have all of them.
    pub fn give_back(&self, base: u32, size: u32) {
        self.slots.borrow_mut().give_back(base, size);
    }

    /// Adds a module that was linked, and returns its link number.
    pub fn add(&self, module: LinkedModule) -> Result<u32, Fault> {
        let link = self.next_link.get();
        self.next_link.set(link.checked_add(1).ok_or(Fault::OutOfMemory)?);
        self.known.borrow_mut().insert(link, module);
        Ok(link)
    }

    /// Adds a form of module `link` that was linked.
    pub fn add_form(&self, link: u32, form: LinkedForm) {
        if let Some(module) = self.known.borrow_mut().get_mut(&link) {
            module.forms.push(form);
        }
    }

    /// Forgets the modules that nothing can run any more, so that other modules get their table slots, and returns their link numbers. Does
    /// nothing if the runtime has not collected since the last time.
    pub fn free_dead(&self, host: &BaseHost<'_>, roots: &Roots) -> Result<Vec<u32>, Fault> {
        let mut found = Vec::new();
        let collections = host.view_record::<records::ExternalMarks>()?.cycles();
        if self.collections.replace(collections) == collections {
            return Ok(found);
        }
        for (&link, module) in &*self.known.borrow() {
            if module.live(host, roots)?.is_empty() {
                found.push(link);
            }
        }
        let mut dead = self.dead.get();
        for link in &found {
            if let Some(module) = self.known.borrow_mut().remove(link) {
                dead.add(&module);
                self.slots.borrow_mut().give_back(module.base, module.size);
            }
        }
        self.dead.set(dead);
        Ok(found)
    }

    /// Returns the dead code that the engine still holds, as of the last full collection.
    pub fn dead(&self, host: &BaseHost<'_>, roots: &Roots) -> Result<DeadCode, Fault> {
        let mut dead = self.dead.get();
        for module in self.known.borrow().values() {
            if module.live(host, roots)?.is_empty() {
                dead.add(module);
            }
        }
        Ok(dead)
    }

    /// Returns the code of the modules that were found dead, which the engine no longer holds.
    pub fn take_dead(&self) -> DeadCode {
        self.dead.take()
    }
}
