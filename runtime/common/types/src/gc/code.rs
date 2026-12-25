//! The forms of compiled programs that an arena knows, and whether anything can still run them.
//!
//! Compiled code reads its constants and its module from the program vector of its form, which a host root slot holds
//! ([`Arena::host_roots`](super::Arena::host_roots)). Such a slot is weak in a full collection: after marking, the collector sets the slot of
//! each form to 0 that nothing can run any more. Two things can run a form:
//!
//! - a procedure, whose object names a function of the form in a field of the kind [`slot::Function`](super::slot::Function);
//! - a record of a suspended coroutine or a continuation, which names the function that a return into it calls. The collector cannot read
//!   records, so the runtime reads them for it (see [`ReturnFinder`]).
//!
//! Code that runs may have neither, because its frames are on the native stack. So a collection that moves nothing keeps every form, and so
//! does one while a run is open (see [`Mutation::hold_code`]). A minor collection keeps every form as well.

use std::cell::Cell;

use super::budget::Budget;
use super::{Heap, Mutation, OutOfMemory, Value, Work};

/// The bytes that the budget counts for each form, besides those of its functions.
const FORM_COST: usize = 64;

/// The work in bytes that reading one record counts as.
const RECORD_WORK: usize = 32;

/// The code of one form of a program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Form {
    /// The number of its first function.
    pub start: u32,
    /// How many functions it has. Their numbers follow each other.
    pub len: u32,
    /// The host root slot that holds its program vector. No other form uses the slot.
    pub root: u32,
    /// The item of the program vector that holds its sites vector.
    pub sites: u32,
    /// The address of the cells of its table reads, or 0 if it has none.
    pub cells: u32,
}

/// Reports to `found` each function that a return into a record of `holder` calls. `holder` is a live object of a type with the attribute
/// `#[records]`. The runtime sets the finder with [`Mutation::set_return_finder`].
pub type ReturnFinder = for<'gc> fn(mc: &Mutation<'gc>, holder: Value<'gc>, found: &mut Returns<'_, 'gc>);

/// Marks the forms that the records of an object return into. See [`ReturnFinder`].
pub struct Returns<'a, 'gc> {
    heap: Heap<'gc>,
    work: &'a mut Work,
    lost: bool,
}

impl Returns<'_, '_> {
    /// Marks the form of function number `function`, if it has one.
    pub fn add(&mut self, function: u32) {
        self.heap.m.pay_later(RECORD_WORK);
        self.heap.mark_function(function, self.work);
    }

    /// Reports that the records cannot be read. The collection then keeps every form.
    pub fn lose(&mut self) {
        self.lost = true;
    }
}

#[derive(Clone, Copy)]
struct Known {
    form: Form,
    /// Whether the full collection that is running, or else the last one, found the form in use.
    marked: bool,
}

/// The forms that an arena knows.
#[derive(Default)]
pub(super) struct Forms {
    /// By form number. A free number has `None`.
    known: Vec<Option<Known>>,
    /// The free form numbers.
    free: Vec<u32>,
    /// By function number, one more than the number of the form that has the function, or 0.
    owners: Vec<u32>,
    /// One bit for each host root slot, set if the slot is that of a form.
    slots: Vec<u64>,
    /// How many known forms are not marked.
    unmarked: usize,
    /// The forms that collections dropped, until [`Arena::take_dead_forms`](super::Arena::take_dead_forms) takes them.
    dead: Vec<Form>,
    /// See [`Mutation::hold_code`].
    held: bool,
    finder: Option<ReturnFinder>,
}

impl Forms {
    fn number_of(&self, function: u32) -> Option<usize> {
        let owner = *self.owners.get(function as usize)?;
        owner.checked_sub(1).map(|number| number as usize)
    }

    fn form_of(&self, function: u32) -> Option<Form> {
        Some(self.known.get(self.number_of(function)?)?.as_ref()?.form)
    }

    /// Returns whether host root slot `slot` is that of a form.
    pub(super) fn has_slot(&self, slot: usize) -> bool {
        self.slots.get(slot / 64).is_some_and(|word| word >> (slot % 64) & 1 != 0)
    }

    /// Makes room for the owners of the functions below `end`. The budget pays for it.
    fn grow(&mut self, budget: &Budget, end: usize) -> Result<(), OutOfMemory> {
        let len = self.owners.len();
        if end <= len {
            return Ok(());
        }
        let grown = end.max(len.saturating_mul(2));
        let bytes = (grown - len).checked_mul(size_of::<u32>()).ok_or(OutOfMemory)?;
        budget.charge_outside(bytes)?;
        if self.owners.try_reserve_exact(grown - len).is_err() {
            budget.refund_outside(bytes);
            return Err(OutOfMemory);
        }
        self.owners.resize(grown, 0);
        Ok(())
    }

    /// Adds `form`, and returns the known forms that had some of its functions. They are forgotten.
    fn add(&mut self, budget: &Budget, form: Form) -> Result<Vec<Form>, OutOfMemory> {
        let end = form.start.checked_add(form.len).ok_or(OutOfMemory)?;
        self.grow(budget, end as usize)?;
        budget.charge_outside(FORM_COST)?;
        let mut replaced = Vec::new();
        for function in form.start..end {
            if let Some(number) = self.number_of(function)
                && let Some(known) = self.forget(budget, number)
            {
                replaced.push(known);
            }
        }
        let number = match self.free.pop() {
            Some(number) => number as usize,
            None => {
                self.known.push(None);
                self.known.len() - 1
            }
        };
        self.known[number] = Some(Known { form, marked: false });
        self.unmarked += 1;
        for function in form.start..end {
            self.owners[function as usize] = number as u32 + 1;
        }
        let slot = form.root as usize;
        if self.slots.len() <= slot / 64 {
            self.slots.resize(slot / 64 + 1, 0);
        }
        self.slots[slot / 64] |= 1 << (slot % 64);
        Ok(replaced)
    }

    /// Forgets the form numbered `number`. Its root slot is an ordinary one from here on.
    fn forget(&mut self, budget: &Budget, number: usize) -> Option<Form> {
        let known = self.known.get_mut(number)?.take()?;
        self.free.push(number as u32);
        if !known.marked {
            self.unmarked -= 1;
        }
        let form = known.form;
        for function in form.start..form.start + form.len {
            self.owners[function as usize] = 0;
        }
        let slot = form.root as usize;
        self.slots[slot / 64] &= !(1 << (slot % 64));
        budget.refund_outside(FORM_COST);
        Some(form)
    }

    /// Clears the marks, at the start of a full collection.
    pub(super) fn clear_marks(&mut self) {
        self.unmarked = 0;
        for known in self.known.iter_mut().flatten() {
            known.marked = false;
            self.unmarked += 1;
        }
    }

    /// Marks the form of `function`, and returns its root slot if it was not marked.
    fn mark(&mut self, function: u32) -> Option<u32> {
        let number = self.number_of(function)?;
        let known = self.known.get_mut(number)?.as_mut()?;
        if known.marked {
            return None;
        }
        known.marked = true;
        self.unmarked -= 1;
        Some(known.form.root)
    }

    /// Marks every form, and returns the root slots of those that were not marked.
    fn mark_all(&mut self) -> Vec<u32> {
        let mut roots = Vec::new();
        for known in self.known.iter_mut().flatten() {
            if !known.marked {
                known.marked = true;
                roots.push(known.form.root);
            }
        }
        self.unmarked = 0;
        roots
    }

    /// Drops each form that is not marked, and sets its slot in `roots` to 0.
    fn drop_unmarked(&mut self, budget: &Budget, roots: &[Cell<u64>]) {
        for number in 0..self.known.len() {
            if self.known[number].is_none_or(|known| known.marked) {
                continue;
            }
            let Some(form) = self.forget(budget, number) else { continue };
            if let Some(slot) = roots.get(form.root as usize) {
                slot.set(0);
            }
            self.dead.push(form);
        }
    }

    /// Returns every form, dead ones included.
    pub(super) fn all(&self) -> Vec<Form> {
        let mut forms = self.dead.clone();
        for known in self.known.iter().flatten() {
            forms.push(known.form);
        }
        forms
    }

    pub(super) fn take_dead(&mut self) -> Vec<Form> {
        std::mem::take(&mut self.dead)
    }

    /// The bytes that the lists take which the budget does not count form by form.
    pub(super) fn list_bytes(&self) -> usize {
        self.slots.capacity() * size_of::<u64>() + self.dead.capacity() * size_of::<Form>()
    }
}

impl<'a> Heap<'a> {
    /// Marks the form of function number `function` and what its root slot holds.
    pub(super) fn mark_function(self, function: u32, work: &mut Work) {
        let root = self.m.code.borrow_mut().mark(function);
        if let Some(root) = root {
            self.visit_host_root(root, work);
        }
    }

    fn visit_host_root(self, root: u32, work: &mut Work) {
        if let Some(slot) = self.m.host_roots.borrow().get(root as usize) {
            self.visit(slot, work);
        }
    }

    /// Settles which forms stay, once everything else is marked: marks those that a record returns into and drops the others, or marks them all
    /// while code runs. See the [module's docs](self).
    pub(super) fn settle_code(self, work: &mut Work) {
        let finder = self.m.code.borrow().finder;
        let mut kept = self.m.nonmoving.get() || self.m.code.borrow().held;
        let mut next = 0;
        // Marking a form can reach more coroutines and continuations, which `drain` adds to the list.
        while !kept && self.m.code.borrow().unmarked > 0 {
            let Some(&holder) = work.records.get(next) else { break };
            next += 1;
            kept = !self.mark_returns(finder, holder, work);
        }
        if !kept {
            self.m.code.borrow_mut().drop_unmarked(&self.m.budget, &self.m.host_roots.borrow());
            return;
        }
        let roots = self.m.code.borrow_mut().mark_all();
        for root in roots {
            self.visit_host_root(root, work);
        }
        self.finish_marking(work);
    }

    /// Marks the forms that the records of the object at `holder` return into, and all that they reach. Returns `false` if the records
    /// cannot be read.
    fn mark_returns(self, finder: Option<ReturnFinder>, holder: u32, work: &mut Work) -> bool {
        let Some(finder) = finder else { return false };
        let Some(value) = super::object_at(self.words(), holder) else { return false };
        let mc = Mutation::during_collection(self);
        let mut found = Returns { heap: self, work, lost: false };
        finder(&mc, value, &mut found);
        let lost = found.lost;
        self.finish_marking(work);
        !lost
    }
}

impl Mutation<'_> {
    /// Adds `form` to the forms that this arena knows. From here on its root slot is weak: see the [module's docs](self). Returns the known
    /// forms that had some of its functions, which are forgotten.
    ///
    /// The slot must hold the program vector already, and something that can run the form must be reachable before the next collection
    /// that can move objects.
    pub fn add_form(&self, form: Form) -> Result<Vec<Form>, OutOfMemory> {
        self.heap.m.code.borrow_mut().add(&self.heap.m.budget, form)
    }

    /// Returns the form that function number `function` belongs to.
    pub fn form_of(&self, function: u32) -> Option<Form> {
        self.heap.m.code.borrow().form_of(function)
    }

    /// Says whether a run is open, so that its frames may name functions that nothing else does. While one is, a full collection keeps every form.
    pub fn hold_code(&self, held: bool) {
        self.heap.m.code.borrow_mut().held = held;
    }

    /// Sets what reads records for the collector. Without it, a full collection keeps every form while an object with records is live.
    pub fn set_return_finder(&self, finder: ReturnFinder) {
        self.heap.m.code.borrow_mut().finder = Some(finder);
    }
}
