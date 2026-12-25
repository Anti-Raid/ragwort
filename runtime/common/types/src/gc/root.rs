//! Roots that Rust code makes: [`Root`] keeps an object alive across mutations from outside the arena, and [`Kept`] keeps a
//! value alive inside one mutation.

use std::cell::{Cell, Ref, RefCell};
use std::fmt;
use std::marker::PhantomData;
use std::rc::Rc;

use crate::gc::{Gc, Mutation, Object, OutOfMemory, Value};

/// Bytes charged per root record.
pub(crate) const ROOT_COST: usize = 32;

/// Collector record for a rooted object. `word` is updated on evacuation; the arena drops the
/// record on the next GC once all [`Root`] clones are gone.
pub(crate) struct RootRecord {
    pub(crate) word: Cell<u64>,
}

/// Unbranded strong handle keeping an object alive across mutations (e.g., in a task).
/// Call [`Root::get`] inside a mutation to access it; once the last clone is dropped, the next GC can collect it.
pub struct Root<T> {
    arena: u64,
    record: Rc<RootRecord>,
    _marker: PhantomData<fn() -> T>,
}

impl<T> Clone for Root<T> {
    fn clone(&self) -> Self {
        Self { arena: self.arena, record: self.record.clone(), _marker: PhantomData }
    }
}

/// Error returned when a root is used with a different arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ForeignRoot;

impl fmt::Display for ForeignRoot {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("root belongs to a different arena")
    }
}

impl std::error::Error for ForeignRoot {}

impl<T: Object> Root<T> {
    pub fn new<'gc>(mc: &Mutation<'gc>, object: Gc<'gc, T>) -> Result<Self, OutOfMemory> {
        let meta = mc.heap.m;
        meta.budget.count_allocation()?;
        meta.budget.charge(ROOT_COST)?;
        let record = Rc::new(RootRecord { word: Cell::new(Value::object(mc, object).to_bits()) });
        meta.handles.borrow_mut().push(record.clone());
        Ok(Self { arena: meta.id, record, _marker: PhantomData })
    }

    pub fn get<'gc>(&self, mc: &Mutation<'gc>) -> Result<Gc<'gc, T>, ForeignRoot> {
        if self.arena != mc.heap.m.id {
            return Err(ForeignRoot);
        }
        Ok(Value::from_bits(self.record.word.get()).downcast(mc).expect("a root keeps its object"))
    }
}

/// The slots of [`Kept`] values, which the collector traces as roots. A slot holds a value word, or `0` when it is free.
pub(crate) struct KeptSlots {
    words: RefCell<Vec<Cell<u64>>>,
    free: RefCell<Vec<u32>>,
}

impl KeptSlots {
    pub(crate) fn new() -> Self {
        Self { words: RefCell::new(Vec::new()), free: RefCell::new(Vec::new()) }
    }

    /// Bytes that the table takes outside the region.
    pub(crate) fn bytes(&self) -> usize {
        self.words.borrow().capacity() * size_of::<Cell<u64>>() + self.free.borrow().capacity() * size_of::<u32>()
    }

    /// The value words, for the collector.
    pub(crate) fn words(&self) -> Ref<'_, Vec<Cell<u64>>> {
        self.words.borrow()
    }

    /// Stores `word` in a free slot (growing the table if needed) and returns its index.
    fn take(&self, word: u64) -> u32 {
        if let Some(slot) = self.free.borrow_mut().pop() {
            self.words.borrow()[slot as usize].set(word);
            return slot;
        }
        let mut words = self.words.borrow_mut();
        words.push(Cell::new(word));
        (words.len() - 1) as u32
    }

    fn release(&self, slot: u32) {
        self.words.borrow()[slot as usize].set(0);
        self.free.borrow_mut().push(slot);
    }
}

/// A value that a mutation keeps alive through the collections that run inside it. See [`Mutation::collect_nonmoving`].
///
/// It is a slot of the arena's table of kept values that is freed when the `Kept` is dropped. It cannot leave the mutation, so nothing moves
/// its value.
pub struct Kept<'gc> {
    table: &'gc KeptSlots,
    slot: u32,
    _brand: PhantomData<Value<'gc>>,
}

impl<'gc> Kept<'gc> {
    pub(crate) fn new(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Self, OutOfMemory> {
        let meta = mc.heap.m;
        let table = &meta.kept;
        // Growing the table allocates outside the region and is subject to the arena budget.
        if table.free.borrow().is_empty() {
            meta.budget.count_allocation()?;
            meta.budget.ensure(size_of::<Cell<u64>>())?;
        }
        Ok(Self { table, slot: table.take(value.to_bits()), _brand: PhantomData })
    }

    #[cfg(test)]
    pub(crate) fn get(&self) -> Value<'gc> {
        Value::from_bits(self.table.words.borrow()[self.slot as usize].get())
    }

    #[cfg(test)]
    pub(crate) fn set(&self, value: Value<'gc>) {
        self.table.words.borrow()[self.slot as usize].set(value.to_bits());
    }
}

impl Drop for Kept<'_> {
    fn drop(&mut self) {
        self.table.release(self.slot);
    }
}
