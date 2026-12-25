//! Unbranded handles that keep arena values alive across mutations from outside the arena.
//!
//! - [`Root`] / [`ValueRoot`]: allocate a shared `Rc` record per root (shared across clones).
//!   Best for long-lived roots such as loaded modules.
//! - [`Handle`]: uses a slot in the arena's root table so creating, cloning, and dropping avoid
//!   allocation. Best for short-lived values such as host call arguments.
//! - [`WeakHandle`]: uses a weak root-table slot and does not keep its target alive.

use std::cell::{Cell, Ref, RefCell};
use std::fmt;
use std::marker::PhantomData;
use std::rc::Rc;

use crate::gc::{Gc, Mutation, OBJECT, Object, OutOfMemory, TAG, Value};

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

/// Unbranded strong handle keeping any [`Value`] alive across mutations (like [`Root`] for arbitrary
/// values). Immediate (non-object) values are stored inline at no arena cost.
#[derive(Clone)]
pub struct ValueRoot {
    arena: u64,
    held: Held,
}

#[derive(Clone)]
enum Held {
    Word(u64),
    Record(Rc<RootRecord>),
}

impl ValueRoot {
    pub fn new<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Self, OutOfMemory> {
        let (meta, word) = (mc.heap.m, value.to_bits());
        if word & TAG != OBJECT {
            return Ok(Self { arena: meta.id, held: Held::Word(word) });
        }
        meta.budget.count_allocation()?;
        meta.budget.charge(ROOT_COST)?;
        let record = Rc::new(RootRecord { word: Cell::new(word) });
        meta.handles.borrow_mut().push(record.clone());
        Ok(Self { arena: meta.id, held: Held::Record(record) })
    }

    pub fn get<'gc>(&self, mc: &Mutation<'gc>) -> Result<Value<'gc>, ForeignRoot> {
        if self.arena != mc.heap.m.id {
            return Err(ForeignRoot);
        }
        Ok(Value::from_bits(match &self.held {
            Held::Word(word) => *word,
            Held::Record(record) => record.word.get(),
        }))
    }
}

/// Table of strong and weak root slots shared by the arena and all [`Handle`] / [`WeakHandle`] instances.
///
/// Each slot holds a value word, or `0` when free; the collector marks strong slots and updates words on evacuation.
pub(crate) struct RootTable {
    /// Arena ID owning this table.
    arena: u64,
    /// Strong handle slots traced as GC roots.
    strong: Slots,
    /// Weak handle slots; not traced as roots and cleared to `0` when their target is collected.
    weak: Slots,
    /// Slots of [`Kept`] values, traced as roots. They live only within one mutation.
    kept: Slots,
}

/// Free-list-managed slot array holding value words (or `0` when free or cleared).
struct Slots {
    cells: RefCell<Cells>,
    free: RefCell<Vec<u32>>,
}

/// The two arrays of a slot table, of one length. They are behind one `RefCell`, so a handle borrows once to read both.
struct Cells {
    words: Vec<Cell<u64>>,
    /// For each slot, the number of handles that share it with the first one. A free slot has `0`.
    shares: Vec<Cell<u16>>,
}

impl Slots {
    /// Bytes that one more slot takes outside the region.
    const SLOT_BYTES: usize = size_of::<Cell<u64>>() + size_of::<Cell<u16>>();

    fn new() -> Self {
        Self { cells: RefCell::new(Cells { words: Vec::new(), shares: Vec::new() }), free: RefCell::new(Vec::new()) }
    }

    fn bytes(&self) -> usize {
        let cells = self.cells.borrow();
        cells.words.capacity() * size_of::<Cell<u64>>() + cells.shares.capacity() * size_of::<Cell<u16>>() + self.free.borrow().capacity() * size_of::<u32>()
    }

    /// Number of slots in use.
    fn used(&self) -> usize {
        self.cells.borrow().words.len() - self.free.borrow().len()
    }

    /// The value words, for the collector.
    fn words(&self) -> Ref<'_, Vec<Cell<u64>>> {
        Ref::map(self.cells.borrow(), |cells| &cells.words)
    }

    /// Stores `word` in a free slot (growing the table if needed) and returns its index.
    fn take(&self, word: u64) -> u32 {
        if let Some(slot) = self.free.borrow_mut().pop() {
            self.cells.borrow().words[slot as usize].set(word);
            return slot;
        }
        let mut cells = self.cells.borrow_mut();
        cells.words.push(Cell::new(word));
        cells.shares.push(Cell::new(0));
        (cells.words.len() - 1) as u32
    }

    /// Adds a handle to `slot` and returns the slot of that handle. A slot shared [`u16::MAX`] times is full: the handle
    /// then takes a slot of its own with the same word.
    fn share(&self, slot: u32) -> u32 {
        let cells = self.cells.borrow();
        let shares = &cells.shares[slot as usize];
        if let Some(more) = shares.get().checked_add(1) {
            shares.set(more);
            return slot;
        }
        let word = cells.words[slot as usize].get();
        drop(cells);
        self.take(word)
    }

    fn word(&self, slot: u32) -> u64 {
        self.cells.borrow().words[slot as usize].get()
    }

    /// Drops one handle of `slot`. The last one frees the slot.
    fn release(&self, slot: u32) {
        let cells = self.cells.borrow();
        let shares = &cells.shares[slot as usize];
        if shares.get() > 0 {
            shares.set(shares.get() - 1);
            return;
        }
        cells.words[slot as usize].set(0);
        self.free.borrow_mut().push(slot);
    }
}

impl RootTable {
    pub(crate) fn new(arena: u64) -> Self {
        Self { arena, strong: Slots::new(), weak: Slots::new(), kept: Slots::new() }
    }

    /// Strong handle slots for GC tracing.
    pub(crate) fn slots(&self) -> Ref<'_, Vec<Cell<u64>>> {
        self.strong.words()
    }

    /// Slots of [`Kept`] values for GC tracing.
    pub(crate) fn kept_slots(&self) -> Ref<'_, Vec<Cell<u64>>> {
        self.kept.words()
    }

    /// Weak handle slots for GC clearing and fixup.
    pub(crate) fn weak_slots(&self) -> Ref<'_, Vec<Cell<u64>>> {
        self.weak.words()
    }

    /// Out-of-region bytes currently used by this table.
    pub(crate) fn bytes(&self) -> usize {
        self.strong.bytes() + self.weak.bytes() + self.kept.bytes()
    }

    /// Number of strong handles: one for each slot in use, and one for each handle that shares a slot.
    pub(crate) fn held(&self) -> usize {
        let mut handles = self.strong.used();
        for shares in self.strong.cells.borrow().shares.iter() {
            handles += usize::from(shares.get());
        }
        handles
    }

    /// Number of strong and of weak slots in use.
    #[cfg(test)]
    pub(crate) fn used(&self) -> (usize, usize) {
        (self.strong.used(), self.weak.used())
    }
}

/// A value that a mutation keeps alive through the collections that run inside it. See [`Mutation::collect_nonmoving`].
///
/// It is a slot of the arena's root table that is freed when the `Kept` is dropped. It cannot leave the mutation, so nothing moves
/// its value, and [`Kept::set`] can replace the value as an operation goes on.
pub struct Kept<'gc> {
    table: &'gc RootTable,
    slot: u32,
    _brand: PhantomData<Value<'gc>>,
}

impl<'gc> Kept<'gc> {
    pub(crate) fn new(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Self, OutOfMemory> {
        let meta = mc.heap.m;
        let table: &'gc RootTable = &meta.rooted;
        // Growing the table allocates outside the region and is subject to the arena budget.
        if table.kept.free.borrow().is_empty() {
            meta.budget.count_allocation()?;
            meta.budget.ensure(Slots::SLOT_BYTES)?;
        }
        Ok(Self { table, slot: table.kept.take(value.to_bits()), _brand: PhantomData })
    }

    #[inline]
    pub fn get(&self) -> Value<'gc> {
        Value::from_bits(self.table.kept.word(self.slot))
    }

    #[inline]
    pub fn set(&self, value: Value<'gc>) {
        self.table.kept.cells.borrow().words[self.slot as usize].set(value.to_bits());
    }
}

impl Drop for Kept<'_> {
    fn drop(&mut self) {
        self.table.kept.release(self.slot);
    }
}

/// Unbranded strong handle backed by a slot in the arena's root table.
///
/// Creating a handle reuses a free slot without allocating (growing only when full). Clones share
/// the slot, which is freed when the last one is dropped; immediate values are stored inline without taking a slot.
///
/// Call [`Handle::get`] inside a mutation to access the value. Object handles are rejected by other arenas.
pub struct Handle {
    /// Owning arena's root table, or `None` for immediate values.
    table: Option<Rc<RootTable>>,
    /// Slot index (for objects) or raw value word (for immediates).
    word: u64,
}

impl Handle {
    pub fn new<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Self, OutOfMemory> {
        let (meta, word) = (mc.heap.m, value.to_bits());
        if word & TAG != OBJECT {
            return Ok(Self { table: None, word });
        }
        let table = &meta.rooted;
        // Growing the table allocates outside the region and is subject to the arena budget.
        if table.strong.free.borrow().is_empty() {
            meta.budget.count_allocation()?;
            meta.budget.ensure(Slots::SLOT_BYTES)?;
        }
        Ok(Self { table: Some(table.clone()), word: u64::from(table.strong.take(word)) })
    }

    /// Returns the rooted value, or [`ForeignRoot`] if the object belongs to another arena.
    #[inline]
    pub fn get<'gc>(&self, mc: &Mutation<'gc>) -> Result<Value<'gc>, ForeignRoot> {
        let Some(table) = &self.table else { return Ok(Value::from_bits(self.word)) };
        if table.arena != mc.heap.m.id {
            return Err(ForeignRoot);
        }
        Ok(Value::from_bits(table.strong.word(self.word as u32)))
    }

    /// Creates a [`WeakHandle`] to the same value without keeping it alive.
    pub fn downgrade(&self) -> WeakHandle {
        match &self.table {
            Some(table) => WeakHandle { table: Some(table.clone()), word: u64::from(table.weak.take(table.strong.word(self.word as u32))) },
            None => WeakHandle { table: None, word: self.word },
        }
    }

    /// Returns `true` if the value is a heap object (stored in the root table rather than inline).
    pub fn is_object(&self) -> bool {
        self.table.is_some()
    }

    /// Returns the current value word (updated on GC evacuation for objects).
    fn current(&self) -> u64 {
        match &self.table {
            Some(table) => table.strong.word(self.word as u32),
            None => self.word,
        }
    }
}

impl Clone for Handle {
    /// Clones the handle. For objects, the clone shares the root-table slot.
    fn clone(&self) -> Self {
        match &self.table {
            Some(table) => Self { table: Some(table.clone()), word: u64::from(table.strong.share(self.word as u32)) },
            None => Self { table: None, word: self.word },
        }
    }
}

impl Drop for Handle {
    fn drop(&mut self) {
        if let Some(table) = &self.table {
            table.strong.release(self.word as u32);
        }
    }
}

/// Unbranded weak handle that does not keep its target alive; once collected, lookups return `None`.
///
/// Call [`WeakHandle::upgrade`] to obtain a strong [`Handle`] while alive. Immediate values never
/// die and always upgrade.
///
/// # Avoiding reference cycles
///
/// A strong [`Handle`] owned by an arena object (e.g., a host function stored in a table holding a
/// handle to that table) creates an uncollectable cycle. Store a `WeakHandle` instead and upgrade
/// it only while in use.
pub struct WeakHandle {
    /// Owning arena's root table, or `None` for immediate values.
    table: Option<Rc<RootTable>>,
    /// Weak slot index (for objects) or raw value word (for immediates).
    word: u64,
}

impl WeakHandle {
    /// Creates a weak handle of `value`. It takes a weak slot only, so nothing keeps the object alive on its account.
    pub fn new<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Self, OutOfMemory> {
        let (meta, word) = (mc.heap.m, value.to_bits());
        if word & TAG != OBJECT {
            return Ok(Self { table: None, word });
        }
        let table = &meta.rooted;
        // Growing the table allocates outside the region and is subject to the arena budget.
        if table.weak.free.borrow().is_empty() {
            meta.budget.count_allocation()?;
            meta.budget.ensure(Slots::SLOT_BYTES)?;
        }
        Ok(Self { table: Some(table.clone()), word: u64::from(table.weak.take(word)) })
    }

    /// Upgrades to a strong [`Handle`] without needing a mutation, or returns `None` if collected.
    pub fn upgrade(&self) -> Option<Handle> {
        let Some(table) = &self.table else { return Some(Handle { table: None, word: self.word }) };
        let word = table.weak.word(self.word as u32);
        if word == 0 {
            return None;
        }
        Some(Handle { table: Some(table.clone()), word: u64::from(table.strong.take(word)) })
    }

    /// Returns the value, `None` if collected, or [`ForeignRoot`] if it belongs to another arena.
    pub fn get<'gc>(&self, mc: &Mutation<'gc>) -> Result<Option<Value<'gc>>, ForeignRoot> {
        let Some(table) = &self.table else { return Ok(Some(Value::from_bits(self.word))) };
        if table.arena != mc.heap.m.id {
            return Err(ForeignRoot);
        }
        let word = table.weak.word(self.word as u32);
        if word == 0 {
            Ok(None)
        } else {
            Ok(Some(Value::from_bits(word)))
        }
    }
}

impl Clone for WeakHandle {
    /// Clones the weak handle. For objects, the clone shares the weak slot.
    fn clone(&self) -> Self {
        match &self.table {
            Some(table) => Self { table: Some(table.clone()), word: u64::from(table.weak.share(self.word as u32)) },
            None => Self { table: None, word: self.word },
        }
    }
}

impl Drop for WeakHandle {
    fn drop(&mut self) {
        if let Some(table) = &self.table {
            table.weak.release(self.word as u32);
        }
    }
}

impl fmt::Debug for WeakHandle {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.table {
            Some(table) => formatter.debug_struct("WeakHandle").field("arena", &table.arena).field("slot", &self.word).finish(),
            None => formatter.debug_struct("WeakHandle").field("word", &self.word).finish(),
        }
    }
}

/// Compares handles by `eq?` identity (same object in the same arena, or identical immediate word) without reading the heap.
impl PartialEq for Handle {
    fn eq(&self, other: &Self) -> bool {
        match (&self.table, &other.table) {
            (Some(first), Some(second)) => first.arena == second.arena && self.current() == other.current(),
            (None, None) => self.word == other.word,
            _ => false,
        }
    }
}

impl Eq for Handle {}

impl fmt::Debug for Handle {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.table {
            Some(table) => formatter.debug_struct("Handle").field("arena", &table.arena).field("slot", &self.word).finish(),
            None => formatter.debug_struct("Handle").field("word", &self.word).finish(),
        }
    }
}

