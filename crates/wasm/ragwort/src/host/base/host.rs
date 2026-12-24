//! Low-level stack, export-call, and memory primitives for driving a Wasm runtime instance.
//! See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.4.

use std::fmt;

use ragwort_wasm_engine::layout::{
    ALLOC_CURSOR, ALLOC_YOUNG, ERROR_SENTINEL, FIXNUM_MASK, INDEX_SHIFT, INLINE_STRING_BYTES_SHIFT, INLINE_STRING_LEN_SHIFT,
    INLINE_STRING_TAG, LENGTH_SHIFT, PAGE, RECORD_WORDS, STARTS_OFFSET, STATUS_BUSY, STATUS_IMMUTABLE, STATUS_OUT_OF_BOUNDS, STATUS_OUT_OF_MEMORY,
    STATUS_OUT_OF_WORK, STATUS_TYPE, TAG_MASK, WINDOW_COUNT, WINDOW_PAUSE_AT, WINDOW_SP,
};
use ragwort_wasm_engine::{Access, Export, Trap, TrapKind};

use crate::host::Fault;
use super::record::{FixedRecord, InlineRecord, RecordView, records};
use super::view::{Cells, GcRef, InlineObj, MemoryView};

#[cfg(test)]
#[path = "tests/host.rs"]
mod tests;

/// Raw 64-bit tagged value bits.
///
/// A `Word` is **not** a GC root: any call into the runtime may collect or move the referenced object. Push it onto the
/// stack via [`BaseHost::push_args`] before calling into the runtime, or discard it.
///
/// Holds the bits as little-endian bytes, as linear memory does, so that the text of a short string can be borrowed from it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Word([u8; 8]);

/// The byte of a value word where the text of a short string starts.
const SHORT_STRING_START: usize = INLINE_STRING_BYTES_SHIFT as usize / 8;
/// The most bytes of text that a value word holds.
const SHORT_STRING_BYTES: usize = 8 - SHORT_STRING_START;
const _: () = assert!(INLINE_STRING_BYTES_SHIFT.is_multiple_of(8), "the text starts at a whole byte");

impl fmt::Debug for Word {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_tuple("Word").field(&self.bits()).finish()
    }
}

impl Word {
    pub const fn from_bits(bits: u64) -> Self {
        Self(bits.to_le_bytes())
    }

    pub const fn bits(self) -> u64 {
        u64::from_le_bytes(self.0)
    }

    /// Returns the integer `number`. It is no object, so it needs no root.
    pub const fn from_u32(number: u32) -> Self {
        Self::from_bits((number as u64) << FIXNUM_MASK.trailing_ones())
    }

    /// Returns the integer that this value is, or `None` if it is no fixnum.
    pub const fn as_fixnum(self) -> Option<i64> {
        if self.bits() & FIXNUM_MASK != 0 {
            return None;
        }
        Some(self.bits() as i64 >> FIXNUM_MASK.trailing_ones())
    }

    /// Returns the string `text` if it fits in a value word: at most 7 bytes. Such a string is no object, so it needs no root.
    pub fn short_string(text: &str) -> Option<Self> {
        if text.len() > SHORT_STRING_BYTES {
            return None;
        }
        let mut word = Self::from_bits((text.len() as u64) << INLINE_STRING_LEN_SHIFT | INLINE_STRING_TAG);
        word.0[SHORT_STRING_START..][..text.len()].copy_from_slice(text.as_bytes());
        Some(word)
    }

    /// Returns the text of a string that [`Word::short_string`] could have made, or `None` for any other value.
    pub fn short_text(&self) -> Result<Option<&str>, Fault> {
        if self.bits() & TAG_MASK != INLINE_STRING_TAG {
            return Ok(None);
        }
        let len = (self.bits() >> INLINE_STRING_LEN_SHIFT & 0xF) as usize;
        let bytes = self.0[SHORT_STRING_START..].get(..len).ok_or(Fault::Malformed)?;
        Ok(Some(std::str::from_utf8(bytes).map_err(|_| Fault::Malformed)?))
    }
}

/// Zero-based index of a slot on the active coroutine's value stack (relative to its segment base).
///
/// Remains valid across stack segment growth and linear memory growth, but only while the same coroutine stack is active.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Slot(u32);

impl Slot {
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    pub const fn index(self) -> u32 {
        self.0
    }

    /// Returns the slot `count` positions above this one (saturating on overflow).
    pub const fn above(self, count: u32) -> Self {
        Self(self.0.saturating_add(count))
    }
}

/// Zero-based index of a root slot. The value in a root slot lives across steps, until another value replaces it.
///
/// See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.11.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct RootSlot(u32);

impl RootSlot {
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    pub const fn index(self) -> u32 {
        self.0
    }
}

/// Fixed linear-memory addresses cached once per runtime instance after `gc_init`.
#[derive(Clone, Copy, Debug)]
pub struct Addresses {
    pub stack_window: u32,
    pub alloc_window: u32,
    pub root_window: u32,
    pub external_marks: u32,
    pub compiler_options: u32,
    pub scratch_window: u32,
    marking: u32,
    page_records: u32,
    work: u32,
    last_error: u32,
    heap_base: u32,
}

impl Addresses {
    /// Queries the runtime for its fixed linear-memory addresses. Must be called after `gc_init`.
    pub fn read(access: &mut dyn Access) -> Result<Self, Fault> {
        Ok(Self {
            stack_window: Self::ask(access, Export::StackWindow)?,
            alloc_window: Self::ask(access, Export::AllocWindow)?,
            root_window: Self::ask(access, Export::RootWindow)?,
            external_marks: Self::ask(access, Export::ExternalMarks)?,
            compiler_options: Self::ask(access, Export::CompilerOptionsAddr)?,
            scratch_window: Self::ask(access, Export::ScratchWindow)?,
            marking: Self::ask(access, Export::MarkingAddr)?,
            page_records: Self::ask(access, Export::RecordsBase)?,
            work: Self::ask(access, Export::WorkAddr)?,
            last_error: Self::ask(access, Export::LastErrorAddr)?,
            heap_base: Self::ask(access, Export::HeapBase)?,
        })
    }

    /// The addresses of a runtime that only allocates.
    #[cfg(test)]
    pub(crate) fn for_tests(alloc_window: u32, marking: u32, page_records: u32, heap_base: u32) -> Self {
        Self { stack_window: 0, alloc_window, root_window: 0, external_marks: 0, compiler_options: 0, scratch_window: 0, marking, page_records, work: 0, last_error: 0, heap_base }
    }

    fn ask(access: &mut dyn Access, export: Export) -> Result<u32, Fault> {
        let mut results = [0];
        access.call(export, &[], &mut results).map_err(BaseHost::trapped)?;
        Ok(results[0] as u32)
    }
}

/// Byte-address bounds of the active coroutine's stack segment (`base <= sp <= end`).
#[derive(Clone, Copy, Debug)]
struct Window {
    base: u32,
    end: u32,
    sp: u32,
}

impl Window {
    /// Reads the current stack window. Re-read on every stack operation because calls may grow or switch stacks.
    #[inline]
    fn read(view: MemoryView<'_>, addresses: &Addresses) -> Result<Self, Fault> {
        let record = RecordView::<records::Window>::read(view, addresses.stack_window)?;
        let window = Self { base: record.base(), end: record.end(), sp: record.sp() };
        if window.base > window.sp || window.sp > window.end || !(window.sp - window.base).is_multiple_of(8) {
            return Err(Fault::Malformed);
        }
        Ok(window)
    }

    /// Makes `sp` the top of the current stack.
    #[inline]
    fn set_sp(memory: &mut [u8], sp: u32, addresses: &Addresses) -> Result<(), Fault> {
        BaseHost::store(memory, u64::from(addresses.stack_window) + u64::from(WINDOW_SP), &sp.to_le_bytes())
    }

    /// Number of occupied 8-byte slots below `sp`.
    #[inline]
    fn used(self) -> u32 {
        (self.sp - self.base) / 8
    }

    /// Number of free 8-byte slots available above `sp`.
    #[inline]
    fn free(self) -> u32 {
        (self.end - self.sp) / 8
    }
}

/// Primitive host operations on a single runtime instance.
///
/// Operations that may collect, grow memory, or mutate the stack take `&mut self`. Read-only views ([`GcRef`],
/// [`Cells`], [`RecordView`]) borrow `&self`, so Rust statically rejects using a view after a mutating call:
///
/// ```compile_fail,E0502
/// use ragwort::host::Fault;
/// use ragwort::host::base::{BaseHost, Export, Slot};
///
/// fn stale(host: &mut BaseHost<'_>) -> Result<(), Fault> {
///     let value = host.slot(Slot::new(0))?;
///     host.call(Export::CollectInStep, &[])?;
///     let _bits = value.word();
///     Ok(())
/// }
/// ```
///
/// To preserve a value across a runtime call, root it on the stack and re-read it afterward:
///
/// ```
/// use ragwort::host::Fault;
/// use ragwort::host::base::{BaseHost, Export, Slot};
///
/// fn kept(host: &mut BaseHost<'_>) -> Result<(), Fault> {
///     let word = host.slot(Slot::new(0))?.word();
///     let kept = host.stack_top()?;
///     host.push_args(&[word])?;
///     host.call(Export::CollectInStep, &[])?;
///     let _bits = host.slot(kept)?.word();
///     host.pop_args(1)
/// }
/// ```
pub struct BaseHost<'a> {
    access: &'a mut dyn Access,
    addresses: &'a Addresses,
}

impl<'a> BaseHost<'a> {
    /// Creates a `BaseHost` over `access` using the `addresses` queried from that instance.
    #[inline]
    pub fn new(access: &'a mut dyn Access, addresses: &'a Addresses) -> Self {
        Self { access, addresses }
    }

    /// Returns a `BaseHost` over the same instance that borrows this one.
    #[inline]
    pub fn reborrow(&mut self) -> BaseHost<'_> {
        BaseHost { access: &mut *self.access, addresses: self.addresses }
    }

    /// Spends the unit of work that a host call costs. Returns the memory to read its arguments in, and the next free slot. Looks memory
    /// up once.
    #[inline]
    pub fn enter_call(&mut self) -> Result<(MemoryView<'_>, Slot), Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let top = Slot(Window::read(MemoryView::new(memory, self.addresses.heap_base), self.addresses)?.used());
        let work = memory.get_mut(self.addresses.work as usize..).and_then(|rest| rest.first_chunk_mut::<8>()).ok_or(Fault::Malformed)?;
        *work = u64::from_le_bytes(*work).checked_sub(1).ok_or(Fault::OutOfFuel)?.to_le_bytes();
        Ok((MemoryView::new(memory, self.addresses.heap_base), top))
    }

    /// Returns the fixed addresses of the runtime.
    pub fn addresses(&self) -> &Addresses {
        self.addresses
    }

    /// Returns the index of the next free stack slot (the current stack height).
    pub fn stack_top(&self) -> Result<Slot, Fault> {
        Ok(Slot(Window::read(self.view()?, self.addresses)?.used()))
    }

    /// Pushes `words` onto the active stack in order (last word on top), rooting them across GC until popped. Returns the
    /// slot of the first word.
    ///
    /// Grows the stack segment if needed (without collecting). Fails with [`Fault::OutOfMemory`] without modifying the
    /// stack if growth exceeds the arena budget.
    pub fn push_args(&mut self, words: &[Word]) -> Result<Slot, Fault> {
        let count = u32::try_from(words.len()).map_err(|_| Fault::OutOfMemory)?;
        if let Some(first) = self.push_in_segment(words, count)? {
            return Ok(first);
        }
        self.call_status(Export::StackGrow, &[u64::from(count)])?;
        self.push_in_segment(words, count)?.ok_or(Fault::Malformed)
    }

    /// Pushes the `count` words of `words`, or returns `None` and changes nothing if the stack segment has no room for them.
    fn push_in_segment(&mut self, words: &[Word], count: u32) -> Result<Option<Slot>, Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let window = Window::read(MemoryView::new(memory, self.addresses.heap_base), self.addresses)?;
        if window.free() < count {
            return Ok(None);
        }
        let start = window.sp as usize;
        let slots = memory.get_mut(start..start + 8 * words.len()).ok_or(Fault::Malformed)?;
        for (slot, word) in slots.as_chunks_mut::<8>().0.iter_mut().zip(words) {
            *slot = word.0;
        }
        Window::set_sp(memory, window.sp + 8 * count, self.addresses)?;
        Ok(Some(Slot(window.used())))
    }

    /// Pushes the value words `args` of a call and spends `work` units of work. Returns the slot of the first one. Looks memory up once.
    ///
    /// Pushes nothing if it fails: with [`Fault::OutOfFuel`] if too little work is left, and otherwise as [`BaseHost::push_args`] does.
    #[inline]
    pub fn push_call(&mut self, args: &[u64], work: u64) -> Result<Slot, Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let view = MemoryView::new(memory, self.addresses.heap_base);
        let window = Window::read(view, self.addresses)?;
        let left = view.word(u64::from(self.addresses.work))?;
        if left < work || (window.free() as usize) < args.len() {
            self.spend_work(work)?;
            let words: Vec<Word> = args.iter().copied().map(Word::from_bits).collect();
            return self.push_args(&words);
        }
        let start = window.sp as usize;
        let slots = memory.get_mut(start..start + 8 * args.len()).ok_or(Fault::Malformed)?;
        for (slot, bits) in slots.as_chunks_mut::<8>().0.iter_mut().zip(args) {
            *slot = bits.to_le_bytes();
        }
        Self::store(memory, u64::from(self.addresses.work), &(left - work).to_le_bytes())?;
        Window::set_sp(memory, window.sp + 8 * args.len() as u32, self.addresses)?;
        Ok(Slot(window.used()))
    }

    /// Pushes a copy of the value at `slot` and returns the slot of the copy. Never collects.
    ///
    /// Fails with [`Fault::OutOfRange`] if `slot` is at or above `stack_top`, and otherwise as [`BaseHost::push_args`] does.
    pub fn push_slot(&mut self, slot: Slot) -> Result<Slot, Fault> {
        let word = self.slot(slot)?.word();
        self.push_args(&[word])
    }

    /// Pops the top `count` slots from the active stack. Popped values are no longer rooted by the stack.
    ///
    /// Callers must only pop slots they pushed; slots below belong to active Scheme frames.
    pub fn pop_args(&mut self, count: u32) -> Result<(), Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let window = Window::read(MemoryView::new(memory, self.addresses.heap_base), self.addresses)?;
        if count > window.used() {
            return Err(Fault::Malformed);
        }
        Window::set_sp(memory, window.sp - 8 * count, self.addresses)
    }

    /// Pops `slot` and every slot above it. Does nothing if `slot` is the next free one. As with [`BaseHost::pop_args`], the
    /// caller must have pushed them.
    #[inline]
    pub fn pop_to(&mut self, slot: Slot) -> Result<(), Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let window = Window::read(MemoryView::new(memory, self.addresses.heap_base), self.addresses)?;
        if slot.0 > window.used() {
            return Err(Fault::OutOfRange);
        }
        Window::set_sp(memory, window.base + 8 * slot.0, self.addresses)
    }

    /// Pops `first` and every slot above it, as [`BaseHost::pop_to`] does, and returns the value that was at `value`. Nothing keeps the
    /// value alive after that. Fails with [`Fault::OutOfRange`], and pops nothing, if `value` is at or above `stack_top`.
    #[inline]
    pub fn pop_result(&mut self, first: Slot, value: Slot) -> Result<Word, Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let view = MemoryView::new(memory, self.addresses.heap_base);
        let window = Window::read(view, self.addresses)?;
        if first.0 > window.used() || value.0 >= window.used() {
            return Err(Fault::OutOfRange);
        }
        let word = Word::from_bits(view.word(u64::from(window.base) + 8 * u64::from(value.0))?);
        Window::set_sp(memory, window.base + 8 * first.0, self.addresses)?;
        Ok(word)
    }

    /// Pops every slot above `slot`, and stores `word` in `slot`, which may be the next free one.
    ///
    /// Fails with [`Fault::OutOfRange`], and changes nothing, if `slot` is above `stack_top` or the stack segment ends there.
    #[inline]
    pub fn set_top(&mut self, slot: Slot, word: Word) -> Result<(), Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let window = Window::read(MemoryView::new(memory, self.addresses.heap_base), self.addresses)?;
        if slot.0 > window.used() || window.base + 8 * slot.0 >= window.end {
            return Err(Fault::OutOfRange);
        }
        Self::store(memory, u64::from(window.base) + 8 * u64::from(slot.0), &word.0)?;
        Window::set_sp(memory, window.base + 8 * (slot.0 + 1), self.addresses)
    }

    /// Returns the memory, and the bytes of the `count` slots from `first` in it. Looks memory up once.
    ///
    /// Fails with [`Fault::OutOfRange`] if the last slot is at or above `stack_top`.
    pub fn slots_in_place(&self, first: Slot, count: u32) -> Result<(MemoryView<'_>, &[[u8; 8]]), Fault> {
        let memory = self.view()?;
        let window = Window::read(memory, self.addresses)?;
        if u64::from(first.0) + u64::from(count) > u64::from(window.used()) {
            return Err(Fault::OutOfRange);
        }
        let bytes = memory.from(u64::from(window.base) + 8 * u64::from(first.0))?;
        Ok((memory, bytes.as_chunks::<8>().0.get(..count as usize).ok_or(Fault::Malformed)?))
    }

    /// Returns a borrowed view of the value at `slot`, or [`Fault::OutOfRange`] if `slot` is at or above `stack_top`.
    #[inline]
    pub fn slot(&self, slot: Slot) -> Result<GcRef<'_>, Fault> {
        let view = self.view()?;
        let window = Window::read(view, self.addresses)?;
        if slot.0 >= window.used() {
            return Err(Fault::OutOfRange);
        }
        Ok(GcRef::new(Word::from_bits(view.word(u64::from(window.base) + 8 * u64::from(slot.0))?), view))
    }

    /// Copies the values at `slots` to `words`, which must be as long. Looks memory up once, unlike a [`BaseHost::slot`] for each.
    ///
    /// Fails with [`Fault::OutOfRange`] if one of `slots` is at or above `stack_top`.
    pub fn read_slots(&self, slots: &[Slot], words: &mut [Word]) -> Result<(), Fault> {
        let view = self.view()?;
        let window = Window::read(view, self.addresses)?;
        let used = window.used();
        for (slot, word) in slots.iter().zip(words) {
            if slot.0 >= used {
                return Err(Fault::OutOfRange);
            }
            *word = Word::from_bits(view.word(u64::from(window.base) + 8 * u64::from(slot.0))?);
        }
        Ok(())
    }

    /// Returns the number of root slots.
    pub fn root_count(&self) -> Result<u32, Fault> {
        Ok(self.view_record::<records::Roots>()?.len())
    }

    /// Grows the table of root slots to at least `count` slots. The new slots hold `()`.
    ///
    /// Fails with [`Fault::OutOfMemory`], and changes nothing, if the table does not fit the arena budget.
    pub fn grow_roots(&mut self, count: u32) -> Result<(), Fault> {
        self.call_status(Export::GrowRoots, &[u64::from(count)])?;
        Ok(())
    }

    /// Returns a borrowed view of the value in root slot `root`, or [`Fault::OutOfRange`] if there is no such slot.
    pub fn read_root(&self, root: RootSlot) -> Result<GcRef<'_>, Fault> {
        let view = self.view()?;
        Ok(GcRef::new(Word::from_bits(view.word(Self::root_address(view, self.addresses, root)?)?), view))
    }

    /// Stores `word` in root slot `root`, or fails with [`Fault::OutOfRange`] if there is no such slot.
    pub fn set_root(&mut self, root: RootSlot, word: Word) -> Result<(), Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let address = Self::root_address(MemoryView::new(memory, self.addresses.heap_base), self.addresses, root)?;
        // Every collection scans every root slot, so the store needs no write barrier.
        Self::store(memory, address, &word.0)
    }

    fn root_address(view: MemoryView<'_>, addresses: &Addresses, root: RootSlot) -> Result<u64, Fault> {
        let table = RecordView::<records::Roots>::read(view, addresses.root_window)?;
        if root.0 >= table.len() {
            return Err(Fault::OutOfRange);
        }
        Ok(u64::from(table.base()) + 8 * u64::from(root.0))
    }

    /// Returns a typed view of the heap object at `slot`, or `None` if it is not a `T`. See [`GcRef::view_cells`].
    pub fn view_cells<T: InlineObj>(&self, slot: Slot) -> Result<Option<Cells<'_, T>>, Fault> {
        self.slot(slot)?.view_cells()
    }

    /// Reads the fixed runtime record `T` (such as [`records::Alloc`]) directly from linear memory without calling Wasm.
    pub fn view_record<T: FixedRecord>(&self) -> Result<RecordView<'_, T>, Fault> {
        self.view_record_at(T::address(self.addresses))
    }

    /// Reads an inline record of type `T` at byte `address` in linear memory.
    pub fn view_record_at<T: InlineRecord>(&self, address: u32) -> Result<RecordView<'_, T>, Fault> {
        RecordView::read(self.view()?, address)
    }

    /// Calls runtime `export` with raw `args` and returns its raw `u64` result (or `0` if void).
    ///
    /// May trigger GC or grow linear memory. Prefer [`BaseHost::call_value`] or [`BaseHost::call_status`] when the export
    /// uses the runtime's standard error-reporting conventions.
    pub fn call(&mut self, export: Export, args: &[u64]) -> Result<u64, Fault> {
        let mut results = [0];
        self.access.call(export, args, &mut results).map_err(Self::trapped)?;
        Ok(results[0])
    }

    /// Calls a value-returning `export`, decoding `ERROR_SENTINEL` via `last_error` into a [`Fault`].
    ///
    /// The value is not rooted. Root its [`Word`] with [`BaseHost::push_args`] to keep it across a later call.
    pub fn call_value(&mut self, export: Export, args: &[u64]) -> Result<GcRef<'_>, Fault> {
        let bits = self.call(export, args)?;
        if bits == ERROR_SENTINEL {
            return Err(Self::failed(self.last_status()?));
        }
        self.value(Word::from_bits(bits))
    }

    /// Returns the coroutine that stands for the main program. May collect.
    ///
    /// Code that runs on it cannot yield, and it cannot be resumed or reset.
    pub fn main_coroutine(&mut self) -> Result<GcRef<'_>, Fault> {
        self.call_value(Export::MainCoroutine, &[])
    }

    /// Returns the status that the last call of a value-returning export or of compiled code left.
    pub fn last_status(&self) -> Result<i32, Fault> {
        Ok(self.view()?.half(u64::from(self.addresses.last_error))? as i32)
    }

    /// Returns the units of work that the runtime may still do.
    pub fn work_left(&self) -> Result<u64, Fault> {
        self.view()?.word(u64::from(self.addresses.work))
    }

    /// Spends `units` units of work. Fails with [`Fault::OutOfFuel`] if fewer are left, and spends those.
    pub fn spend_work(&mut self, units: u64) -> Result<(), Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let left = MemoryView::new(memory, self.addresses.heap_base).word(u64::from(self.addresses.work))?;
        Self::store(memory, u64::from(self.addresses.work), &left.saturating_sub(units).to_le_bytes())?;
        if units > left {
            return Err(Fault::OutOfFuel);
        }
        Ok(())
    }

    /// Sets the status that [`BaseHost::last_status`] returns, for compiled code that called the host.
    pub fn set_last_status(&mut self, status: i32) -> Result<(), Fault> {
        self.write(self.addresses.last_error, &status.to_le_bytes())
    }

    /// Writes `bytes` to linear memory at `address`. The caller must own that memory, such as the scratch buffer or a record
    /// that the ABI lets a host write.
    pub fn write(&mut self, address: u32, bytes: &[u8]) -> Result<(), Fault> {
        Self::store(self.access.memory_mut().map_err(Self::trapped)?, u64::from(address), bytes)
    }

    /// Returns the first `len` bytes of the scratch buffer, where some exports leave text or code for the host. The next call that
    /// uses the buffer overwrites them.
    pub fn scratch(&self, len: u32) -> Result<&[u8], Fault> {
        let window = self.view_record::<records::Scratch>()?;
        if len > window.len() {
            return Err(Fault::OutOfRange);
        }
        self.view()?.from(u64::from(window.base()))?.get(..len as usize).ok_or(Fault::Malformed)
    }

    /// Writes `bytes` to the start of the scratch buffer. Calls the runtime only if the buffer is too short.
    pub fn write_scratch(&mut self, bytes: &[u8]) -> Result<(), Fault> {
        let address = self.reserve_scratch(bytes.len())?;
        self.write(address, bytes)
    }

    /// Returns the address of the scratch buffer, which has room for `len` bytes. Calls the runtime only if it was too short.
    fn reserve_scratch(&mut self, len: usize) -> Result<u32, Fault> {
        let len = u32::try_from(len).map_err(|_| Fault::OutOfMemory)?;
        let window = self.view_record::<records::Scratch>()?;
        if window.len() >= len {
            return Ok(window.base());
        }
        let address = self.call(Export::ScratchReserve, &[u64::from(len)])? as u32;
        if address == 0 {
            return Err(Self::failed(self.last_status()?));
        }
        Ok(address)
    }

    /// Writes `texts` to the scratch buffer as the exports that take several texts read them: first the length of each in bytes, as
    /// a `u32`, and then the texts one directly after the other. Returns the number of bytes. Calls the runtime only if the buffer
    /// is too short.
    pub fn write_scratch_texts(&mut self, texts: &[&str]) -> Result<u32, Fault> {
        let mut len = 4 * texts.len();
        for text in texts {
            len += text.len();
        }
        let start = self.reserve_scratch(len)? as usize;
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let buffer = memory.get_mut(start..).and_then(|rest| rest.get_mut(..len)).ok_or(Fault::Malformed)?;
        let (lengths, mut rest) = buffer.split_at_mut(4 * texts.len());
        for (length, text) in lengths.as_chunks_mut::<4>().0.iter_mut().zip(texts) {
            // The sum of the lengths fits a `u32`.
            *length = (text.len() as u32).to_le_bytes();
            let (target, after) = rest.split_at_mut(text.len());
            target.copy_from_slice(text.as_bytes());
            rest = after;
        }
        Ok(len as u32)
    }

    /// Moves the top `count` slots down to `to`, and pops the slots that were between.
    pub fn move_down(&mut self, to: Slot, count: u32) -> Result<(), Fault> {
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let window = Window::read(MemoryView::new(memory, self.addresses.heap_base), self.addresses)?;
        let from = window.used().checked_sub(count).filter(|from| to.0 <= *from).ok_or(Fault::OutOfRange)?;
        let first = (window.base + 8 * from) as usize;
        let target = (window.base + 8 * to.0) as usize;
        if window.sp as usize > memory.len() {
            return Err(Fault::Malformed);
        }
        memory.copy_within(first..window.sp as usize, target);
        Window::set_sp(memory, window.base + 8 * (to.0 + count), self.addresses)
    }

    /// Sets the number of values that compiled code finds on top of the stack.
    pub fn set_value_count(&mut self, count: u32) -> Result<(), Fault> {
        self.write(self.addresses.stack_window + WINDOW_COUNT, &u64::from(count).to_le_bytes())
    }

    /// Sets the units of work left at which compiled code pauses. Unlike `gc_set_pause`, this keeps the last status.
    pub fn set_pause_at(&mut self, work: u64) -> Result<(), Fault> {
        self.write(self.addresses.stack_window + WINDOW_PAUSE_AT, &work.to_le_bytes())
    }

    /// Calls a status/count-returning `export`, decoding negative status codes into a [`Fault`].
    pub fn call_status(&mut self, export: Export, args: &[u64]) -> Result<u32, Fault> {
        let status = self.call(export, args)? as i32;
        if status < 0 {
            return Err(Self::failed(status.saturating_neg()));
        }
        Ok(status as u32)
    }

    /// Returns a borrowed view of the value `word`, which must have been read or returned since the last call that may collect.
    pub fn value(&self, word: Word) -> Result<GcRef<'_>, Fault> {
        Ok(GcRef::new(word, self.view()?))
    }

    /// Returns whether [`BaseHost::allocate`] can make a `T` with `items` items. It cannot while a major collection marks, or if the
    /// allocation window has no room: the caller then calls the export that makes a `T`.
    ///
    /// `memory` must be the current [`BaseHost::view`] of this host.
    pub fn has_room<T: InlineObj>(&self, memory: MemoryView<'_>, items: usize) -> Result<bool, Fault> {
        Ok(Self::room::<T>(memory, self.addresses, items)?.is_some())
    }

    /// Returns whether a major collection marks.
    pub fn marking(&self) -> Result<bool, Fault> {
        Self::marks(self.view()?, self.addresses)
    }

    fn marks(memory: MemoryView<'_>, addresses: &Addresses) -> Result<bool, Fault> {
        Ok(memory.word(u64::from(addresses.marking))? != 0)
    }

    /// Returns the allocation window, and the cursor after a new `T` with `items` items, if there is room for one.
    fn room<'h, T: InlineObj>(
        memory: MemoryView<'h>, addresses: &Addresses, items: usize,
    ) -> Result<Option<(RecordView<'h, records::Alloc>, u32)>, Fault> {
        let [ty, ..] = T::TYPES else { return Ok(None) };
        if Self::marks(memory, addresses)? {
            return Ok(None);
        }
        let window = RecordView::<records::Alloc>::read(memory, addresses.alloc_window)?;
        let items = u32::try_from(items).map_err(|_| Fault::Malformed)?;
        let size = items.checked_add(ty.items_offset / 8).ok_or(Fault::Malformed)?;
        let next = window.cursor().checked_add(size).ok_or(Fault::Malformed)?;
        if next > window.end() {
            return Ok(None);
        }
        Ok(Some((window, next)))
    }

    /// Allocates a `T` with `header`, `fields` and `items` from the bump window, without calling the runtime. Fails with
    /// [`Fault::Malformed`], and changes nothing, if [`BaseHost::has_room`] is false. The object is not rooted. See
    /// `docs/wasm-abi/layout-barrier-and-inline-reads.md`, "Inline bump-pointer allocation".
    ///
    /// `T` must be one of the types that the document lists, with no more items than it allows, and `header` and `fields` must be what
    /// the runtime would store.
    pub fn allocate<T: InlineObj>(&mut self, header: T::Header, fields: &T::Fields, items: &[Word]) -> Result<GcRef<'_>, Fault> {
        let [ty, ..] = T::TYPES else { return Err(Fault::Malformed) };
        let fields = fields.as_ref().as_flattened();
        let memory = self.access.memory_mut().map_err(Self::trapped)?;
        let view = MemoryView::new(memory, self.addresses.heap_base);
        let (window, next) = Self::room::<T>(view, self.addresses, items.len())?.ok_or(Fault::Malformed)?;
        let at = window.cursor();
        let young = window.young().wrapping_add((next - at) * 8);
        let index = u64::from(at);
        let starts_word = index / PAGE * RECORD_WORDS + STARTS_OFFSET + index % PAGE / 64;
        let starts_address = u64::from(self.addresses.page_records) + 8 * starts_word;
        let starts = view.word(starts_address)? | 1 << (index % 64);

        // The object lies in free memory, and the other addresses were read above. So a write that fails leaves the heap whole.
        let object = u64::from(self.addresses.heap_base) + 8 * index;
        let window_address = u64::from(self.addresses.alloc_window);
        Self::store(memory, object + 8, fields)?;
        let mut address = object + u64::from(ty.items_offset);
        for item in items {
            Self::store(memory, address, &item.0)?;
            address += 8;
        }
        let header = u64::from(ty.number) | (items.len() as u64) << LENGTH_SHIFT | T::header_bits(header);
        Self::store(memory, object, &header.to_le_bytes())?;
        Self::store(memory, starts_address, &starts.to_le_bytes())?;
        Self::store(memory, window_address + u64::from(ALLOC_YOUNG), &young.to_le_bytes())?;
        Self::store(memory, window_address + u64::from(ALLOC_CURSOR), &next.to_le_bytes())?;
        Ok(GcRef::new(Word::from_bits(index << INDEX_SHIFT | ty.reference_bits()), MemoryView::new(memory, self.addresses.heap_base)))
    }

    /// Writes `bytes` to `memory` at `address`.
    pub fn store(memory: &mut [u8], address: u64, bytes: &[u8]) -> Result<(), Fault> {
        let start = usize::try_from(address).map_err(|_| Fault::Malformed)?;
        let target = memory.get_mut(start..).and_then(|rest| rest.get_mut(..bytes.len())).ok_or(Fault::Malformed)?;
        target.copy_from_slice(bytes);
        Ok(())
    }

    /// Returns a view of the linear memory. Reading several things through one view is faster than looking memory up for each.
    pub fn view(&self) -> Result<MemoryView<'_>, Fault> {
        Ok(MemoryView::new(self.access.memory().map_err(Self::trapped)?, self.addresses.heap_base))
    }

    /// Maps an engine trap to a [`Fault`]: fuel/epoch limits become [`Fault::OutOfFuel`], all other traps become
    /// [`Fault::Malformed`].
    pub fn trapped(trap: Trap) -> Fault {
        match trap.kind {
            TrapKind::OutOfFuel | TrapKind::Interrupted => Fault::OutOfFuel,
            TrapKind::Other => Fault::Malformed,
        }
    }

    /// Maps a runtime `ERR_*` status code to a [`Fault`]. See `docs/wasm-abi/values-and-errors.md`, section 2.
    pub fn failed(status: i32) -> Fault {
        match status {
            STATUS_OUT_OF_MEMORY => Fault::OutOfMemory,
            STATUS_TYPE => Fault::WrongType,
            STATUS_OUT_OF_BOUNDS => Fault::OutOfRange,
            STATUS_IMMUTABLE => Fault::Immutable,
            STATUS_OUT_OF_WORK => Fault::OutOfFuel,
            STATUS_BUSY => Fault::Busy,
            _ => Fault::Malformed,
        }
    }
}
