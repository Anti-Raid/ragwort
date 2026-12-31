//! The active coroutine's stack in linear memory, and objects that are made and pushed there in one look at memory.

use ragwort_wasm_engine::layout::{
    ALLOC_CURSOR, ALLOC_YOUNG, INDEX_SHIFT, LENGTH_SHIFT, PAGE, RECORD_WORDS, STARTS_OFFSET, WINDOW_SP,
};

use crate::host::Fault;
use super::host::{Addresses, BaseHost, RootSlot, Slot, Word};
use super::record::{RecordView, records};
use super::view::{GcRef, InlineObj, MemoryView};

/// Byte-address bounds of the active coroutine's stack segment (`base <= sp <= end`).
#[derive(Clone, Copy, Debug)]
pub struct Window {
    pub base: u32,
    pub end: u32,
    pub sp: u32,
}

impl Window {
    /// Reads the current stack window. Re-read on every stack operation because calls may grow or switch stacks.
    #[inline]
    pub fn read(view: MemoryView<'_>, addresses: &Addresses) -> Result<Self, Fault> {
        let record = RecordView::<records::Window>::read(view, addresses.stack_window)?;
        let window = Self { base: record.base(), end: record.end(), sp: record.sp() };
        if window.base > window.sp || window.sp > window.end || !(window.sp - window.base).is_multiple_of(8) {
            return Err(Fault::Malformed);
        }
        Ok(window)
    }

    /// Makes `sp` the top of the current stack.
    #[inline]
    pub fn set_sp(memory: &mut [u8], sp: u32, addresses: &Addresses) -> Result<(), Fault> {
        BaseHost::store(memory, u64::from(addresses.stack_window) + u64::from(WINDOW_SP), &sp.to_le_bytes())
    }

    /// Number of occupied 8-byte slots below `sp`.
    #[inline]
    pub fn used(self) -> u32 {
        (self.sp - self.base) / 8
    }

    /// Number of free 8-byte slots available above `sp`.
    #[inline]
    pub fn free(self) -> u32 {
        (self.end - self.sp) / 8
    }

    /// Returns the value at `slot`, or [`Fault::OutOfRange`] if `slot` is at or above the top.
    #[inline]
    pub fn word(self, view: MemoryView<'_>, slot: Slot) -> Result<Word, Fault> {
        if slot.index() >= self.used() {
            return Err(Fault::OutOfRange);
        }
        Ok(Word::from_bits(view.word(u64::from(self.base) + 8 * u64::from(slot.index()))?))
    }

    /// Copies the values at `slots` to `words`, which must be as long.
    #[inline]
    pub fn words(self, view: MemoryView<'_>, slots: &[Slot], words: &mut [Word]) -> Result<(), Fault> {
        for (slot, word) in slots.iter().zip(words) {
            *word = self.word(view, *slot)?;
        }
        Ok(())
    }
}

/// One look at linear memory, for an operation that reads values, makes an object of them and pushes it. See [`BaseHost::stack`].
///
/// Looking memory up is most of the cost of a short operation. Nothing here calls the runtime, so nothing collects either, and a
/// [`Word`] read from a slot stays good.
///
/// ```
/// use ragwort::host::Fault;
/// use ragwort::host::base::{BaseHost, Export, Slot, objects};
///
/// /// Pushes a new box of the value at `value`.
/// fn push_box(host: &mut BaseHost<'_>, value: Slot) -> Result<Slot, Fault> {
///     let mut stack = host.stack()?;
///     let value = stack.slot(value)?.word().bits();
///     if let Some(made) = stack.push_object::<objects::Box>([], &[value.to_le_bytes()], &[])? {
///         return Ok(made);
///     }
///     host.call_push(Export::MakeBox, &[value])
/// }
/// ```
pub struct Stack<'h> {
    memory: &'h mut [u8],
    addresses: &'h Addresses,
    window: Window,
}

impl<'h> Stack<'h> {
    /// Reads the stack window of the runtime with this `memory` and these `addresses`.
    #[inline]
    pub fn new(memory: &'h mut [u8], addresses: &'h Addresses) -> Result<Self, Fault> {
        let window = Window::read(MemoryView::new(memory, addresses.heap_base), addresses)?;
        Ok(Self { memory, addresses, window })
    }

    #[inline]
    fn view(&self) -> MemoryView<'_> {
        MemoryView::new(self.memory, self.addresses.heap_base)
    }

    /// Returns the value at `slot`, or [`Fault::OutOfRange`] if `slot` is at or above the top.
    #[inline]
    pub fn slot(&self, slot: Slot) -> Result<GcRef<'_>, Fault> {
        Ok(GcRef::new(self.window.word(self.view(), slot)?, self.view()))
    }

    /// Returns the value in root slot `root`, or [`Fault::OutOfRange`] if there is no such slot.
    #[inline]
    pub fn root(&self, root: RootSlot) -> Result<Word, Fault> {
        BaseHost::root_word(self.view(), self.addresses, root)
    }

    /// Copies the values at `slots` to `words`, which must be as long.
    #[inline]
    pub fn read_slots(&self, slots: &[Slot], words: &mut [Word]) -> Result<(), Fault> {
        self.window.words(self.view(), slots, words)
    }

    /// Pushes `words` in order and returns the slot of the first one, or returns `None` and changes nothing if the segment has no room
    /// for them.
    #[inline]
    pub fn push(&mut self, words: &[Word]) -> Result<Option<Slot>, Fault> {
        if (self.window.free() as usize) < words.len() {
            return Ok(None);
        }
        let start = self.window.sp as usize;
        let slots = self.memory.get_mut(start..start + 8 * words.len()).ok_or(Fault::Malformed)?;
        for (slot, word) in slots.as_chunks_mut::<8>().0.iter_mut().zip(words) {
            *slot = word.bytes();
        }
        let first = Slot::new(self.window.used());
        self.window.sp += 8 * words.len() as u32;
        Window::set_sp(self.memory, self.window.sp, self.addresses)?;
        Ok(Some(first))
    }

    /// Pushes the values of the `count` root slots that `roots` gives, and returns the slot of the first one. Returns `None` if the
    /// segment has no room for them. Changes nothing then, or if it fails.
    #[inline]
    pub fn push_roots(&mut self, count: usize, roots: impl Iterator<Item = Result<RootSlot, Fault>>) -> Result<Option<Slot>, Fault> {
        if (self.window.free() as usize) < count {
            return Ok(None);
        }
        let mut sp = self.window.sp;
        for root in roots.take(count) {
            let word = self.root(root?)?;
            BaseHost::store(self.memory, u64::from(sp), &word.bytes())?;
            sp += 8;
        }
        let first = Slot::new(self.window.used());
        self.window.sp = sp;
        Window::set_sp(self.memory, sp, self.addresses)?;
        Ok(Some(first))
    }

    /// Makes a `T` with `header`, `fields` and `items`, pushes it, and returns its slot. See
    /// `docs/wasm-abi/layout-barrier-and-inline-reads.md`, "Inline bump-pointer allocation".
    ///
    /// Returns `None`, and changes nothing, while a major collection marks, or if the allocation window or the stack segment has no
    /// room. The caller then calls the export that makes a `T`.
    ///
    /// `T` must be one of the types that the document lists, with no more items than it allows, and `header` and `fields` must be what
    /// the runtime would store.
    #[inline]
    pub fn push_object<T: InlineObj>(&mut self, header: T::Header, fields: &T::Fields, items: &[Word]) -> Result<Option<Slot>, Fault> {
        if self.window.free() == 0 {
            return Ok(None);
        }
        match self.allocate::<T>(header, fields, items)? {
            Some(object) => self.push(&[object]),
            None => Ok(None),
        }
    }

    /// Allocates a `T` from the bump window, or returns `None` and changes nothing if that is not possible now.
    #[inline]
    fn allocate<T: InlineObj>(&mut self, header: T::Header, fields: &T::Fields, items: &[Word]) -> Result<Option<Word>, Fault> {
        let [ty, ..] = T::TYPES else { return Ok(None) };
        let fields = fields.as_ref().as_flattened();
        let view = self.view();
        if Self::marking(view, self.addresses)? {
            return Ok(None);
        }
        let window = RecordView::<records::Alloc>::read(view, self.addresses.alloc_window)?;
        let count = u32::try_from(items.len()).map_err(|_| Fault::Malformed)?;
        let size = count.checked_add(ty.items_offset / 8).ok_or(Fault::Malformed)?;
        let at = window.cursor();
        let next = at.checked_add(size).ok_or(Fault::Malformed)?;
        if next > window.end() {
            return Ok(None);
        }
        let young = window.young().wrapping_add(size * 8);
        let index = u64::from(at);
        let starts_word = index / PAGE * RECORD_WORDS + STARTS_OFFSET + index % PAGE / 64;
        let starts_address = u64::from(self.addresses.page_records) + 8 * starts_word;
        let starts = view.word(starts_address)? | 1 << (index % 64);

        // The object lies in free memory, and the other addresses were read above. So a write that fails leaves the heap whole.
        let object = u64::from(self.addresses.heap_base) + 8 * index;
        let window_address = u64::from(self.addresses.alloc_window);
        let memory = &mut *self.memory;
        BaseHost::store(memory, object + 8, fields)?;
        let mut address = object + u64::from(ty.items_offset);
        for item in items {
            BaseHost::store(memory, address, &item.bytes())?;
            address += 8;
        }
        let header = u64::from(ty.number) | u64::from(count) << LENGTH_SHIFT | T::header_bits(header);
        BaseHost::store(memory, object, &header.to_le_bytes())?;
        BaseHost::store(memory, starts_address, &starts.to_le_bytes())?;
        BaseHost::store(memory, window_address + u64::from(ALLOC_YOUNG), &young.to_le_bytes())?;
        BaseHost::store(memory, window_address + u64::from(ALLOC_CURSOR), &next.to_le_bytes())?;
        Ok(Some(Word::from_bits(index << INDEX_SHIFT | ty.reference_bits())))
    }

    /// Sets the mark of the external index `number`, or fails with [`Fault::OutOfRange`] if there is no room for it. An external made
    /// with [`Stack::push_object`] needs it, as the next collection may only look at the marks.
    pub fn mark_external(&mut self, number: u32) -> Result<(), Fault> {
        let view = self.view();
        let marks = RecordView::<records::ExternalMarks>::read(view, self.addresses.external_marks)?;
        if number >= marks.len() {
            return Err(Fault::OutOfRange);
        }
        let address = u64::from(marks.base()) + u64::from(number / 8);
        let bits = *view.from(address)?.first().ok_or(Fault::Malformed)?;
        BaseHost::store(self.memory, address, &[bits | 1 << (number % 8)])
    }

    /// Returns whether a major collection marks.
    #[inline]
    pub fn marking(memory: MemoryView<'_>, addresses: &Addresses) -> Result<bool, Fault> {
        Ok(memory.word(u64::from(addresses.marking))? != 0)
    }
}
