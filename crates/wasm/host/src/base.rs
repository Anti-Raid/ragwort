//! The runtime's current stack, as the host uses it. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.4.

use ragwort_common_shared::Fault;
use ragwort_wasm_engine::layout::{
    ERROR_SENTINEL, STATUS_IMMUTABLE, STATUS_OUT_OF_BOUNDS, STATUS_OUT_OF_MEMORY, STATUS_OUT_OF_WORK, STATUS_TYPE, WINDOW_SP,
};
use ragwort_wasm_engine::{Access, Export, Trap, TrapKind};

use crate::record::{FixedRecord, InlineRecord, RecordView, records};
use crate::view::{Cells, GcRef, InlineObj, MemoryView};

#[cfg(test)]
#[path = "tests/base.rs"]
mod tests;

/// The bits of a value. Nothing keeps its object alive or tracks where it moves.
///
/// A call into the runtime may free the object, so a word is pushed before the next call or not used again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Word(u64);

impl Word {
    pub const fn from_bits(bits: u64) -> Self {
        Self(bits)
    }

    pub const fn bits(self) -> u64 {
        self.0
    }
}

/// A slot of the current stack, counted from the base of its segment. It stays valid when the segment moves, but not when
/// another coroutine runs, which has a stack of its own.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Slot(u32);

impl Slot {
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    pub const fn index(self) -> u32 {
        self.0
    }

    /// Returns the slot `count` above this one.
    pub const fn above(self, count: u32) -> Self {
        Self(self.0.saturating_add(count))
    }
}

/// The addresses that a host reads memory from. The runtime sets them in `gc_init` and never changes them, so a host reads them
/// once for each instance.
#[derive(Clone, Copy, Debug)]
pub struct Addresses {
    pub(crate) stack_window: u32,
    pub(crate) alloc_window: u32,
    pub(crate) root_window: u32,
    pub(crate) compiler_options: u32,
    pub(crate) host_text: u32,
    last_error: u32,
    heap_base: u32,
}

impl Addresses {
    /// Asks the runtime for its addresses, after `gc_init`.
    pub fn read(access: &mut dyn Access) -> Result<Self, Fault> {
        Ok(Self {
            stack_window: Self::ask(access, Export::StackWindow)?,
            alloc_window: Self::ask(access, Export::AllocWindow)?,
            root_window: Self::ask(access, Export::RootWindow)?,
            compiler_options: Self::ask(access, Export::CompilerOptionsAddr)?,
            host_text: Self::ask(access, Export::HostTextAddr)?,
            last_error: Self::ask(access, Export::LastErrorAddr)?,
            heap_base: Self::ask(access, Export::HeapBase)?,
        })
    }

    fn ask(access: &mut dyn Access, export: Export) -> Result<u32, Fault> {
        let mut results = [0];
        access.call(export, &[], &mut results).map_err(BaseHost::trapped)?;
        Ok(results[0] as u32)
    }
}

/// The bounds of the current stack, as the stack window shows them. `base`, `end` and `sp` are byte addresses.
#[derive(Clone, Copy, Debug)]
struct Window {
    base: u32,
    end: u32,
    sp: u32,
}

impl Window {
    /// Returns the number of slots below `sp`.
    fn used(self) -> u32 {
        (self.sp - self.base) / 8
    }

    /// Returns the number of slots that fit above `sp`.
    fn free(self) -> u32 {
        (self.end - self.sp) / 8
    }
}

/// The primitive operations of a host on one instance of the runtime.
///
/// Every operation that may free or move an object takes `&mut self`. A [`GcRef`] borrows the host, so the compiler refuses
/// one that is used after such an operation:
///
/// ```compile_fail,E0502
/// use ragwort_common_shared::Fault;
/// use ragwort_wasm_host::{BaseHost, Export, Slot};
///
/// fn stale(host: &mut BaseHost<'_>) -> Result<(), Fault> {
///     let value = host.slot(Slot::new(0))?;
///     host.call(Export::CollectInStep, &[])?;
///     let _bits = value.word();
///     Ok(())
/// }
/// ```
///
/// A value is kept across a call on the stack, and read again after it:
///
/// ```
/// use ragwort_common_shared::Fault;
/// use ragwort_wasm_host::{BaseHost, Export, Slot};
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
    addresses: Addresses,
}

impl<'a> BaseHost<'a> {
    /// `addresses` are those of the instance that `access` reaches.
    pub fn new(access: &'a mut dyn Access, addresses: Addresses) -> Self {
        Self { access, addresses }
    }

    /// Returns the first free slot, which the next push writes.
    pub fn stack_top(&self) -> Result<Slot, Fault> {
        Ok(Slot(self.window()?.used()))
    }

    /// Pushes `words` in order, so the last is on top. A collection keeps their objects until they are popped.
    ///
    /// The stack grows if it has no room, which never collects. It fails with [`Fault::OutOfMemory`], and pushes nothing, past
    /// the arena's budget.
    pub fn push_args(&mut self, words: &[Word]) -> Result<(), Fault> {
        let count = u32::try_from(words.len()).map_err(|_| Fault::OutOfMemory)?;
        let mut window = self.window()?;
        if window.free() < count {
            self.call_status(Export::StackGrow, &[u64::from(count)])?;
            window = self.window()?;
            if window.free() < count {
                return Err(Fault::Malformed);
            }
        }
        let start = window.sp as usize;
        let bytes = 8 * words.len();
        let slots = self.access.memory_mut().map_err(Self::trapped)?.get_mut(start..start + bytes).ok_or(Fault::Malformed)?;
        for (slot, word) in slots.as_chunks_mut::<8>().0.iter_mut().zip(words) {
            *slot = word.0.to_le_bytes();
        }
        self.set_sp(window.sp + 8 * count)
    }

    /// Pops the top `count` slots. The next call into the runtime may free their objects.
    ///
    /// The caller pops only what it pushed: below that are the frames and values of the running program.
    pub fn pop_args(&mut self, count: u32) -> Result<(), Fault> {
        let window = self.window()?;
        if count > window.used() {
            return Err(Fault::Malformed);
        }
        self.set_sp(window.sp - 8 * count)
    }

    /// Reads the value in `slot`, or fails with [`Fault::OutOfRange`] if it is not below the top.
    pub fn slot(&self, slot: Slot) -> Result<GcRef<'_>, Fault> {
        let view = self.view()?;
        let window = self.window_in(view)?;
        if slot.0 >= window.used() {
            return Err(Fault::OutOfRange);
        }
        Ok(GcRef::new(Word(view.word(u64::from(window.base) + 8 * u64::from(slot.0))?), view))
    }

    /// Reads the object in `slot`, or returns `None` if it is no `T`. See [`GcRef::view_cells`].
    pub fn view_cells<T: InlineObj>(&self, slot: Slot) -> Result<Option<Cells<'_, T>>, Fault> {
        self.slot(slot)?.view_cells()
    }

    /// Reads the record `T` of the instance, such as [`records::Alloc`]. It makes no call into the runtime.
    pub fn view_record<T: FixedRecord>(&self) -> Result<RecordView<'_, T>, Fault> {
        self.view_record_at(T::address(&self.addresses))
    }

    /// Reads the record at `address`, which the runtime gave as that of a `T`.
    pub fn view_record_at<T: InlineRecord>(&self, address: u32) -> Result<RecordView<'_, T>, Fault> {
        RecordView::read(self.view()?, address)
    }

    /// Calls `export` with `args`, one per parameter as [`Access::call`] passes them, and returns its result, or 0 if it has
    /// none. It may collect. The caller tells a failure from the result, as [`BaseHost::call_value`] and
    /// [`BaseHost::call_status`] do.
    pub fn call(&mut self, export: Export, args: &[u64]) -> Result<u64, Fault> {
        let mut results = [0];
        self.access.call(export, args, &mut results).map_err(Self::trapped)?;
        Ok(results[0])
    }

    /// Calls `export`, which returns a value or `ERROR_SENTINEL`.
    pub fn call_value(&mut self, export: Export, args: &[u64]) -> Result<Word, Fault> {
        let bits = self.call(export, args)?;
        if bits == ERROR_SENTINEL {
            let status = self.view()?.half(u64::from(self.addresses.last_error))? as i32;
            return Err(Self::failed(status));
        }
        Ok(Word(bits))
    }

    /// Calls `export`, which returns a count or a status, negative on failure.
    pub fn call_status(&mut self, export: Export, args: &[u64]) -> Result<u32, Fault> {
        let status = self.call(export, args)? as i32;
        if status < 0 {
            return Err(Self::failed(status.saturating_neg()));
        }
        Ok(status as u32)
    }

    fn view(&self) -> Result<MemoryView<'_>, Fault> {
        Ok(MemoryView::new(self.access.memory().map_err(Self::trapped)?, self.addresses.heap_base))
    }

    /// Reads the stack window. Every operation reads it again, since a call may grow the stack or switch to another.
    fn window(&self) -> Result<Window, Fault> {
        self.window_in(self.view()?)
    }

    fn window_in(&self, view: MemoryView<'_>) -> Result<Window, Fault> {
        let record = RecordView::<records::Window>::read(view, self.addresses.stack_window)?;
        let window = Window { base: record.base(), end: record.end(), sp: record.sp() };
        if window.base > window.sp || window.sp > window.end || !(window.sp - window.base).is_multiple_of(8) {
            return Err(Fault::Malformed);
        }
        Ok(window)
    }

    fn set_sp(&mut self, sp: u32) -> Result<(), Fault> {
        let address = self.addresses.stack_window + WINDOW_SP;
        self.access.write(address, &sp.to_le_bytes()).map_err(Self::trapped)
    }

    /// Returns the fault of a trap. Any trap but one of an engine limit means that the runtime broke.
    fn trapped(trap: Trap) -> Fault {
        match trap.kind {
            TrapKind::OutOfFuel | TrapKind::Interrupted => Fault::OutOfFuel,
            TrapKind::Other => Fault::Malformed,
        }
    }

    /// Returns the fault of the runtime's `status`. See `docs/wasm-abi/values-and-errors.md`, section 2.
    fn failed(status: i32) -> Fault {
        match status {
            STATUS_OUT_OF_MEMORY => Fault::OutOfMemory,
            STATUS_TYPE => Fault::WrongType,
            STATUS_OUT_OF_BOUNDS => Fault::OutOfRange,
            STATUS_IMMUTABLE => Fault::Immutable,
            STATUS_OUT_OF_WORK => Fault::OutOfFuel,
            _ => Fault::Malformed,
        }
    }
}
