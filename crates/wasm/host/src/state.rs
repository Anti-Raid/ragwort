//! What the host keeps for an instance of the runtime: the root slots that handles use, and the data of external references.

use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use ragwort_common_core::Fault;
use ragwort_common_core::host::{HostTable, HostVector};

/// Numbers each [`HostState`], so a handle of another runtime is noticed.
static RUNTIMES: AtomicU64 = AtomicU64::new(1);

/// The kind id of every external reference that the host makes. The runtime compares two of them by their handle only, so a
/// reference is equal to itself and nothing else.
pub const HOST_EXTERNAL_KIND: u32 = 1;
/// The kind id of a table that the host keeps. The runtime asks the host on every access. See `ABI.md`, section 4.10.
pub const HOST_TABLE_KIND: u32 = 2;
/// The kind id of a vector that the host keeps.
pub const HOST_VECTOR_KIND: u32 = 3;

/// The host's side of an instance of the runtime.
#[derive(Debug)]
pub struct HostState {
    pub(crate) roots: Roots,
    pub(crate) externals: Externals,
    /// The address of the runtime's work counter, once read.
    pub(crate) work_address: Option<u32>,
    /// The fault of the last host call that failed. See [`HostDispatch::run`](crate::HostDispatch::run).
    pub(crate) fault: Option<Fault>,
    /// What an access to a host object left for the runtime to take. See [`crate::hosted`].
    pub(crate) pending: Pending,
}

/// What an access to a host object left for the runtime to take next.
#[derive(Default, Debug)]
pub(crate) struct Pending {
    /// The text of a result longer than the runtime's buffer.
    pub(crate) text: Vec<u8>,
    /// The keys that the last listing of a table's keys found, which the runtime takes one at a time.
    pub(crate) keys: Vec<crate::hosted::Owned>,
}

impl HostState {
    /// A state for a runtime started with `root_slots` root slots.
    pub fn new(root_slots: u32) -> Self {
        let roots = Roots { runtime: RUNTIMES.fetch_add(1, Ordering::Relaxed), next: 0, capacity: root_slots, freed: Rc::default() };
        Self { roots, externals: Externals::default(), work_address: None, fault: None, pending: Pending::default() }
    }

    /// Takes the fault of the last host call that failed, if it was not taken yet.
    pub fn take_fault(&mut self) -> Option<Fault> {
        self.fault.take()
    }

    /// Returns the number of external references whose data the host still keeps.
    pub fn externals(&self) -> usize {
        self.externals.live
    }
}

/// The root slots of the runtime that handles hold. A dropped handle gives its slot back, and the next handle takes it.
#[derive(Debug)]
pub(crate) struct Roots {
    runtime: u64,
    next: u32,
    capacity: u32,
    freed: Rc<RefCell<Vec<u32>>>,
}

impl Roots {
    /// Takes a free slot for a new handle. The caller writes the value. Fails with [`Fault::OutOfMemory`] if every slot is held.
    pub(crate) fn take(&mut self) -> Result<WasmHandle, Fault> {
        let reused = self.freed.borrow_mut().pop();
        let index = match reused {
            Some(index) => index,
            None if self.next < self.capacity => {
                self.next += 1;
                self.next - 1
            }
            None => return Err(Fault::OutOfMemory),
        };
        Ok(WasmHandle(Rc::new(Slot { runtime: self.runtime, index, freed: Rc::clone(&self.freed) })))
    }

    /// Returns the slots that no handle holds and that may still hold a value.
    pub(crate) fn freed(&self) -> Vec<u32> {
        self.freed.borrow().clone()
    }

    /// Returns the slot of `handle`. A handle of another runtime fails with [`Fault::WrongType`].
    pub(crate) fn slot(&self, handle: &WasmHandle) -> Result<u32, Fault> {
        if handle.0.runtime == self.runtime {
            Ok(handle.0.index)
        } else {
            Err(Fault::WrongType)
        }
    }
}

/// A value of the runtime that a root slot keeps across steps and collections. Clones share the slot, which is freed when the
/// last one is dropped. The value it held stays alive until another handle takes the slot, or until
/// [`WasmRuntime::collect`](crate::WasmRuntime::collect) clears it.
#[derive(Clone, Debug)]
pub struct WasmHandle(Rc<Slot>);

#[derive(Debug)]
struct Slot {
    runtime: u64,
    index: u32,
    freed: Rc<RefCell<Vec<u32>>>,
}

impl Drop for Slot {
    fn drop(&mut self) {
        if let Ok(mut freed) = self.freed.try_borrow_mut() {
            freed.push(self.index);
        }
    }
}

/// The data of the external references that the host made. The runtime holds each reference's handle: its index here plus 1.
#[derive(Default, Debug)]
pub(crate) struct Externals {
    slots: Vec<Option<Data>>,
    free: Vec<usize>,
    live: usize,
}

/// The data of one external reference.
struct Data(Box<dyn Any>);

/// A table that the host keeps, as [`Externals`] holds it, with whether it was writable when it was made.
pub(crate) struct KeptTable {
    pub(crate) table: Box<dyn HostTable>,
    pub(crate) writable: bool,
}

/// A vector that the host keeps, as [`Externals`] holds it, with whether it was writable and its length when it was made.
pub(crate) struct KeptVector {
    pub(crate) vector: Box<dyn HostVector>,
    pub(crate) writable: bool,
    pub(crate) len: usize,
}

impl std::fmt::Debug for Data {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("Data")
    }
}

impl Externals {
    /// Keeps `data` and returns the handle that the runtime's reference holds.
    pub(crate) fn keep(&mut self, data: Box<dyn Any>) -> u64 {
        self.live += 1;
        let index = match self.free.pop() {
            Some(index) => {
                self.slots[index] = Some(Data(data));
                index
            }
            None => {
                self.slots.push(Some(Data(data)));
                self.slots.len() - 1
            }
        };
        index as u64 + 1
    }

    /// Returns the data of handle `handle`, or `None` if it is no handle of a kept reference.
    pub(crate) fn get(&self, handle: u64) -> Option<&dyn Any> {
        let index = usize::try_from(handle.checked_sub(1)?).ok()?;
        Some(&*self.slots.get(index)?.as_ref()?.0)
    }

    /// Returns the data of handle `handle` to change, or `None` if it is no handle of a kept reference.
    pub(crate) fn get_mut(&mut self, handle: u64) -> Option<&mut dyn Any> {
        let index = usize::try_from(handle.checked_sub(1)?).ok()?;
        Some(&mut *self.slots.get_mut(index)?.as_mut()?.0)
    }

    /// Drops the data of handle `handle`, whose reference the runtime collected.
    pub(crate) fn drop_handle(&mut self, handle: u64) {
        let Some(index) = handle.checked_sub(1).and_then(|index| usize::try_from(index).ok()) else { return };
        if let Some(slot) = self.slots.get_mut(index)
            && slot.take().is_some()
        {
            self.live -= 1;
            self.free.push(index);
        }
    }
}
