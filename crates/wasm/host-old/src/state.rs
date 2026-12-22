//! What the host keeps for an instance of the runtime: the root slots that handles use, and the data of external references.

use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use ragwort_embedding_host::Fault;
use crate::direct::{Held, Layouts};
use crate::engine::HostAccess;
use crate::hosted::{HostObjects, OBJECT_BIT, SharedObjects};

/// Numbers each [`HostState`], so a handle of another runtime is noticed.
static RUNTIMES: AtomicU64 = AtomicU64::new(1);

/// The kind id of every external reference that the host makes. The runtime compares two of them by their handle only, so a
/// reference is equal to itself and nothing else.
pub const HOST_EXTERNAL_KIND: u32 = 1;

/// The host's side of an instance of the runtime.
#[derive(Debug)]
pub struct HostState {
    pub(crate) roots: Roots,
    pub(crate) externals: Externals,
    /// The address of the runtime's work counter, once read.
    pub(crate) work_address: Option<u32>,
    /// The address of the stack window, once read. It never moves.
    pub(crate) stack_window: Option<u32>,
    /// The address of the root window, once read. It never moves; the table it shows moves when it grows.
    pub(crate) root_window: Option<u32>,
    /// The object layouts that the host reads in place. Without them every read is an export call.
    pub(crate) layouts: Layouts,
    /// The values that the host holds inside the step, which a collection inside it keeps.
    pub(crate) held: Held,
    /// The address of the last-error word, read once at load. It is a static of the runtime, so it never moves.
    pub(crate) last_error_word: u32,
    /// The address of the area where `gc_string_host_text` leaves a byte range, read once at load. It is a static too.
    pub(crate) host_text_area: u32,
    /// The address of the epoch word of the inline table read, read once at load. It is a static too.
    pub(crate) hint_epoch: u32,
    /// The address of the compiler options record, read once at load. It is a static too.
    pub(crate) compiler_options: u32,
    /// The address of the cells that the host's table reads use, once `gc_hint_cells` gave them, or 0 if it refused.
    pub(crate) table_cells: Option<u32>,
    /// The fault of the last host call that failed. See [`HostDispatch::run`](crate::HostDispatch::run).
    pub(crate) fault: Option<Fault>,
    /// The tables and vectors that the host keeps, shared with the runtime's import. See [`crate::hosted`].
    pub(crate) objects: SharedObjects,
    /// True while compiled code runs. Compiled code that a run calls from inside an export of the runtime cannot be nested in
    /// another run, so the import `ragwort.host_code` refuses then. See [`crate::host_code`].
    pub(crate) running: bool,
    /// The handles of the program vectors of loaded forms. They live as long as the runtime, so the root slot that a form's
    /// closures read their program by is never reused.
    pub(crate) programs: Vec<WasmHandle>,
    /// The message of an engine trap that stopped compiled code or the runtime part way, such as a fuel or epoch limit. The
    /// runtime's state may be half changed, so every later call is refused. See [`HostState::usable`].
    pub(crate) broken: Option<String>,
    /// How many callbacks of host calls the state is nested in. See [`MAX_NESTED`].
    pub(crate) nested: u8,
    /// The most callbacks that may nest: [`MAX_NESTED`] or less. See [`crate::WasmRuntime::set_max_nested`].
    pub(crate) max_nested: u8,
    /// The token that the host cancels runs with. A run checks it at each pause and ends with [`Fault::Cancelled`] once it
    /// is cancelled. See [`crate::WasmRuntime::set_cancel_token`].
    pub(crate) cancel: Option<ragwort_embedding_host::CancelToken>,
}

/// How deep host calls may call back into the runtime. Each level
/// holds a native frame of the host and of the engine, so the limit keeps untrusted scripts from exhausting the native stack.
pub const MAX_NESTED: u8 = 8;

impl HostState {
    /// A state for a new instance of the runtime.
    pub fn new() -> Self {
        let roots = Roots { runtime: RUNTIMES.fetch_add(1, Ordering::Relaxed), next: 0, freed: Rc::default() };
        Self {
            roots,
            externals: Externals::default(),
            work_address: None,
            stack_window: None,
            root_window: None,
            layouts: Layouts::default(),
            held: Held::default(),
            last_error_word: 0,
            host_text_area: 0,
            hint_epoch: 0,
            compiler_options: 0,
            table_cells: None,
            fault: None,
            objects: SharedObjects::default(),
            running: false,
            programs: Vec::new(),
            broken: None,
            nested: 0,
            max_nested: MAX_NESTED,
            cancel: None,
        }
    }

    /// Moves the state out for a callback of a host call, and leaves a stand-in that refuses every use. The state that it
    /// returns is one level deeper and not running, so the callback can start a run. Fails with [`Fault::OutOfRange`] past
    /// the state's limit, at most [`MAX_NESTED`]. [`HostState::take_back`] undoes it with the `bool` that it returns.
    pub fn lend(&mut self) -> Result<(HostState, bool), Fault> {
        if self.nested >= self.max_nested {
            return Err(Fault::OutOfRange);
        }
        let mut stand_in = HostState::new();
        stand_in.broken = Some("the state is lent to a callback of a host call".to_string());
        let mut lent = std::mem::replace(self, stand_in);
        lent.nested += 1;
        let running = std::mem::replace(&mut lent.running, false);
        Ok((lent, running))
    }

    /// Puts back the state that [`HostState::lend`] moved out, with `running` as `lend` returned it.
    pub fn take_back(&mut self, mut lent: HostState, running: bool) {
        lent.nested -= 1;
        lent.running = running;
        *self = lent;
    }

    /// Takes the fault of the last host call that failed, if it was not taken yet.
    pub fn take_fault(&mut self) -> Option<Fault> {
        self.fault.take()
    }

    /// Returns the message of the engine trap that broke the runtime, if one did. Every later call of the runtime then fails
    /// with [`Fault::Finished`], and the host makes a new runtime.
    pub fn broken(&self) -> Option<&str> {
        self.broken.as_deref()
    }

    /// Fails with [`Fault::Finished`] once an engine trap broke the runtime. A trap that `access` recorded, such as one of an
    /// export that the host called directly, breaks it too.
    pub(crate) fn usable(&mut self, access: &dyn HostAccess) -> Result<(), Fault> {
        if self.broken.is_none()
            && let Some(message) = access.trapped()
        {
            self.broken = Some(message.to_string());
        }
        if self.broken.is_some() {
            return Err(Fault::Finished);
        }
        Ok(())
    }

    /// Returns the number of external references whose data the host still keeps, tables and vectors included.
    pub fn externals(&self) -> usize {
        self.externals.live + self.objects.borrow().live()
    }

    /// Returns the tables and vectors that the host keeps, for an engine's import `ragwort.host_object`.
    pub fn objects(&self) -> Rc<RefCell<HostObjects>> {
        Rc::clone(&self.objects)
    }

    /// Drops the data of `handle`, which the runtime reported dead.
    pub(crate) fn drop_handle(&mut self, handle: u64) {
        if handle & OBJECT_BIT != 0 {
            self.objects.borrow_mut().drop_handle(handle);
        } else {
            self.externals.drop_handle(handle);
        }
    }
}

impl Default for HostState {
    fn default() -> Self {
        Self::new()
    }
}

/// The root slots of the runtime that handles hold. A dropped handle gives its slot back, and the next handle takes it.
#[derive(Debug)]
pub(crate) struct Roots {
    runtime: u64,
    next: u32,
    freed: Rc<RefCell<Vec<u32>>>,
}

impl Roots {
    /// Takes a free slot of a table of `len` slots for a new handle. The caller writes the value. Returns `None` if every
    /// slot is held: the caller grows the table to more than [`Roots::next`] slots and asks again.
    pub(crate) fn take(&mut self, len: u32) -> Option<WasmHandle> {
        let reused = self.freed.borrow_mut().pop();
        let index = match reused {
            Some(index) => index,
            None if self.next < len => {
                self.next += 1;
                self.next - 1
            }
            None => return None,
        };
        Some(WasmHandle(Rc::new(Slot { runtime: self.runtime, index, freed: Rc::clone(&self.freed) })))
    }

    /// Returns the number of slots that handles have taken so far, held or freed.
    pub(crate) fn next(&self) -> u32 {
        self.next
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
