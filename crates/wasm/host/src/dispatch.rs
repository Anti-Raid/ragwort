//! The import `ragwort.host_call`, which compiled code calls for a host call. See `ABI.md`, section 4.9.
//!
//! The arguments and the reply are slots of the running segment, which the host reads and writes in place: a call makes no
//! export call unless the segment has no room for the reply.

use ragwort_common_core::Fault;
use ragwort_common_core::host::{HostDef, HostLibrary, Reply};

use crate::cx::{Calls, WasmCx, WasmValue};
use crate::direct::{self, Stack};
use crate::engine::{Access, Export};
use crate::state::HostState;

/// The status of a host call that returned a value. The value is in slot `base`.
pub const HOST_VALUE: i32 = 0;
/// The status of a host call that raises. The raised value is in slot `base`.
pub const HOST_RAISE: i32 = 1;
/// The status of a host call that tail-calls a procedure. The procedure is in slot `base`, and the list of its arguments in
/// slot `base + 1`.
pub const HOST_CALL: i32 = 2;
/// The status of a host call that failed. [`HostState::take_fault`] gives the fault.
pub const HOST_FAULT: i32 = -1;

/// The most slots that a reply fills.
const REPLY_SLOTS: u32 = 2;

/// The function that runs an entry of a library on the runtime.
type RunEntry = for<'a, 'c, 'gc> fn(u16, &'a mut WasmCx<'c, 'gc>) -> Result<Reply<WasmValue<'gc>>, Fault>;

/// A [`HostLibrary`](ragwort_common_core::host::HostLibrary) as the wasm runtime runs it. Host calls are numbered across the libraries in order, as
/// `ragwort_common_front::Callable` numbers them.
#[derive(Clone, Copy)]
pub struct WasmHostLib {
    pub defs: &'static [HostDef],
    run: RunEntry,
}

impl WasmHostLib {
    /// Returns the library of `L`.
    pub const fn of<L: HostLibrary>() -> Self {
        Self { defs: L::DEFS, run: run_entry::<L> }
    }
}

impl std::fmt::Debug for WasmHostLib {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_struct("WasmHostLib").field("defs", &self.defs).finish_non_exhaustive()
    }
}

/// Runs entry `entry` of `L`. Its lifetimes are late-bound, so it is a [`RunEntry`].
fn run_entry<'gc, L: HostLibrary>(entry: u16, cx: &mut WasmCx<'_, 'gc>) -> Result<Reply<WasmValue<'gc>>, Fault> {
    L::run(entry, cx)
}

/// The host calls of a runtime instance.
#[derive(Clone, Copy, Debug)]
pub struct HostDispatch {
    pub libs: &'static [WasmHostLib],
}

impl HostDispatch {
    /// No host calls.
    pub const NONE: HostDispatch = HostDispatch { libs: &[] };

    /// Runs host call `index` on the `count` arguments in slots `base` up of the running segment, which must be the top
    /// slots below `sp`. It writes its reply from slot `base`, sets `sp` past it, and returns its status: [`HOST_VALUE`],
    /// [`HOST_RAISE`] or [`HOST_CALL`]. A fault returns [`HOST_FAULT`], keeps the fault in `state`, and leaves `sp` as it was.
    ///
    /// The segment moves if it has no room for the reply, so compiled code reads the stack window again after the call.
    ///
    /// A host yield fails with [`Fault::NoCoroutine`]. Wasm coroutines unwind their frames when they switch, so a yield
    /// needs compiled code that returns to the resume loop, and there is no wasm compiler yet.
    pub fn run(&self, access: &mut dyn Access, state: &mut HostState, index: i32, base: i32, count: i32) -> i32 {
        match self.reply(access, state, index, base, count) {
            Ok(status) => status,
            Err(fault) => {
                state.fault = Some(fault);
                HOST_FAULT
            }
        }
    }

    /// Runs the call, as [`HostDispatch::run`] does, with its fault as an error.
    fn reply(&self, access: &mut dyn Access, state: &mut HostState, index: i32, base: i32, count: i32) -> Result<i32, Fault> {
        let (Ok(index), Ok(base), Ok(count)) = (u16::try_from(index), u32::try_from(base), u32::try_from(count)) else {
            return Err(Fault::Malformed);
        };
        let (library, entry) = self.locate(index).ok_or(Fault::Malformed)?;
        let def = library.defs.get(usize::from(entry)).ok_or(Fault::Malformed)?;
        let mut calls = Calls { access };
        let window = calls.stack_window(state)?;
        let stack = Stack::read(calls.memory()?, window)?;
        if base.checked_add(count) != Some(stack.used()) {
            return Err(Fault::Malformed);
        }
        if !def.arity.takes(count as usize) {
            return Err(Fault::Arity);
        }
        // Growing may collect, which would free a reply that only the host holds. So the room comes first, while the
        // arguments are still below `sp`.
        let reply_end = base.checked_add(REPLY_SLOTS).ok_or(Fault::Malformed)?;
        if reply_end > stack.capacity() {
            calls.status(Export::StackGrow, &[u64::from(reply_end - stack.used())])?;
        }
        let reply = (library.run)(entry, &mut WasmCx::new(calls.access, state, base, count))?;
        let (status, first, second) = match reply {
            Reply::Value(value) => (HOST_VALUE, value, None),
            Reply::Raise(raised) => (HOST_RAISE, raised, None),
            Reply::Call(procedure, arguments) => (HOST_CALL, procedure, Some(arguments)),
            Reply::HostYield(_) | Reply::Yield(_) => return Err(Fault::NoCoroutine),
        };
        let mut calls = Calls { access };
        let memory = calls.memory_mut()?;
        let stack = Stack::read(memory, window)?;
        if reply_end > stack.capacity() {
            return Err(Fault::Malformed);
        }
        direct::set_word(memory, stack.slot(base), first.bits())?;
        let mut top = base + 1;
        if let Some(second) = second {
            direct::set_word(memory, stack.slot(top), second.bits())?;
            top += 1;
        }
        stack.set_top(memory, window, top)?;
        Ok(status)
    }

    /// Returns the library and the entry in it of host call `index`.
    fn locate(&self, index: u16) -> Option<(&WasmHostLib, u16)> {
        let mut rest = index;
        for library in self.libs {
            if usize::from(rest) < library.defs.len() {
                return Some((library, rest));
            }
            rest -= library.defs.len() as u16;
        }
        None
    }
}
