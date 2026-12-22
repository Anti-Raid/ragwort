//! The imports that compiled code calls for a host call. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
//!
//! - `ragwort.host` / `<name>` takes the arguments as `i64` parameters and returns `(status, first, second)`. Each host call
//!   that takes exactly [`MAX_FLAT_HOST`] arguments or fewer has one ([`HostDispatch::run_typed`]).
//! - `ragwort.host_call` runs any host call by number. The arguments and the reply are slots of the running segment, which
//!   the host reads and writes in place: a call makes no export call unless the segment has no room for the reply.

use ragwort_embedding_host::host::{HostDef, HostLibrary, Reply};
use ragwort_embedding_host::{ExpectedArity, Fault};

use crate::cx::{Arguments, Calls, WasmCx, WasmValue};
use crate::direct::{self, Stack};
use crate::engine::{Export, HostAccess};
use crate::layout::VALUE_FALSE;
use crate::state::HostState;

pub use crate::layout::{
    HOST_STATUS_CALL as HOST_CALL, HOST_STATUS_FAULT as HOST_FAULT, HOST_STATUS_RAISE as HOST_RAISE, HOST_STATUS_VALUE as HOST_VALUE,
    HOST_STATUS_YIELD as HOST_YIELD,
};

/// The most slots that a reply fills.
const REPLY_SLOTS: u32 = 2;

/// The most arguments of a host call that has a typed import. One with more, or whose arity is not exact, goes through
/// `ragwort.host_call` only.
pub const MAX_FLAT_HOST: u32 = 8;

/// The import module of the typed host-call imports. Each one's name is its host call's.
pub const HOST_MODULE: &str = "ragwort.host";

/// The function that runs an entry of a library on the runtime.
type RunEntry = for<'a, 'c, 'gc> fn(u16, &'a mut WasmCx<'c, 'gc>) -> Result<Reply<WasmValue<'gc>>, Fault>;

/// A [`HostLibrary`](ragwort_embedding_host::host::HostLibrary) as the wasm runtime runs it. Host calls are numbered across the libraries in order, as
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

/// A host call of a [`HostDispatch`]: its name and arity, and where it is.
#[derive(Clone, Copy, Debug)]
pub struct HostEntry {
    pub name: &'static str,
    pub arity: ExpectedArity,
    /// The library's position in [`HostDispatch::libs`].
    pub library: usize,
    /// The entry's position in the library.
    pub entry: u16,
}

impl HostEntry {
    /// Returns the number of `i64` parameters of the call's typed import, if it has one: it takes exactly
    /// [`MAX_FLAT_HOST`] arguments or fewer.
    pub fn typed_arity(&self) -> Option<u32> {
        match self.arity {
            ExpectedArity::Exactly(count) if count <= MAX_FLAT_HOST => Some(count),
            _ => None,
        }
    }
}

impl HostDispatch {
    /// No host calls.
    pub const NONE: HostDispatch = HostDispatch { libs: &[] };

    /// Returns every host call, numbered across the libraries in order, as `ragwort.host_call` numbers them.
    pub fn entries(&self) -> Vec<HostEntry> {
        let mut entries = Vec::new();
        for (library, lib) in self.libs.iter().enumerate() {
            for (entry, def) in (0..).zip(lib.defs) {
                entries.push(HostEntry { name: def.name, arity: def.arity, library, entry });
            }
        }
        entries
    }

    /// Runs entry `entry` of library `library` on `args`, the parameters of its typed import `ragwort.host` / `<name>`. Returns
    /// its status and two words: [`HOST_VALUE`] and the value, [`HOST_RAISE`] and the raised value, or [`HOST_CALL`], the
    /// procedure and the list of its arguments. Words that a status does not use are 0. A fault returns [`HOST_FAULT`] and
    /// keeps the fault in `state`.
    ///
    /// The arguments are kept on the current stack for the call, so a collection during it keeps them.
    pub fn run_typed(&self, access: &mut dyn HostAccess, state: &mut HostState, library: usize, entry: u16, args: &[u64]) -> (i32, i64, i64) {
        match self.reply_typed(access, state, library, entry, args) {
            Ok((status, first, second)) => (status, first as i64, second as i64),
            Err(fault) => {
                state.fault = Some(fault);
                write_fault_kind(access, state, fault);
                (HOST_FAULT, 0, 0)
            }
        }
    }

    /// Runs the call, as [`HostDispatch::run_typed`] does, with its fault as an error.
    fn reply_typed(&self, access: &mut dyn HostAccess, state: &mut HostState, library: usize, entry: u16, args: &[u64]) -> Result<(i32, u64, u64), Fault> {
        let lib = self.libs.get(library).ok_or(Fault::Malformed)?;
        let def = lib.defs.get(usize::from(entry)).ok_or(Fault::Malformed)?;
        if !def.arity.takes(args.len()) {
            return Err(Fault::Arity);
        }
        // The arguments wait with the values that the call holds, and are written to the stack only before an export call.
        let mark = state.held.mark();
        state.held.hold_all(args);
        let reply = (lib.run)(entry, &mut WasmCx::new(access, state, Arguments::Given(args)));
        // The reply goes back to compiled code with no export call in between, so it needs no slot. Compiled code finds
        // `sp` where it left it.
        let mut calls = Calls { access: &mut *access, error_word: state.last_error_word };
        calls.release(state, mark)?;
        calls.settle(state)?;
        Ok(match reply? {
            Reply::Value(value) => (HOST_VALUE, value.bits(), 0),
            Reply::Raise(raised) => (HOST_RAISE, raised.bits(), 0),
            Reply::Call(procedure, arguments) => (HOST_CALL, procedure.bits(), arguments.bits()),
            Reply::HostYield(values) => {
                let mut calls = Calls { access, error_word: state.last_error_word };
                if calls.raw(Export::CoroutineCurrent, &[])? == VALUE_FALSE {
                    return Err(Fault::NoCoroutine);
                }
                (HOST_YIELD, values.bits(), 0)
            }
            Reply::Yield(_) => return Err(Fault::NoCoroutine),
        })
    }

    /// Runs host call `index` on the `count` arguments in slots `base` up of the running segment, which must be the top
    /// slots below `sp`. It writes its reply from slot `base`, sets `sp` past it, and returns its status: [`HOST_VALUE`],
    /// [`HOST_RAISE`] or [`HOST_CALL`]. A fault returns [`HOST_FAULT`], keeps the fault in `state`, and leaves `sp` as it was.
    ///
    /// The segment moves if it has no room for the reply, so compiled code reads the stack window again after the call.
    ///
    /// A host yield fails with [`Fault::NoCoroutine`]. Wasm coroutines unwind their frames when they switch, so a yield
    /// needs compiled code that returns to the resume loop, and there is no wasm compiler yet.
    pub fn run(&self, access: &mut dyn HostAccess, state: &mut HostState, index: i32, base: i32, count: i32) -> i32 {
        match self.reply(access, state, index, base, count) {
            Ok(status) => status,
            Err(fault) => {
                state.fault = Some(fault);
                write_fault_kind(access, state, fault);
                HOST_FAULT
            }
        }
    }

    /// Runs the call, as [`HostDispatch::run`] does, with its fault as an error.
    fn reply(&self, access: &mut dyn HostAccess, state: &mut HostState, index: i32, base: i32, count: i32) -> Result<i32, Fault> {
        let (Ok(index), Ok(base), Ok(count)) = (u16::try_from(index), u32::try_from(base), u32::try_from(count)) else {
            return Err(Fault::Malformed);
        };
        let (library, entry) = self.locate(index).ok_or(Fault::Malformed)?;
        let def = library.defs.get(usize::from(entry)).ok_or(Fault::Malformed)?;
        let mut calls = Calls { access, error_word: state.last_error_word };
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
        // The arguments stay below `sp`, where collections find them.
        let mark = state.held.mark();
        let reply = (library.run)(entry, &mut WasmCx::new(calls.access, state, Arguments::Slots { first: base, count }));
        let mut calls = Calls { access, error_word: state.last_error_word };
        calls.release(state, mark)?;
        let (status, first, second) = match reply? {
            Reply::Value(value) => (HOST_VALUE, value, None),
            Reply::Raise(raised) => (HOST_RAISE, raised, None),
            Reply::Call(procedure, arguments) => (HOST_CALL, procedure, Some(arguments)),
            Reply::HostYield(values) => {
                if calls.raw(Export::CoroutineCurrent, &[])? == VALUE_FALSE {
                    return Err(Fault::NoCoroutine);
                }
                (HOST_YIELD, values, None)
            }
            Reply::Yield(_) => return Err(Fault::NoCoroutine),
        };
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
        // Setting `sp` past the reply dropped the slots that the call released too.
        state.held.take_owed();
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

/// Writes `-(fault.kind() + 2)` to the runtime's last-error word so compiled code can pass it straight to
/// `gc_raise_fault` when a host call returns [`HOST_FAULT`].
fn write_fault_kind(access: &mut dyn HostAccess, state: &HostState, fault: Fault) {
    let encoded = -(fault.kind() as i32 + 2);
    let _ = access.write(state.last_error_word, &encoded.to_le_bytes());
}
