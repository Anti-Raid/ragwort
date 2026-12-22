//! [`WasmCx`], the context of a host call on the wasm runtime. Immediates are decoded from their bits, as compiled code decodes
//! them. Arguments, roots, flat strings, the lengths and the host's text of other strings, pairs, vectors, shapes, boxed
//! flonums and table values that a cell finds are read in the runtime's memory, as the layout constants lay them out.
//! Everything else is an export call.

use std::any::Any;
use std::marker::PhantomData;
use std::ops::Range;

use ragwort_embedding_host::host::{AsShape, AsStr, AsSymbol, AsTable, AsValue, AsVector, Called, ExternalKind, HostCx, HostTable, HostText, HostVector, ScopeBody, TraceCall, Typed};
use ragwort_embedding_host::Fault;

use crate::direct::{self, Hinted, RootTable, Stack, TextPlace};
use crate::encoding::{self, InlineText};
use crate::engine::{Export, HostAccess, Trap, TrapKind};
use crate::layout::{
    HINT_CELL_BYTES, HOST_ARITY_AT_LEAST, HOST_ARITY_EVEN, HOST_ARITY_EXACTLY, HOST_ARITY_ONE_OF, HOST_ARITY_RANGE,
    HOST_TEXT_BYTES, HOST_TEXT_LEN, HOST_TEXT_START, KIND_EXTERNAL, KIND_NUMBER, KIND_PAIR, KIND_STRING, KIND_SYMBOL, KIND_TABLE,
    KIND_VECTOR, VALUE_FALSE, VALUE_NULL, VALUE_TRUE, VALUE_VOID, WORK_PER_FUEL,
};
use crate::state::{HOST_EXTERNAL_KIND, HostState, WasmHandle};

/// The status of a table read that found no entry.
const ERR_NOT_FOUND: i64 = crate::layout::STATUS_NOT_FOUND as i64;
/// The status of a shape that the runtime refused for a duplicate key or one that compares by identity.
const ERR_INVALID_ARG: i64 = crate::layout::STATUS_INVALID_ARG as i64;

/// Texts shorter than this many bytes are copied into the runtime: keeping the host's text costs more. The runtime's own
/// strings use the same bound.
const COPY_EXTERNAL: usize = 64;

/// The work that a list or vector read pays for each item, as for 8 bytes of text. The VM charges the same.
const ITEM_WORK: u64 = 8;

/// A type that is invariant in `'gc`, so a value of one step is no value of another.
pub(crate) type Invariant<'gc> = fn(&'gc ()) -> &'gc ();

/// Ties a value to the step `'gc`.
type Step<'gc> = PhantomData<Invariant<'gc>>;

/// A value of the runtime: its bits. It stays valid until the step that it was read in ends, and `'gc` is that step's, so a
/// value cannot outlive its [`WasmSession`](crate::WasmSession). A handle keeps a value across steps.
///
/// ```compile_fail
/// use ragwort_embedding_host::Fault;
/// use ragwort_embedding_host::host::HostCx;
/// use ragwort_wasm_host_old::{HostEngine, WasmRuntime};
///
/// fn stale<E: HostEngine>(runtime: &mut WasmRuntime<E>) -> Result<(), Fault> {
///     let mut text = None;
///     runtime.step(|session| {
///         text = Some(session.with_cx(|cx| HostCx::string(cx, "made in the first step"))?);
///         Ok::<(), Fault>(())
///     })??;
///     // A collection between the steps may move or free the string.
///     if let Some(text) = text {
///         runtime.step(|session| session.with_cx(|cx| HostCx::str_len(cx, text)))??;
///     }
///     Ok(())
/// }
/// ```
///
/// A handle carries the value across instead:
///
/// ```
/// use ragwort_embedding_host::Fault;
/// use ragwort_embedding_host::host::HostCx;
/// use ragwort_wasm_host_old::{HostEngine, WasmRuntime};
///
/// fn kept<E: HostEngine>(runtime: &mut WasmRuntime<E>) -> Result<(), Fault> {
///     let kept = runtime.step(|session| {
///         session.with_cx(|cx| {
///             let text = HostCx::string(cx, "made in the first step")?;
///             HostCx::handle(cx, text)
///         })
///     })??;
///     runtime.step(|session| {
///         session.with_cx(|cx| {
///             let text = HostCx::handle_value(cx, &kept)?;
///             HostCx::str_len(cx, text)
///         })
///     })??;
///     Ok(())
/// }
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct WasmValue<'gc> {
    bits: u64,
    step: Step<'gc>,
}

impl<'gc> WasmValue<'gc> {
    pub(crate) fn new(bits: u64) -> Self {
        Self { bits, step: PhantomData }
    }

    /// Returns the bits, as compiled code and the runtime's exports take them.
    pub fn bits(self) -> u64 {
        self.bits
    }

    /// Returns whether the value is a flonum, from its bits.
    pub fn is_flonum(self) -> bool {
        encoding::is_flonum(self.bits)
    }

    /// Returns the number of the value's kind, from its bits and the layout facts.
    fn kind(self) -> u8 {
        encoding::kind_of(self.bits)
    }
}

impl std::fmt::Debug for WasmValue<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_tuple("WasmValue").field(&self.bits).finish()
    }
}

impl Typed for WasmValue<'_> {
    type Kind = AsValue;
}

/// Declares the typed values of [`WasmCx`]: checked bits.
macro_rules! typed_values {
    ($($(#[$doc:meta])* $name:ident { $($field:ident: $ty:ty),* } = $kind:ident;)*) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq)]
        pub struct $name<'gc> {
            bits: u64,
            step: Step<'gc>,
            $($field: $ty),*
        }

        impl $name<'_> {
            fn new(bits: u64) -> Self {
                Self { bits, step: PhantomData }
            }
        }

        impl std::fmt::Debug for $name<'_> {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.debug_struct(stringify!($name)).field("bits", &self.bits).finish()
            }
        }

        impl Typed for $name<'_> {
            type Kind = $kind;
        }
    )*};
}

typed_values! {
    /// A table on wasm: [`HostCx::Table`] of [`WasmCx`].
    WasmTable {} = AsTable;
    /// A shape on wasm: [`HostCx::Shape`] of [`WasmCx`].
    WasmShape {} = AsShape;
    /// A symbol on wasm: [`HostCx::Symbol`] of [`WasmCx`].
    WasmSymbol {} = AsSymbol;
    /// A vector on wasm: [`HostCx::Vector`] of [`WasmCx`].
    WasmVector {} = AsVector;
    /// A string on wasm: [`HostCx::Str`] of [`WasmCx`]. Its text stays in the runtime until it is read.
    WasmStr {} = AsStr;
}

/// Returns the little-endian `u32` at byte `offset` of `bytes`, or 0 past their end.
fn u32_at(bytes: &[u8], offset: u32) -> u32 {
    let offset = offset as usize;
    let mut word = [0; 4];
    if let Some(found) = bytes.get(offset..offset + 4) {
        word.copy_from_slice(found);
    }
    u32::from_le_bytes(word)
}

/// Returns the fault for status code `status` of the runtime. See `docs/wasm-abi/values-and-errors.md`, section 2.
pub(crate) fn fault_of(status: i64) -> Fault {
    match status {
        2 => Fault::OutOfMemory,
        3 => Fault::WrongType,
        4 => Fault::OutOfRange,
        5 => Fault::Immutable,
        8 => Fault::OutOfFuel,
        _ => Fault::Malformed,
    }
}

/// What an export that returns a value returns when it fails. The last-error word gives the status.
pub(crate) use crate::layout::ERROR_SENTINEL;

/// Calls of the runtime's exports, with their failures as faults.
pub(crate) struct Calls<'a> {
    pub(crate) access: &'a mut dyn HostAccess,
    /// The address of the last-error word ([`HostState::last_error_word`]).
    pub(crate) error_word: u32,
}

impl Calls<'_> {
    /// Calls `export` and returns its result. A trap is [`Fault::Malformed`]: the runtime broke its contract.
    pub(crate) fn raw(&mut self, export: Export, args: &[u64]) -> Result<u64, Fault> {
        let mut results = [0];
        self.access.call(export, args, &mut results).map_err(|_| Fault::Malformed)?;
        Ok(results[0])
    }

    /// Calls `export`, which returns a value, [`ERROR_SENTINEL`] with the status `missing` for no value, or [`ERROR_SENTINEL`]
    /// for a failure.
    fn optional(&mut self, export: Export, args: &[u64], missing: i64) -> Result<Option<u64>, Fault> {
        let bits = self.raw(export, args)?;
        if bits != ERROR_SENTINEL {
            return Ok(Some(bits));
        }
        let status = self.last_error()?;
        if status == missing {
            return Ok(None);
        }
        Err(fault_of(status))
    }

    /// Reads the last-error word, the status of the last export call, from memory.
    pub(crate) fn last_error(&mut self) -> Result<i64, Fault> {
        let mut word = [0; 4];
        self.access.read(self.error_word, &mut word).map_err(|_| Fault::Malformed)?;
        Ok(i64::from(i32::from_le_bytes(word)))
    }

    /// Calls `export`, which returns a value or [`ERROR_SENTINEL`].
    pub(crate) fn value(&mut self, export: Export, args: &[u64]) -> Result<u64, Fault> {
        let bits = self.raw(export, args)?;
        if bits == ERROR_SENTINEL {
            return Err(fault_of(self.last_error()?));
        }
        Ok(bits)
    }

    /// Calls `export`, which returns a plain number or [`ERROR_SENTINEL`]. The number 1 is also a success if the status is `OK`.
    pub(crate) fn number(&mut self, export: Export, args: &[u64]) -> Result<u64, Fault> {
        let number = self.raw(export, args)?;
        if number == ERROR_SENTINEL {
            let status = self.last_error()?;
            if status != 0 {
                return Err(fault_of(status));
            }
        }
        Ok(number)
    }

    /// Calls `export`, which returns a float or NaN. A NaN is the answer only if the last-error word is `OK`.
    pub(crate) fn real(&mut self, export: Export, args: &[u64]) -> Result<f64, Fault> {
        let real = f64::from_bits(self.raw(export, args)?);
        if real.is_nan() {
            let status = self.last_error()?;
            if status != 0 {
                return Err(fault_of(status));
            }
        }
        Ok(real)
    }

    /// Calls `export`, which returns a status or count, negative on failure.
    pub(crate) fn status(&mut self, export: Export, args: &[u64]) -> Result<u32, Fault> {
        let status = self.raw(export, args)? as i64;
        if status < 0 {
            return Err(fault_of(-status));
        }
        Ok(status as u32)
    }

    /// Returns the address of the runtime's work counter.
    pub(crate) fn work_address(&mut self, state: &mut HostState) -> Result<u32, Fault> {
        if let Some(address) = state.work_address {
            return Ok(address);
        }
        let address = self.raw(Export::WorkAddr, &[])? as u32;
        state.work_address = Some(address);
        Ok(address)
    }

    /// Returns the work left of the runtime's allowance.
    pub(crate) fn work_left(&mut self, state: &mut HostState) -> Result<u64, Fault> {
        let address = self.work_address(state)?;
        let mut bytes = [0; 8];
        self.access.read(address, &mut bytes).map_err(|_| Fault::Malformed)?;
        Ok(u64::from_le_bytes(bytes))
    }

    /// Spends `work` of the runtime's allowance, which compiled code and the runtime's operations share. Fails with
    /// [`Fault::OutOfFuel`], and spends nothing, if less is left.
    pub(crate) fn spend(&mut self, state: &mut HostState, work: u64) -> Result<(), Fault> {
        let left = self.work_left(state)?;
        let Some(rest) = left.checked_sub(work) else { return Err(Fault::OutOfFuel) };
        let address = self.work_address(state)?;
        self.access.write(address, &rest.to_le_bytes()).map_err(|_| Fault::Malformed)
    }

    /// Returns the address of the stack window.
    pub(crate) fn stack_window(&mut self, state: &mut HostState) -> Result<u32, Fault> {
        if let Some(address) = state.stack_window {
            return Ok(address);
        }
        let address = self.raw(Export::StackWindow, &[])? as u32;
        state.stack_window = Some(address);
        Ok(address)
    }

    /// Returns the root table as the root window shows it now.
    fn roots(&mut self, state: &mut HostState) -> Result<RootTable, Fault> {
        let window = match state.root_window {
            Some(address) => address,
            None => {
                let address = self.raw(Export::RootWindow, &[])? as u32;
                state.root_window = Some(address);
                address
            }
        };
        RootTable::read(self.memory()?, window)
    }

    /// Returns the runtime's memory.
    pub(crate) fn memory(&self) -> Result<&[u8], Fault> {
        self.access.memory().map_err(broken)
    }

    /// Returns the runtime's memory to change.
    pub(crate) fn memory_mut(&mut self) -> Result<&mut [u8], Fault> {
        self.access.memory_mut().map_err(broken)
    }

    /// Roots `value` in a free root slot, growing the table if every slot is held.
    pub(crate) fn root(&mut self, state: &mut HostState, value: WasmValue<'_>) -> Result<WasmHandle, Fault> {
        self.flush(state)?;
        let mut table = self.roots(state)?;
        let handle = match state.roots.take(table.len) {
            Some(handle) => handle,
            None => {
                let wanted = state.roots.next().checked_add(1).ok_or(Fault::OutOfMemory)?;
                self.status(Export::GrowRoots, &[u64::from(wanted)])?;
                table = self.roots(state)?;
                state.roots.take(table.len).ok_or(Fault::Malformed)?
            }
        };
        let slot = state.roots.slot(&handle)?;
        self.set_root(table, slot, value.bits)?;
        Ok(handle)
    }

    /// Returns the value in the root slot of `handle`. The caller keeps it: the handle may be dropped while it is in use.
    pub(crate) fn root_value<'gc>(&mut self, state: &mut HostState, handle: &WasmHandle) -> Result<WasmValue<'gc>, Fault> {
        let slot = state.roots.slot(handle)?;
        self.flush(state)?;
        let table = self.roots(state)?;
        let bits = direct::word(self.memory()?, table.slot(slot)?)?;
        Ok(WasmValue::new(bits))
    }

    /// Writes `value` to root slot `slot` of `table`. The collector scans the slots at every collection, so the write needs
    /// no barrier.
    fn set_root(&mut self, table: RootTable, slot: u32, value: u64) -> Result<(), Fault> {
        let address = table.slot(slot)?;
        direct::set_word(self.memory_mut()?, address, value)
    }

    /// Keeps the value `bits` on the current stack until the held values are released below it or the step ends, so a
    /// collection inside the step keeps it. A value that is not an object needs no slot. It writes the slot at once, for work
    /// outside a host call, after which compiled code may run.
    pub(crate) fn keep(&mut self, state: &mut HostState, bits: u64) -> Result<(), Fault> {
        state.held.hold(bits);
        self.flush(state)
    }

    /// Writes the values that the host holds and has not written yet above `sp` of the current stack, and raises `sp` past
    /// them, so a collection keeps them. Every export call while the host holds values comes after one.
    pub(crate) fn flush(&mut self, state: &mut HostState) -> Result<(), Fault> {
        let count = state.held.pending.len();
        if count == 0 {
            return Ok(());
        }
        let count = u32::try_from(count).map_err(|_| Fault::OutOfMemory)?;
        let window = self.stack_window(state)?;
        // One look at the memory reads the window and writes the values: the common case asks the engine for it once.
        let memory = self.access.memory_mut().map_err(broken)?;
        let stack = Stack::read(memory, window)?;
        if count <= stack.capacity() - stack.used() + state.held.owed {
            return state.held.write_pending(memory, window, stack);
        }
        // Growing never collects, so the pending values stay. It may move the segment, so the window is read again.
        self.status(Export::StackGrow, &[u64::from(count)])?;
        let memory = self.access.memory_mut().map_err(broken)?;
        let stack = Stack::read(memory, window)?;
        if count > stack.capacity() - stack.used() + state.held.owed {
            return Err(Fault::Malformed);
        }
        state.held.write_pending(memory, window, stack)
    }

    /// Drops the values held since [`Held::mark`] gave `mark`. It writes nothing: [`Calls::settle`] or the next write of held
    /// values lowers `sp` below the slots that the host wrote since.
    pub(crate) fn release(&mut self, state: &mut HostState, mark: usize) -> Result<(), Fault> {
        state.held.release(mark);
        Ok(())
    }

    /// Lowers `sp` past the slots that [`Calls::release`] freed. Code that reads `sp` after the host, such as compiled code
    /// that a host call returns to, needs it first.
    pub(crate) fn settle(&mut self, state: &mut HostState) -> Result<(), Fault> {
        let popped = state.held.take_owed();
        self.pop_held(state, popped)
    }

    /// Drops every value that the host holds above the frames of a paused run, as the runtime drops its own when a step
    /// begins or ends.
    pub(crate) fn clear_held(&mut self, state: &mut HostState) -> Result<(), Fault> {
        let popped = state.held.drop_all();
        self.pop_held(state, popped)
    }

    /// Lowers `sp` of the current stack by `popped` slots that the host wrote.
    fn pop_held(&mut self, state: &mut HostState, popped: u32) -> Result<(), Fault> {
        if popped == 0 {
            return Ok(());
        }
        let window = self.stack_window(state)?;
        let memory = self.access.memory_mut().map_err(broken)?;
        let stack = Stack::read(memory, window)?;
        let top = stack.used().checked_sub(popped).ok_or(Fault::Malformed)?;
        stack.set_top(memory, window, top)
    }

    /// Clears the root slots that no handle holds, so their values can go.
    pub(crate) fn clear_freed_roots(&mut self, state: &mut HostState) -> Result<(), Fault> {
        self.flush(state)?;
        let table = self.roots(state)?;
        for slot in state.roots.freed() {
            self.set_root(table, slot, VALUE_FALSE)?;
        }
        Ok(())
    }
}

/// The runtime's memory is out of reach, or an engine limit stopped the call.
fn broken(trap: Trap) -> Fault {
    match trap.kind {
        TrapKind::OutOfFuel | TrapKind::Interrupted => Fault::OutOfFuel,
        TrapKind::Other => Fault::Malformed,
    }
}

/// Where the arguments of a host call are.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Arguments<'a> {
    /// `count` slots of the running segment from slot `first`, for `ragwort.host_call`. They are read when asked for, since
    /// nothing moves the segment during a call.
    Slots { first: u32, count: u32 },
    /// The parameters of a typed import.
    Given(&'a [u64]),
}

impl Arguments<'_> {
    /// No arguments, for work outside a host call.
    pub(crate) const NONE: Arguments<'static> = Arguments::Given(&[]);

    fn count(self) -> u32 {
        match self {
            Arguments::Slots { count, .. } => count,
            Arguments::Given(args) => args.len() as u32,
        }
    }
}

/// The context of a host call on the wasm runtime: its arguments, and the runtime that it reads and makes values in.
///
/// The values that a call holds wait in a list of the host's, and every export call writes them to the current stack first.
/// Only an export call can collect while the host runs, so a call that makes none writes no slot. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.4.
pub struct WasmCx<'a, 'gc> {
    calls: Calls<'a>,
    state: &'a mut HostState,
    arguments: Arguments<'a>,
    /// Whether each held value is written at once, for work outside a host call: compiled code may run after it, and no
    /// export call of the context comes first.
    eager: bool,
    step: Step<'gc>,
}

/// Returns the arity kind and the two numbers of `arity` in an entry of `gc_set_hosts`.
fn arity_items(arity: ragwort_embedding_host::ExpectedArity) -> (u32, i64, i64) {
    use ragwort_embedding_host::ExpectedArity;
    match arity {
        ExpectedArity::Exactly(count) => (HOST_ARITY_EXACTLY, i64::from(count), 0),
        ExpectedArity::Range { min, max } => (HOST_ARITY_RANGE, i64::from(min), i64::from(max)),
        ExpectedArity::AtLeast(min) => (HOST_ARITY_AT_LEAST, i64::from(min), 0),
        ExpectedArity::Even => (HOST_ARITY_EVEN, 0, 0),
        ExpectedArity::OneOf { counts, at_least } => {
            let at_least = match at_least {
                Some(min) => i64::from(min),
                None => -1,
            };
            (HOST_ARITY_ONE_OF, i64::from(counts), at_least)
        }
    }
}

/// Returns the fixnum `number` as a value.
fn small<'gc>(number: i64) -> Result<WasmValue<'gc>, Fault> {
    Ok(WasmValue::new(encoding::fixnum(number).ok_or(Fault::OutOfRange)?))
}

/// The cells of the inline table read that a host's table reads use. A key's bits pick its cell.
const TABLE_CELLS: u32 = 64;

impl<'a, 'gc> WasmCx<'a, 'gc> {
    /// A context for a host call, which holds values until its next export call.
    pub(crate) fn new(access: &'a mut dyn HostAccess, state: &'a mut HostState, arguments: Arguments<'a>) -> Self {
        Self { calls: Calls { access, error_word: state.last_error_word }, state, arguments, eager: false, step: PhantomData }
    }

    /// A context for work outside a host call, which writes each value that it holds at once.
    pub(crate) fn outside(access: &'a mut dyn HostAccess, state: &'a mut HostState) -> Self {
        Self { calls: Calls { access, error_word: state.last_error_word }, state, arguments: Arguments::NONE, eager: true, step: PhantomData }
    }

    /// Gives the runtime the declarations of the host calls of `hosts` with `gc_set_hosts`, so that source it loads with
    /// `gc_load_module` can call them by name. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
    pub(crate) fn declare_hosts(&mut self, hosts: crate::HostDispatch) -> Result<(), Fault> {
        let mut libraries = Vec::with_capacity(hosts.libs.len());
        for library in hosts.libs {
            let mut entries = Vec::with_capacity(library.defs.len());
            for def in library.defs {
                let name = self.string(def.name)?;
                let (kind, first, second) = arity_items(def.arity);
                let items = [self.str_value(name), small(i64::from(kind))?, small(first)?, small(second)?, small(i64::from(def.flags.bits()))?];
                let entry = self.vector(&items)?;
                entries.push(self.vector_value(entry));
            }
            let library = self.vector(&entries)?;
            libraries.push(self.vector_value(library));
        }
        let decls = self.vector(&libraries)?;
        self.export()?.status(Export::SetHosts, &[decls.bits])?;
        Ok(())
    }

    /// Writes the held values to the current stack and returns the calls of the runtime's exports. Every export call of the
    /// context goes through here, since any of them may collect.
    fn export(&mut self) -> Result<&mut Calls<'a>, Fault> {
        self.flush()?;
        Ok(&mut self.calls)
    }

    /// Writes the held values to the current stack. See [`Calls::flush`].
    fn flush(&mut self) -> Result<(), Fault> {
        if self.state.held.pending.is_empty() {
            return Ok(());
        }
        self.calls.flush(self.state)
    }

    /// Holds the value `bits` until the step ends, such as the result of an export that the host called itself, so a
    /// collection keeps it.
    pub(crate) fn keep_bits(&mut self, bits: u64) -> Result<u64, Fault> {
        self.kept(bits)
    }

    /// Returns the value with the bits `bits`, such as a result that compiled code left in memory. The bits must be of a
    /// value of this step: bits kept from an earlier one may be of an object that a collection moved or freed.
    pub fn value_from_bits(&self, bits: u64) -> WasmValue<'gc> {
        WasmValue::new(bits)
    }

    /// Returns the handle of the host's text that the string `bits` is a part of, with the byte range of the part, or `None` if
    /// the runtime keeps the string's text.
    fn remote_text(&mut self, bits: u64) -> Result<Option<(u64, Range<usize>)>, Fault> {
        // The string holds the handle and the range in fields, so the host reads them in place.
        match self.state.layouts.text_place(self.calls.memory()?, bits)? {
            TextPlace::Host { handle, start, len } => {
                let start = start as usize;
                return Ok(Some((handle, start..start + len as usize)));
            }
            TextPlace::Runtime => return Ok(None),
            TextPlace::Unknown => {}
        }
        let handle = self.export()?.number(Export::StringHostText, &[bits])?;
        if handle == 0 {
            return Ok(None);
        }
        let mut area = [0; HOST_TEXT_BYTES as usize];
        self.calls.access.read(self.state.host_text_area, &mut area).map_err(|_| Fault::Malformed)?;
        let start = u32_at(&area, HOST_TEXT_START) as usize;
        let len = u32_at(&area, HOST_TEXT_LEN) as usize;
        Ok(Some((handle, start..start + len)))
    }

    /// Reads argument `position`, which must be below the count.
    fn read_arg(&self, position: u32) -> Result<WasmValue<'gc>, Fault> {
        let first = match self.arguments {
            Arguments::Given(args) => return Ok(WasmValue::new(*args.get(position as usize).ok_or(Fault::Malformed)?)),
            Arguments::Slots { first, .. } => first,
        };
        let window = self.state.stack_window.ok_or(Fault::Malformed)?;
        let memory = self.calls.memory()?;
        let stack = Stack::read(memory, window)?;
        Ok(WasmValue::new(direct::word(memory, stack.slot(first.wrapping_add(position)))?))
    }

    /// Holds `bits`, a value that the call made or read, and returns them. It is written to the current stack before the
    /// next export call, or at once outside a host call.
    fn kept(&mut self, bits: u64) -> Result<u64, Fault> {
        if self.eager {
            self.calls.keep(self.state, bits)?;
        } else {
            self.state.held.hold(bits);
        }
        Ok(bits)
    }

    /// Makes the arguments of [`Export::MakeErrorObject`] and calls it. The caller drops what this holds.
    fn make_error_object(&mut self, fault: Fault, message: Option<&str>, irritants: &[WasmValue<'gc>], calls: &[TraceCall<'_>]) -> Result<u64, Fault> {
        let message = match message {
            Some(message) => HostCx::string(self, message)?.bits,
            None => VALUE_VOID,
        };
        let irritants = HostCx::list(self, irritants)?;
        let mut shown = Vec::with_capacity(calls.len());
        for call in calls {
            let mut parts = [WasmValue::new(VALUE_FALSE); 3];
            if let Some(procedure) = call.procedure {
                parts[0] = WasmValue::new(HostCx::symbol(self, procedure)?.bits);
            }
            if let Some(file) = call.file {
                parts[1] = WasmValue::new(HostCx::string(self, file)?.bits);
            }
            if let Some(line) = call.line {
                parts[2] = HostCx::integer(self, i64::from(line))?;
            }
            shown.push(HostCx::list(self, &parts)?);
        }
        let calls = HostCx::list(self, &shown)?;
        self.export()?.value(Export::MakeErrorObject, &[fault.kind() as u64, message, irritants.bits, calls.bits])
    }

    /// Returns the head (`tail` false) or the tail of the pair `pair`.
    fn pair_field(&mut self, pair: WasmValue<'gc>, tail: bool) -> Result<WasmValue<'gc>, Fault> {
        if let Some(bits) = self.state.layouts.pair_field(self.calls.memory()?, pair.bits, tail)? {
            return Ok(WasmValue::new(bits));
        }
        let export = if tail {
            Export::Cdr
        } else {
            Export::Car
        };
        Ok(WasmValue::new(self.export()?.value(export, &[pair.bits])?))
    }

    /// Returns the character count and the byte length of `string`, if its layout is known.
    fn str_counts(&self, string: WasmStr<'gc>) -> Result<Option<(usize, usize)>, Fault> {
        if let Some(inline) = InlineText::of(string.bits) {
            return Ok(Some((inline.chars(), inline.len())));
        }
        let memory = self.calls.memory()?;
        if let Some(flat) = self.state.layouts.flat(memory, string.bits)? {
            return Ok(Some((flat.chars, flat.bytes.len())));
        }
        self.state.layouts.extern_counts(memory, string.bits)
    }

    /// Returns the address of the cell for `key` of the host's table reads, or `None` if the runtime gave no cells.
    fn table_cell(&mut self, key: u64) -> Result<Option<u32>, Fault> {
        let cells = match self.state.table_cells {
            Some(cells) => cells,
            None => {
                // Cells stay for the life of the module. Without them, every read is a `gc_table_get`.
                let cells = self.export()?.raw(Export::HintCells, &[u64::from(TABLE_CELLS)])? as u32;
                self.state.table_cells = Some(cells);
                cells
            }
        };
        if cells == 0 {
            return Ok(None);
        }
        let mixed = (key ^ key >> 32) as u32;
        let index = mixed.wrapping_mul(0x9E37_79B9) >> (32 - TABLE_CELLS.trailing_zeros());
        Ok(Some(cells.wrapping_add(index * HINT_CELL_BYTES)))
    }

    /// Spends one unit of work for each item of `items`, as [`ITEM_WORK`] says.
    fn spend_items(&mut self, items: usize) -> Result<(), Fault> {
        let work = (items as u64).saturating_mul(ITEM_WORK);
        self.calls.spend(self.state, work)
    }

    /// Writes `text` to the start of the runtime's scratch buffer and returns its length.
    fn text_to_scratch(&mut self, text: &str) -> Result<u64, Fault> {
        let len = u32::try_from(text.len()).map_err(|_| Fault::OutOfRange)?;
        let address = self.export()?.raw(Export::ScratchReserve, &[u64::from(len)])? as u32;
        if address == 0 {
            return Err(Fault::Malformed);
        }
        self.calls.access.write(address, text.as_bytes()).map_err(|_| Fault::Malformed)?;
        Ok(u64::from(len))
    }

    /// Reads `len` bytes of text from the start of the runtime's scratch buffer.
    fn text_from_scratch(&mut self, len: u32) -> Result<String, Fault> {
        let address = self.export()?.raw(Export::ScratchReserve, &[0])? as u32;
        let mut bytes = vec![0; len as usize];
        self.calls.access.read(address, &mut bytes).map_err(|_| Fault::Malformed)?;
        String::from_utf8(bytes).map_err(|_| Fault::Malformed)
    }

    /// Fills `vector` from `items`.
    fn filled(&mut self, items: &[WasmValue<'gc>]) -> Result<u64, Fault> {
        let len = u32::try_from(items.len()).map_err(|_| Fault::OutOfRange)?;
        let vector = self.export()?.value(Export::MakeVector, &[u64::from(len), VALUE_FALSE])?;
        for (index, item) in (0..len).zip(items) {
            self.export()?.status(Export::VectorSet, &[vector, u64::from(index), item.bits])?;
        }
        Ok(vector)
    }
}

impl<'gc> HostCx<'gc> for WasmCx<'_, 'gc> {
    type Value = WasmValue<'gc>;
    type Handle = WasmHandle;
    type Table = WasmTable<'gc>;
    type Shape = WasmShape<'gc>;
    type Symbol = WasmSymbol<'gc>;
    type Vector = WasmVector<'gc>;
    type Str = WasmStr<'gc>;

    fn len(&self) -> usize {
        self.arguments.count() as usize
    }

    fn arg(&self, position: usize) -> Option<WasmValue<'gc>> {
        let position = u32::try_from(position).ok().filter(|position| *position < self.arguments.count())?;
        self.read_arg(position).ok()
    }

    fn charge(&mut self, units: u64) -> Result<(), Fault> {
        self.calls.spend(self.state, units.saturating_mul(WORK_PER_FUEL))
    }

    fn void(&self) -> WasmValue<'gc> {
        WasmValue::new(VALUE_VOID)
    }

    fn boolean(&self, boolean: bool) -> WasmValue<'gc> {
        WasmValue::new(encoding::boolean(boolean))
    }

    fn as_boolean(&self, value: WasmValue<'gc>) -> Option<bool> {
        if value.bits == VALUE_TRUE {
            Some(true)
        } else if value.bits == VALUE_FALSE {
            Some(false)
        } else {
            None
        }
    }

    fn is_true(&self, value: WasmValue<'gc>) -> bool {
        encoding::is_true(value.bits)
    }

    fn char(&self, character: char) -> WasmValue<'gc> {
        WasmValue::new(encoding::char(character))
    }

    fn as_char(&self, value: WasmValue<'gc>) -> Option<char> {
        encoding::as_char(value.bits)
    }

    fn integer(&mut self, integer: i64) -> Result<WasmValue<'gc>, Fault> {
        if let Some(fixnum) = encoding::fixnum(integer) {
            return Ok(WasmValue::new(fixnum));
        }
        let bits = self.export()?.value(Export::NumFromI64, &[integer as u64])?;
        Ok(WasmValue::new(self.kept(bits)?))
    }

    fn as_integer(&mut self, value: WasmValue<'gc>) -> Option<i64> {
        // A bignum that fits an `i64` has no export that reads it, so only fixnums are read.
        encoding::as_fixnum(value.bits)
    }

    fn real(&mut self, real: f64) -> Result<WasmValue<'gc>, Fault> {
        if let Some(inline) = encoding::inline_flonum(real) {
            return Ok(WasmValue::new(inline));
        }
        let bits = self.export()?.value(Export::Flonum, &[real.to_bits()])?;
        Ok(WasmValue::new(self.kept(bits)?))
    }

    fn as_real(&mut self, value: WasmValue<'gc>) -> Option<f64> {
        if let Some(fixnum) = encoding::as_fixnum(value.bits) {
            return Some(fixnum as f64);
        }
        if let Some(inline) = encoding::as_inline_flonum(value.bits) {
            return Some(inline);
        }
        if value.kind() != KIND_NUMBER {
            return None;
        }
        if let Ok(Some(boxed)) = self.state.layouts.boxed_flonum(self.calls.memory().ok()?, value.bits) {
            return Some(boxed);
        }
        // A NaN is also the answer for a number that is no flonum, such as a ratio. The status tells them apart.
        self.export().ok()?.real(Export::AsFlonum, &[value.bits]).ok()
    }

    fn string(&mut self, text: &str) -> Result<WasmStr<'gc>, Fault> {
        let len = self.text_to_scratch(text)?;
        let bits = self.export()?.value(Export::StringFromScratch, &[len])?;
        Ok(WasmStr::new(self.kept(bits)?))
    }

    fn as_string(&mut self, value: WasmValue<'gc>) -> Result<Option<String>, Fault> {
        let Some(string) = HostCx::as_str(self, value) else { return Ok(None) };
        Ok(Some(self.str_text(string)?))
    }

    fn as_str(&mut self, value: WasmValue<'gc>) -> Option<WasmStr<'gc>> {
        if value.kind() != KIND_STRING {
            return None;
        }
        Some(WasmStr::new(value.bits))
    }

    fn str_value(&self, string: WasmStr<'gc>) -> WasmValue<'gc> {
        WasmValue::new(string.bits)
    }

    fn str_len(&mut self, string: WasmStr<'gc>) -> Result<usize, Fault> {
        if let Some((chars, _)) = self.str_counts(string)? {
            return Ok(chars);
        }
        Ok(self.export()?.status(Export::StringLen, &[string.bits])? as usize)
    }

    fn str_byte_len(&mut self, string: WasmStr<'gc>) -> Result<usize, Fault> {
        if let Some((_, bytes)) = self.str_counts(string)? {
            return Ok(bytes);
        }
        Ok(self.export()?.status(Export::StringByteLen, &[string.bits])? as usize)
    }

    /// Spends work by the length, as the runtime does when it copies the text to its scratch buffer.
    fn str_text(&mut self, string: WasmStr<'gc>) -> Result<String, Fault> {
        if let Some(inline) = InlineText::of(string.bits) {
            self.calls.spend(self.state, inline.len() as u64)?;
            let text = std::str::from_utf8(inline.bytes()).map_err(|_| Fault::Malformed)?;
            return Ok(text.to_string());
        }
        let flat_len = self.state.layouts.flat(self.calls.memory()?, string.bits)?.map(|flat| flat.bytes.len());
        if let Some(len) = flat_len {
            self.calls.spend(self.state, len as u64)?;
            let flat = self.state.layouts.flat(self.calls.memory()?, string.bits)?.ok_or(Fault::Malformed)?;
            let text = std::str::from_utf8(flat.bytes).map_err(|_| Fault::Malformed)?;
            return Ok(text.to_string());
        }
        // The host's own text is read where the host keeps it, so the runtime never reads it in.
        if let Some((handle, range)) = self.remote_text(string.bits)? {
            self.calls.spend(self.state, range.len() as u64)?;
            let objects = self.state.objects.borrow();
            let text = objects.any_text(handle).and_then(|text| text.get(range)).ok_or(Fault::Malformed)?;
            return Ok(text.to_string());
        }
        let len = self.export()?.status(Export::StringToScratch, &[string.bits])?;
        self.text_from_scratch(len)
    }

    fn external_string<T: HostText>(&mut self, text: T) -> Result<WasmStr<'gc>, Fault> {
        let content = text.text();
        if content.len() < COPY_EXTERNAL {
            return HostCx::string(self, content);
        }
        let bytes = u32::try_from(content.len()).map_err(|_| Fault::OutOfMemory)?;
        let chars = u32::try_from(content.chars().count()).map_err(|_| Fault::OutOfMemory)?;
        // The runtime takes the handle: it goes back to the host when the string is collected, or at once if making it fails.
        self.flush()?;
        let handle = self.state.objects.borrow_mut().keep_text(text);
        let bits = self.export()?.value(Export::MakeHostString, &[handle, u64::from(bytes), u64::from(chars)])?;
        Ok(WasmStr::new(self.kept(bits)?))
    }

    fn host_text<T: HostText + Clone>(&mut self, string: WasmStr<'gc>) -> Option<(T, Range<usize>)> {
        let (handle, range) = self.remote_text(string.bits).ok()??;
        let text = self.state.objects.borrow().text::<T>(handle)?.clone();
        Some((text, range))
    }

    fn symbol(&mut self, name: &str) -> Result<WasmSymbol<'gc>, Fault> {
        let len = self.text_to_scratch(name)?;
        let bits = self.export()?.value(Export::InternFromScratch, &[len])?;
        Ok(WasmSymbol::new(self.kept(bits)?))
    }

    fn as_symbol(&mut self, value: WasmValue<'gc>) -> Option<WasmSymbol<'gc>> {
        if value.kind() != KIND_SYMBOL {
            return None;
        }
        Some(WasmSymbol::new(value.bits))
    }

    fn symbol_value(&self, symbol: WasmSymbol<'gc>) -> WasmValue<'gc> {
        WasmValue::new(symbol.bits)
    }

    /// The runtime spends work by the length as it copies the name to its scratch buffer.
    fn symbol_text(&mut self, symbol: WasmSymbol<'gc>) -> Result<String, Fault> {
        let len = self.export()?.status(Export::SymbolToScratch, &[symbol.bits])?;
        self.text_from_scratch(len)
    }

    fn list(&mut self, items: &[WasmValue<'gc>]) -> Result<WasmValue<'gc>, Fault> {
        self.spend_items(items.len())?;
        let mut list = VALUE_NULL;
        // Each pair is an argument of the next `gc_cons`, which keeps it if it collects.
        for item in items.iter().rev() {
            list = self.export()?.value(Export::Cons, &[item.bits, list])?;
        }
        Ok(WasmValue::new(self.kept(list)?))
    }

    fn error_object(&mut self, fault: Fault, message: Option<&str>, irritants: &[WasmValue<'gc>], calls: &[TraceCall<'_>]) -> Result<WasmValue<'gc>, Fault> {
        let mark = self.state.held.mark();
        let made = self.make_error_object(fault, message, irritants, calls);
        let released = self.calls.release(self.state, mark);
        let bits = made?;
        released?;
        Ok(WasmValue::new(self.kept(bits)?))
    }

    fn list_items(&mut self, value: WasmValue<'gc>) -> Result<Option<Vec<WasmValue<'gc>>>, Fault> {
        let mut items = Vec::new();
        let mut rest = value;
        while rest.kind() == KIND_PAIR {
            // A cycle never ends the list, so each item pays as it is read.
            self.spend_items(1)?;
            let item = self.pair_field(rest, false)?;
            items.push(WasmValue::new(self.kept(item.bits)?));
            rest = self.pair_field(rest, true)?;
        }
        if rest.bits == VALUE_NULL {
            Ok(Some(items))
        } else {
            Ok(None)
        }
    }

    fn vector(&mut self, items: &[WasmValue<'gc>]) -> Result<WasmVector<'gc>, Fault> {
        self.spend_items(items.len())?;
        let bits = self.filled(items)?;
        Ok(WasmVector::new(self.kept(bits)?))
    }

    fn as_vector(&mut self, value: WasmValue<'gc>) -> Option<WasmVector<'gc>> {
        if value.kind() == KIND_VECTOR {
            return Some(WasmVector::new(value.bits));
        }
        None
    }

    fn vector_value(&self, vector: WasmVector<'gc>) -> WasmValue<'gc> {
        WasmValue::new(vector.bits)
    }

    fn vector_len(&mut self, vector: WasmVector<'gc>) -> Result<usize, Fault> {
        if let Some(len) = self.state.layouts.vector_len(self.calls.memory()?, vector.bits)? {
            return Ok(len);
        }
        Ok(self.export()?.status(Export::VectorLen, &[vector.bits])? as usize)
    }

    /// A vector that the host keeps is read through the runtime, which caches what it reads.
    fn vector_ref(&mut self, vector: WasmVector<'gc>, index: usize) -> Result<WasmValue<'gc>, Fault> {
        if let Some(bits) = self.state.layouts.vector_ref(self.calls.memory()?, vector.bits, index)? {
            return Ok(WasmValue::new(self.kept(bits)?));
        }
        let index = u32::try_from(index).map_err(|_| Fault::OutOfRange)?;
        let bits = self.export()?.value(Export::VectorRef, &[vector.bits, u64::from(index)])?;
        Ok(WasmValue::new(self.kept(bits)?))
    }

    fn vector_items(&mut self, vector: WasmVector<'gc>) -> Result<Vec<WasmValue<'gc>>, Fault> {
        let len = self.vector_len(vector)?;
        self.spend_items(len)?;
        let mut items = Vec::with_capacity(len);
        for index in 0..len {
            items.push(self.vector_ref(vector, index)?);
        }
        Ok(items)
    }

    fn table(&mut self, entries: &[(WasmValue<'gc>, WasmValue<'gc>)]) -> Result<WasmTable<'gc>, Fault> {
        self.spend_items(entries.len())?;
        let table = self.export()?.value(Export::MakeTable, &[])?;
        // The table is an argument of each `gc_table_set`, which keeps it if it collects.
        for (key, value) in entries {
            self.export()?.status(Export::TableSet, &[table, key.bits, value.bits])?;
        }
        Ok(WasmTable::new(self.kept(table)?))
    }

    fn as_table(&mut self, value: WasmValue<'gc>) -> Option<WasmTable<'gc>> {
        if value.kind() == KIND_TABLE {
            return Some(WasmTable::new(value.bits));
        }
        None
    }

    fn table_value(&self, table: WasmTable<'gc>) -> WasmValue<'gc> {
        WasmValue::new(table.bits)
    }

    fn table_len(&mut self, table: WasmTable<'gc>) -> Result<usize, Fault> {
        Ok(self.export()?.status(Export::TableLen, &[table.bits])? as usize)
    }

    /// A table that the host keeps is read through the runtime, which caches what it reads.
    ///
    /// The host reads the table in place through a cell of the inline table read, as compiled code does. A miss asks the
    /// runtime, which fills the cell.
    fn table_get(&mut self, table: WasmTable<'gc>, key: WasmValue<'gc>) -> Result<Option<WasmValue<'gc>>, Fault> {
        let Some(cell) = self.table_cell(key.bits)? else {
            let Some(bits) = self.export()?.optional(Export::TableGet, &[table.bits, key.bits], ERR_NOT_FOUND)? else { return Ok(None) };
            return Ok(Some(WasmValue::new(self.kept(bits)?)));
        };
        let memory = self.calls.memory()?;
        let epoch = direct::word(memory, self.state.hint_epoch)?;
        match self.state.layouts.table_hinted(memory, table.bits, key.bits, cell, epoch)? {
            Hinted::Found(bits) => return Ok(Some(WasmValue::new(self.kept(bits)?))),
            Hinted::Absent => return Ok(None),
            Hinted::Miss => {}
        }
        let args = [table.bits, key.bits, u64::from(cell)];
        let Some(bits) = self.export()?.optional(Export::TableGetHinted, &args, ERR_NOT_FOUND)? else { return Ok(None) };
        Ok(Some(WasmValue::new(self.kept(bits)?)))
    }

    fn table_set(&mut self, table: WasmTable<'gc>, key: WasmValue<'gc>, value: WasmValue<'gc>) -> Result<(), Fault> {
        self.export()?.status(Export::TableSet, &[table.bits, key.bits, value.bits]).map(drop)
    }

    fn table_keys(&mut self, table: WasmTable<'gc>) -> Result<Vec<WasmValue<'gc>>, Fault> {
        let len = self.table_len(table)?;
        self.spend_items(len)?;
        let keys = self.export()?.value(Export::TableKeys, &[table.bits])?;
        self.vector_items(WasmVector::new(keys))
    }

    fn shape(&mut self, keys: &[WasmValue<'gc>]) -> Result<WasmShape<'gc>, Fault> {
        self.spend_items(keys.len())?;
        let listed = self.filled(keys)?;
        let bits = self.export()?.raw(Export::MakeShape, &[listed])?;
        if bits == ERROR_SENTINEL {
            let status = self.export()?.last_error()?;
            if status == ERR_INVALID_ARG {
                return Err(Fault::WrongType);
            }
            return Err(fault_of(status));
        }
        Ok(WasmShape::new(self.kept(bits)?))
    }

    fn as_shape(&mut self, value: WasmValue<'gc>) -> Option<WasmShape<'gc>> {
        // A shape is an object of its own type, so the value's bits and its header tell.
        let shape = self.state.layouts.is_shape(self.calls.memory().ok()?, value.bits).ok()?;
        if shape {
            Some(WasmShape::new(value.bits))
        } else {
            None
        }
    }

    fn shape_value(&self, shape: WasmShape<'gc>) -> WasmValue<'gc> {
        WasmValue::new(shape.bits)
    }

    fn shaped_table(&mut self, shape: WasmShape<'gc>, values: &[WasmValue<'gc>]) -> Result<WasmTable<'gc>, Fault> {
        self.spend_items(values.len())?;
        let listed = self.filled(values)?;
        let bits = self.export()?.value(Export::MakeShapedTable, &[shape.bits, listed])?;
        Ok(WasmTable::new(self.kept(bits)?))
    }

    /// The runtime caches what it reads of the table, as the VM does. It takes the handle, and gives it back if making the
    /// table fails.
    fn external_table<T: HostTable>(&mut self, table: T, shape: Option<WasmShape<'gc>>, bytes: usize) -> Result<WasmTable<'gc>, Fault> {
        let bytes = u32::try_from(bytes).map_err(|_| Fault::OutOfMemory)?;
        self.flush()?;
        let (handle, writable, limit) = self.state.objects.borrow_mut().keep_table(Box::new(table));
        let shape = match shape {
            Some(shape) => shape.bits,
            None => VALUE_FALSE,
        };
        let args = [handle, shape, u64::from(writable), u64::from(bytes), u64::from(limit)];
        let bits = self.export()?.value(Export::MakeHostTable, &args)?;
        Ok(WasmTable::new(self.kept(bits)?))
    }

    /// The runtime caches what it reads of the vector, as for [`WasmCx::external_table`].
    fn external_vector<T: HostVector>(&mut self, vector: T, bytes: usize) -> Result<WasmVector<'gc>, Fault> {
        let bytes = u32::try_from(bytes).map_err(|_| Fault::OutOfMemory)?;
        self.flush()?;
        let (handle, writable, len, limit) = self.state.objects.borrow_mut().keep_vector(Box::new(vector));
        let Ok(len) = u32::try_from(len) else {
            self.state.objects.borrow_mut().drop_handle(handle);
            return Err(Fault::OutOfRange);
        };
        let args = [handle, u64::from(len), u64::from(writable), u64::from(bytes), u64::from(limit)];
        let bits = self.export()?.value(Export::MakeHostVector, &args)?;
        Ok(WasmVector::new(self.kept(bits)?))
    }

    /// The runtime compares the reference by identity: `kind`'s equality and hash are not used on wasm, and the arena does not
    /// count `bytes`.
    fn external<T: Any>(&mut self, _kind: &'static ExternalKind<T>, data: T, _bytes: usize) -> Result<WasmValue<'gc>, Fault> {
        // The flush comes first, so a failed one leaves no handle behind.
        self.flush()?;
        let handle = self.state.externals.keep(Box::new(data));
        let made = match self.export() {
            Ok(calls) => calls.value(Export::MakeExternal, &[u64::from(HOST_EXTERNAL_KIND), handle]),
            Err(fault) => Err(fault),
        };
        if made.is_err() {
            self.state.externals.drop_handle(handle);
        }
        Ok(WasmValue::new(self.kept(made?)?))
    }

    fn as_external<T: Any>(&mut self, value: WasmValue<'gc>) -> Option<&T> {
        if value.kind() != KIND_EXTERNAL {
            return None;
        }
        let kind = self.export().ok()?.status(Export::ExternalKind, &[value.bits]).ok()?;
        if kind != HOST_EXTERNAL_KIND {
            return None;
        }
        let handle = self.export().ok()?.number(Export::ExternalHandle, &[value.bits]).ok()?;
        self.state.externals.get(handle)?.downcast_ref::<T>()
    }

    fn root(&mut self, value: WasmValue<'gc>) -> Result<WasmHandle, Fault> {
        self.calls.root(self.state, value)
    }

    fn root_value(&mut self, handle: &WasmHandle) -> Result<WasmValue<'gc>, Fault> {
        let value = self.calls.root_value(self.state, handle)?;
        Ok(WasmValue::new(self.kept(value.bits)?))
    }

    /// The scope is the part of the current stack above the values held when it starts.
    fn scope<D: 'static>(
        &mut self,
        data: &mut D,
        carried: &[WasmValue<'gc>],
        body: ScopeBody<Self, D, WasmValue<'gc>>,
    ) -> Result<WasmValue<'gc>, Fault> {
        let mark = self.state.held.mark();
        let result = body(self, data, carried);
        let released = self.calls.release(self.state, mark);
        let bits = result?.bits;
        released?;
        Ok(WasmValue::new(self.kept(bits)?))
    }

    /// Calls `procedure` as a callback, through the engine ([`HostAccess::call_procedure`]): a run of its own above the values that the
    /// host holds, on the same step and allowance. A deeper call than [`crate::MAX_NESTED`] fails with
    /// [`Fault::OutOfRange`], and a procedure that yields with [`Fault::NoCoroutine`], as on the VM. See
    /// `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
    fn call(&mut self, procedure: WasmValue<'gc>, args: &[WasmValue<'gc>]) -> Result<Called<WasmValue<'gc>>, Fault> {
        let list = self.list(args)?;
        // The run may collect, so the procedure and its arguments are held below it.
        self.state.held.hold(procedure.bits);
        self.state.held.hold(list.bits);
        let called = self.calls.access.call_procedure(self.state, procedure.bits, list.bits)?;
        // The result is held before the host uses it: the host's next export call may collect.
        Ok(match called {
            Called::Done(bits) => Called::Done(WasmValue::new(self.kept(bits)?)),
            Called::Raised(bits) => Called::Raised(WasmValue::new(self.kept(bits)?)),
        })
    }
}
