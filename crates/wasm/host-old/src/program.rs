//! Compiled programs in a runtime: linking the code that a compile inside the runtime made, and starting and going on with
//! runs. See `docs/wasm-abi/compiled-programs-and-loading.md`, sections 4.18 to 4.20.
//!
//! The host compiles nothing: every module that it links comes from the runtime, the support module from
//! `gc_support_module()` and a program's code from `gc_program_code`.

use std::cell::RefCell;
use std::rc::Rc;

use ragwort_embedding_host::Fault;

use crate::backend::{Ran, WasmSession};
use crate::cx::{Calls, ERROR_SENTINEL, WasmValue, fault_of};
use crate::engine::{Access, EngineError, Export, HostEngine, TrapKind};
use crate::layout::{
    PAUSE_NOW, PROGRAM_CODE_BYTES, PROGRAM_CODE_INIT, PROGRAM_CODE_LINK, PROGRAM_CODE_NONE, PROGRAM_CODE_ROOT, PROGRAM_CODE_TABLE_SIZE,
    STATUS_HOST_YIELDED, STATUS_PAUSED, STATUS_RAISED, STATUS_YIELDED, SUPPORT_COUNT, VALUE_NULL, VALUE_VALUES, VALUE_VOID, WINDOW_COUNT,
    WINDOW_END, WINDOW_PAUSE_AT, WINDOW_SP, WINDOW_VALUE,
};
use crate::state::{HostState, WasmHandle};

/// The units of work that a run may do between two pauses. A run reaches a step boundary at least this often, so the
/// collector can move objects between its slices.
pub const SLICE: u64 = 1 << 26;

/// A compiled program linked into a runtime: its instance, where its functions are in the shared table, and its program
/// vector, which a root slot keeps.
pub(crate) struct WasmProgram<E: HostEngine> {
    /// Shared by the forms of one linked module. Never read: it keeps the engine's instance of the code as long as the program.
    #[allow(dead_code)]
    code: Rc<E::Code>,
    table_base: u32,
    root: u32,
    program: WasmHandle,
}

/// What the runtime keeps of the compiled code that it runs: the support module, the next free slot of the shared table, and
/// the modules that compiles inside the runtime made, each with its table base, by the link number that its code cell holds.
struct Linked<E: HostEngine> {
    support: Rc<E::Code>,
    next_base: u32,
    live: Vec<(Rc<E::Code>, u32)>,
}

/// What a [`WasmRuntime`](crate::WasmRuntime) has linked of compiled code, shared with its engine's import `ragwort.host_code`, which runs
/// compiled code from inside the runtime.
pub struct Links<E: HostEngine>(Rc<RefCell<Option<Linked<E>>>>);

impl<E: HostEngine> Links<E> {
    pub(crate) fn new() -> Self {
        Self(Rc::new(RefCell::new(None)))
    }

    /// Returns the support module, which runs of compiled code enter through, once a program is loaded.
    pub(crate) fn support(&self) -> Option<Rc<E::Code>> {
        self.0.borrow().as_ref().map(|linked| Rc::clone(&linked.support))
    }

    /// Links `support`, the support module, unless a load has.
    pub(crate) fn ensure_support(&self, cx: &mut E::Cx<'_>, support: &E::Module) -> Result<(), LoadError> {
        if self.support().is_some() {
            return Ok(());
        }
        let code = E::link_code(cx, support, 0, SUPPORT_COUNT)?;
        let ready = E::call_code(cx, &code, "init", &[]).map_err(EngineError::Trap)?;
        if ready as i64 != 1 {
            return Err(LoadError::Engine(EngineError::CodeStamp));
        }
        *self.0.borrow_mut() = Some(Linked { support: Rc::new(code), next_base: SUPPORT_COUNT, live: Vec::new() });
        Ok(())
    }

    /// Links `loaded` at the next free range of `table_size` slots of the shared table. Returns the code and its table base.
    /// Fails with [`Fault::NotPending`] before the support module is linked.
    pub(crate) fn link(&self, cx: &mut E::Cx<'_>, loaded: &E::Module, table_size: u32) -> Result<(E::Code, u32), LoadError> {
        let Some(table_base) = self.0.borrow().as_ref().map(|linked| linked.next_base) else {
            return Err(LoadError::Fault(Fault::NotPending));
        };
        let code = E::link_code(cx, loaded, table_base, table_size)?;
        let next_base = table_base.checked_add(table_size).ok_or(LoadError::Fault(Fault::OutOfMemory))?;
        if let Some(linked) = self.0.borrow_mut().as_mut() {
            linked.next_base = next_base;
        }
        Ok((code, table_base))
    }
}

impl<E: HostEngine> Links<E> {
    /// Returns the code and table base of the module that [`Links::add_live`] numbered `link`.
    fn live(&self, link: u32) -> Option<(Rc<E::Code>, u32)> {
        let linked = self.0.borrow();
        let (code, table_base) = linked.as_ref()?.live.get(link as usize)?;
        Some((Rc::clone(code), *table_base))
    }

    /// Returns how many modules that compiles inside the runtime made are linked.
    pub(crate) fn live_count(&self) -> usize {
        self.0.borrow().as_ref().map_or(0, |linked| linked.live.len())
    }

    /// Keeps `code`, linked at `table_base`, for the other forms of its module, and returns its link number.
    fn add_live(&self, code: Rc<E::Code>, table_base: u32) -> Result<u32, LoadError> {
        let mut linked = self.0.borrow_mut();
        let Some(linked) = linked.as_mut() else { return Err(LoadError::Fault(Fault::NotPending)) };
        let link = u32::try_from(linked.live.len()).ok().filter(|link| *link != PROGRAM_CODE_NONE).ok_or(LoadError::Fault(Fault::OutOfMemory))?;
        linked.live.push((code, table_base));
        Ok(link)
    }
}

impl<E: HostEngine> Clone for Links<E> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

/// A program could not be loaded.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LoadError {
    /// The engine refused a module or could not link it.
    Engine(EngineError),
    /// The runtime refused an operation of the load, such as making a constant.
    Fault(Fault),
}

impl From<EngineError> for LoadError {
    fn from(error: EngineError) -> Self {
        Self::Engine(error)
    }
}

impl From<Fault> for LoadError {
    fn from(fault: Fault) -> Self {
        Self::Fault(fault)
    }
}

/// Calls `init`, the init export of a form of `code`, with the root slot of its program vector. A trap breaks the runtime.
fn call_init<E: HostEngine>(cx: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, code: &E::Code, init: &str, slot: u32) -> Result<(), LoadError> {
    let ready = match E::call_code(cx, code, init, &[u64::from(slot)]) {
        Ok(ready) => ready,
        Err(trap) => {
            state.borrow_mut().broken = Some(trap.message.clone());
            return Err(LoadError::Engine(EngineError::Trap(trap)));
        }
    };
    // `init` returns 2 when the runtime refused the module's inline table-read cells.
    if ready as i64 == 2 {
        return Err(LoadError::Fault(Fault::OutOfMemory));
    }
    // It returns 3 when the program vector is not a vector that holds every item the code reads.
    if ready as i64 == 3 {
        return Err(LoadError::Fault(Fault::Malformed));
    }
    if ready as i64 != 1 {
        return Err(LoadError::Engine(EngineError::CodeStamp));
    }
    Ok(())
}

/// Links `program`, a program value that a compile in this runtime made, with the module `module`: makes its program vector
/// in a root slot from the values of its constants as they are (`gc_program`), compiles and links its code (`gc_program_code`),
/// and calls its `init`. A module that several forms share is compiled and linked by its first form only: the host records
/// its link number in the module's code cell (`gc_program_linked`), and the later forms reuse it. The support module must be
/// linked. See `docs/wasm-abi/compiled-programs-and-loading.md`, sections 4.19 and 4.20.
pub(crate) fn link_live<E: HostEngine>(cx: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, program: u64, module: u64) -> Result<WasmProgram<E>, LoadError> {
    let (handle, header, bytes) = {
        let mut held = state.borrow_mut();
        let mut calls = Calls { access: &mut *cx, error_word: held.last_error_word };
        // Read the code bytes before `Export::Program` allocates (a collection there could move `program`).
        let total = calls.status(Export::ProgramCode, &[program])? as usize;
        let address = calls.raw(Export::ScratchReserve, &[0])? as u32 as usize;
        let copied = calls.memory()?.get(address..address + total).ok_or(Fault::Malformed)?;
        let header = CodeHeader::read(copied).ok_or(Fault::Malformed)?;
        let bytes = copied.get(PROGRAM_CODE_BYTES as usize..).ok_or(Fault::Malformed)?.to_vec();
        let vector = calls.value(Export::Program, &[program, module])?;
        let handle = calls.root(&mut held, WasmValue::new(vector))?;
        (handle, header, bytes)
    };
    let (code, table_base) = if header.link == PROGRAM_CODE_NONE {
        let loaded = E::load_code(cx, &bytes)?;
        let (code, table_base) = links.link(cx, &loaded, header.table_size)?;
        let code = Rc::new(code);
        if header.init != PROGRAM_CODE_NONE {
            let link = links.add_live(Rc::clone(&code), table_base)?;
            let held = state.borrow();
            let mut calls = Calls { access: &mut *cx, error_word: held.last_error_word };
            calls.status(Export::ProgramLinked, &[program, u64::from(link)])?;
        }
        (code, table_base)
    } else {
        links.live(header.link).ok_or(LoadError::Fault(Fault::Malformed))?
    };
    let slot = state.borrow().roots.slot(&handle)?;
    state.borrow_mut().programs.push(handle.clone());
    call_init::<E>(cx, state, &code, &header.init_name(), slot)?;
    Ok(WasmProgram { code, table_base, root: header.root, program: handle })
}

/// Returns the little-endian `u32` at `offset` of `copied`, or `None` past its end.
fn header_word(copied: &[u8], offset: u32) -> Option<u32> {
    let start = offset as usize;
    let bytes = copied.get(start..start + 4)?;
    Some(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
}

/// The header that `gc_program_code` writes before a program's code.
struct CodeHeader {
    table_size: u32,
    root: u32,
    init: u32,
    link: u32,
}

impl CodeHeader {
    /// Reads the header at the start of `copied`, or `None` if it is too short.
    fn read(copied: &[u8]) -> Option<CodeHeader> {
        Some(CodeHeader {
            table_size: header_word(copied, PROGRAM_CODE_TABLE_SIZE)?,
            root: header_word(copied, PROGRAM_CODE_ROOT)?,
            init: header_word(copied, PROGRAM_CODE_INIT)?,
            link: header_word(copied, PROGRAM_CODE_LINK)?,
        })
    }

    /// Returns the name of the program's `init` export.
    fn init_name(&self) -> String {
        if self.init == PROGRAM_CODE_NONE {
            "init".to_string()
        } else {
            format!("init{}", self.init)
        }
    }
}

/// Starts a run of the body of `program`, a procedure of no arguments, and returns how it ended: a value, a raise, or a
/// pause for a step boundary.
pub(crate) fn run_program<'gc, E: HostEngine>(cx: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, support: &E::Code, program: &WasmProgram<E>) -> Result<Ran<'gc>, Fault> {
    let index = program.table_base + program.root;
    let held = state.borrow();
    let mut calls = Calls { access: &mut *cx, error_word: held.last_error_word };
    // A program of another runtime fails here, so its table range is never read in this one.
    held.roots.slot(&program.program)?;
    let closure = calls.value(Export::MakeClosure, &[u64::from(index), 0, 0])?;
    drop(held);
    enter_run::<E>(cx, state, support, "enter_0", &[u64::from(index), closure])
}

/// Goes on with a run that paused, as [`Wasm::run`](crate::Wasm::run) does.
pub(crate) fn resume_run<'gc, E: HostEngine>(session: &mut WasmSession<'_, 'gc, E>) -> Result<Ran<'gc>, Fault> {
    let support = session.support();
    let (instance, state) = session.parts();
    let Some(support) = support else { return Err(Fault::NotPending) };
    enter_run::<E>(&mut E::cx(instance), state, &support, "continue_run", &[])
}

impl Calls<'_> {
    /// Returns the values that a run which just ended with `VALUES` left at `sp`. The next runtime call may overwrite them.
    fn returned_values(&mut self, state: &mut HostState) -> Result<Vec<u64>, Fault> {
        let window = self.stack_window(state)?;
        let count = self.read_word(window + WINDOW_COUNT)?;
        // `sp` and `end` are `u32`s.
        let sp = self.read_word(window + WINDOW_SP)? as u32;
        let end = self.read_word(window + WINDOW_END)? as u32;
        if count > u64::from(end.saturating_sub(sp) / 8) {
            return Err(Fault::Malformed);
        }
        let mut bytes = vec![0; count as usize * 8];
        self.access.read(sp, &mut bytes).map_err(|_| Fault::Malformed)?;
        let mut values = Vec::with_capacity(count as usize);
        for word in bytes.as_chunks::<8>().0 {
            values.push(u64::from_le_bytes(*word));
        }
        Ok(values)
    }

    /// Reads the `u64` at `address`.
    fn read_word(&mut self, address: u32) -> Result<u64, Fault> {
        let mut word = [0; 8];
        self.access.read(address, &mut word).map_err(|_| Fault::Malformed)?;
        Ok(u64::from_le_bytes(word))
    }
}

/// Resumes `coroutine` with `values`, as [`Wasm::resume`](crate::Wasm::resume) does.
pub(crate) fn resume_coroutine<'gc, E: HostEngine>(
    session: &mut WasmSession<'_, 'gc, E>,
    coroutine: WasmValue<'gc>,
    values: &[WasmValue<'gc>],
) -> Result<Ran<'gc>, Fault> {
    let support = session.support();
    let (instance, state) = session.parts();
    let Some(support) = support else { return Err(Fault::NotPending) };
    let (val, list) = match values {
        [only] => (only.bits(), VALUE_NULL),
        [] => (VALUE_VALUES, VALUE_NULL),
        many => {
            let mut held = state.borrow_mut();
            let mut calls = Calls { access: &mut *instance, error_word: held.last_error_word };
            let mut list = VALUE_NULL;
            for item in many.iter().rev() {
                list = calls.value(Export::Cons, &[item.bits(), list])?;
                calls.keep(&mut held, list)?;
            }
            (VALUE_VALUES, list)
        }
    };
    enter_run::<E>(&mut E::cx(instance), state, &support, "enter_resume", &[coroutine.bits(), val, list])
}

/// Resumes `coroutine` by raising `raised` inside it, as [`Wasm::raise_in`](crate::Wasm::raise_in) does.
pub(crate) fn raise_in_coroutine<'gc, E: HostEngine>(
    session: &mut WasmSession<'_, 'gc, E>,
    coroutine: WasmValue<'gc>,
    raised: WasmValue<'gc>,
) -> Result<Ran<'gc>, Fault> {
    let support = session.support();
    let (instance, state) = session.parts();
    let Some(support) = support else { return Err(Fault::NotPending) };
    enter_run::<E>(&mut E::cx(instance), state, &support, "enter_raise_in", &[coroutine.bits(), raised.bits()])
}

/// Closes `coroutine`, running its `after` winders first, as [`Wasm::close`](crate::Wasm::close) does.
pub(crate) fn close_coroutine<'gc, E: HostEngine>(
    session: &mut WasmSession<'_, 'gc, E>,
    coroutine: WasmValue<'gc>,
) -> Result<Ran<'gc>, Fault> {
    let support = session.support();
    let (instance, state) = session.parts();
    let Some(support) = support else { return Err(Fault::NotPending) };
    enter_run::<E>(&mut E::cx(instance), state, &support, "enter_close", &[coroutine.bits()])
}

/// Calls support export `name` with `args`, with the next slice set, and returns how the run ended. Collections inside the
/// step stay on: compiled code keeps its values below `sp` around each call that may collect (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18).
/// Compiled code pauses instead of running out of work, so a pause in the allowance's last slice is [`Fault::OutOfFuel`],
/// and the host unwinds the run.
pub(crate) fn enter_run<'gc, E: HostEngine>(
    instance: &mut E::Cx<'_>,
    state: &Rc<RefCell<HostState>>,
    support: &E::Code,
    name: &str,
    args: &[u64],
) -> Result<Ran<'gc>, Fault> {
    // `continue_run` goes on with the frames of a paused run, which are already above the values held below it.
    let fresh = name != "continue_run";
    let pause_at = {
        let mut held = state.borrow_mut();
        let mut calls = Calls { access: &mut *instance, error_word: held.last_error_word };
        if !fresh && (held.held.pushed > 0 || !held.held.pending.is_empty()) {
            // The paused run's frames would return below the values held since it paused, and write over them.
            return Err(Fault::NotPending);
        }
        calls.flush(&mut held)?;
        // The run's frames start at `sp`, so the slots that the host released go first.
        calls.settle(&mut held)?;
        let left = calls.work_left(&mut held)?;
        let pause_at = left.saturating_sub(SLICE);
        calls.status(Export::SetPause, &[pause_at])?;
        pause_at
    };
    if fresh {
        state.borrow_mut().held.run_starts();
    }
    state.borrow_mut().running = true;
    let ran = E::call_code(instance, support, name, args);
    state.borrow_mut().running = false;
    let mut held = state.borrow_mut();
    // Only a run that returned the sentinel paused: a value may leave an earlier pause's status in the last-error word.
    let paused = matches!(ran, Ok(result) if result == ERROR_SENTINEL) && {
        let mut word = [0; 4];
        instance.read(held.last_error_word, &mut word).is_ok() && i32::from_le_bytes(word) == STATUS_PAUSED
    };
    if !paused {
        // The run's frames are gone, so the values held below it are on top again.
        held.held.run_ends();
    }
    // An export that the run reached through a host call may have trapped while the run went on.
    if ran.is_ok()
        && let Some(message) = instance.trapped()
    {
        held.broken = Some(message.to_string());
        return Err(Fault::Malformed);
    }
    let mut calls = Calls { access: &mut *instance, error_word: held.last_error_word };
    // The status is read before the next export call, which clears the last-error word.
    let status = calls.last_error()?;
    let result = match ran {
        Ok(result) => result,
        Err(trap) => {
            // The trap may have stopped compiled code or the runtime part way, so the runtime gets no more calls.
            held.broken = Some(trap.message.clone());
            return Err(match trap.kind {
                TrapKind::OutOfFuel | TrapKind::Interrupted => Fault::OutOfFuel,
                TrapKind::Other => Fault::Malformed,
            });
        }
    };
    if result != ERROR_SENTINEL {
        let returned = if result == VALUE_VALUES {
            calls.returned_values(&mut held)?.first().copied().unwrap_or(VALUE_VOID)
        } else {
            result
        };
        calls.keep(&mut held, returned)?;
        return Ok(Ran::Done(WasmValue::new(returned)));
    }
    let window = calls.stack_window(&mut held)?;
    if status == i64::from(STATUS_PAUSED) {
        let mut word = [0; 8];
        calls.access.read(window + WINDOW_PAUSE_AT, &mut word).map_err(|_| Fault::Malformed)?;
        // With no pause point left, only the allowance's end or an allocation's request makes a charge pause.
        if pause_at > 0 || u64::from_le_bytes(word) == PAUSE_NOW {
            // A cancelled run ends at its next pause, as the VM's ends at its next slice.
            if held.cancel.as_ref().is_some_and(ragwort_embedding_host::CancelToken::is_cancelled) {
                calls.status(Export::UnwindRun, &[])?;
                held.held.run_ends();
                return Err(Fault::Cancelled);
            }
            return Ok(Ran::Paused);
        }
        calls.status(Export::UnwindRun, &[])?;
        held.held.run_ends();
        return Err(Fault::OutOfFuel);
    }
    if status == i64::from(STATUS_RAISED) {
        let mut word = [0; 8];
        calls.access.read(window + WINDOW_VALUE, &mut word).map_err(|_| Fault::Malformed)?;
        let raised = u64::from_le_bytes(word);
        calls.keep(&mut held, raised)?;
        return Ok(Ran::Raised(WasmValue::new(raised)));
    }
    if status == i64::from(STATUS_YIELDED) || status == i64::from(STATUS_HOST_YIELDED) {
        let mut word = [0; 8];
        calls.access.read(window + WINDOW_VALUE, &mut word).map_err(|_| Fault::Malformed)?;
        let value = u64::from_le_bytes(word);
        let yielded = if value == VALUE_VALUES {
            calls.returned_values(&mut held)?
        } else {
            vec![value]
        };
        let mut values = Vec::with_capacity(yielded.len());
        for bits in yielded {
            held.held.hold(bits);
            values.push(WasmValue::new(bits));
        }
        calls.flush(&mut held)?;
        return Ok(Ran::Yielded { values, host: status == i64::from(STATUS_HOST_YIELDED) });
    }
    // A fatal fault: the run's records are dropped before the host enters again.
    calls.status(Export::UnwindRun, &[])?;
    Err(fault_of(status))
}
