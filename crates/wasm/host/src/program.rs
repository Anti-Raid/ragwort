//! Compiled programs in a [`WasmRuntime`]: loading one, and starting and going on with its runs. See `ABI.md`, section
//! 4.18.
//!
//! A compile of [`Wasm`](crate::Wasm) returns a program value ([`Compiled::to_value`]) in the compiler's arena. The host
//! reads it back with [`Compiled::from_value`] and loads it into a runtime with [`WasmRuntime::load`]. Programs of one module
//! share a [`WasmModule`], whose vector holds the module's variables.

use std::rc::Rc;

use ragwort_common_core::Fault;
use ragwort_common_front::Ran;
use ragwort_common_types::gc::Value;
use ragwort_wasm_compiler::codegen::{Compiled, Constant, LibraryImage, Linked as LinkedModule, Part};
use ragwort_wasm_compiler::support::{SUPPORT_FUNCTIONS, enter_name};
use ragwort_wasm_layout::{PAUSE_NOW, PROGRAM_CONSTANTS, PROGRAM_MODULE, STATUS_PAUSED, STATUS_RAISED, WINDOW_PAUSE_AT, WINDOW_VALUE};

use crate::backend::{Wasm, WasmRuntime, WasmSession};
use crate::cx::{Calls, ERROR_SENTINEL, WasmValue, fault_of};
use crate::engine::{Engine, EngineError, Export};
use crate::state::{HostState, WasmHandle};

/// The units of work that a run may do between two pauses. A run reaches a step boundary at least this often, so the
/// collector can move objects between its slices.
pub const SLICE: u64 = 1 << 26;

/// The vector of a module's variables in a runtime, which the programs of the module share.
pub struct WasmModule {
    vector: WasmHandle,
    slots: u32,
}

impl WasmModule {
    /// Returns the number of the module's variables.
    pub fn slots(&self) -> u32 {
        self.slots
    }
}

/// A compiled program loaded into a runtime: its instance, where its functions are in the shared table, and its program
/// vector, which a root slot keeps.
pub struct WasmProgram<E: Engine> {
    /// Shared by the forms of one linked module.
    code: Rc<E::Code>,
    table_base: u32,
    root: u32,
    program: WasmHandle,
}

impl<E: Engine> WasmProgram<E> {
    /// Returns the engine's instance of the program's module.
    pub fn code(&self) -> &E::Code {
        &self.code
    }
}

/// What the runtime keeps of the compiled code that it runs: the support module, and the next free slot of the shared table.
pub(crate) struct Linked<E: Engine> {
    pub(crate) support: E::Code,
    next_base: u32,
}

/// A program could not be loaded.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LoadError {
    /// The engine refused a module or could not link it.
    Engine(EngineError),
    /// The runtime refused an operation of the load, such as making a constant.
    Fault(Fault),
    /// The program imports a library of this name, which no [`WasmRuntime::add_library`] or
    /// [`WasmRuntime::register_library`] gave the runtime.
    UnknownLibrary(String),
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

impl<E: Engine> WasmRuntime<E> {
    /// Makes the vector of a module with `slots` variables, each `UNDEFINED` until a program defines it.
    pub fn make_module(&mut self, slots: u32) -> Result<WasmModule, Fault> {
        let (instance, state, _linked) = self.parts_linked();
        let mut state = state.borrow_mut();
        let mut calls = Calls { access: instance, error_word: state.last_error_word };
        calls.status(Export::BeginStep, &[])?;
        state.scope.clear();
        let made = module_vector(&mut calls, &mut state, slots);
        calls.status(Export::EndStep, &[])?;
        Ok(WasmModule { vector: made?, slots })
    }

    /// Makes the vector of the library in `image`, a library that ran on the VM, and registers it under the image's name, so
    /// that programs loaded later can import it. See `ABI.md`, section 4.18.
    pub fn add_library(&mut self, image: &LibraryImage) -> Result<WasmModule, Fault> {
        let slots = u32::try_from(image.items.len()).map_err(|_| Fault::OutOfMemory)?;
        let (instance, state, _linked) = self.parts_linked();
        let mut state = state.borrow_mut();
        let mut calls = Calls { access: instance, error_word: state.last_error_word };
        calls.status(Export::BeginStep, &[])?;
        state.scope.clear();
        // The image's values are held in Rust locals between export calls, so no collection may run inside this step.
        calls.status(Export::CollectInsideSteps, &[0])?;
        let made = library_vector(&mut calls, &mut state, image, slots);
        calls.status(Export::CollectInsideSteps, &[1])?;
        calls.status(Export::EndStep, &[])?;
        drop(state);
        let module = WasmModule { vector: made?, slots };
        self.register_library(&image.name, &module);
        Ok(module)
    }

    /// Registers `module`, the vector of a library that runs in this runtime, under `name`, so that programs loaded later
    /// can import it. A later registration under the same name replaces it for later loads.
    pub fn register_library(&mut self, name: &str, module: &WasmModule) {
        self.libraries().insert(name.to_string(), module.vector.clone());
    }

    /// Loads `compiled` into the runtime, for the module `module`: links its module at a free range of the shared table,
    /// makes its program vector and constants, and calls its `init`. The first load also links the support module. See
    /// `ABI.md`, section 4.18.
    ///
    /// A module with fewer variables than the program uses fails with [`Fault::OutOfRange`].
    pub fn load(&mut self, engine: &E, compiled: &Compiled, module: &WasmModule) -> Result<WasmProgram<E>, LoadError> {
        if compiled.slots > module.slots {
            return Err(LoadError::Fault(Fault::OutOfRange));
        }
        let loaded = engine.load(&compiled.bytes)?;
        let (code, table_base) = self.link_module(engine, &loaded, compiled.table_size)?;
        self.start_form(&Rc::new(code), table_base, &compiled.constants, compiled.root, "init", module)
    }

    /// Loads the forms of `linked`, one module for a whole file, as [`WasmRuntime::load`] loads each: the engine compiles
    /// the module once, and each form gets its program vector and its `init` call. Returns the forms' programs in order.
    pub fn load_linked(&mut self, engine: &E, linked: &LinkedModule, module: &WasmModule) -> Result<Vec<WasmProgram<E>>, LoadError> {
        for form in &linked.forms {
            if form.slots > module.slots {
                return Err(LoadError::Fault(Fault::OutOfRange));
            }
        }
        let loaded = engine.load(&linked.bytes)?;
        let (code, table_base) = self.link_module(engine, &loaded, linked.table_size)?;
        let code = Rc::new(code);
        let mut programs = Vec::with_capacity(linked.forms.len());
        for form in &linked.forms {
            programs.push(self.start_form(&code, table_base, &form.constants, form.root, &form.init, module)?);
        }
        Ok(programs)
    }

    /// Links `loaded` at a free range of `table_size` slots of the shared table, linking the support module first if no
    /// load has. Returns the code and its table base.
    fn link_module(&mut self, engine: &E, loaded: &E::Module, table_size: u32) -> Result<(E::Code, u32), LoadError> {
        let support = if self.parts_linked().2.is_none() {
            Some(engine.support()?)
        } else {
            None
        };
        let (instance, _state, linked) = self.parts_linked();
        if let Some(support) = support {
            let code = E::link_code(instance, &support, 0, SUPPORT_FUNCTIONS)?;
            let ready = E::call_code(instance, &code, "init", &[]).map_err(EngineError::Trap)?;
            if ready as i64 != 1 {
                return Err(LoadError::Engine(EngineError::CodeStamp));
            }
            *linked = Some(Linked { support: code, next_base: SUPPORT_FUNCTIONS });
        }
        let Some(linked) = linked.as_mut() else { return Err(LoadError::Fault(Fault::Malformed)) };
        let table_base = linked.next_base;
        let code = E::link_code(instance, loaded, table_base, table_size)?;
        linked.next_base = table_base.checked_add(table_size).ok_or(LoadError::Fault(Fault::OutOfMemory))?;
        Ok((code, table_base))
    }

    /// Makes the program vector of one form of `code`, with `constants`, and calls the form's `init` export `init`.
    fn start_form(
        &mut self,
        code: &Rc<E::Code>,
        table_base: u32,
        constants: &[Constant],
        root: u32,
        init: &str,
        module: &WasmModule,
    ) -> Result<WasmProgram<E>, LoadError> {
        let mut imports = Vec::new();
        for constant in constants {
            if let Constant::Module(name) = constant {
                let library = self.libraries().get(name).cloned().ok_or_else(|| LoadError::UnknownLibrary(name.clone()))?;
                imports.push(library);
            }
        }
        let (instance, state, _linked) = self.parts_linked();
        let mut state = state.borrow_mut();
        let mut calls = Calls { access: &mut *instance, error_word: state.last_error_word };
        calls.status(Export::BeginStep, &[])?;
        state.scope.clear();
        // The loader holds values in Rust locals between export calls, so no collection may run inside this step.
        calls.status(Export::CollectInsideSteps, &[0])?;
        let made = make_program(&mut calls, &mut state, constants, module, &imports);
        calls.status(Export::CollectInsideSteps, &[1])?;
        calls.status(Export::EndStep, &[])?;
        let program = made?;
        let slot = state.roots.slot(&program)?;
        drop(state);
        let ready = E::call_code(instance, code, init, &[u64::from(slot)]).map_err(EngineError::Trap)?;
        // `init` returns 2 when the runtime refused the module's inline table-read cells.
        if ready as i64 == 2 {
            return Err(LoadError::Fault(Fault::OutOfMemory));
        }
        if ready as i64 != 1 {
            return Err(LoadError::Engine(EngineError::CodeStamp));
        }
        Ok(WasmProgram { code: Rc::clone(code), table_base, root, program })
    }
}

/// Makes a module vector of `slots` variables, each `UNDEFINED`, in a root slot.
fn module_vector(calls: &mut Calls<'_>, state: &mut HostState, slots: u32) -> Result<WasmHandle, Fault> {
    let vector = calls.value(Export::MakeVector, &[u64::from(slots), Value::UNDEFINED.to_bits()])?;
    calls.root(state, WasmValue::new(vector))
}

/// Makes the program vector of a form for `module` in a root slot, with its `constants`. Each part of a constant is read
/// back from the program vector, so no value that a constant needs is held only by the host. `imports` are the vectors of
/// the program's [`Constant::Module`] constants, in order; each goes in as itself, not a copy. See `ABI.md`, section 4.18.
fn make_program(
    calls: &mut Calls<'_>,
    state: &mut HostState,
    constants: &[Constant],
    module: &WasmModule,
    imports: &[WasmHandle],
) -> Result<WasmHandle, Fault> {
    let count = u64::from(PROGRAM_CONSTANTS) + constants.len() as u64;
    let vector = calls.value(Export::MakeVector, &[count, Value::VOID.to_bits()])?;
    let handle = calls.root(state, WasmValue::new(vector))?;
    let modules = calls.root_value(state, &module.vector)?.bits();
    calls.status(Export::VectorSet, &[vector, u64::from(PROGRAM_MODULE), modules])?;
    let mut imports = imports.iter();
    for (position, constant) in (0..).zip(constants) {
        let made = if let Constant::Module(_) = constant {
            let library = imports.next().ok_or(Fault::Malformed)?;
            calls.root_value(state, library)?.bits()
        } else {
            make_constant(calls, vector, constant)?
        };
        calls.status(Export::VectorSet, &[vector, u64::from(PROGRAM_CONSTANTS + position), made])?;
    }
    Ok(handle)
}

/// Makes the vector of the library in `image`, with `slots` items, in a root slot. Its constants go first into a scratch
/// vector laid out as a program vector, so [`make_constant`] reads their parts from it.
fn library_vector(calls: &mut Calls<'_>, state: &mut HostState, image: &LibraryImage, slots: u32) -> Result<WasmHandle, Fault> {
    let count = u64::from(PROGRAM_CONSTANTS) + image.constants.len() as u64;
    let constants = calls.value(Export::MakeVector, &[count, Value::VOID.to_bits()])?;
    for (position, constant) in (0..).zip(&image.constants) {
        let made = make_constant(calls, constants, constant)?;
        calls.status(Export::VectorSet, &[constants, u64::from(PROGRAM_CONSTANTS + position), made])?;
    }
    let vector = calls.value(Export::MakeVector, &[u64::from(slots), Value::UNDEFINED.to_bits()])?;
    for (index, item) in (0u64..).zip(&image.items) {
        let value = part(calls, constants, *item)?;
        calls.status(Export::VectorSet, &[vector, index, value])?;
    }
    calls.root(state, WasmValue::new(vector))
}

/// Makes `constant` in the runtime, reading its parts from the program vector `program`.
fn make_constant(calls: &mut Calls<'_>, program: u64, constant: &Constant) -> Result<u64, Fault> {
    match constant {
        Constant::String(text) | Constant::Symbol(text) | Constant::Keyword(text) => {
            let len = u32::try_from(text.len()).map_err(|_| Fault::OutOfMemory)?;
            let address = calls.raw(Export::ScratchReserve, &[u64::from(len)])? as u32;
            let target = calls.memory_mut()?.get_mut(address as usize..address as usize + text.len()).ok_or(Fault::Malformed)?;
            target.copy_from_slice(text.as_bytes());
            let export = match constant {
                Constant::String(_) => Export::StringFromScratch,
                Constant::Symbol(_) => Export::InternFromScratch,
                Constant::Keyword(_) => Export::KeywordFromScratch,
                _ => unreachable!(),
            };
            calls.value(export, &[u64::from(len)])
        }
        Constant::Clauses(entries) => {
            let len = u64::try_from(entries.len()).map_err(|_| Fault::OutOfMemory)?;
            let clauses = calls.value(Export::MakeClauses, &[len])?;
            for (index, &(rel, arity)) in (0u64..).zip(entries) {
                calls.status(Export::ClausesSet, &[clauses, index, u64::from(rel), u64::from(arity)])?;
            }
            Ok(clauses)
        }
        Constant::Flonum(double) => calls.value(Export::Flonum, &[double.to_bits()]),
        Constant::Pair(head, tail) => {
            let head = part(calls, program, *head)?;
            let tail = part(calls, program, *tail)?;
            calls.value(Export::Cons, &[head, tail])
        }
        Constant::Vector(items) => {
            let len = u64::try_from(items.len()).map_err(|_| Fault::OutOfMemory)?;
            let vector = calls.value(Export::MakeVector, &[len, Value::VOID.to_bits()])?;
            for (index, item) in (0u64..).zip(items) {
                let value = part(calls, program, *item)?;
                calls.status(Export::VectorSet, &[vector, index, value])?;
            }
            calls.value(Export::VectorFreeze, &[vector])
        }
        // `make_program` puts a library's own vector in place of this constant.
        Constant::Module(_) => Err(Fault::Malformed),
    }
}

/// Returns the value of `part`: its bits, or an earlier constant read from the program vector.
fn part(calls: &mut Calls<'_>, program: u64, part: Part) -> Result<u64, Fault> {
    match part {
        Part::Bits(bits) => Ok(bits),
        Part::Constant(index) => calls.value(Export::VectorRef, &[program, u64::from(PROGRAM_CONSTANTS + index)]),
    }
}

impl<'gc, E: Engine> WasmSession<'_, 'gc, E> {
    /// Starts a run of the body of `program`, a procedure of no arguments, and returns how it ended: a value, a raise, or a
    /// pause for a step boundary, after which [`Backend::run`](ragwort_common_front::Backend::run) goes on with it. Compiled
    /// code keeps values in Wasm locals, so collections inside the step are off while it runs. See `ABI.md`, section 4.18.
    pub fn start(&mut self, program: &WasmProgram<E>) -> Result<Ran<'gc, Wasm<E>>, Fault> {
        let index = program.table_base + program.root;
        let (instance, state, linked) = self.parts();
        let Some(linked) = linked else { return Err(Fault::NotPending) };
        let held = state.borrow();
        let mut calls = Calls { access: &mut *instance, error_word: held.last_error_word };
        // A program of another runtime fails here, so its table range is never read in this one.
        held.roots.slot(&program.program)?;
        let closure = calls.value(Export::MakeClosure, &[u64::from(index), 0, 0])?;
        drop(held);
        enter_run(instance, state, &linked.support, &enter_name(0), &[u64::from(index), closure])
    }
}

/// Goes on with a run that paused, as [`Backend::run`](ragwort_common_front::Backend::run) does.
pub(crate) fn resume_run<'gc, E: Engine>(session: &mut WasmSession<'_, 'gc, E>) -> Result<Ran<'gc, Wasm<E>>, Fault> {
    let (instance, state, linked) = session.parts();
    let Some(linked) = linked else { return Err(Fault::NotPending) };
    enter_run(instance, state, &linked.support, "continue_run", &[])
}

/// Calls support export `name` with `args`, with the next slice set and collections inside the step off, and returns how
/// the run ended. Compiled code pauses instead of running out of work, so a pause in the allowance's last slice is
/// [`Fault::OutOfFuel`], and the host unwinds the run.
fn enter_run<'gc, E: Engine>(
    instance: &mut E::Instance,
    state: &std::rc::Rc<std::cell::RefCell<HostState>>,
    support: &E::Code,
    name: &str,
    args: &[u64],
) -> Result<Ran<'gc, Wasm<E>>, Fault> {
    let pause_at = {
        let mut held = state.borrow_mut();
        let mut calls = Calls { access: &mut *instance, error_word: held.last_error_word };
        let left = calls.work_left(&mut held)?;
        let pause_at = left.saturating_sub(SLICE);
        calls.status(Export::SetPause, &[pause_at])?;
        calls.status(Export::CollectInsideSteps, &[0])?;
        pause_at
    };
    let ran = E::call_code(instance, support, name, args);
    let mut held = state.borrow_mut();
    let mut calls = Calls { access: &mut *instance, error_word: held.last_error_word };
    // The status is read before the next export call, which clears the last-error word.
    let status = calls.last_error()?;
    calls.status(Export::CollectInsideSteps, &[1])?;
    let Ok(result) = ran else {
        // A trap left the run's records on the segment.
        calls.status(Export::UnwindRun, &[])?;
        return Err(Fault::Malformed);
    };
    if result != ERROR_SENTINEL {
        calls.keep(&mut held, result)?;
        return Ok(Ran::Done(WasmValue::new(result)));
    }
    let window = calls.stack_window(&mut held)?;
    if status == i64::from(STATUS_PAUSED) {
        let mut word = [0; 8];
        calls.access.read(window + WINDOW_PAUSE_AT, &mut word).map_err(|_| Fault::Malformed)?;
        // With no pause point left, only the allowance's end or an allocation's request makes a charge pause.
        if pause_at > 0 || u64::from_le_bytes(word) == PAUSE_NOW {
            return Ok(Ran::Paused);
        }
        calls.status(Export::UnwindRun, &[])?;
        return Err(Fault::OutOfFuel);
    }
    if status == i64::from(STATUS_RAISED) {
        let mut word = [0; 8];
        calls.access.read(window + WINDOW_VALUE, &mut word).map_err(|_| Fault::Malformed)?;
        let raised = u64::from_le_bytes(word);
        calls.keep(&mut held, raised)?;
        return Ok(Ran::Raised(WasmValue::new(raised)));
    }
    // A fatal fault: the run's records are dropped before the host enters again.
    calls.status(Export::UnwindRun, &[])?;
    Err(fault_of(status))
}
