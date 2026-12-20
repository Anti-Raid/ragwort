//! Compiled programs in a [`WasmRuntime`]: loading one, and starting and going on with its runs. See `docs/wasm-abi/compiled-programs-and-loading.md`, section
//! 4.18.
//!
//! A compile of [`Wasm`](crate::Wasm) returns a program value ([`Compiled::to_value`]) in the compiler's arena. The host
//! reads it back with [`Compiled::from_value`] and loads it into a runtime with [`WasmRuntime::load`]. Programs of one module
//! share a [`WasmModule`], the runtime's module object, whose items are the module's variables.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use ragwort_common_core::Fault;
use ragwort_common_front::Ran;
use ragwort_common_types::gc::Value;
use ragwort_wasm_compiler::codegen::{Compiled, Constant, LibraryImage, Linked as LinkedModule, Part};
use ragwort_wasm_compiler::support::{SUPPORT_FUNCTIONS, enter_name};
use ragwort_wasm_layout::{
    PAUSE_NOW, PROGRAM_CODE_HEADER, PROGRAM_CODE_INIT, PROGRAM_CODE_LINK, PROGRAM_CODE_NONE, PROGRAM_CODE_ROOT, PROGRAM_CODE_TABLE_SIZE,
    PROGRAM_CONSTANTS, PROGRAM_MODULE, STATUS_HOST_YIELDED, STATUS_PAUSED, STATUS_RAISED, STATUS_YIELDED, WINDOW_PAUSE_AT, WINDOW_VALUE,
    WINDOW_VALUES,
};

use crate::backend::{Wasm, WasmRuntime, WasmSession};
use crate::cx::{Calls, ERROR_SENTINEL, WasmValue, fault_of};
use crate::engine::{Access, Engine, EngineError, Export, TrapKind};
use crate::state::{HostState, WasmHandle};

/// The units of work that a run may do between two pauses. A run reaches a step boundary at least this often, so the
/// collector can move objects between its slices.
pub const SLICE: u64 = 1 << 26;

/// A module of a runtime: its module object, whose items are its variables, which the programs of the module share.
pub struct WasmModule {
    module: WasmHandle,
    slots: u32,
    /// Shared identity constants (`StructType`, `EnumBase`, `UninternedSymbol`) keyed by compiler-side id, so every
    /// form of the module gets the exact same runtime descriptor / symbol object.
    shared: RefCell<HashMap<u64, WasmHandle>>,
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

/// What the runtime keeps of the compiled code that it runs: the support module, the next free slot of the shared table, and
/// the modules that compiles inside the runtime made, each with its table base, by the link number that its code cell holds.
struct Linked<E: Engine> {
    support: Rc<E::Code>,
    next_base: u32,
    live: Vec<(Rc<E::Code>, u32)>,
}

/// What a [`WasmRuntime`] has linked of compiled code, shared with its engine's import `ragwort.host_code`, which runs
/// compiled code from inside the runtime.
pub struct Links<E: Engine>(Rc<RefCell<Option<Linked<E>>>>);

impl<E: Engine> Links<E> {
    pub(crate) fn new() -> Self {
        Self(Rc::new(RefCell::new(None)))
    }

    /// Returns the support module, which runs of compiled code enter through, once a program is loaded.
    pub(crate) fn support(&self) -> Option<Rc<E::Code>> {
        self.0.borrow().as_ref().map(|linked| Rc::clone(&linked.support))
    }

    /// Links the support module that `support` gives, unless a load has.
    pub(crate) fn ensure_support(&self, cx: &mut E::Cx<'_>, support: impl FnOnce() -> Result<E::Module, EngineError>) -> Result<(), LoadError> {
        if self.support().is_some() {
            return Ok(());
        }
        let code = E::link_code(cx, &support()?, 0, SUPPORT_FUNCTIONS)?;
        let ready = E::call_code(cx, &code, "init", &[]).map_err(EngineError::Trap)?;
        if ready as i64 != 1 {
            return Err(LoadError::Engine(EngineError::CodeStamp));
        }
        *self.0.borrow_mut() = Some(Linked { support: Rc::new(code), next_base: SUPPORT_FUNCTIONS, live: Vec::new() });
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

impl<E: Engine> Links<E> {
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

impl<E: Engine> Clone for Links<E> {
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
    /// Makes a module with `slots` variables, each `UNDEFINED` until a program defines it.
    pub fn make_module(&mut self, slots: u32) -> Result<WasmModule, Fault> {
        self.usable()?;
        let (instance, state, _links) = self.parts_linked();
        let mut state = state.borrow_mut();
        let mut calls = Calls { access: instance, error_word: state.last_error_word };
        calls.status(Export::BeginStep, &[])?;
        calls.clear_held(&mut state)?;
        let made = module_vector(&mut calls, &mut state, slots);
        let cleared = calls.clear_held(&mut state);
        calls.status(Export::EndStep, &[])?;
        cleared?;
        Ok(WasmModule { module: made?, slots, shared: RefCell::new(HashMap::new()) })
    }

    /// Makes the module of the library in `image`, a library that ran on the VM, and registers it under the image's name, so
    /// that programs loaded later can import it. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
    pub fn add_library(&mut self, image: &LibraryImage) -> Result<WasmModule, Fault> {
        self.usable()?;
        let slots = u32::try_from(image.items.len()).map_err(|_| Fault::OutOfMemory)?;
        let (instance, state, _links) = self.parts_linked();
        let mut state = state.borrow_mut();
        let mut calls = Calls { access: instance, error_word: state.last_error_word };
        calls.status(Export::BeginStep, &[])?;
        calls.clear_held(&mut state)?;
        let made = library_vector(&mut calls, &mut state, image, slots);
        let cleared = calls.clear_held(&mut state);
        calls.status(Export::EndStep, &[])?;
        cleared?;
        drop(state);
        let module = WasmModule { module: made?, slots, shared: RefCell::new(HashMap::new()) };
        self.register_library(&image.name, &module);
        Ok(module)
    }

    /// Registers `module`, a library that runs in this runtime, under `name`, so that programs loaded later
    /// can import it. A later registration under the same name replaces it for later loads.
    pub fn register_library(&mut self, name: &str, module: &WasmModule) {
        self.libraries().insert(name.to_string(), module.module.clone());
    }

    /// Loads `compiled` into the runtime, for the module `module`: links its module at a free range of the shared table,
    /// makes its program vector and constants, and calls its `init`. The first load also links the support module. See
    /// `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
    ///
    /// A module with fewer variables than the program uses fails with [`Fault::OutOfRange`].
    pub fn load(&mut self, engine: &E, compiled: &Compiled, module: &WasmModule) -> Result<WasmProgram<E>, LoadError> {
        self.usable()?;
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
        self.usable()?;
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
        let (instance, _state, links) = self.parts_linked();
        let mut cx = E::cx(instance);
        links.ensure_support(&mut cx, || engine.support())?;
        links.link(&mut cx, loaded, table_size)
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
        let (instance, shared, _links) = self.parts_linked();
        let mut state = shared.borrow_mut();
        let mut calls = Calls { access: &mut *instance, error_word: state.last_error_word };
        calls.status(Export::BeginStep, &[])?;
        calls.clear_held(&mut state)?;
        let made = make_program(&mut calls, &mut state, constants, module, &imports);
        let cleared = calls.clear_held(&mut state);
        calls.status(Export::EndStep, &[])?;
        cleared?;
        let program = made?;
        let slot = state.roots.slot(&program)?;
        state.programs.push(program.clone());
        drop(state);
        call_init::<E>(&mut E::cx(instance), shared, code, init, slot)?;
        Ok(WasmProgram { code: Rc::clone(code), table_base, root, program })
    }
}

/// Calls `init`, the init export of a form of `code`, with the root slot of its program vector. A trap breaks the runtime.
fn call_init<E: Engine>(cx: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, code: &E::Code, init: &str, slot: u32) -> Result<(), LoadError> {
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
pub(crate) fn link_live<E: Engine>(cx: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, program: u64, module: u64) -> Result<WasmProgram<E>, LoadError> {
    let (handle, header, bytes) = {
        let mut held = state.borrow_mut();
        let mut calls = Calls { access: &mut *cx, error_word: held.last_error_word };
        // Read the code bytes before `Export::Program` allocates (a collection there could move `program`).
        let total = calls.status(Export::ProgramCode, &[program])? as usize;
        let address = calls.raw(Export::ScratchReserve, &[0])? as u32 as usize;
        let copied = calls.memory()?.get(address..address + total).ok_or(Fault::Malformed)?;
        let header = CodeHeader::read(copied).ok_or(Fault::Malformed)?;
        let bytes = copied.get(PROGRAM_CODE_HEADER as usize..).ok_or(Fault::Malformed)?.to_vec();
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

/// Makes a module of `slots` variables, each `UNDEFINED`, in a root slot.
fn module_vector(calls: &mut Calls<'_>, state: &mut HostState, slots: u32) -> Result<WasmHandle, Fault> {
    let vector = calls.value(Export::MakeVector, &[u64::from(slots), Value::UNDEFINED.to_bits()])?;
    let module = calls.value(Export::MakeModule, &[Value::FALSE.to_bits(), vector])?;
    calls.root(state, WasmValue::new(module))
}

/// Makes the program vector of a form for `module` in a root slot, with its `constants`. Each part of a constant is read
/// back from the program vector, so no value that a constant needs is held only by the host. `imports` are the vectors of
/// the program's [`Constant::Module`] constants, in order; each goes in as itself, not a copy. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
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
    let modules = calls.root_value(state, &module.module)?.bits();
    calls.status(Export::VectorSet, &[vector, u64::from(PROGRAM_MODULE), modules])?;
    let mut imports = imports.iter();
    for (position, constant) in (0..).zip(constants) {
        let made = if let Constant::Module(_) = constant {
            let library = imports.next().ok_or(Fault::Malformed)?;
            calls.root_value(state, library)?.bits()
        } else if defers_entries(constant, position) {
            empty_table(calls, constant)?
        } else {
            make_constant(calls, state, vector, Some(&mut module.shared.borrow_mut()), constant)?
        };
        calls.status(Export::VectorSet, &[vector, u64::from(PROGRAM_CONSTANTS + position), made])?;
    }
    fill_cycles(calls, vector, constants)?;
    Ok(handle)
}

/// Writes the parts of cyclic constants that refer to a constant later in the list, which was not made yet when their owner
/// was: a vector's items, a box's value, a struct's fields, a struct type's metadata, and every entry of a table or ephemeron
/// table that has such a part, in order. A frozen table is frozen after its entries. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18.
fn fill_cycles(calls: &mut Calls<'_>, program: u64, constants: &[Constant]) -> Result<(), Fault> {
    for (position, constant) in (0u32..).zip(constants) {
        let later: Vec<(u32, Part)> = match constant {
            Constant::Vector(items) | Constant::Struct { fields: items, .. } => {
                let mut later = Vec::new();
                for (item, part) in (0u32..).zip(items) {
                    if is_later(*part, position) {
                        later.push((item, *part));
                    }
                }
                later
            }
            Constant::Box(part) if is_later(*part, position) => vec![(0, *part)],
            Constant::StructType { meta, .. } if is_later(*meta, position) => {
                let ty = part(calls, program, Part::Constant(position))?;
                // A struct type that an earlier form made has its metadata already.
                let current = calls.value(Export::StructTypeMeta, &[ty])?;
                if current == Value::FALSE.to_bits() {
                    let meta = part(calls, program, *meta)?;
                    calls.status(Export::StructSetMeta, &[ty, meta])?;
                }
                continue;
            }
            Constant::Table { .. } | Constant::EphemeronTable(_) if defers_entries(constant, position) => {
                let table = part(calls, program, Part::Constant(position))?;
                set_entries(calls, program, table, constant)?;
                continue;
            }
            _ => continue,
        };
        if later.is_empty() {
            continue;
        }
        let owner = part(calls, program, Part::Constant(position))?;
        for (item, later_part) in later {
            let value = part(calls, program, later_part)?;
            calls.status(Export::FillConstant, &[owner, u64::from(item), value])?;
        }
    }
    Ok(())
}

/// Returns whether `part` refers to a constant at `position` in the list or after it, which is not made yet when the
/// constant at `position` is.
fn is_later(part: Part, position: u32) -> bool {
    if let Part::Constant(index) = part {
        index >= position
    } else {
        false
    }
}

/// Returns whether `constant`, at `position` in the list, is a table or ephemeron table with a part later in the list. The
/// loader makes such a table empty and not frozen, and sets its entries once every constant is made.
fn defers_entries(constant: &Constant, position: u32) -> bool {
    let entries = match constant {
        Constant::Table { entries, .. } | Constant::EphemeronTable(entries) => entries,
        _ => return false,
    };
    for (key, value) in entries {
        if is_later(*key, position) || is_later(*value, position) {
            return true;
        }
    }
    false
}

/// Makes the empty table or ephemeron table of `constant`, whose entries [`fill_cycles`] sets.
fn empty_table(calls: &mut Calls<'_>, constant: &Constant) -> Result<u64, Fault> {
    if let Constant::EphemeronTable(_) = constant {
        calls.value(Export::MakeEphemeronTable, &[])
    } else {
        calls.value(Export::MakeTable, &[])
    }
}

/// Sets the entries of the table or ephemeron table `constant` in `table`, in order, and freezes a frozen table after them.
fn set_entries(calls: &mut Calls<'_>, program: u64, table: u64, constant: &Constant) -> Result<(), Fault> {
    match constant {
        Constant::Table { entries, frozen } => {
            for (key, val) in entries {
                let key = part(calls, program, *key)?;
                let val = part(calls, program, *val)?;
                calls.status(Export::TableSet, &[table, key, val])?;
            }
            if *frozen {
                calls.status(Export::TableFreeze, &[table])?;
            }
        }
        Constant::EphemeronTable(entries) => {
            for (key, value) in entries {
                let key = part(calls, program, *key)?;
                let value = part(calls, program, *value)?;
                calls.status(Export::EphemeronSet, &[table, key, value])?;
            }
        }
        _ => return Err(Fault::Malformed),
    }
    Ok(())
}

/// Makes the module of the library in `image`, with `slots` variables, in a root slot. Its constants go first into a scratch
/// vector laid out as a program vector, so [`make_constant`] reads their parts from it.
fn library_vector(calls: &mut Calls<'_>, state: &mut HostState, image: &LibraryImage, slots: u32) -> Result<WasmHandle, Fault> {
    let count = u64::from(PROGRAM_CONSTANTS) + image.constants.len() as u64;
    let constants = calls.value(Export::MakeVector, &[count, Value::VOID.to_bits()])?;
    calls.keep(state, constants)?;
    let mut shared = HashMap::new();
    for (position, constant) in (0..).zip(&image.constants) {
        let made = if defers_entries(constant, position) {
            empty_table(calls, constant)?
        } else {
            make_constant(calls, state, constants, Some(&mut shared), constant)?
        };
        calls.status(Export::VectorSet, &[constants, u64::from(PROGRAM_CONSTANTS + position), made])?;
    }
    fill_cycles(calls, constants, &image.constants)?;
    let vector = calls.value(Export::MakeVector, &[u64::from(slots), Value::UNDEFINED.to_bits()])?;
    calls.keep(state, vector)?;
    for (index, item) in (0u64..).zip(&image.items) {
        let value = part(calls, constants, *item)?;
        calls.status(Export::VectorSet, &[vector, index, value])?;
    }
    let module = calls.value(Export::MakeModule, &[Value::FALSE.to_bits(), vector])?;
    calls.root(state, WasmValue::new(module))
}

/// Makes `constant` in the runtime, reading its parts from the program vector `program`.
fn make_constant(
    calls: &mut Calls<'_>,
    state: &mut HostState,
    program: u64,
    shared: Option<&mut HashMap<u64, WasmHandle>>,
    constant: &Constant,
) -> Result<u64, Fault> {
    match constant {
        Constant::String(text) | Constant::Symbol(text) | Constant::Keyword(text) => {
            let len = write_scratch(calls, text.as_bytes())?;
            let export = match constant {
                Constant::String(_) => Export::StringFromScratch,
                Constant::Symbol(_) => Export::InternFromScratch,
                _ => Export::KeywordFromScratch,
            };
            calls.value(export, &[len])
        }
        Constant::UninternedSymbol { id, name } => shared_made(calls, state, shared, *id, |calls, _state| {
            let len = write_scratch(calls, name.as_bytes())?;
            calls.value(Export::UninternedFromScratch, &[len])
        }),
        Constant::Bytevector { bytes, immutable } => {
            let len = write_scratch(calls, bytes)?;
            calls.value(Export::BytevectorFromScratch, &[len, u64::from(*immutable)])
        }
        Constant::BigInt { negative, limbs } => {
            let bytes: Vec<u8> = limbs.iter().flat_map(|limb| limb.to_le_bytes()).collect();
            write_scratch(calls, &bytes)?;
            calls.value(Export::BigFromScratch, &[limbs.len() as u64, u64::from(*negative)])
        }
        Constant::Ratio(num, den) => {
            let num = part(calls, program, *num)?;
            let den = part(calls, program, *den)?;
            calls.value(Export::MakeRatio, &[num, den])
        }
        Constant::Complex(re, im) => {
            let re = part(calls, program, *re)?;
            let im = part(calls, program, *im)?;
            calls.value(Export::MakeComplex, &[re, im])
        }
        Constant::Shape(keys) => {
            let vector = parts_vector(calls, program, keys)?;
            calls.value(Export::MakeShape, &[vector])
        }
        Constant::Table { .. } => {
            let table = calls.value(Export::MakeTable, &[])?;
            calls.keep(state, table)?;
            set_entries(calls, program, table, constant)?;
            Ok(table)
        }
        Constant::StructType { id, name, parent, fields, field_flags, flags, owner, meta } => shared_made(calls, state, shared, *id, |calls, state| {
            let name = part(calls, program, *name)?;
            let parent = part(calls, program, *parent)?;
            let owner = part(calls, program, *owner)?;
            let meta = part(calls, program, *meta)?;
            let fields = parts_list(calls, program, fields)?;
            calls.keep(state, fields)?;
            let field_flags = flags_list(calls, field_flags)?;
            let flags = fixnum(i64::from(*flags))?;
            let ty = calls.value(Export::MakeStructType, &[name, parent, fields, field_flags, flags, owner])?;
            // A metadata later in the list reads as `#<void>` here; `fill_cycles` sets it.
            if meta != Value::FALSE.to_bits() && meta != Value::VOID.to_bits() {
                calls.status(Export::StructSetMeta, &[ty, meta])?;
            }
            Ok(ty)
        }),
        Constant::EnumBase { id, name, variants, fold } => shared_made(calls, state, shared, *id, |calls, state| {
            let name = part(calls, program, *name)?;
            let mut specs = Vec::with_capacity(variants.len());
            for (variant, fields, field_flags) in variants {
                let fields = parts_list(calls, program, fields)?;
                calls.keep(state, fields)?;
                let field_flags = flags_list(calls, field_flags)?;
                calls.keep(state, field_flags)?;
                let variant = part(calls, program, *variant)?;
                let spec = list_of(calls, &[variant, fields, field_flags])?;
                calls.keep(state, spec)?;
                specs.push(spec);
            }
            let specs = list_of(calls, &specs)?;
            calls.value(Export::MakeEnum, &[name, specs, u64::from(*fold)])
        }),
        Constant::EnumVariant { base, index } => {
            let base = part(calls, program, *base)?;
            calls.value(Export::EnumVariant, &[base, u64::from(*index)])
        }
        Constant::Struct { kind, fields } => {
            let kind = part(calls, program, *kind)?;
            let inst = calls.value(Export::MakeStruct, &[kind])?;
            for (index, field) in (0u64..).zip(fields) {
                let val = part(calls, program, *field)?;
                calls.status(Export::StructInitField, &[inst, index, val])?;
            }
            Ok(inst)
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
            let vector = parts_vector(calls, program, items)?;
            calls.value(Export::VectorFreeze, &[vector])
        }
        Constant::Box(value) => {
            let value = part(calls, program, *value)?;
            calls.value(Export::MakeBox, &[value])
        }
        Constant::WeakRef(target) => {
            // A weak reference whose object died gives `#nil`, as one to `#nil` does.
            let target = match target {
                Some(target) => part(calls, program, *target)?,
                None => Value::NIL.to_bits(),
            };
            calls.value(Export::MakeWeak, &[target])
        }
        Constant::EphemeronTable(_) => {
            let table = calls.value(Export::MakeEphemeronTable, &[])?;
            calls.keep(state, table)?;
            set_entries(calls, program, table, constant)?;
            Ok(table)
        }
        Constant::StringBuilder(text) | Constant::StringBuffer(text) => {
            let len = write_scratch(calls, text.as_bytes())?;
            let added = calls.value(Export::StringFromScratch, &[len])?;
            calls.keep(state, added)?;
            let bytes = u64::try_from(text.len()).map_err(|_| Fault::OutOfMemory)?;
            if let Constant::StringBuilder(_) = constant {
                let builder = calls.value(Export::MakeStringBuilder, &[bytes])?;
                calls.value(Export::StringBuilderAdd, &[builder, 0, added])
            } else {
                let buffer = calls.value(Export::MakeStringBuffer, &[bytes])?;
                calls.status(Export::StringBufferAdd, &[buffer, added])?;
                Ok(buffer)
            }
        }
        Constant::Condition { failure, message, irritants, trace } => {
            let message = part(calls, program, *message)?;
            let irritants = part(calls, program, *irritants)?;
            let trace = part(calls, program, *trace)?;
            let len = write_scratch(calls, failure)?;
            calls.value(Export::ConditionFromScratch, &[len, message, irritants, trace])
        }
        // `make_program` puts a library's own module in place of this constant.
        Constant::Module(_) => Err(Fault::Malformed),
        // A live constant is a value of the runtime that compiled the code; such code is loaded there, by `gc_program`.
        Constant::Live => Err(Fault::Malformed),
        Constant::SyntaxScope { id } => shared_made(calls, state, shared, *id, |calls, _state| calls.value(Export::MakeSyntaxScope, &[])),
        Constant::SyntaxSource { id, name, size, lines } => shared_made(calls, state, shared, *id, |calls, _state| {
            let mut bytes = Vec::with_capacity(lines.len() * 4 + name.as_ref().map_or(0, Vec::len));
            for line in lines {
                bytes.extend_from_slice(&line.to_le_bytes());
            }
            bytes.extend(name.iter().flatten());
            write_scratch(calls, &bytes)?;
            let name_len = name.as_ref().map_or(Ok(u32::MAX), |name| u32::try_from(name.len()).map_err(|_| Fault::OutOfMemory))?;
            let lines = u32::try_from(lines.len()).map_err(|_| Fault::OutOfMemory)?;
            calls.value(Export::MakeSyntaxSource, &[u64::from(name_len), u64::from(*size), u64::from(lines)])
        }),
        Constant::SyntaxContext(scopes) => {
            let scopes = parts_vector(calls, program, scopes)?;
            calls.value(Export::MakeSyntaxContext, &[scopes])
        }
        Constant::SyntaxOrigin { source, span, parent } => {
            let (source, parent) = (part(calls, program, *source)?, part(calls, program, *parent)?);
            calls.value(Export::MakeSyntaxOrigin, &[source, *span, parent])
        }
        Constant::SyntaxMeta { kind, context, origin } => {
            let (context, origin) = (part(calls, program, *context)?, part(calls, program, *origin)?);
            calls.value(Export::MakeSyntaxMeta, &[u64::from(*kind), context, origin])
        }
        Constant::Syntax { datum, source, span, meta, binding } => {
            let datum = part(calls, program, *datum)?;
            let source = part(calls, program, *source)?;
            let (meta, binding) = (part(calls, program, *meta)?, part(calls, program, *binding)?);
            calls.value(Export::MakeSyntax, &[datum, source, *span, meta, binding])
        }
        Constant::ModuleBinding { module, key } => {
            let len = write_scratch(calls, module.as_bytes())?;
            let name = calls.value(Export::StringFromScratch, &[len])?;
            calls.keep(state, name)?;
            let key = part(calls, program, *key)?;
            let vector = vector_of(calls, &[name, key])?;
            calls.value(Export::VectorFreeze, &[vector])
        }
        Constant::SyntaxPattern { shape, items } | Constant::SyntaxTemplate { shape, items } => {
            let items = parts_vector(calls, program, items)?;
            write_scratch(calls, shape)?;
            let export = if matches!(constant, Constant::SyntaxPattern { .. }) {
                Export::MakeSyntaxPattern
            } else {
                Export::MakeSyntaxTemplate
            };
            calls.value(export, &[shape.len() as u64, items])
        }
    }
}

/// Returns the constant of compiler-side `id` that `shared` holds, or makes it with `make` and keeps it there, so each form of a
/// module gets the same one.
fn shared_made(
    calls: &mut Calls<'_>,
    state: &mut HostState,
    shared: Option<&mut HashMap<u64, WasmHandle>>,
    id: u64,
    make: impl FnOnce(&mut Calls<'_>, &mut HostState) -> Result<u64, Fault>,
) -> Result<u64, Fault> {
    if let Some(existing) = shared.as_deref().and_then(|map| map.get(&id)) {
        return Ok(calls.root_value(state, existing)?.bits());
    }
    let made = make(calls, state)?;
    if let Some(map) = shared {
        let handle = calls.root(state, WasmValue::new(made))?;
        map.insert(id, handle);
    }
    Ok(made)
}

/// Copies `bytes` to the start of the runtime's scratch buffer, and returns their count.
fn write_scratch(calls: &mut Calls<'_>, bytes: &[u8]) -> Result<u64, Fault> {
    let len = u32::try_from(bytes.len()).map_err(|_| Fault::OutOfMemory)?;
    let address = calls.raw(Export::ScratchReserve, &[u64::from(len)])? as u32 as usize;
    let target = calls.memory_mut()?.get_mut(address..address + bytes.len()).ok_or(Fault::Malformed)?;
    target.copy_from_slice(bytes);
    Ok(u64::from(len))
}

/// Makes a vector of `values` in the runtime. The loader keeps no collection from running meanwhile, so the values stay put.
fn vector_of(calls: &mut Calls<'_>, values: &[u64]) -> Result<u64, Fault> {
    let vector = calls.value(Export::MakeVector, &[values.len() as u64, Value::VOID.to_bits()])?;
    for (index, &value) in (0u64..).zip(values) {
        calls.status(Export::VectorSet, &[vector, index, value])?;
    }
    Ok(vector)
}

/// Makes a list of `values` in the runtime, as [`vector_of`] makes a vector.
fn list_of(calls: &mut Calls<'_>, values: &[u64]) -> Result<u64, Fault> {
    let mut list = Value::NULL.to_bits();
    for &value in values.iter().rev() {
        list = calls.value(Export::Cons, &[value, list])?;
    }
    Ok(list)
}

/// Returns the values of `parts`.
fn parts_of(calls: &mut Calls<'_>, program: u64, parts: &[Part]) -> Result<Vec<u64>, Fault> {
    parts.iter().map(|&item| part(calls, program, item)).collect()
}

/// Makes a vector of `parts` in the runtime.
fn parts_vector(calls: &mut Calls<'_>, program: u64, parts: &[Part]) -> Result<u64, Fault> {
    let values = parts_of(calls, program, parts)?;
    vector_of(calls, &values)
}

/// Makes a list of `parts` in the runtime.
fn parts_list(calls: &mut Calls<'_>, program: u64, parts: &[Part]) -> Result<u64, Fault> {
    let values = parts_of(calls, program, parts)?;
    list_of(calls, &values)
}

/// Makes a list of the field flags `flags` in the runtime, each a fixnum.
fn flags_list(calls: &mut Calls<'_>, flags: &[u8]) -> Result<u64, Fault> {
    let values = flags.iter().map(|&flag| fixnum(i64::from(flag))).collect::<Result<Vec<_>, _>>()?;
    list_of(calls, &values)
}

/// Returns the bits of the fixnum `number`.
fn fixnum(number: i64) -> Result<u64, Fault> {
    Ok(Value::fixnum(number).ok_or(Fault::OutOfRange)?.to_bits())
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
    /// pause for a step boundary, after which [`Backend::run`](ragwort_common_front::Backend::run) goes on with it. Collections
    /// inside the step stay on: compiled code keeps its live values below `sp` at each call that may collect. See `docs/wasm-abi/compiled-programs-and-loading.md`,
    /// section 4.18.
    pub fn start(&mut self, program: &WasmProgram<E>) -> Result<Ran<'gc, Wasm<E>>, Fault> {
        let support = self.support();
        let (instance, state) = self.parts();
        let Some(support) = support else { return Err(Fault::NotPending) };
        run_program::<E>(&mut E::cx(instance), state, &support, program)
    }
}

/// Starts a run of the body of `program`, as [`WasmSession::start`] does.
pub(crate) fn run_program<'gc, E: Engine>(cx: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, support: &E::Code, program: &WasmProgram<E>) -> Result<Ran<'gc, Wasm<E>>, Fault> {
    let index = program.table_base + program.root;
    let held = state.borrow();
    let mut calls = Calls { access: &mut *cx, error_word: held.last_error_word };
    // A program of another runtime fails here, so its table range is never read in this one.
    held.roots.slot(&program.program)?;
    let closure = calls.value(Export::MakeClosure, &[u64::from(index), 0, 0])?;
    drop(held);
    enter_run::<E>(cx, state, support, &enter_name(0), &[u64::from(index), closure])
}

/// Goes on with a run that paused, as [`Backend::run`](ragwort_common_front::Backend::run) does.
pub(crate) fn resume_run<'gc, E: Engine>(session: &mut WasmSession<'_, 'gc, E>) -> Result<Ran<'gc, Wasm<E>>, Fault> {
    let support = session.support();
    let (instance, state) = session.parts();
    let Some(support) = support else { return Err(Fault::NotPending) };
    enter_run::<E>(&mut E::cx(instance), state, &support, "continue_run", &[])
}

/// Resumes `coroutine` with `values`, as [`Backend::resume`](ragwort_common_front::Backend::resume) does.
pub(crate) fn resume_coroutine<'gc, E: Engine>(
    session: &mut WasmSession<'_, 'gc, E>,
    coroutine: WasmValue<'gc>,
    values: &[WasmValue<'gc>],
) -> Result<Ran<'gc, Wasm<E>>, Fault> {
    let support = session.support();
    let (instance, state) = session.parts();
    let Some(support) = support else { return Err(Fault::NotPending) };
    let (val, list) = match values {
        [only] => (only.bits(), Value::NULL.to_bits()),
        [] => (Value::VALUES.to_bits(), Value::NULL.to_bits()),
        many => {
            let mut held = state.borrow_mut();
            let mut calls = Calls { access: &mut *instance, error_word: held.last_error_word };
            let mut list = Value::NULL.to_bits();
            for item in many.iter().rev() {
                list = calls.value(Export::Cons, &[item.bits(), list])?;
                calls.keep(&mut held, list)?;
            }
            (Value::VALUES.to_bits(), list)
        }
    };
    enter_run::<E>(&mut E::cx(instance), state, &support, "enter_resume", &[coroutine.bits(), val, list])
}

/// Resumes `coroutine` by raising `raised` inside it, as [`Backend::raise_in`](ragwort_common_front::Backend::raise_in) does.
pub(crate) fn raise_in_coroutine<'gc, E: Engine>(
    session: &mut WasmSession<'_, 'gc, E>,
    coroutine: WasmValue<'gc>,
    raised: WasmValue<'gc>,
) -> Result<Ran<'gc, Wasm<E>>, Fault> {
    let support = session.support();
    let (instance, state) = session.parts();
    let Some(support) = support else { return Err(Fault::NotPending) };
    enter_run::<E>(&mut E::cx(instance), state, &support, "enter_raise_in", &[coroutine.bits(), raised.bits()])
}

/// Closes `coroutine`, running its `after` winders first, as [`Backend::close`](ragwort_common_front::Backend::close) does.
pub(crate) fn close_coroutine<'gc, E: Engine>(
    session: &mut WasmSession<'_, 'gc, E>,
    coroutine: WasmValue<'gc>,
) -> Result<Ran<'gc, Wasm<E>>, Fault> {
    let support = session.support();
    let (instance, state) = session.parts();
    let Some(support) = support else { return Err(Fault::NotPending) };
    enter_run::<E>(&mut E::cx(instance), state, &support, "enter_close", &[coroutine.bits()])
}

/// Calls support export `name` with `args`, with the next slice set, and returns how the run ended. Collections inside the
/// step stay on: compiled code keeps its values below `sp` around each call that may collect (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18).
/// Compiled code pauses instead of running out of work, so a pause in the allowance's last slice is [`Fault::OutOfFuel`],
/// and the host unwinds the run.
pub(crate) fn enter_run<'gc, E: Engine>(
    instance: &mut E::Cx<'_>,
    state: &Rc<RefCell<HostState>>,
    support: &E::Code,
    name: &str,
    args: &[u64],
) -> Result<Ran<'gc, Wasm<E>>, Fault> {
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
        let returned = if result == Value::VALUES.to_bits() {
            let window = calls.stack_window(&mut held)?;
            let mut word = [0; 8];
            calls.access.read(window + WINDOW_VALUES, &mut word).map_err(|_| Fault::Malformed)?;
            let list = u64::from_le_bytes(word);
            if list == Value::NULL.to_bits() {
                Value::VOID.to_bits()
            } else {
                calls.value(Export::Car, &[list])?
            }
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
            if held.cancel.as_ref().is_some_and(ragwort_common_core::CancelToken::is_cancelled) {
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
        let values = u64::from_le_bytes(word);
        calls.keep(&mut held, values)?;
        return Ok(Ran::Yielded { values: WasmValue::new(values), host: status == i64::from(STATUS_HOST_YIELDED) });
    }
    // A fatal fault: the run's records are dropped before the host enters again.
    calls.status(Export::UnwindRun, &[])?;
    Err(fault_of(status))
}
