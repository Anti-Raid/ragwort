//! Linking the modules that the runtime makes. See `docs/wasm-abi/compiled-programs-and-loading.md`, sections 4.18 and 4.20.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ops::Range;
use std::rc::Rc;

use ragwort_wasm_engine::layout::{
    PROGRAM_CODE_BYTES, PROGRAM_CODE_INIT, PROGRAM_CODE_LINK, PROGRAM_CODE_NONE, PROGRAM_CODE_ROOT, PROGRAM_CODE_TABLE_SIZE,
    SUPPORT_COUNT,
};
use ragwort_wasm_engine::{Engine, EngineError};

use crate::host::base::{Addresses, BaseHost, Export, RootSlot};
use crate::host::linked::{LinkedForm, LinkedModule};
use crate::host::{Fault, Host, State};

/// Links the modules that a runtime makes into it. [`State::linked`] lists them.
pub struct Linker<E: Engine> {
    /// The support module, which every run enters through.
    support: RefCell<Option<Rc<E::Code>>>,
    /// The code of the linked modules, by link number.
    code: RefCell<BTreeMap<u32, LinkedCode<E>>>,
}

struct LinkedCode<E: Engine> {
    module: E::Module,
    instance: Rc<E::Code>,
}

impl<E: Engine> Linker<E> {
    /// Creates a linker that has linked no code.
    pub fn new() -> Self {
        Self { support: RefCell::new(None), code: RefCell::new(BTreeMap::new()) }
    }

    /// Returns the support module, and links it first if no code has run yet.
    pub fn support(&self, runtime: &mut E::Cx<'_>, addresses: Addresses) -> Result<Rc<E::Code>, Fault> {
        if let Some(support) = &*self.support.borrow() {
            return Ok(Rc::clone(support));
        }
        let mut host = BaseHost::new(runtime, &addresses);
        let start = host.call(Export::SupportModule, &[])? as u32;
        let len = host.call(Export::SupportModuleLen, &[])? as u32;
        let bytes = host.view()?.from(u64::from(start))?.get(..len as usize).ok_or(Fault::Malformed)?.to_vec();
        let support = Self::instantiate(runtime, &bytes, 0, SUPPORT_COUNT)?.instance;
        if E::call_code(runtime, &support, "init", &[]).map_err(BaseHost::trapped)? as i64 != 1 {
            return Err(Fault::Malformed);
        }
        *self.support.borrow_mut() = Some(Rc::clone(&support));
        Ok(support)
    }

    /// Links `program` with the module `module`, and returns the table slot of its body. `state` must be the one of `runtime`.
    pub fn link(&self, runtime: &mut E::Cx<'_>, addresses: Addresses, state: &State, program: u64, module: u64) -> Result<u32, Fault> {
        let mut host = BaseHost::new(runtime, &addresses);
        // The next call that uses the scratch buffer overwrites the code, so it is copied before that.
        let len = host.call_status(Export::ProgramCode, &[program])?;
        let copied = host.scratch(len)?;
        let header = Header::read(copied)?;
        let bytes = copied.get(PROGRAM_CODE_BYTES as usize..).ok_or(Fault::Malformed)?.to_vec();
        let vector = host.call_value(Export::Program, &[program, module])?.word();
        let mut host = Host::new(host, state)?;
        let slot = host.base_mut().push_args(&[vector])?;
        let vector = host.root_slot(slot)?;
        host.base_mut().pop_args(1)?;

        let slot = state.roots().slot(&vector)?;
        let link = self.module(runtime, addresses, state, program, &header, &bytes)?;
        let code = self.instance(link)?;
        Self::init(runtime, &code, header.init, slot)?;
        state.linked().add_form(link, LinkedForm { init: header.init, program: vector });
        state.linked().base(link)?.checked_add(header.root).ok_or(Fault::Malformed)
    }

    /// Calls the `init` of form number `form` of `code`, whose program vector is in the root slot `program`.
    fn init(runtime: &mut E::Cx<'_>, code: &E::Code, form: u32, program: RootSlot) -> Result<(), Fault> {
        match E::call_code(runtime, code, &Header::init_name(form), &[u64::from(program.index())]).map_err(BaseHost::trapped)? {
            1 => Ok(()),
            // The runtime had no memory for the form or for the caches of its table reads. It does not know the form then, so nothing else
            // reads the root slot.
            2 => Err(Fault::OutOfMemory),
            _ => Err(Fault::Malformed),
        }
    }

    fn instance(&self, link: u32) -> Result<Rc<E::Code>, Fault> {
        self.code.borrow().get(&link).map(|code| Rc::clone(&code.instance)).ok_or(Fault::Malformed)
    }

    /// Returns the link number of the module of `program`. The forms of one module share its code, so only the first of them compiles
    /// `bytes`.
    fn module(&self, runtime: &mut E::Cx<'_>, addresses: Addresses, state: &State, program: u64, header: &Header, bytes: &[u8]) -> Result<u32, Fault> {
        if header.link != PROGRAM_CODE_NONE {
            return Ok(header.link);
        }
        self.free_dead(&BaseHost::new(runtime, &addresses), state)?;
        let size = header.table_size;
        let base = state.linked().take_slots(size)?;
        let code = match Self::instantiate(runtime, bytes, base, size) {
            Ok(code) => code,
            Err(fault) => {
                state.linked().give_back(base, size);
                return Err(fault);
            }
        };
        let link = state.linked().add(LinkedModule { base, size, bytes: E::code_size(&code.module), forms: Vec::new() })?;
        self.code.borrow_mut().insert(link, code);
        // A module without form numbers has one form, so no other form looks for it.
        if header.init != PROGRAM_CODE_NONE {
            BaseHost::new(runtime, &addresses).call_status(Export::ProgramLinked, &[program, u64::from(link)])?;
        }
        Ok(link)
    }

    /// Forgets the modules that nothing can run any more: see [`LinkedModules::free_dead`](crate::host::linked::LinkedModules::free_dead).
    ///
    /// The engine's instance of a dead module stays in memory until the runtime is [compacted](crate::host::Runtime::compact).
    pub fn free_dead(&self, host: &BaseHost<'_>, state: &State) -> Result<(), Fault> {
        for link in state.linked().free_dead(host, state.roots())? {
            self.code.borrow_mut().remove(&link);
        }
        Ok(())
    }

    /// Makes a copy of `instance`, the runtime that this linker's modules are linked into. The copy keeps those modules, but has not linked them.
    /// `unused` is what [`BaseHost::unused_memory`] returned.
    pub fn copy(&self, instance: &E::Instance, unused: &[Range<u32>]) -> Result<E::Instance, EngineError> {
        let code = self.code.borrow();
        let modules: Vec<&E::Module> = code.values().map(|code| &code.module).collect();
        E::copy(instance, &modules, unused)
    }

    /// Links everything again into `runtime`, which [`Linker::copy`] made: the support module, and each module that something can still run, at
    /// the table slots that it has. If that fails, this linker goes on with the runtime that it had.
    pub fn relink(&self, runtime: &mut E::Cx<'_>, addresses: Addresses, state: &State) -> Result<(), Fault> {
        let copy = Self::new();
        copy.support(runtime, addresses)?;
        let mut instances = Vec::new();
        for link in state.linked().numbers() {
            let module = state.linked().get(link)?;
            let instance = match self.code.borrow().get(&link) {
                Some(code) => Rc::new(E::link_code(runtime, &code.module, module.base, module.size).map_err(|_| Fault::OutOfMemory)?),
                None => return Err(Fault::Malformed),
            };
            // `init` stores addresses in globals of the instance. The runtime replaces what it knew of the form, and frees its old hint cells.
            for (form, program) in module.live(&BaseHost::new(runtime, &addresses), state.roots())? {
                Self::init(runtime, &instance, form, program)?;
            }
            instances.push((link, instance));
        }
        *self.support.borrow_mut() = copy.support.take();
        for (link, instance) in instances {
            if let Some(code) = self.code.borrow_mut().get_mut(&link) {
                code.instance = instance;
            }
        }
        Ok(())
    }

    /// Compiles the module `bytes` and links it to the `size` table slots from `base`.
    fn instantiate(runtime: &mut E::Cx<'_>, bytes: &[u8], base: u32, size: u32) -> Result<LinkedCode<E>, Fault> {
        let module = E::load_code(runtime, bytes).map_err(|_| Fault::Malformed)?;
        let instance = Rc::new(E::link_code(runtime, &module, base, size).map_err(|_| Fault::Malformed)?);
        Ok(LinkedCode { module, instance })
    }
}

/// The header that `gc_program_code` writes before a program's code.
struct Header {
    table_size: u32,
    /// The table slot of the form's body, from the module's first one.
    root: u32,
    /// The number of the form in its module, or [`PROGRAM_CODE_NONE`] if the module has one form.
    init: u32,
    /// The link number of the module, or [`PROGRAM_CODE_NONE`] if no form has linked it.
    link: u32,
}

impl Header {
    fn read(copied: &[u8]) -> Result<Self, Fault> {
        Ok(Self {
            table_size: Self::word(copied, PROGRAM_CODE_TABLE_SIZE)?,
            root: Self::word(copied, PROGRAM_CODE_ROOT)?,
            init: Self::word(copied, PROGRAM_CODE_INIT)?,
            link: Self::word(copied, PROGRAM_CODE_LINK)?,
        })
    }

    fn word(copied: &[u8], offset: u32) -> Result<u32, Fault> {
        let bytes = copied.get(offset as usize..).and_then(|rest| rest.first_chunk()).ok_or(Fault::Malformed)?;
        Ok(u32::from_le_bytes(*bytes))
    }

    /// Returns the name of the export that prepares form number `form` of its module.
    fn init_name(form: u32) -> String {
        if form == PROGRAM_CODE_NONE {
            "init".to_string()
        } else {
            format!("init{form}")
        }
    }
}
