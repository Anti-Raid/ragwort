//! Linking the modules that the runtime makes. See `docs/wasm-abi/compiled-programs-and-loading.md`, sections 4.18 and 4.20.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use ragwort_wasm_engine::Engine;
use ragwort_wasm_engine::layout::{
    PROGRAM_CODE_BYTES, PROGRAM_CODE_INIT, PROGRAM_CODE_LINK, PROGRAM_CODE_NONE, PROGRAM_CODE_ROOT, PROGRAM_CODE_TABLE_SIZE,
    SUPPORT_COUNT,
};

use crate::host::base::{Addresses, BaseHost, Export};
use crate::host::{Externals, Fault, Host, Root, Roots};

/// The modules that a runtime made, linked into it.
pub struct Linker<E: Engine> {
    roots: Roots,
    /// The support module, which every run enters through.
    support: RefCell<Option<Rc<E::Code>>>,
    /// The first slot of the shared function table that no module has.
    next_base: Cell<u32>,
    /// The modules that several forms share. The index is the module's link number.
    modules: RefCell<Vec<Linked<E>>>,
    /// The program vector of each form that was loaded. The form's closures read it by its root slot, so it is never dropped.
    programs: RefCell<Vec<Root>>,
}

/// A linked module.
pub struct Linked<E: Engine> {
    pub code: Rc<E::Code>,
    /// Its first slot of the shared function table.
    pub base: u32,
}

impl<E: Engine> Linker<E> {
    /// Creates a linker that has linked no code. `roots` must be the one of the runtime.
    pub fn new(roots: Roots) -> Self {
        Self {
            roots,
            support: RefCell::new(None),
            next_base: Cell::new(SUPPORT_COUNT),
            modules: RefCell::new(Vec::new()),
            programs: RefCell::new(Vec::new()),
        }
    }

    /// Returns the root slots of the runtime.
    pub fn roots(&self) -> &Roots {
        &self.roots
    }

    /// Returns how many modules are linked that several forms share.
    pub fn modules(&self) -> usize {
        self.modules.borrow().len()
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
        let support = Self::instantiate(runtime, &bytes, 0, SUPPORT_COUNT)?;
        if E::call_code(runtime, &support, "init", &[]).map_err(BaseHost::trapped)? as i64 != 1 {
            return Err(Fault::Malformed);
        }
        *self.support.borrow_mut() = Some(Rc::clone(&support));
        Ok(support)
    }

    /// Links `program` with the module `module`, and returns the table slot of its body.
    pub fn link(
        &self, runtime: &mut E::Cx<'_>, addresses: Addresses, externals: &Externals, program: u64, module: u64,
    ) -> Result<u32, Fault> {
        let mut host = BaseHost::new(runtime, &addresses);
        // The next call that uses the scratch buffer overwrites the code, so it is copied before that.
        let len = host.call_status(Export::ProgramCode, &[program])?;
        let copied = host.scratch(len)?;
        let header = Header::read(copied)?;
        let bytes = copied.get(PROGRAM_CODE_BYTES as usize..).ok_or(Fault::Malformed)?.to_vec();
        let vector = host.call_value(Export::Program, &[program, module])?.word();
        let mut host = Host::new(host, &self.roots, externals)?;
        let slot = host.base_mut().push_args(&[vector])?;
        let vector = host.root_slot(slot)?;
        host.base_mut().pop_args(1)?;

        let linked = self.module(runtime, addresses, program, &header, &bytes)?;
        let slot = self.roots.slot(&vector)?;
        self.programs.borrow_mut().push(vector);
        match E::call_code(runtime, &linked.code, &header.init_name(), &[u64::from(slot.index())]).map_err(BaseHost::trapped)? {
            1 => linked.base.checked_add(header.root).ok_or(Fault::Malformed),
            // The runtime had no memory for the caches of the module's table reads.
            2 => Err(Fault::OutOfMemory),
            _ => Err(Fault::Malformed),
        }
    }

    /// Returns the module of `program`. The forms of one module share its code, so only the first of them compiles `bytes`.
    fn module(&self, runtime: &mut E::Cx<'_>, addresses: Addresses, program: u64, header: &Header, bytes: &[u8]) -> Result<Linked<E>, Fault> {
        if header.link != PROGRAM_CODE_NONE {
            let modules = self.modules.borrow();
            let linked = modules.get(header.link as usize).ok_or(Fault::Malformed)?;
            return Ok(Linked { code: Rc::clone(&linked.code), base: linked.base });
        }
        let base = self.next_base.get();
        let next_base = base.checked_add(header.table_size).ok_or(Fault::OutOfMemory)?;
        let code = Self::instantiate(runtime, bytes, base, header.table_size)?;
        self.next_base.set(next_base);
        // A module without form numbers has one form, so no other form looks for it.
        if header.init != PROGRAM_CODE_NONE {
            let link = self.modules() as u64;
            self.modules.borrow_mut().push(Linked { code: Rc::clone(&code), base });
            BaseHost::new(runtime, &addresses).call_status(Export::ProgramLinked, &[program, link])?;
        }
        Ok(Linked { code, base })
    }

    /// Compiles the module `bytes` and links it to the `size` table slots from `base`.
    fn instantiate(runtime: &mut E::Cx<'_>, bytes: &[u8], base: u32, size: u32) -> Result<Rc<E::Code>, Fault> {
        let module = E::load_code(runtime, bytes).map_err(|_| Fault::Malformed)?;
        Ok(Rc::new(E::link_code(runtime, &module, base, size).map_err(|_| Fault::Malformed)?))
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

    /// Returns the name of the export that prepares the form.
    fn init_name(&self) -> String {
        if self.init == PROGRAM_CODE_NONE {
            "init".to_string()
        } else {
            format!("init{}", self.init)
        }
    }
}
