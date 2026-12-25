//! Linking the modules that the runtime makes. See `docs/wasm-abi/compiled-programs-and-loading.md`, sections 4.18 and 4.20.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use ragwort_wasm_engine::Engine;
use ragwort_wasm_engine::layout::{
    PROGRAM_CODE_BYTES, PROGRAM_CODE_INIT, PROGRAM_CODE_LINK, PROGRAM_CODE_NONE, PROGRAM_CODE_ROOT, PROGRAM_CODE_TABLE_SIZE,
    SUPPORT_COUNT,
};

use crate::host::base::{Addresses, BaseHost, Export, records};
use crate::host::{Fault, Host, Root, State};

/// The modules that a runtime made, linked into it.
pub struct Linker<E: Engine> {
    /// The support module, which every run enters through.
    support: RefCell<Option<Rc<E::Code>>>,
    /// The slots of the shared function table that no module has.
    slots: RefCell<FreeSlots>,
    /// The linked modules that something can still run, by link number. No number is given out twice.
    modules: RefCell<BTreeMap<u32, Linked<E>>>,
    next_link: Cell<u32>,
    /// What the runtime's count of collections was when [`Linker::free_dead`] last looked for dead modules.
    collections: Cell<u32>,
}

/// A linked module.
pub struct Linked<E: Engine> {
    pub code: Rc<E::Code>,
    /// Its first slot of the shared function table.
    pub base: u32,
    /// How many slots it has.
    pub size: u32,
    /// The program vector of each of its forms that is linked. The form's closures read it by its root slot, which the runtime sets to 0
    /// once nothing can run the form.
    pub programs: Vec<Root>,
}

/// The slots of a function table that no module has.
pub struct FreeSlots {
    /// The first slot that no module ever had.
    next: u32,
    /// The slots below `next` that dead modules had, as a first slot and a count. In order, and no range touches the next one.
    ranges: Vec<(u32, u32)>,
}

impl FreeSlots {
    /// Creates a table whose slots from `next` on are free.
    pub fn new(next: u32) -> Self {
        Self { next, ranges: Vec::new() }
    }

    /// Takes `size` slots that follow each other, and returns the first one.
    pub fn take(&mut self, size: u32) -> Result<u32, Fault> {
        if let Some(index) = self.ranges.iter().position(|&(_, free)| free >= size) {
            let (base, free) = self.ranges[index];
            if free == size {
                self.ranges.remove(index);
            } else {
                self.ranges[index] = (base + size, free - size);
            }
            return Ok(base);
        }
        let base = self.next;
        self.next = base.checked_add(size).ok_or(Fault::OutOfMemory)?;
        Ok(base)
    }

    /// Gives back the `size` slots from `base` on, which [`FreeSlots::take`] returned.
    pub fn give_back(&mut self, base: u32, size: u32) {
        let index = self.ranges.partition_point(|&(other, _)| other < base);
        self.ranges.insert(index, (base, size));
        self.join(index);
        if index > 0 {
            self.join(index - 1);
        }
    }

    /// Joins the range at `index` with the one after it if they touch.
    fn join(&mut self, index: usize) {
        if let Some(&(next, more)) = self.ranges.get(index + 1)
            && self.ranges[index].0 + self.ranges[index].1 == next
        {
            self.ranges[index].1 += more;
            self.ranges.remove(index + 1);
        }
    }
}

impl<E: Engine> Linker<E> {
    /// Creates a linker that has linked no code.
    pub fn new() -> Self {
        Self {
            support: RefCell::new(None),
            slots: RefCell::new(FreeSlots::new(SUPPORT_COUNT)),
            modules: RefCell::new(BTreeMap::new()),
            next_link: Cell::new(0),
            collections: Cell::new(0),
        }
    }

    /// Returns how many modules are linked, without those that were found dead.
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
        let (code, base) = match self.modules.borrow().get(&link) {
            Some(linked) => (Rc::clone(&linked.code), linked.base),
            None => return Err(Fault::Malformed),
        };
        match E::call_code(runtime, &code, &header.init_name(), &[u64::from(slot.index())]).map_err(BaseHost::trapped)? {
            1 => {}
            // The runtime had no memory for the form or for the caches of its table reads. It does not know the form then, so nothing else
            // reads the root slot.
            2 => return Err(Fault::OutOfMemory),
            _ => return Err(Fault::Malformed),
        }
        if let Some(linked) = self.modules.borrow_mut().get_mut(&link) {
            linked.programs.push(vector);
        }
        base.checked_add(header.root).ok_or(Fault::Malformed)
    }

    /// Returns the link number of the module of `program`. The forms of one module share its code, so only the first of them compiles
    /// `bytes`.
    fn module(&self, runtime: &mut E::Cx<'_>, addresses: Addresses, state: &State, program: u64, header: &Header, bytes: &[u8]) -> Result<u32, Fault> {
        if header.link != PROGRAM_CODE_NONE {
            return Ok(header.link);
        }
        self.free_dead(&BaseHost::new(runtime, &addresses), state)?;
        let size = header.table_size;
        let base = self.slots.borrow_mut().take(size)?;
        let code = match Self::instantiate(runtime, bytes, base, size) {
            Ok(code) => code,
            Err(fault) => {
                self.slots.borrow_mut().give_back(base, size);
                return Err(fault);
            }
        };
        let link = self.next_link.get();
        self.next_link.set(link.checked_add(1).ok_or(Fault::OutOfMemory)?);
        self.modules.borrow_mut().insert(link, Linked { code, base, size, programs: Vec::new() });
        // A module without form numbers has one form, so no other form looks for it.
        if header.init != PROGRAM_CODE_NONE {
            BaseHost::new(runtime, &addresses).call_status(Export::ProgramLinked, &[program, u64::from(link)])?;
        }
        Ok(link)
    }

    /// Forgets the modules that nothing can run any more, so that other modules get their table slots. Does nothing if the runtime has not
    /// collected since the last time.
    ///
    /// The engine's instance of a dead module stays in memory as long as the runtime.
    fn free_dead(&self, host: &BaseHost<'_>, state: &State) -> Result<(), Fault> {
        let collections = host.view_record::<records::ExternalMarks>()?.cycles();
        if self.collections.replace(collections) == collections {
            return Ok(());
        }
        let mut dead = Vec::new();
        for (&link, linked) in &*self.modules.borrow() {
            if !Self::is_live(host, state, linked)? {
                dead.push(link);
            }
        }
        for link in dead {
            if let Some(linked) = self.modules.borrow_mut().remove(&link) {
                self.slots.borrow_mut().give_back(linked.base, linked.size);
            }
        }
        Ok(())
    }

    /// Returns whether something can still run a form of `linked`.
    fn is_live(host: &BaseHost<'_>, state: &State, linked: &Linked<E>) -> Result<bool, Fault> {
        for program in &linked.programs {
            if host.read_root(state.roots().slot(program)?)?.word().bits() != 0 {
                return Ok(true);
            }
        }
        Ok(false)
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
