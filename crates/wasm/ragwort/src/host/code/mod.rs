//! The functions that a runtime imports from its host, so that code inside the runtime can run compiled code. See
//! `docs/wasm-abi/compiled-programs-and-loading.md`, sections 4.18 to 4.20.
//!
//! The host compiles no ragwort code itself. Every module that it links comes from the runtime.
//!
//! - [`Linker`] links the modules that the runtime makes.
//! - [`Run`] runs linked code until it ends.

use std::cell::Cell;

use ragwort_wasm_engine::layout::{
    HOST_CODE_ENTER, HOST_CODE_LOAD, HOST_CODE_RAISED, HOST_CODE_RETURNED, HOST_STATUS_FAULT, STATUS_BUSY, STATUS_INVALID_ARG,
    STATUS_NOT_INITIALIZED, STATUS_OUT_OF_MEMORY, STATUS_OUT_OF_WORK, STATUS_TYPE, VALUE_VALUES,
};
use ragwort_wasm_engine::{Access, Engine, Imports, TypedImport};

use crate::host::base::{Addresses, BaseHost, Export};
use crate::host::{Fault, Roots};

pub mod link;
pub mod run;

use link::Linker;
use run::{Ended, Run};

/// The compiled code of one runtime, and the functions that the runtime imports from the host.
pub struct Code<E: Engine> {
    /// Set once the runtime has started. The runtime runs no code before that.
    addresses: Cell<Option<Addresses>>,
    linker: Linker<E>,
    /// Whether an operation of `ragwort.host_code` runs. An export that compiled code calls cannot start another one.
    running: Cell<bool>,
}

impl<E: Engine> Code<E> {
    /// Creates the state of a runtime that has linked no code. `roots` must be the one of that runtime.
    pub fn new(roots: Roots) -> Self {
        Self { addresses: Cell::new(None), linker: Linker::new(roots), running: Cell::new(false) }
    }

    /// Sets the addresses of the runtime. Must be called after `gc_init`, before the runtime loads anything.
    pub fn start(&self, addresses: Addresses) {
        self.addresses.set(Some(addresses));
    }

    /// Returns the root slots of the runtime.
    pub fn roots(&self) -> &Roots {
        self.linker.roots()
    }

    /// Returns how many modules are linked that several forms share.
    pub fn modules(&self) -> usize {
        self.linker.modules()
    }

    /// Runs operation `op` of `ragwort.host_code`, and returns how the code ended.
    fn operate(&self, runtime: &mut E::Cx<'_>, op: u32, a: u64, b: u64) -> Result<Ended, i32> {
        let addresses = self.addresses.get().ok_or(STATUS_NOT_INITIALIZED)?;
        if self.running.replace(true) {
            return Err(STATUS_BUSY);
        }
        let ended = match op {
            HOST_CODE_ENTER => self.enter(runtime, addresses, a, b),
            HOST_CODE_LOAD => self.load(runtime, addresses, a, b),
            _ => Err(Fault::Malformed),
        };
        self.running.set(false);
        ended.map_err(Self::status)
    }

    /// Returns the runtime's status for `fault`.
    fn status(fault: Fault) -> i32 {
        match fault {
            Fault::OutOfFuel => STATUS_OUT_OF_WORK,
            Fault::OutOfMemory => STATUS_OUT_OF_MEMORY,
            _ => STATUS_INVALID_ARG,
        }
    }

    /// Enters the new coroutine `coroutine` with the items of the list `args`.
    fn enter(&self, runtime: &mut E::Cx<'_>, addresses: Addresses, coroutine: u64, args: u64) -> Result<Ended, Fault> {
        let support = self.linker.support(runtime, addresses)?;
        let top = BaseHost::new(runtime, addresses).stack_top()?;
        let ended = Run::<E>::new(runtime, addresses, &support).to_end("enter_resume", &[coroutine, VALUE_VALUES, args])?;
        // Several returned values are still on the stack.
        BaseHost::new(runtime, addresses).pop_to(top)?;
        Ok(ended)
    }

    /// Links `program`, which a compile in the runtime made, with the module `module`, and runs its body.
    fn load(&self, runtime: &mut E::Cx<'_>, addresses: Addresses, program: u64, module: u64) -> Result<Ended, Fault> {
        let support = self.linker.support(runtime, addresses)?;
        let body = u64::from(self.linker.link(runtime, addresses, program, module)?);
        let closure = BaseHost::new(runtime, addresses).call_value(Export::MakeClosure, &[body, 0, 0])?.word();
        Run::<E>::new(runtime, addresses, &support).to_end("enter_0", &[body, closure.bits()])
    }
}

impl<E: Engine> Imports<E> for Code<E> {
    /// Returns none: this host has no host calls yet.
    fn typed(&self) -> &[TypedImport] {
        &[]
    }

    fn typed_call(&self, _runtime: &mut E::Cx<'_>, _position: usize, _args: &[u64]) -> (i32, i64, i64) {
        (HOST_STATUS_FAULT, 0, 0)
    }

    fn host_call(&self, _runtime: &mut E::Cx<'_>, _index: i32, _base: i32, _count: i32) -> i32 {
        HOST_STATUS_FAULT
    }

    /// Refuses the question: this host makes no host objects yet, so the runtime has none to ask about.
    fn host_object(&self, _memory: &mut [u8], _op: i32, _handle: i64, _exchange: i32) -> i64 {
        -i64::from(STATUS_TYPE)
    }

    fn host_code(&self, runtime: &mut E::Cx<'_>, op: u32, a: u64, b: u64, exchange: u32) -> i32 {
        let (status, value) = match self.operate(runtime, op, a, b) {
            Ok(Ended::Returned(value)) => (HOST_CODE_RETURNED, value),
            Ok(Ended::Raised(raised)) => (HOST_CODE_RAISED, raised),
            Err(status) => return -status,
        };
        match runtime.write(exchange, &value.bits().to_le_bytes()) {
            Ok(()) => status as i32,
            Err(_) => -STATUS_INVALID_ARG,
        }
    }
}
