//! The functions that a runtime imports from its host. See `docs/wasm-abi/compiled-programs-and-loading.md`, sections 4.18 to 4.20.
//!
//! The host compiles no ragwort code itself. Every module that it links comes from the runtime, which also runs them.
//!
//! - [`Linker`] links the modules that the runtime makes.
//! - [`Caller`] runs a host function that linked code calls.

use std::cell::OnceCell;

use ragwort_wasm_engine::layout::{
    HOST_STATUS_FAULT, STATUS_INVALID_ARG, STATUS_NOT_INITIALIZED, STATUS_OUT_OF_MEMORY, STATUS_OUT_OF_WORK, SUPPORT_COUNT,
};
use ragwort_wasm_engine::{Engine, HostCallbacks};

use crate::host::base::{Addresses, BaseHost, RootSlot, Slot};
use crate::host::{Args, Fault, HostFunctions, State};

pub mod call;
pub mod link;

use call::Caller;
use link::Linker;

/// The compiled code of one runtime, and the functions that the runtime imports from the host.
pub struct Code<E: Engine> {
    /// Set once the runtime has started. The runtime runs no code before that.
    addresses: OnceCell<Addresses>,
    linker: Linker<E>,
    state: State,
    functions: HostFunctions,
}

impl<E: Engine> Code<E> {
    /// Creates the code of a runtime that has linked none, and whose code can call `functions`.
    pub fn new(functions: HostFunctions) -> Self {
        Self { addresses: OnceCell::new(), linker: Linker::new(), state: State::new(RootSlot::new(0)), functions }
    }

    /// Sets the addresses of the runtime, and links its support module. Must be called after `gch_init`, before the runtime loads
    /// anything.
    pub fn start(&self, runtime: &mut E::Cx<'_>, addresses: Addresses) -> Result<(), Fault> {
        let own = E::table_size(runtime).map_err(|_| Fault::Malformed)?;
        self.state.linked().start_at(own);
        let base = self.state.linked().take_slots(SUPPORT_COUNT)?;
        self.linker.support(runtime, addresses, base)?;
        let _ = self.addresses.set(addresses);
        Ok(())
    }

    /// Returns what the host keeps for the runtime.
    pub fn state(&self) -> &State {
        &self.state
    }

    /// Returns the host functions that the code of the runtime can call.
    pub fn functions(&self) -> &HostFunctions {
        &self.functions
    }

    /// Returns what runs the host functions that code of `runtime` calls, or `None` if the runtime has not started.
    #[inline]
    fn caller<'a>(&'a self, runtime: &'a mut E::Cx<'_>) -> Option<Caller<'a>> {
        let addresses = self.addresses.get()?;
        Some(Caller::new(BaseHost::new(runtime, addresses), &self.state))
    }

    /// Returns what links the modules of the runtime.
    pub fn linker(&self) -> &Linker<E> {
        &self.linker
    }

    /// Returns the runtime's status for `fault`.
    fn status(fault: Fault) -> i32 {
        match fault {
            Fault::OutOfFuel => STATUS_OUT_OF_WORK,
            Fault::OutOfMemory => STATUS_OUT_OF_MEMORY,
            _ => STATUS_INVALID_ARG,
        }
    }

    /// Links `program`, which a compile in the runtime made, with the module `module`, and returns the table slot of its body.
    fn link(&self, runtime: &mut E::Cx<'_>, program: u64, module: u64) -> Result<i32, i32> {
        let addresses = *self.addresses.get().ok_or(STATUS_NOT_INITIALIZED)?;
        let body = self.linker.link(runtime, addresses, &self.state, program, module).map_err(Self::status)?;
        i32::try_from(body).map_err(|_| STATUS_OUT_OF_MEMORY)
    }
}

impl<E: Engine> HostCallbacks<E> for Code<E> {
    fn host_import(&self, runtime: &mut E::Cx<'_>, number: u32, args: &[u64]) -> (i32, i64) {
        match (self.functions.get(number), self.caller(runtime)) {
            (Some(run), Some(mut caller)) => caller.import(args, number, run),
            _ => (HOST_STATUS_FAULT, 0),
        }
    }

    fn host_call(&self, runtime: &mut E::Cx<'_>, index: i32, base: i32, count: i32) -> i32 {
        let args = Args::new(Slot::new(base as u32), count as u32);
        let number = index as u32;
        let Some(run) = self.functions.get(number) else { return HOST_STATUS_FAULT };
        match self.caller(runtime) {
            Some(mut caller) => caller.on_stack(args, number, run),
            None => HOST_STATUS_FAULT,
        }
    }

    fn host_link(&self, runtime: &mut E::Cx<'_>, program: u64, module: u64) -> i32 {
        self.link(runtime, program, module).unwrap_or_else(|status| -status)
    }
}
