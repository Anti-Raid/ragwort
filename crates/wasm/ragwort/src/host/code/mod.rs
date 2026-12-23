//! The functions that a runtime imports from its host, so that code inside the runtime can run compiled code. See
//! `docs/wasm-abi/compiled-programs-and-loading.md`, sections 4.18 to 4.20.
//!
//! The host compiles no ragwort code itself. Every module that it links comes from the runtime.
//!
//! - [`Linker`] links the modules that the runtime makes.
//! - [`Run`] runs linked code until it ends or yields.
//! - [`Call`] runs a host function that linked code calls.

use std::cell::Cell;

use ragwort_wasm_engine::layout::{
    HOST_CODE_CALL, HOST_CODE_CLOSE, HOST_CODE_LINK, HOST_CODE_RAISED, HOST_CODE_RESUME, HOST_CODE_RESUME_ERROR,
    HOST_CODE_HOST_YIELDED, HOST_CODE_RETURNED, HOST_CODE_YIELDED, HOST_STATUS_FAULT, STATUS_INVALID_ARG, STATUS_NOT_INITIALIZED,
    STATUS_OUT_OF_MEMORY, STATUS_OUT_OF_WORK, VALUE_VALUES,
};
use ragwort_wasm_engine::{Access, Engine, Imports, TypedImport};

use crate::host::base::{Addresses, BaseHost, Export, Slot, records};
use crate::host::{Externals, Fault, Functions, Host, Roots};

pub mod call;
pub mod link;
pub mod run;

use call::Call;
use link::Linker;
use run::{Ended, Run};

/// The compiled code of one runtime, and the functions that the runtime imports from the host.
pub struct Code<E: Engine> {
    /// Set once the runtime has started. The runtime runs no code before that.
    addresses: Cell<Option<Addresses>>,
    linker: Linker<E>,
    externals: Externals,
    functions: Functions,
    /// How many runs of code are under way, each one inside a host function or an export that the one before it called.
    runs: Cell<u32>,
}

impl<E: Engine> Code<E> {
    /// Creates the state of a runtime that has linked no code, and whose code can call `functions`. `roots` must be the one of that
    /// runtime.
    pub fn new(roots: Roots, functions: Functions) -> Self {
        Self { addresses: Cell::new(None), linker: Linker::new(roots), externals: Externals::default(), functions, runs: Cell::new(0) }
    }

    /// Sets the addresses of the runtime, and links its support module. Must be called after `gc_init`, before the runtime loads
    /// anything.
    pub fn start(&self, runtime: &mut E::Cx<'_>, addresses: Addresses) -> Result<(), Fault> {
        self.linker.support(runtime, addresses)?;
        self.addresses.set(Some(addresses));
        Ok(())
    }

    /// Returns the root slots of the runtime.
    pub fn roots(&self) -> &Roots {
        self.linker.roots()
    }

    /// Returns the tables, vectors and texts that the host keeps for the runtime.
    pub fn externals(&self) -> &Externals {
        &self.externals
    }

    /// Returns the host functions that the code of the runtime can call.
    pub fn functions(&self) -> &Functions {
        &self.functions
    }

    /// Returns the host's operations on the runtime, for a call from inside it.
    fn host<'a>(&'a self, runtime: &'a mut E::Cx<'_>) -> Result<Host<'a>, Fault> {
        let addresses = self.addresses.get().ok_or(Fault::Malformed)?;
        Ok(Host::new(BaseHost::new(runtime, addresses), self.roots(), &self.externals)?.inside(self.runs.get()))
    }

    /// Returns how many modules are linked that several forms share.
    pub fn modules(&self) -> usize {
        self.linker.modules()
    }

    /// Runs operation `op` of `ragwort.host_code`, and returns how the code ended.
    fn operate(&self, runtime: &mut E::Cx<'_>, op: u32, a: u64, b: u64) -> Result<Ended, i32> {
        let addresses = self.addresses.get().ok_or(STATUS_NOT_INITIALIZED)?;
        let ended = match op {
            HOST_CODE_RESUME => self.run(runtime, addresses, "enter_resume", &[a, VALUE_VALUES, b]),
            HOST_CODE_CALL => self.run(runtime, addresses, "enter_apply", &[a, b]),
            HOST_CODE_LINK => self.link(runtime, addresses, a, b),
            HOST_CODE_RESUME_ERROR => self.run(runtime, addresses, "enter_raise_in", &[a, b]),
            HOST_CODE_CLOSE => self.run(runtime, addresses, "enter_close", &[a, b]),
            _ => Err(Fault::Malformed),
        };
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

    /// Calls the function `entry` of the support module with `args`, and runs until the code ends or yields. The code runs above the
    /// code that is already running, if any, and shares its allowance.
    fn run(&self, runtime: &mut E::Cx<'_>, addresses: Addresses, entry: &str, args: &[u64]) -> Result<Ended, Fault> {
        let support = self.linker.support(runtime, addresses)?;
        let outer = self.runs.get();
        let pause_at = BaseHost::new(runtime, addresses).view_record::<records::Window>()?.pause_at();
        self.runs.set(outer + 1);
        let ended = Run::<E>::new(runtime, addresses, &support).finish(entry, args);
        self.runs.set(outer);
        if outer == 0 {
            return ended;
        }
        // Each run sets its own pause point, and the outer run goes on with the one that it had.
        let restored = BaseHost::new(runtime, addresses).set_pause_at(pause_at);
        let ended = ended?;
        restored?;
        Ok(ended)
    }

    /// Links `program`, which a compile in the runtime made, with the module `module`, and returns the closure of its body.
    fn link(&self, runtime: &mut E::Cx<'_>, addresses: Addresses, program: u64, module: u64) -> Result<Ended, Fault> {
        let body = u64::from(self.linker.link(runtime, addresses, &self.externals, program, module)?);
        let closure = BaseHost::new(runtime, addresses).call_value(Export::MakeClosure, &[body, 0, 0])?.word();
        Ok(Ended::Returned(closure))
    }
}

impl<E: Engine> Imports<E> for Code<E> {
    fn typed(&self) -> &[TypedImport] {
        self.functions.typed()
    }

    fn typed_call(&self, runtime: &mut E::Cx<'_>, position: usize, args: &[u64]) -> (i32, i64) {
        let (Ok(mut host), Some(number)) = (self.host(runtime), self.functions.typed_number(position)) else {
            return (HOST_STATUS_FAULT, 0);
        };
        Call { functions: &self.functions, number }.typed(&mut host, args).results()
    }

    fn host_call(&self, runtime: &mut E::Cx<'_>, index: i32, base: i32, count: i32) -> i32 {
        let Ok(mut host) = self.host(runtime) else { return HOST_STATUS_FAULT };
        Call { functions: &self.functions, number: index as u32 }.on_stack(&mut host, Slot::new(base as u32), count as u32)
    }

    fn host_object(&self, memory: &mut [u8], op: i32, handle: i64, exchange: i32) -> i64 {
        self.externals.ask(memory, op as u32, handle as u64, exchange as u32)
    }

    fn host_code(&self, runtime: &mut E::Cx<'_>, op: u32, a: u64, b: u64, exchange: u32) -> i32 {
        let (status, value) = match self.operate(runtime, op, a, b) {
            Ok(Ended::Returned(value)) => (HOST_CODE_RETURNED, value),
            Ok(Ended::Raised(raised)) => (HOST_CODE_RAISED, raised),
            Ok(Ended::Yielded(value)) => (HOST_CODE_YIELDED, value),
            Ok(Ended::HostYielded(value)) => (HOST_CODE_HOST_YIELDED, value),
            Err(status) => return -status,
        };
        match runtime.write(exchange, &value.bits().to_le_bytes()) {
            Ok(()) => status as i32,
            Err(_) => -STATUS_INVALID_ARG,
        }
    }
}
