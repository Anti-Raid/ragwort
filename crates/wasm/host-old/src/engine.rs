//! What this host needs of a wasm engine besides `ragwort-wasm-engine`'s [`Engine`] and [`Access`]: to instantiate the runtime
//! with the host-call imports, and to call back into ragwort from a host call.

use std::cell::RefCell;
use std::rc::Rc;

use crate::dispatch::HostDispatch;
use crate::program::Links;
use crate::state::HostState;
use ragwort_embedding_host::Fault;
use ragwort_embedding_host::host::Called;

pub use ragwort_wasm_engine::{Access, Engine, EngineError, Export, RUNTIME_MODULE, TABLE_MODULE, Trap, TrapKind, Ty};

/// An [`Engine`] that runs this crate's host calls.
pub trait HostEngine: for<'a> Engine<Instance: HostAccess, Cx<'a>: HostAccess> {
    /// Instantiates the runtime module. Modules linked to it later import `ragwort.host_call`, which runs [`HostDispatch::run`]
    /// with `hosts` and `state`, and `ragwort.host` / `<name>` for each host call that has a typed import
    /// ([`HostDispatch::entries`]), which runs [`HostDispatch::run_typed`]. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
    ///
    /// The runtime imports `ragwort.host_object`, which runs [`host_object`](crate::host_object) with the objects of `state`
    /// ([`HostState::objects`]), and `ragwort.host_code`, which runs [`host_code`](crate::host_code) with `state` and `links`. See
    /// `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.10, and
    /// `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.
    fn instantiate(&self, runtime: &Self::Module, hosts: HostDispatch, state: Rc<RefCell<HostState>>, links: Links<Self>) -> Result<Self::Instance, EngineError>;
}

/// An [`Access`] that can call back into ragwort.
pub trait HostAccess: Access {
    /// Calls `procedure` with the items of the list `args` from inside a host call that holds `state`, and returns how it
    /// ended. The values that the host holds stay below the run. An engine that cannot run compiled code from inside a host
    /// call fails with [`Fault::NotPending`]. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
    fn call_procedure(&mut self, _state: &mut HostState, _procedure: u64, _args: u64) -> Result<Called<u64>, Fault> {
        Err(Fault::NotPending)
    }
}

impl<A: HostAccess + ?Sized> HostAccess for &mut A {
    fn call_procedure(&mut self, state: &mut HostState, procedure: u64, args: u64) -> Result<Called<u64>, Fault> {
        (**self).call_procedure(state, procedure, args)
    }
}
