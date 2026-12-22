//! [`Wasm`], the runs of the wasm runtime, and [`WasmRuntime`], an instance of the runtime that hosts drive.

use std::cell::RefCell;
use std::marker::PhantomData;
use std::rc::Rc;

use ragwort_embedding_host::Fault;

use crate::cx::{Calls, Invariant, WasmCx, WasmValue};
use crate::direct::Layouts;
use crate::dispatch::HostDispatch;
use crate::engine::{Access, EngineError, Export, HostAccess, HostEngine};
use crate::layout::{STAMP, WORK_PER_FUEL};
use crate::program::Links;
use crate::state::{HostState, WasmHandle};

#[cfg(test)]
#[path = "tests/backend.rs"]
mod tests;

/// The root slots that a runtime starts with. Each handle holds one, and the table grows when they are all held.
const INITIAL_ROOTS: u32 = 64;

/// The runs of the wasm runtime on the engine `E`. It is a type, not a value: its associated functions drive runs.
pub struct Wasm<E> {
    engine: PhantomData<fn() -> E>,
}

/// An instance of the runtime on the engine `E`, with its host calls.
pub struct WasmRuntime<E: HostEngine> {
    instance: E::Instance,
    state: Rc<RefCell<HostState>>,
    /// The support module and the shared table's next free slot, once a program is loaded.
    links: Links<E>,
}

impl<E: HostEngine> WasmRuntime<E> {
    /// Loads the runtime module `runtime` (`ragwort_wasm_gc.wasm`) and starts an arena of `heap` bytes in it. Host calls run
    /// from `hosts`.
    ///
    /// Fails with [`EngineError::Stamp`] if the runtime's layout stamp differs from this build's.
    pub fn new(engine: &E, runtime: &[u8], heap: u32, hosts: HostDispatch) -> Result<Self, EngineError> {
        let module = engine.load(runtime)?;
        Self::with_module(engine, &module, heap, hosts)
    }

    /// Instantiates a previously compiled runtime `module` (`ragwort_wasm_gc.wasm`) and starts an arena of `heap` bytes in it.
    /// Reusing one compiled module across instances avoids recompiling the runtime.
    pub fn with_module(engine: &E, module: &E::Module, heap: u32, hosts: HostDispatch) -> Result<Self, EngineError> {
        let state = Rc::new(RefCell::new(HostState::new()));
        let links = Links::new();
        let mut instance = engine.instantiate(module, hosts, Rc::clone(&state), links.clone())?;
        check_stamp(&mut instance)?;
        let mut results = [0];
        instance.call(Export::Init, &[u64::from(heap), u64::from(INITIAL_ROOTS)], &mut results)?;
        if results[0] as i64 != 0 {
            return Err(EngineError::Start(results[0] as i64 as i32));
        }
        let mut runtime = Self { instance, state, links };
        {
            let mut state = runtime.state.borrow_mut();
            let mut calls = Calls { access: &mut runtime.instance, error_word: 0 };
            calls.error_word = calls.raw(Export::LastErrorAddr, &[]).map_err(|_| EngineError::Start(-1))? as u32;
            state.last_error_word = calls.error_word;
            state.host_text_area = calls.raw(Export::HostTextAddr, &[]).map_err(|_| EngineError::Start(-1))? as u32;
            state.hint_epoch = calls.raw(Export::HintEpochAddr, &[]).map_err(|_| EngineError::Start(-1))? as u32;
            state.compiler_options = calls.raw(Export::CompilerOptionsAddr, &[]).map_err(|_| EngineError::Start(-1))? as u32;
            calls.work_address(&mut state).map_err(|_| EngineError::Start(-1))?;
            calls.stack_window(&mut state).map_err(|_| EngineError::Start(-1))?;
            let heap_base = calls.raw(Export::HeapBase, &[]).map_err(|_| EngineError::Start(-1))? as u32;
            state.layouts = Layouts::new(heap_base);
        }
        // Source that the runtime loads itself calls host functions by the names declared here.
        if !hosts.libs.is_empty() {
            let declared = runtime.step(|session| session.with_cx(|cx| cx.declare_hosts(hosts)));
            if !matches!(declared, Ok(Ok(()))) {
                if let Some(name) = runtime.host_clash(hosts) {
                    return Err(EngineError::HostName(name));
                }
                return Err(EngineError::Start(-1));
            }
        }
        Ok(runtime)
    }

    /// Returns the name of the host call of `hosts` that `gc_set_hosts` refused, or `None` if it refused no name.
    fn host_clash(&mut self, hosts: HostDispatch) -> Option<&'static str> {
        let error_word = self.state.borrow().last_error_word;
        let mut calls = Calls { access: &mut self.instance, error_word };
        let mut position = calls.status(Export::HostClash, &[]).ok()?;
        for library in hosts.libs {
            for def in library.defs {
                if position == 0 {
                    return Some(def.name);
                }
                position -= 1;
            }
        }
        None
    }

    /// Sets the token that cancels this runtime's runs: a run that pauses after the token is cancelled ends with
    /// [`Fault::Cancelled`], its records dropped, as a VM run does at its next slice. Compiled code pauses at least every
    /// [`crate::SLICE`] units of work. `None` takes the token away.
    pub fn set_cancel_token(&mut self, token: Option<ragwort_embedding_host::CancelToken>) {
        self.state.borrow_mut().cancel = token;
    }

    /// Sets how deep host calls may call back into this runtime. A value above [`crate::MAX_NESTED`] counts as that limit.
    pub fn set_max_nested(&mut self, depth: u8) {
        self.state.borrow_mut().max_nested = depth.min(crate::MAX_NESTED);
    }

    /// Runs `body` in a step, in which values do not move, and ends the step after it. See `docs/wasm-abi/steps-collection-and-fuel.md`, section 4.1.
    ///
    /// Each step has its own `'gc`, so its values cannot leave `body` or reach another runtime's step. A handle keeps a value
    /// across steps.
    ///
    /// ```compile_fail
    /// use ragwort_embedding_host::Fault;
    /// use ragwort_embedding_host::host::HostCx;
    /// use ragwort_wasm_host_old::{HostEngine, WasmRuntime};
    ///
    /// fn escaped<E: HostEngine>(runtime: &mut WasmRuntime<E>) -> Result<(), Fault> {
    ///     // A collection after the step may move or free the string.
    ///     let text = runtime.step(|session| session.with_cx(|cx| HostCx::string(cx, "made in the step")))??;
    ///     Ok(())
    /// }
    /// ```
    ///
    /// A value of one runtime is no value of another:
    ///
    /// ```compile_fail
    /// use ragwort_embedding_host::Fault;
    /// use ragwort_embedding_host::host::HostCx;
    /// use ragwort_wasm_host_old::{HostEngine, WasmRuntime};
    ///
    /// fn mixed<E: HostEngine>(first: &mut WasmRuntime<E>, second: &mut WasmRuntime<E>) -> Result<(), Fault> {
    ///     first.step(|first_session| {
    ///         let text = first_session.with_cx(|cx| HostCx::string(cx, "made in the first runtime"))?;
    ///         second.step(|second_session| second_session.with_cx(|cx| HostCx::str_len(cx, text)))?
    ///     })??;
    ///     Ok(())
    /// }
    /// ```
    pub fn step<R>(&mut self, body: impl for<'gc> FnOnce(&mut WasmSession<'_, 'gc, E>) -> R) -> Result<R, Fault> {
        let mut session = self.begin_step()?;
        Ok(body(&mut session))
    }

    /// Fails with [`Fault::Finished`] once an engine trap broke the runtime. See [`HostState::broken`].
    pub(crate) fn usable(&mut self) -> Result<(), Fault> {
        self.state.borrow_mut().usable(&self.instance)
    }

    /// Starts a step. Only [`WasmRuntime::step`] calls it, so each step's `'gc` is a fresh one.
    fn begin_step(&mut self) -> Result<WasmSession<'_, '_, E>, Fault> {
        self.usable()?;
        let error_word = self.state.borrow().last_error_word;
        let mut calls = Calls { access: &mut self.instance, error_word };
        calls.status(Export::BeginStep, &[])?;
        // A step's values are of no use after it, so it starts holding none.
        calls.clear_held(&mut self.state.borrow_mut())?;
        Ok(WasmSession { instance: &mut self.instance, state: &self.state, links: &self.links, step: PhantomData })
    }

    /// Returns how many modules that compiles inside the runtime made (`gc_load_module`) the host has linked. See
    /// `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20.
    pub fn live_modules(&self) -> usize {
        self.links.live_count()
    }

    /// Runs a full collection, between steps, and drops the data of the external references that it freed. The root slots of
    /// dropped handles are cleared first, so their values can go.
    pub fn collect(&mut self) -> Result<(), Fault> {
        let mut state = self.state.borrow_mut();
        state.usable(&self.instance)?;
        let mut calls = Calls { access: &mut self.instance, error_word: state.last_error_word };
        calls.clear_freed_roots(&mut state)?;
        calls.status(Export::Collect, &[])?;
        loop {
            let handle = calls.raw(Export::DeadHandle, &[])?;
            if handle == 0 {
                return Ok(());
            }
            state.drop_handle(handle);
        }
    }

    /// Returns the host's state of the runtime, such as the fault of the last host call that failed.
    pub fn state(&self) -> &Rc<RefCell<HostState>> {
        &self.state
    }

    /// Returns the engine's instance of the runtime.
    pub fn instance(&mut self) -> &mut E::Instance {
        &mut self.instance
    }
}

/// Checks that the runtime's layout stamp is the one of the layout JSON that this build read ([`STAMP`]): the host reads
/// memory by the same facts as the runtime.
fn check_stamp(instance: &mut dyn HostAccess) -> Result<(), EngineError> {
    let mut results = [0];
    instance.call(Export::LayoutStamp, &[], &mut results)?;
    let host = STAMP;
    if results[0] != host {
        return Err(EngineError::Stamp { runtime: results[0], host });
    }
    Ok(())
}

/// A step of a [`WasmRuntime`]: what the host holds while it drives the runtime. Dropping it ends the step.
///
/// `'gc` is the step's. Values of the runtime carry it, so none outlives the step.
pub struct WasmSession<'s, 'gc, E: HostEngine> {
    instance: &'s mut E::Instance,
    state: &'s Rc<RefCell<HostState>>,
    /// What the runtime has linked: the support module, which runs of compiled code enter through, once a program is loaded.
    links: &'s Links<E>,
    step: PhantomData<(&'s &'gc (), Invariant<'gc>)>,
}

impl<'gc, E: HostEngine> WasmSession<'_, 'gc, E> {
    /// Returns the runtime's instance and its host state, apart.
    pub(crate) fn parts(&mut self) -> (&mut E::Instance, &Rc<RefCell<HostState>>) {
        (&mut *self.instance, self.state)
    }

    /// Returns the support module, which runs of compiled code enter through, once a program is loaded.
    pub(crate) fn support(&self) -> Option<Rc<E::Code>> {
        self.links.support()
    }

    fn calls(&mut self) -> Calls<'_> {
        let error_word = self.state.borrow().last_error_word;
        Calls { access: &mut *self.instance, error_word }
    }

    /// Returns a context for host-call-style work outside a call, such as making the values that a host passes in.
    ///
    /// The values that it makes or reads stay on the current stack until the step ends, since they may be used anywhere in it.
    pub fn with_cx<R>(&mut self, body: impl FnOnce(&mut WasmCx<'_, 'gc>) -> R) -> R {
        let mut state = self.state.borrow_mut();
        body(&mut WasmCx::outside(&mut *self.instance, &mut state))
    }

    /// Returns the engine's instance of the runtime, to run code in the step.
    pub fn instance(&mut self) -> &mut E::Instance {
        self.instance
    }
}

impl<E: HostEngine> Drop for WasmSession<'_, '_, E> {
    fn drop(&mut self) {
        // A runtime that a trap broke gets no more calls.
        if self.state.borrow_mut().usable(&*self.instance).is_err() {
            return;
        }
        // The values that the step held leave the current stack with it.
        let mut state = self.state.borrow_mut();
        let mut calls = Calls { access: &mut *self.instance, error_word: state.last_error_word };
        let _cleared = calls.clear_held(&mut state);
        let _ended = calls.status(Export::EndStep, &[]);
    }
}

/// Values, handles and coroutines go through the runtime's exports. A run starts in a coroutine: [`Wasm::make_coroutine`]
/// makes it, [`Wasm::resume`] starts it, and [`Wasm::run`] goes on with it after a pause. The runtime's side of a
/// switch is `gc_coroutine_resume` and `gc_coroutine_suspend`: frames stay on the coroutine's segment as continuation
/// records, and a switch returns into the other coroutine's top record.
impl<E: HostEngine> Wasm<E> {
    /// Returns a handle that keeps `value` across steps.
    pub fn handle<'gc>(session: &mut WasmSession<'_, 'gc, E>, value: WasmValue<'gc>) -> Result<WasmHandle, Fault> {
        let mut state = session.state.borrow_mut();
        Calls { access: &mut *session.instance, error_word: state.last_error_word }.root(&mut state, value)
    }

    /// Returns the value that `handle` keeps.
    pub fn value<'gc>(session: &mut WasmSession<'_, 'gc, E>, handle: &WasmHandle) -> Result<WasmValue<'gc>, Fault> {
        let mut state = session.state.borrow_mut();
        let mut calls = Calls { access: &mut *session.instance, error_word: state.last_error_word };
        let value = calls.root_value(&mut state, handle)?;
        // The handle may be dropped while the value is in use.
        calls.keep(&mut state, value.bits())?;
        Ok(value)
    }

    /// Makes a coroutine that calls `body` when it is first resumed.
    pub fn make_coroutine<'gc>(session: &mut WasmSession<'_, 'gc, E>, body: WasmValue<'gc>) -> Result<WasmValue<'gc>, Fault> {
        // A segment of 0 slots is the runtime's default.
        let bits = session.calls().value(Export::MakeCoroutine, &[body.bits(), 0])?;
        let mut state = session.state.borrow_mut();
        Calls { access: &mut *session.instance, error_word: state.last_error_word }.keep(&mut state, bits)?;
        Ok(WasmValue::new(bits))
    }

    /// Resumes `coroutine` with `values`: the values of its yield, or of the host call that it waits in.
    pub fn resume<'gc>(session: &mut WasmSession<'_, 'gc, E>, coroutine: WasmValue<'gc>, values: &[WasmValue<'gc>]) -> Result<Ran<'gc>, Fault> {
        crate::program::resume_coroutine(session, coroutine, values)
    }

    /// Raises `raised` in `coroutine`, at its yield or at the host call that it waits in.
    pub fn raise_in<'gc>(session: &mut WasmSession<'_, 'gc, E>, coroutine: WasmValue<'gc>, raised: WasmValue<'gc>) -> Result<Ran<'gc>, Fault> {
        crate::program::raise_in_coroutine(session, coroutine, raised)
    }

    /// Goes on with a run that paused.
    pub fn run<'gc>(session: &mut WasmSession<'_, 'gc, E>) -> Result<Ran<'gc>, Fault> {
        crate::program::resume_run(session)
    }

    /// Closes `coroutine`: runs the `after` thunks of its `dynamic-wind`s and ends it.
    pub fn close<'gc>(session: &mut WasmSession<'_, 'gc, E>, coroutine: WasmValue<'gc>) -> Result<Ran<'gc>, Fault> {
        crate::program::close_coroutine(session, coroutine)
    }

    /// Ends `coroutine` at once. Its `after` thunks run on `fuel` and cannot wait.
    pub fn kill<'gc>(session: &mut WasmSession<'_, 'gc, E>, coroutine: WasmValue<'gc>, fuel: u64) -> Result<Ran<'gc>, Fault> {
        Self::set_fuel(session, fuel);
        crate::program::close_coroutine(session, coroutine)
    }

    /// Returns the fuel left for runs. The runtime counts work, and a unit of fuel is [`WORK_PER_FUEL`] units of work.
    pub fn fuel(session: &WasmSession<'_, '_, E>) -> u64 {
        let Some(address) = session.state.borrow().work_address else { return 0 };
        let mut bytes = [0; 8];
        if session.instance.read(address, &mut bytes).is_err() {
            return 0;
        }
        u64::from_le_bytes(bytes) / WORK_PER_FUEL
    }

    /// Sets the fuel left for runs.
    pub fn set_fuel(session: &mut WasmSession<'_, '_, E>, fuel: u64) {
        let _set = session.calls().status(Export::SetWork, &[fuel.saturating_mul(WORK_PER_FUEL)]);
    }
}

/// How a run that the host started or went on with ended.
pub enum Ran<'gc> {
    /// The coroutine returned this value. If it returned several values, this is the first. If it returned none, this is void.
    Done(WasmValue<'gc>),
    /// The coroutine raised this value, and no guard caught it.
    Raised(WasmValue<'gc>),
    /// The coroutine yielded these values. `host` is `true` if a host call yielded and waits for the host, and `false`
    /// if the coroutine yielded with `co/yield`.
    Yielded { values: Vec<WasmValue<'gc>>, host: bool },
    /// A collection step is due. [`Wasm::run`] goes on.
    Paused,
}
