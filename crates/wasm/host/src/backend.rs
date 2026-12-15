//! [`Wasm`], the wasm back end as a [`Backend`], and [`WasmRuntime`], an instance of the runtime that hosts drive.

use std::cell::RefCell;
use std::marker::PhantomData;
use std::rc::Rc;

use ragwort_common_front::{Backend, BackendCompile, CompileError, Compiled, Lowered, Ran, ir, module};
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_core::layout::{Descriptor, Key};
use ragwort_common_core::objects::Module;
use ragwort_common_core::runner::Outcome;
use ragwort_common_core::{Fault, Runner};

use crate::cx::{Calls, Invariant, WasmCx, WasmValue};
use crate::direct::Layouts;
use crate::dispatch::HostDispatch;
use crate::engine::{Access, Engine, EngineError, Export};
use crate::state::{HostState, WasmHandle};

/// The root slots that a runtime starts with. Each handle holds one, and the table grows when they are all held.
const INITIAL_ROOTS: u32 = 64;

/// The layout keys of the value encoding and kind numbers. The host decodes immediates with this build's encoding, so the
/// runtime must have the same values. See `ABI.md`, section 4.6.
const ENCODING: [Key; 15] = [
    Key::TagMask,
    Key::ObjectTag,
    Key::TypeShift,
    Key::TypeMask,
    Key::IndexShift,
    Key::FixnumMask,
    Key::FlonumMask,
    Key::InlineStringTag,
    Key::CursorTag,
    Key::ConstantTag,
    Key::ConstantShift,
    Key::CharBit,
    Key::False,
    Key::FalseIds,
    Key::KindNames,
];

/// The wasm back end on the engine `E`. It is a type, not a value of use: its methods are the [`Backend`] functions.
pub struct Wasm<E> {
    engine: PhantomData<fn() -> E>,
}

impl<E> Wasm<E> {
    pub const fn new() -> Self {
        Self { engine: PhantomData }
    }
}

impl<E> Default for Wasm<E> {
    fn default() -> Self {
        Self::new()
    }
}

/// An instance of the runtime on the engine `E`, with its host calls.
pub struct WasmRuntime<E: Engine> {
    instance: E::Instance,
    state: Rc<RefCell<HostState>>,
}

impl<E: Engine> WasmRuntime<E> {
    /// Loads the runtime module `runtime` (`ragwort_wasm_gc.wasm`) and starts an arena of `heap` bytes in it. Host calls run
    /// from `hosts`.
    ///
    /// Fails with [`EngineError::Encoding`] if the runtime encodes values differently from this build.
    pub fn new(engine: &E, runtime: &[u8], heap: u32, hosts: HostDispatch) -> Result<Self, EngineError> {
        let module = engine.load(runtime)?;
        let state = Rc::new(RefCell::new(HostState::new()));
        let mut instance = engine.instantiate(&module, hosts, Rc::clone(&state))?;
        let descriptor = check_encoding(&mut instance)?;
        let mut results = [0];
        instance.call(Export::Init, &[u64::from(heap), u64::from(INITIAL_ROOTS)], &mut results)?;
        if results[0] as i64 != 0 {
            return Err(EngineError::Start(results[0] as i64 as i32));
        }
        let mut runtime = Self { instance, state };
        {
            let mut state = runtime.state.borrow_mut();
            let mut calls = Calls { access: &mut runtime.instance };
            calls.work_address(&mut state).map_err(|_| EngineError::Start(-1))?;
            calls.stack_window(&mut state).map_err(|_| EngineError::Start(-1))?;
            let heap_base = calls.raw(Export::HeapBase, &[]).map_err(|_| EngineError::Start(-1))? as u32;
            state.layouts = Layouts::of(&descriptor, heap_base);
        }
        Ok(runtime)
    }

    /// Runs `body` in a step, in which values do not move, and ends the step after it. See `ABI.md`, section 4.1.
    ///
    /// Each step has its own `'gc`, so its values cannot leave `body` or reach another runtime's step. A handle keeps a value
    /// across steps.
    ///
    /// ```compile_fail
    /// use ragwort_common_core::Fault;
    /// use ragwort_common_core::host::HostCx;
    /// use ragwort_wasm_host::{Engine, WasmRuntime};
    ///
    /// fn escaped<E: Engine>(runtime: &mut WasmRuntime<E>) -> Result<(), Fault> {
    ///     // A collection after the step may move or free the string.
    ///     let text = runtime.step(|session| session.with_cx(|cx| HostCx::string(cx, "made in the step")))??;
    ///     Ok(())
    /// }
    /// ```
    ///
    /// A value of one runtime is no value of another:
    ///
    /// ```compile_fail
    /// use ragwort_common_core::Fault;
    /// use ragwort_common_core::host::HostCx;
    /// use ragwort_wasm_host::{Engine, WasmRuntime};
    ///
    /// fn mixed<E: Engine>(first: &mut WasmRuntime<E>, second: &mut WasmRuntime<E>) -> Result<(), Fault> {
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

    /// Starts a step. Only [`WasmRuntime::step`] calls it, so each step's `'gc` is a fresh one.
    fn begin_step(&mut self) -> Result<WasmSession<'_, '_, E>, Fault> {
        Calls { access: &mut self.instance }.status(Export::BeginStep, &[])?;
        Ok(WasmSession { instance: &mut self.instance, state: &self.state, step: PhantomData })
    }

    /// Runs a full collection, between steps, and drops the data of the external references that it freed. The root slots of
    /// dropped handles are cleared first, so their values can go.
    pub fn collect(&mut self) -> Result<(), Fault> {
        let mut calls = Calls { access: &mut self.instance };
        let mut state = self.state.borrow_mut();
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

/// Checks that the runtime's descriptor has this build's value encoding, and returns the descriptor.
fn check_encoding(instance: &mut dyn Access) -> Result<Descriptor, EngineError> {
    let mut calls = Calls { access: instance };
    let address = calls.raw(Export::LayoutDescriptor, &[]).map_err(|_| EngineError::Encoding)? as u32;
    let len = calls.raw(Export::LayoutDescriptorLen, &[]).map_err(|_| EngineError::Encoding)? as u32;
    let mut bytes = vec![0; len as usize];
    instance.read(address, &mut bytes)?;
    let runtime = Descriptor::parse(&bytes).ok_or(EngineError::Encoding)?;
    // Only the keys of the encoding are compared, so no object kinds are needed.
    let own = Descriptor::with_kinds(&[]);
    for key in ENCODING {
        if runtime.get(key) != own.get(key) {
            return Err(EngineError::Encoding);
        }
    }
    Ok(runtime)
}

/// A step of a [`WasmRuntime`]: what the host holds while it drives the runtime. Dropping it ends the step.
///
/// `'gc` is the step's, as for [`Backend::Session`]. Values of the runtime carry it, so none outlives the step.
pub struct WasmSession<'s, 'gc, E: Engine> {
    instance: &'s mut E::Instance,
    state: &'s Rc<RefCell<HostState>>,
    step: PhantomData<(&'s &'gc (), Invariant<'gc>)>,
}

impl<'gc, E: Engine> WasmSession<'_, 'gc, E> {
    fn calls(&mut self) -> Calls<'_> {
        Calls { access: &mut *self.instance }
    }

    /// Returns a context for host-call-style work outside a call, such as making the values that a host passes in.
    pub fn with_cx<R>(&mut self, body: impl FnOnce(&mut WasmCx<'_, 'gc>) -> R) -> R {
        let mut state = self.state.borrow_mut();
        body(&mut WasmCx::new(&mut *self.instance, &mut state, 0, 0))
    }

    /// Returns the engine's instance of the runtime, to run code in the step.
    pub fn instance(&mut self) -> &mut E::Instance {
        self.instance
    }
}

impl<E: Engine> Drop for WasmSession<'_, '_, E> {
    fn drop(&mut self) {
        let _ended = self.calls().status(Export::EndStep, &[]);
    }
}

/// Fails with [`CompileError::NoCompiler`] until the wasm compiler exists.
impl<E: Engine> BackendCompile for Wasm<E> {
    fn compile<'id, 'gc>(
        &self,
        _mc: &Mutation<'gc>,
        _module: Option<Gc<'gc, Module>>,
        _form: Lowered<'id, 'gc>,
        _names: &mut ir::Origins<'gc>,
        _unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError> {
        Err(CompileError::NoCompiler)
    }

    fn runner(&self, _segment: usize, fuel: u64) -> Box<dyn Runner> {
        Box::new(NoRunner { fuel })
    }

    /// This back end runs no code at compile time, so nothing is a transformer.
    fn is_transformer<'gc>(&self, _mc: &Mutation<'gc>, _value: Value<'gc>) -> bool {
        false
    }

    /// This back end compiles no procedures, so none has a pool.
    fn template_pool<'gc>(&self, _mc: &Mutation<'gc>, _procedure: Value<'gc>) -> Option<Value<'gc>> {
        None
    }

    /// The runtime's objects live in its own memory, so the host's images hold only the shared types.
    fn image_types(&self) -> ragwort_common_front::image::Types {
        ragwort_common_front::image::Types::default()
    }
}

/// The compile-time runner of a back end that cannot compile: there is no code to run. Every run fails with
/// [`Fault::NotPending`].
struct NoRunner {
    fuel: u64,
}

impl Runner for NoRunner {
    fn start<'gc>(&mut self, _mc: &Mutation<'gc>, _procedure: Value<'gc>, _args: &[Value<'gc>]) -> Result<(), Fault> {
        Err(Fault::NotPending)
    }

    fn run<'gc>(&mut self, _mc: &Mutation<'gc>) -> Result<Outcome<'gc>, Fault> {
        Err(Fault::NotPending)
    }

    fn fuel(&self) -> u64 {
        self.fuel
    }

    fn set_fuel(&mut self, fuel: u64) {
        self.fuel = fuel;
    }
}

/// Values, handles and coroutines go through the runtime's exports. Running a coroutine needs compiled code: until the wasm
/// compiler exists, [`Backend::resume`], [`Backend::raise_in`], [`Backend::run`], [`Backend::close`] and [`Backend::kill`] fail
/// with [`Fault::NotPending`]. The runtime's side of a switch is `gc_coroutine_resume` and `gc_coroutine_suspend`: frames unwind
/// when a coroutine switches, and only the top frame is entered again.
impl<E: Engine> Backend for Wasm<E> {
    type Value<'gc> = WasmValue<'gc>;
    type Handle = WasmHandle;
    type Session<'s, 'gc>
        = WasmSession<'s, 'gc, E>
    where
        'gc: 's;
    type Cx<'s, 'gc>
        = WasmCx<'s, 'gc>
    where
        'gc: 's;

    fn handle<'gc>(session: &mut Self::Session<'_, 'gc>, value: Self::Value<'gc>) -> Result<WasmHandle, Fault> {
        let mut state = session.state.borrow_mut();
        Calls { access: &mut *session.instance }.root(&mut state, value)
    }

    fn value<'gc>(session: &mut Self::Session<'_, 'gc>, handle: &WasmHandle) -> Result<Self::Value<'gc>, Fault> {
        let mut state = session.state.borrow_mut();
        Calls { access: &mut *session.instance }.root_value(&mut state, handle)
    }

    fn make_coroutine<'gc>(session: &mut Self::Session<'_, 'gc>, body: Self::Value<'gc>) -> Result<Self::Value<'gc>, Fault> {
        // A segment of 0 slots is the runtime's default.
        Ok(WasmValue::new(session.calls().value(Export::MakeCoroutine, &[body.bits(), 0])?))
    }

    fn resume<'gc>(_session: &mut Self::Session<'_, 'gc>, _coroutine: Self::Value<'gc>, _values: &[Self::Value<'gc>]) -> Result<Ran<'gc, Self>, Fault> {
        Err(Fault::NotPending)
    }

    fn raise_in<'gc>(_session: &mut Self::Session<'_, 'gc>, _coroutine: Self::Value<'gc>, _raised: Self::Value<'gc>) -> Result<Ran<'gc, Self>, Fault> {
        Err(Fault::NotPending)
    }

    fn run<'gc>(_session: &mut Self::Session<'_, 'gc>) -> Result<Ran<'gc, Self>, Fault> {
        Err(Fault::NotPending)
    }

    fn close<'gc>(_session: &mut Self::Session<'_, 'gc>, _coroutine: Self::Value<'gc>) -> Result<Ran<'gc, Self>, Fault> {
        Err(Fault::NotPending)
    }

    fn kill<'gc>(_session: &mut Self::Session<'_, 'gc>, _coroutine: Self::Value<'gc>, _fuel: u64) -> Result<Ran<'gc, Self>, Fault> {
        Err(Fault::NotPending)
    }

    /// The runtime counts work, and a unit of fuel is [`PER_FUEL`] units of work.
    fn fuel(session: &Self::Session<'_, '_>) -> u64 {
        let Some(address) = session.state.borrow().work_address else { return 0 };
        let mut bytes = [0; 8];
        if session.instance.read(address, &mut bytes).is_err() {
            return 0;
        }
        u64::from_le_bytes(bytes) / PER_FUEL
    }

    fn set_fuel(session: &mut Self::Session<'_, '_>, fuel: u64) {
        let _set = session.calls().status(Export::SetWork, &[fuel.saturating_mul(PER_FUEL)]);
    }
}
