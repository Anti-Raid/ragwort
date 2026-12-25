//! A running instance of the runtime ([`Runtime`]), and the steps that a host works in ([`Step`]).

use std::rc::Rc;

use ragwort_wasm_engine::layout::STAMP;
use ragwort_wasm_engine::{Access, Engine, EngineError};

use crate::host::base::{Addresses, BaseHost, Export, Slot};
use crate::host::code::Code;
use crate::host::{Fault, Host, HostFunctions};

/// The number of root slots that a runtime starts with. The table grows when they are all taken.
const ROOTS: u32 = 64;

/// An instance of the runtime on the engine `E`.
///
/// ```
/// use ragwort::host::{Fault, Loaded, PrintMode, Resumed, Runtime};
/// use ragwort_wasm_engine::Engine;
///
/// /// Runs `source`, and returns the list of values of its last form as text, or the report of its error.
/// fn run<E: Engine>(runtime: &mut Runtime<E>, source: &str) -> Result<String, Fault> {
///     let mut step = runtime.step()?;
///     let mut host = step.host()?;
///     host.set_fuel(1_000_000)?;
///     let libraries = host.push_table()?;
///     let chunk = match host.load("main", &[("main", source)], libraries, &[])? {
///         Loaded::Compiled(chunk) => chunk,
///         Loaded::Failed(error) => {
///             let error = host.push_root(&error)?;
///             return Ok(host.load_problem(error)?.to_string());
///         }
///     };
///     let main = host.main_coroutine()?;
///     match host.run_in_coroutine(&main, chunk.procedure, &[])? {
///         Resumed::Returned(values) => {
///             let values = host.push_root(&values)?;
///             host.print(values, PrintMode::Write)
///         }
///         Resumed::Raised(raised) => host.render_raised(&raised),
///         // Only code on another coroutine than the main one can yield.
///         Resumed::Yielded(_) | Resumed::HostYielded(_) => Err(Fault::Malformed),
///     }
/// }
/// ```
pub struct Runtime<E: Engine> {
    instance: E::Instance,
    addresses: Addresses,
    code: Rc<Code<E>>,
}

impl<E: Engine> Runtime<E> {
    /// Instantiates `module`, the compiled runtime (`ragwort_wasm_gc.wasm`), and starts an arena of `heap` bytes in it. One
    /// compiled module can start any number of runtimes.
    ///
    /// Scripts can call `functions` with `rg/host`. See [`HostCall`](crate::host::HostCall).
    ///
    /// Fails with [`EngineError::Stamp`] if the runtime has another memory layout than the one this crate was built for, and with
    /// [`EngineError::HostName`] if two functions have the same name.
    pub fn start(engine: &E, module: &E::Module, heap: u32, functions: &HostFunctions) -> Result<Self, EngineError> {
        let code = Rc::new(Code::new(functions.clone()));
        let imports: Rc<Code<E>> = Rc::clone(&code);
        let mut instance = engine.instantiate(module, imports)?;
        let mut results = [0];
        instance.call(Export::LayoutStamp, &[], &mut results)?;
        if results[0] != STAMP {
            return Err(EngineError::Stamp { runtime: results[0], host: STAMP });
        }
        instance.call(Export::Init, &[u64::from(heap), u64::from(ROOTS)], &mut results)?;
        let status = results[0] as i32;
        if status != 0 {
            return Err(EngineError::Start(status));
        }
        let addresses = Addresses::read(&mut instance).map_err(|_| EngineError::Start(-1))?;
        code.start(&mut E::cx(&mut instance), addresses).map_err(|_| EngineError::Start(-1))?;
        let mut runtime = Self { instance, addresses, code };
        let code = Rc::clone(&runtime.code);
        let mut step = runtime.step().map_err(|_| EngineError::Start(-1))?;
        code.functions().declare(&mut step.host().map_err(|_| EngineError::Start(-1))?)?;
        drop(step);
        code.functions().link::<E>(&mut runtime.instance)?;
        Ok(runtime)
    }

    /// Starts a step, which lasts until the returned [`Step`] is dropped. Objects never move inside a step.
    pub fn step(&mut self) -> Result<Step<'_, E>, Fault> {
        let mut host = BaseHost::new(&mut self.instance, &self.addresses);
        self.code.state().externals().clear(&mut host)?;
        host.call_status(Export::BeginStep, &[])?;
        let bottom = host.stack_top()?;
        Ok(Step { runtime: self, bottom })
    }

    /// Runs a full collection. The values of dropped [`Root`](crate::host::Root)s are freed too. Drops the values
    /// whose externals were collected.
    pub fn collect(&mut self) -> Result<(), Fault> {
        let mut host = Host::new(BaseHost::new(&mut self.instance, &self.addresses), self.code.state())?;
        host.base_mut().call_status(Export::Collect, &[])?;
        host.clear_externals()
    }

    /// Returns how many values the host keeps for externals of the runtime.
    pub fn externals(&self) -> usize {
        self.code.state().externals().live()
    }

    /// Returns how many modules are linked that loads made.
    pub fn modules(&self) -> usize {
        self.code.modules()
    }
}

/// A step of a [`Runtime`]. Dropping it ends the step, and pops what the host pushed in it.
pub struct Step<'r, E: Engine> {
    runtime: &'r mut Runtime<E>,
    /// The height of the stack when the step began.
    bottom: Slot,
}

impl<E: Engine> Step<'_, E> {
    /// Returns the host's operations on the runtime. What one `Host` pushed is still there for the next one.
    pub fn host(&mut self) -> Result<Host<'_>, Fault> {
        let Runtime { instance, addresses, code } = &mut *self.runtime;
        Host::new(BaseHost::new(instance, addresses), code.state())
    }

    /// Returns the engine's instance, for exports that [`BaseHost`] does not cover.
    pub fn instance(&mut self) -> &mut E::Instance {
        &mut self.runtime.instance
    }

    fn base(&mut self) -> BaseHost<'_> {
        BaseHost::new(&mut self.runtime.instance, &self.runtime.addresses)
    }
}

impl<E: Engine> Drop for Step<'_, E> {
    fn drop(&mut self) {
        let bottom = self.bottom;
        let mut host = self.base();
        // Both fail only once a trap has broken the runtime. The next step then fails too.
        let _popped = host.pop_to(bottom);
        let _ended = host.call_status(Export::EndStep, &[]);
    }
}
