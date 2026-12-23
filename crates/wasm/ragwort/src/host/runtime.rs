//! A running instance of the runtime ([`Runtime`]), and the steps that a host works in ([`Step`]).

use std::rc::Rc;

use ragwort_wasm_engine::layout::STAMP;
use ragwort_wasm_engine::{Access, Engine, EngineError};

use crate::host::base::{Addresses, BaseHost, Export, RootSlot, Slot};
use crate::host::code::Code;
use crate::host::{Fault, Functions, Host, HostFunction, Roots};

/// The number of root slots that a runtime starts with. The table grows when they are all taken.
const ROOTS: u32 = 64;

/// An instance of the runtime on the engine `E`.
///
/// ```
/// use ragwort::host::{Fault, Loaded, PrintMode, Runtime};
/// use ragwort_wasm_engine::Engine;
///
/// /// Runs `source` and returns the text of its last value.
/// fn run<E: Engine>(runtime: &mut Runtime<E>, source: &str) -> Result<String, Fault> {
///     let mut step = runtime.step()?;
///     let mut host = step.host()?;
///     host.set_fuel(1_000_000)?;
///     let libraries = host.push_table()?;
///     let main = host.main_coroutine()?;
///     match host.load("main", &[("main", source)], libraries, &[], &main)? {
///         Loaded::Ran { last, .. } => {
///             let last = host.push_root(&last)?;
///             host.print(last, PrintMode::Write)
///         }
///         // Only code on another coroutine than the main one can yield.
///         Loaded::Yielded { .. } | Loaded::HostYielded { .. } => Err(Fault::Malformed),
///         Loaded::Raised(raised) => {
///             let raised = host.push_root(&raised)?;
///             host.render_error(raised)
///         }
///         Loaded::Failed(error) => {
///             let error = host.push_root(&error)?;
///             Ok(host.load_problem(error)?.to_string())
///         }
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
    /// Scripts can call the functions of every table in `functions` with `rg/host`. See [`HostFunction`].
    ///
    /// Fails with [`EngineError::Stamp`] if the runtime has another memory layout than the one this crate was built for, and with
    /// [`EngineError::HostName`] if two functions have the same name.
    pub fn start(engine: &E, module: &E::Module, heap: u32, functions: &[&'static [HostFunction]]) -> Result<Self, EngineError> {
        let code = Rc::new(Code::new(Roots::new(RootSlot::new(0)), Functions::new(functions)));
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
        Ok(runtime)
    }

    /// Starts a step, which lasts until the returned [`Step`] is dropped. Objects never move inside a step.
    pub fn step(&mut self) -> Result<Step<'_, E>, Fault> {
        let mut host = BaseHost::new(&mut self.instance, self.addresses);
        self.code.externals().clear(&mut host)?;
        host.call_status(Export::BeginStep, &[])?;
        let bottom = host.stack_top()?;
        Ok(Step { runtime: self, bottom })
    }

    /// Runs a full collection. The values of dropped [`Root`](crate::host::Root)s are freed too. Drops the host's tables, vectors and
    /// texts that were collected.
    pub fn collect(&mut self) -> Result<(), Fault> {
        let mut host = Host::new(BaseHost::new(&mut self.instance, self.addresses), self.code.roots(), self.code.externals())?;
        host.base_mut().call_status(Export::Collect, &[])?;
        host.clear_externals()
    }

    /// Returns how many tables, vectors, texts and values of externals the host keeps for the runtime.
    pub fn externals(&self) -> usize {
        self.code.externals().live() + self.code.externals().held().live()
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
        Host::new(BaseHost::new(instance, *addresses), code.roots(), code.externals())
    }

    /// Returns the engine's instance, for exports that [`BaseHost`] does not cover.
    pub fn instance(&mut self) -> &mut E::Instance {
        &mut self.runtime.instance
    }

    fn base(&mut self) -> BaseHost<'_> {
        BaseHost::new(&mut self.runtime.instance, self.runtime.addresses)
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
