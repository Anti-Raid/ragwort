//! A running instance of the runtime ([`Runtime`]).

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
///     let mut host = runtime.host()?;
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
        code.functions().declare(&mut runtime.host().map_err(|_| EngineError::Start(-1))?)?;
        code.functions().link::<E>(&mut runtime.instance)?;
        Ok(runtime)
    }

    /// Returns the host's operations on the runtime.
    ///
    /// Pops what an earlier `Host` left on the stack, and lets go of dropped [`Root`](crate::host::Root)s and of the values whose
    /// externals were collected. So a [`Slot`] of an earlier `Host` is no longer good: keep a value in a `Root` instead.
    ///
    /// The collector does the work that is due, usually none. Fails with [`Fault::OutOfMemory`] if live data nearly fills the arena
    /// also after a full collection: drop some `Root`s and try again. Fails with [`Fault::Malformed`] once a trap has broken the
    /// runtime.
    ///
    /// ```
    /// use ragwort::host::{Fault, Root, Runtime};
    /// use ragwort_wasm_engine::Engine;
    ///
    /// fn greeting<E: Engine>(runtime: &mut Runtime<E>) -> Result<Root, Fault> {
    ///     let mut host = runtime.host()?;
    ///     let text = host.push_string("good morning")?;
    ///     host.root_slot(text)
    /// }
    /// ```
    pub fn host(&mut self) -> Result<Host<'_>, Fault> {
        let mut base = BaseHost::new(&mut self.instance, &self.addresses);
        // No program is running, so everything on the stack is the host's.
        base.pop_to(Slot::new(0))?;
        let mut host = Host::new(base, self.code.state())?;
        host.base_mut().call_status(Export::MaybeCollect, &[])?;
        host.clear_externals()?;
        Ok(host)
    }

    /// Returns the engine's instance, for exports that [`BaseHost`] does not cover.
    pub fn instance(&mut self) -> &mut E::Instance {
        &mut self.instance
    }

    /// Runs a full collection. What a `Host` left on the stack and the values of dropped [`Root`](crate::host::Root)s are freed too.
    /// Drops the values whose externals were collected.
    ///
    /// A host need not call this: the runtime collects by itself.
    pub fn collect(&mut self) -> Result<(), Fault> {
        let mut host = self.host()?;
        host.base_mut().call_status(Export::Collect, &[])?;
        host.clear_externals()
    }

    /// Returns how many values the host keeps for externals of the runtime.
    pub fn externals(&self) -> usize {
        self.code.state().externals().live()
    }

    /// Returns how many modules are linked that loads made. A module that nothing can run any more is left out from the next load that links one.
    pub fn modules(&self) -> usize {
        self.code.modules()
    }
}
