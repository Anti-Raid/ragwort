//! A running instance of the runtime ([`Runtime`]).

use std::hash::{BuildHasher, RandomState};
use std::rc::Rc;

use ragwort_wasm_engine::layout::STAMP;
use ragwort_wasm_engine::{Access, Engine, EngineError};

use crate::host::base::{Addresses, BaseHost, Export, Slot};
use crate::host::code::Code;
use crate::host::{DeadCode, Fault, Host, HostFunctions};

/// The number of root slots that a runtime starts with. The table grows when they are all taken.
const ROOTS: u32 = 64;

/// An instance of the runtime on the engine `E`.
///
/// ```
/// use ragwort::host::{Fault, Loaded, PrintMode, RunResult, Runtime};
/// use ragwort_wasm_engine::Engine;
///
/// /// Runs `source`, and returns the first value of its last form as text, or the report of its error.
/// fn run<E: Engine>(runtime: &mut Runtime<E>, source: &str) -> Result<String, Fault> {
///     let mut host = runtime.host()?;
///     host.set_fuel(1_000_000)?;
///     let libraries = host.push_table()?;
///     if let Loaded::Failed(error) = host.load("main", &[("main", source)], libraries, &[])? {
///         let error = host.push_root(&error)?;
///         return Ok(host.load_problem(error)?.to_string());
///     }
///     // The load left the procedure that runs the forms on top of the stack.
///     let main = host.main_coroutine()?;
///     match host.run_in_coroutine(&main, 0)? {
///         RunResult::Returned(values) if values.is_empty() => Ok(String::new()),
///         RunResult::Returned(values) => host.print(values.at(0)?, PrintMode::Write),
///         RunResult::Raised(raised) => host.render_raised(&raised),
///         // Only code on another coroutine than the main one can yield.
///         RunResult::Yielded(_) | RunResult::HostYielded(_) => Err(Fault::Malformed),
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
        // The keys of a `RandomState` are random, and so is what it hashes to.
        let seed = RandomState::new().hash_one(0u8);
        instance.call(Export::Init, &[u64::from(heap), u64::from(ROOTS), seed], &mut results)?;
        let status = results[0] as i32;
        if status != 0 {
            return Err(EngineError::Start(status));
        }
        let addresses = Addresses::read(&mut instance).map_err(|_| EngineError::Start(-1))?;
        code.start(addresses);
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
        self.code.state().linked().count()
    }

    /// Frees the compiled code of scripts that nothing can run any more, and returns what it freed. [`Host::dead_code`] tells how much there is.
    ///
    /// Call this now and then if scripts are loaded again and again: once too many modules were linked, loads fail with [`Fault::TooManyModules`].
    ///
    /// An engine such as wasmtime frees no code of an instance before the instance itself. So this collects, copies the runtime's memory to a new
    /// instance, and links the code that is still in use again. Everything else stays valid: [`Root`](crate::host::Root)s, externals,
    /// paused coroutines. If nothing is dead, it only collects. The engine itself may keep some of the code for the next load of the same
    /// source.
    ///
    /// Memory for both instances is needed until the old one is dropped. If there is not enough, or the call fails for another reason, the
    /// runtime goes on as it was. The new instance has the fuel that the old one had left, and the same epoch deadline, whose ticks count from now on.
    ///
    /// No code can be running, which the borrow checks: a [`HostCall`](crate::host::HostCall) never gives out a `Runtime`.
    ///
    /// ```
    /// use ragwort::host::{Fault, Runtime};
    /// use ragwort_wasm_engine::Engine;
    ///
    /// /// Call this between two events, for example after a script was loaded again.
    /// fn tidy<E: Engine>(runtime: &mut Runtime<E>) -> Result<(), Fault> {
    ///     if runtime.host()?.dead_code()?.bytes > 8 << 20 {
    ///         runtime.compact()?;
    ///     }
    ///     Ok(())
    /// }
    /// ```
    pub fn compact(&mut self) -> Result<DeadCode, Fault> {
        self.collect()?;
        let code = Rc::clone(&self.code);
        let linker = code.linker();
        let mut host = BaseHost::new(&mut self.instance, &self.addresses);
        linker.free_dead(&host, code.state())?;
        if code.state().linked().dead(&host, code.state().roots())?.modules == 0 {
            return Ok(DeadCode::default());
        }
        let unused = host.unused_memory()?;
        let mut copy = linker.copy(&self.instance, &unused).map_err(|_| Fault::OutOfMemory)?;
        code.functions().link::<E>(&mut copy).map_err(|_| Fault::OutOfMemory)?;
        linker.relink(&mut E::cx(&mut copy), self.addresses, code.state())?;
        self.instance = copy;
        Ok(code.state().linked().take_dead())
    }
}
