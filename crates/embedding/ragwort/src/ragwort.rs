//! The runtime: an arena, its bundle of prebuilt modules and the machine that runs its code.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use ragwort_common_front::bundle::Bundle;
use ragwort_modules_core::bundle::{BundleError, PrebuiltModule, SchemeLoader};
use ragwort_printer_scheme::render;
use crate::static_types::Value;
use ragwort_common_types::gc::{Arena, Handle, Mutation};
use ragwort_bytecode_vm::report::{Report, VmCode};
use ragwort_common_front::Callable;
use ragwort_bytecode_vm::host::{HostDef, HostLib};
use ragwort_bytecode_vm::{MIN_SEGMENT, Machine, Outcome, PER_FUEL, SLICE};
use ragwort_common_core::{CancelToken, Fault};
use ragwort_wasm_host::WasmHostLib;

use crate::Error;
use crate::conversion::{ChargedComparison, Compared};

/// The arena root that holds the shelf of loaded prebuilt modules.
pub(crate) const SHELF: usize = 0;
const ROOTS: usize = 1;
/// The longest report of a raised value, in bytes.
const REPORT: usize = 1 << 16;
/// The most machines that stay ready between top-level calls. A deeper nested run leaves a machine that is dropped.
const KEPT_MACHINES: usize = 4;

/// The limits of a [`Ragwort`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most memory the arena may use, in bytes.
    pub heap: usize,
    /// The fuel of one top level. The run fails with [`Error::OutOfFuel`] when it is used up. A nested run draws on it, and
    /// starts only while more than 32,768 units are left.
    pub fuel: u64,
    /// The fuel for the `dynamic-wind` exits of a run that ran out of fuel. Nested runs share the one of their top level.
    pub cleanup_fuel: u64,
    /// The fuel of one compile of a module: reading, macro expansion and the compiler's passes. The compile fails with
    /// [`Error::Compile`] when it is used up. The compiler's own memory is checked against `heap` as it grows.
    pub compile_fuel: u64,
    /// The most runs that host functions may nest in a top-level run. A host function that runs code in its own runtime starts a
    /// nested run. A deeper run fails with [`Error::TooDeep`].
    ///
    /// Each nested run uses the host's stack: about 6 KB in an optimized build and about 150 KB in an unoptimized one, plus the
    /// frames of the host function. A stack that overflows ends the process, so the limit must fit the thread. See
    /// [`Limits::DEPTH`].
    pub depth: usize,
}

impl Limits {
    /// A value of [`Limits::depth`] that fits a stack of 2 MiB: 200 in an optimized build, 8 in an unoptimized one.
    pub const DEPTH: usize = if cfg!(debug_assertions) {
        8
    } else {
        200
    };
}

/// The host libraries of a runtime: what its machines run host calls from, and the declarations that its modules compile
/// against, in the same order. [`hosts!`](crate::hosts) makes one from the library types.
///
/// It holds the tables of both back ends: `libs` for the bytecode VM and `wasm` for the wasm runtime, made from the same library
/// types in the same order.
#[derive(Clone, Copy, Debug)]
pub struct Hosts {
    pub libs: &'static [HostLib],
    pub wasm: &'static [WasmHostLib],
    pub defs: &'static [&'static [HostDef]],
}

impl Hosts {
    /// No host calls.
    pub const NONE: Hosts = Hosts { libs: &[], wasm: &[], defs: &[] };

    /// Returns what the compiler resolves host call names with.
    pub(crate) fn callable(self) -> Callable {
        Callable::new(self.defs)
    }

    /// Checks that the declarations are those of the libraries, and that no host call hides a standard primitive or another call.
    pub(crate) fn check(self) -> Result<(), Error> {
        let mut same = self.libs.len() == self.defs.len() && self.wasm.len() == self.defs.len();
        for (library, defs) in self.libs.iter().zip(self.defs) {
            if library.defs != *defs {
                same = false;
            }
        }
        for (library, defs) in self.wasm.iter().zip(self.defs) {
            if library.defs != *defs {
                same = false;
            }
        }
        if !same {
            return Err(Error::Hosts("the declarations are not those of the host libraries".to_string()));
        }
        if let Some(name) = self.callable().clash() {
            return Err(Error::Hosts(format!("host call `{name}` has the name of a standard primitive or another host call")));
        }
        Ok(())
    }
}

/// A runtime: one arena, the prebuilt modules its code can require, and the machine that runs the code.
///
/// It is a reference-counted handle. A clone refers to the same runtime.
#[derive(Clone)]
pub struct Ragwort {
    raw: Rc<RawRagwort>,
}

/// The state behind a [`Ragwort`]. A [`Module`](crate::Module) refers to it weakly.
///
/// A step borrows the arena shared, so steps nest, and only the collector's work between steps borrows it mutably. See
/// [`RawRagwort::step`]. A call takes a machine of its own, so a host function can run code while a run is in progress. See
/// [`RawRagwort::call`].
pub(crate) struct RawRagwort {
    pub(crate) bundle: Rc<Bundle>,
    pub(crate) hosts: Hosts,
    limits: Limits,
    arena: RefCell<Arena>,
    /// The machines that no call uses. Each has finished its run, so the next call restarts it.
    idle: RefCell<Vec<Machine>>,
    /// The number of calls in progress. A call that starts while it is not zero is a nested run.
    depth: Cell<usize>,
    /// What is left of the cleanup fuel of the top-level call in progress. Its nested runs share it, so the exits of all of them
    /// together get no more than one top level's.
    cleanup: Cell<u64>,
    /// Set when the arena ran out of memory, a stopped run was not cleaned up, or a call panicked. Every later call fails.
    poisoned: Cell<bool>,
    /// The token of the calls that start from now on. A call gives it to its machine.
    token: RefCell<CancelToken>,
}

/// One call of the API, which holds a machine until it returns. A panic during the call poisons the runtime: a host function
/// that panics can leave the machine in the middle of a run.
pub(crate) struct Call<'a> {
    raw: &'a RawRagwort,
    /// `None` once a fault left the machine in the middle of a run. Such a machine is never restarted.
    machine: Option<Machine>,
    /// The number of calls around this one. It is zero for a top-level call.
    depth: usize,
}

impl Drop for Call<'_> {
    fn drop(&mut self) {
        let raw = self.raw;
        raw.depth.set(self.depth);
        if std::thread::panicking() {
            raw.poisoned.set(true);
        }
        if let Some(machine) = self.machine.take()
            && let Ok(mut idle) = raw.idle.try_borrow_mut()
        {
            idle.push(machine);
            // The machines of a deep nest hold their stacks. They go once no run is left that could need them.
            if self.depth == 0 {
                idle.truncate(KEPT_MACHINES);
            }
        }
    }
}

impl Ragwort {
    /// Builds `modules` and the prebuilt modules they require into a bundle.
    /// 
    /// Bundles are compiled in a temporary arena with a heap limit of `heap`. Once compiled, bundles
    /// can be shared across instances
    pub fn build_bundle(modules: &[&'static PrebuiltModule], heap: usize) -> Result<Bundle, BundleError> {
        Bundle::build(&SchemeLoader, modules, heap, &ragwort_bytecode_compiler::Compiler::DEFAULT, Callable::NONE)
    }

    /// Like [`Ragwort::build_bundle`], for modules that call the host calls of `hosts` with `rg/intr`. Their top levels run with
    /// them. A runtime that loads the bundle must have host calls that start with those of `hosts`, in the same order.
    ///
    /// Fails with [`BundleError::Image`] of [`ImageError::Hosts`](crate::ImageError::Hosts) if [`Ragwort::with_hosts`] would
    /// refuse `hosts`.
    pub fn build_bundle_with_hosts(modules: &[&'static PrebuiltModule], heap: usize, hosts: Hosts) -> Result<Bundle, BundleError> {
        if hosts.check().is_err() {
            return Err(BundleError::Image(crate::ImageError::Hosts));
        }
        let compiler = ragwort_bytecode_compiler::Compiler::DEFAULT.with_hosts(hosts.libs);
        Bundle::build(&SchemeLoader, modules, heap, &compiler, hosts.callable())
    }

    /// Creates a runtime whose code can require the prebuilt modules of `bundle`. Its code calls no host calls.
    pub fn new(bundle: impl Into<Rc<Bundle>>, limits: Limits) -> Result<Self, Error> {
        Self::with_hosts(bundle, Hosts::NONE, limits)
    }

    /// Like [`Ragwort::new`], for code that calls the host calls of `hosts` with `rg/intr`. Every module of the runtime can call
    /// them. Prebuilt modules call those that the bundle was built with. See [`Ragwort::build_bundle_with_hosts`].
    ///
    /// Fails with [`Error::Hosts`] if a host call has the name of a standard primitive or of an earlier host call, or if the
    /// declarations of `hosts` are not those of its libraries. See [`hosts!`](crate::hosts). It also fails if the host calls of
    /// `hosts` do not start with those of the bundle.
    pub fn with_hosts(bundle: impl Into<Rc<Bundle>>, hosts: Hosts, limits: Limits) -> Result<Self, Error> {
        hosts.check()?;
        let bundle = bundle.into();
        if !hosts.callable().starts_with(&bundle.callable().names()) {
            return Err(Error::Hosts("the bundle's host calls are not the first host calls of the runtime".to_string()));
        }
        let mut arena = Arena::new(limits.heap, ROOTS);
        let started = arena.step(|mc| {
            let shelf = bundle.start(mc).map_err(|_| Fault::OutOfMemory)?;
            mc.set_root(SHELF, shelf.value(mc));
            Machine::empty(mc, MIN_SEGMENT)
        });
        let Ok(Ok(mut machine)) = started else { return Err(Error::OutOfMemory) };
        machine.set_hosts(hosts.libs);
        let (arena, idle) = (RefCell::new(arena), RefCell::new(vec![machine]));
        let token = RefCell::new(CancelToken::new());
        Ok(Self { raw: Rc::new(RawRagwort { bundle, hosts, limits, arena, idle, depth: Cell::new(0), cleanup: Cell::new(0), poisoned: Cell::new(false), token }) })
    }

    pub(crate) fn from_raw(raw: Rc<RawRagwort>) -> Self {
        Self { raw }
    }

    pub(crate) fn raw(&self) -> &Rc<RawRagwort> {
        &self.raw
    }

    /// Returns the bundle of prebuilt modules that the runtime's code can require.
    pub fn bundle(&self) -> &Rc<Bundle> {
        &self.raw.bundle
    }

    /// Returns the token that cancels the runtime's runs. A clone shares its flag, and any thread can set it.
    ///
    /// A run reads the flag each time it has spent 16,384 units of fuel. If the flag is set, the run ends with
    /// [`Error::Cancelled`], after its `dynamic-wind` exits ran with the cleanup fuel. A call that starts while the flag is set
    /// fails with the same error and runs nothing, until [`CancelToken::reset`]. A compile is not interrupted:
    /// [`Limits::compile_fuel`] bounds it.
    pub fn cancel_token(&self) -> CancelToken {
        self.raw.token.borrow().clone()
    }

    /// Replaces the runtime's cancel token, such as with a new one for each run or one that several runtimes share. A run that
    /// has started keeps the token that it started with.
    pub fn set_cancel_token(&self, token: CancelToken) {
        *self.raw.token.borrow_mut() = token;
    }

    /// Sets the most suspended coroutines that keep their stack segment, or no limit for `None` (the default).
    ///
    /// A coroutine that keeps its segment resumes without copying, at about 1 KB of memory. Without a limit, a coroutine keeps it
    /// until it has gone two major collections without running, and then a run compacts it. Until then, a coroutine that the
    /// program dropped stays alive, with what its frames hold. A limit bounds that memory: past it, a coroutine that suspends
    /// pushes another out of the list, which is compacted at once and copies its frames back when it is resumed.
    pub fn set_idle_coroutines(&self, limit: Option<usize>) -> Result<(), Error> {
        self.raw.usable()?;
        self.raw.step(|mc| Machine::set_idle_coroutines(mc, limit))?.map_err(Error::Fault)
    }

    /// Returns whether the two values are the same for `eqv?`. See [`Value::eqv`].
    ///
    /// The comparison is not work of a run, so no fuel limits it, unless one of the values is [`Charged`](crate::Charged).
    pub fn eqv(&self, first: &impl Compared, second: &impl Compared) -> Result<bool, Error> {
        let fuel = ChargedComparison::fuel(first, second);
        let first = first.value();
        let second = second.value();
        let same = match fuel {
            Some(fuel) => self.raw.step(|mc| ChargedComparison::Eqv.of(mc, fuel, first, second))?,
            None => self.raw.step(|mc| first.eqv(mc, second))?,
        };
        Ok(same?)
    }

    /// Returns whether the two values are the same for `equal?`. See [`Value::equal`].
    ///
    /// The comparison is not work of a run, so no fuel limits it, unless one of the values is [`Charged`](crate::Charged).
    pub fn equal(&self, first: &impl Compared, second: &impl Compared) -> Result<bool, Error> {
        let fuel = ChargedComparison::fuel(first, second);
        let first = first.value();
        let second = second.value();
        let same = match fuel {
            Some(fuel) => self.raw.step(|mc| ChargedComparison::Equal.of(mc, fuel, first, second))?,
            None => self.raw.step(|mc| first.equal(mc, second))?,
        };
        Ok(same?)
    }
}

/// How a step of a run ended.
enum Ran {
    More,
    Done(Value),
    Raised(Error),
    OutOfFuel,
    Cancelled,
    OutOfMemory,
    Fault(Fault),
}

impl Ran {
    /// Converts what a run of the machine returned, inside the step. Values leave the arena here.
    fn of<'gc>(mc: &Mutation<'gc>, outcome: Result<Outcome<'gc>, Fault>) -> Ran {
        match outcome {
            Ok(Outcome::Paused) => Ran::More,
            Ok(Outcome::Done(value)) => match Value::from_gc(mc, value) {
                Ok(value) => Ran::Done(value),
                Err(_) => Ran::OutOfMemory,
            },
            Ok(Outcome::Raised(raised)) => {
                let message = render(mc, &Report::of(mc, VmCode, raised), REPORT);
                match Value::from_gc(mc, raised) {
                    Ok(value) => Ran::Raised(Error::Raised { message, value }),
                    Err(_) => Ran::OutOfMemory,
                }
            }
            // The machine's first task never yields: a yield there raises an error in the program.
            Ok(Outcome::Yielded(_)) => Ran::Fault(Fault::NoCoroutine),
            Err(Fault::OutOfFuel) => Ran::OutOfFuel,
            Err(Fault::Cancelled) => Ran::Cancelled,
            Err(Fault::OutOfMemory) => Ran::OutOfMemory,
            Err(fault) => Ran::Fault(fault),
        }
    }
}

/// How the run of a thunk ended.
enum Ended {
    Value(Value),
    /// Out of fuel. The machine waits for [`Call::clean_up`] to run its exits.
    OutOfFuel,
    /// Cancelled. The machine waits for [`Call::clean_up`] as well.
    Cancelled,
}

/// How a step of a cleanup ended.
enum Cleaned {
    More,
    Done,
    Failed,
}

impl RawRagwort {
    /// Fails with [`Error::Poisoned`] once the runtime cannot be used again.
    pub(crate) fn usable(&self) -> Result<(), Error> {
        if self.poisoned.get() {
            return Err(Error::Poisoned);
        }
        Ok(())
    }

    /// Returns the fuel of one compile. See [`Limits::compile_fuel`].
    pub(crate) fn compile_fuel(&self) -> u64 {
        self.limits.compile_fuel
    }

    /// Starts one call of the API. A call made while another one runs, such as from a host function, is a nested run: it gets a
    /// machine of its own. Fails with [`Error::TooDeep`] past [`Limits::depth`] nested runs.
    pub(crate) fn call(&self) -> Result<Call<'_>, Error> {
        if self.poisoned.get() {
            return Err(Error::Poisoned);
        }
        // A run would stop at its first step. The call fails here, so that the compile before the run is skipped too.
        let token = self.token.borrow().clone();
        if token.is_cancelled() {
            return Err(Error::Cancelled);
        }
        let depth = self.depth.get();
        if depth > self.limits.depth {
            return Err(Error::TooDeep);
        }
        // A kept machine is restarted. A new one for each nested run would fill the arena: nothing is collected inside a run.
        let kept = self.idle.try_borrow_mut().map_err(|_| Error::Busy)?.pop();
        let mut machine = match kept {
            Some(machine) => machine,
            None => self.new_machine()?,
        };
        machine.set_cancel_token(token);
        self.depth.set(depth + 1);
        Ok(Call { raw: self, machine: Some(machine), depth })
    }

    /// Makes a machine with no run. An arena with no room for it poisons the runtime.
    fn new_machine(&self) -> Result<Machine, Error> {
        match self.step(|mc| Machine::empty(mc, MIN_SEGMENT))? {
            Ok(mut machine) => {
                machine.set_hosts(self.hosts.libs);
                Ok(machine)
            }
            Err(Fault::OutOfMemory) => Err(self.out_of_memory()),
            Err(fault) => Err(Error::Fault(fault)),
        }
    }

    /// Runs `body` in a step of the arena, and lets the collector work after it.
    ///
    /// The body borrows the arena shared, so it can run steps of its own. The collector's work borrows the arena mutably, so a
    /// step inside another one never collects: it leaves that work to the outermost step. An allocation that failed, in the
    /// body or a step inside it, poisons the runtime when the outermost step ends.
    ///
    /// Fails with [`Error::Busy`] only while the collector works.
    pub(crate) fn step<R>(&self, body: impl for<'gc> FnOnce(&Mutation<'gc>) -> R) -> Result<R, Error> {
        let arena = &self.arena;
        // A step is alive, such as the one of the run that called a host function. This one nests in it.
        let Ok(mut collector) = arena.try_borrow_mut() else {
            return Ok(arena.try_borrow().map_err(|_| Error::Busy)?.mutate(body));
        };
        let begun = collector.begin_step();
        drop(collector);
        if begun.is_err() {
            return Err(self.out_of_memory());
        }
        let result = arena.try_borrow().map_err(|_| Error::Busy)?.mutate(body);
        let ended = arena.try_borrow_mut().map_err(|_| Error::Busy)?.end_step();
        if ended.is_err() {
            return Err(self.out_of_memory());
        }
        Ok(result)
    }

    /// Runs `body` in a step that never collects. Inside a host function, it nests in the step of the run. It fails with
    /// [`Error::Busy`] only while the collector works, which no host function sees. An allocation that fails in it fails the
    /// step around it.
    // Only the tests call it until the runtime's handles do.
    #[cfg(test)]
    pub(crate) fn mutate<R>(&self, body: impl for<'gc> FnOnce(&Mutation<'gc>) -> R) -> Result<R, Error> {
        if self.poisoned.get() {
            return Err(Error::Poisoned);
        }
        Ok(self.arena.try_borrow().map_err(|_| Error::Busy)?.mutate(body))
    }

    /// Returns the work that the run of this step can still pay for a nested run, in units of work.
    ///
    /// Two slices are held back. The run spends up to one slice itself before it pays, and a nested run that ends out of fuel
    /// can have used up to one slice more than it was given.
    pub(crate) fn payable(mc: &Mutation<'_>) -> u64 {
        mc.work_left().saturating_sub(SLICE.saturating_mul(2).saturating_mul(PER_FUEL))
    }

    /// Returns the number of machines that no call uses.
    #[cfg(test)]
    pub(crate) fn idle_machines(&self) -> usize {
        self.idle.borrow().len()
    }

    /// Marks the runtime unusable after the arena ran out of memory, and returns the error.
    pub(crate) fn out_of_memory(&self) -> Error {
        self.poisoned.set(true);
        Error::OutOfMemory
    }
}

impl Call<'_> {
    /// Returns whether the call was made inside another one.
    pub(crate) fn is_nested(&self) -> bool {
        self.depth > 0
    }

    /// Returns the fuel of this call's run. A nested run draws on the run around it: it gets what that run can still pay for.
    fn granted(&self) -> Result<u64, Error> {
        let fuel = self.raw.limits.fuel;
        if !self.is_nested() {
            return Ok(fuel);
        }
        Ok(fuel.min(self.raw.step(RawRagwort::payable)? / PER_FUEL))
    }

    /// Counts the fuel that a nested run used against the allowance of the run around it, which pays for it as for its own work.
    fn pay(&self, used: u64) {
        if !self.is_nested() {
            return;
        }
        // A refusal means the allowance is spent. The run around this one then stops for lack of fuel by itself.
        let _ = self.raw.step(|mc| mc.spend_work(used.saturating_mul(PER_FUEL)).is_ok());
    }

    /// Runs `thunks` in order with one budget of fuel. Returns the value of the last one, or void if there is none.
    pub(crate) fn run(&mut self, thunks: &[Handle]) -> Result<Value, Error> {
        let granted = self.granted()?;
        if granted == 0 {
            return Err(Error::OutOfFuel);
        }
        if !self.is_nested() {
            self.raw.cleanup.set(self.raw.limits.cleanup_fuel);
        }
        if let Some(machine) = &mut self.machine {
            machine.set_fuel(granted);
        }
        let mut last = Ok(Ended::Value(Value::Void));
        for thunk in thunks {
            last = self.run_one(thunk);
            if !matches!(last, Ok(Ended::Value(_))) {
                break;
            }
        }
        let used = match (&last, &self.machine) {
            // A run that ends out of fuel can have used up to a slice more than it had.
            (Ok(Ended::OutOfFuel), _) | (_, None) => granted.saturating_add(SLICE),
            (_, Some(machine)) => granted.saturating_sub(machine.fuel()),
        };
        self.pay(used);
        match last {
            Ok(Ended::Value(value)) => Ok(value),
            // The run is paid for by now, so its exits cannot draw on the same fuel again.
            Ok(Ended::OutOfFuel) => self.clean_up(Error::OutOfFuel),
            Ok(Ended::Cancelled) => self.clean_up(Error::Cancelled),
            Err(error) => Err(error),
        }
    }

    /// Runs one thunk on the call's machine. The machine keeps the fuel left for the next thunk.
    fn run_one(&mut self, thunk: &Handle) -> Result<Ended, Error> {
        let Call { raw, machine: Some(machine), .. } = self else { return Err(Error::Fault(Fault::NotPending)) };
        let started = raw.step(|mc| {
            let thunk = thunk.get(mc)?;
            machine.restart(mc, thunk, &[]).map_err(Error::Fault)
        });
        match started {
            Ok(Ok(())) => {}
            Ok(Err(Error::Fault(Fault::OutOfMemory))) => return Err(self.raw.out_of_memory()),
            Ok(Err(Error::Fault(fault))) => {
                self.machine = None;
                return Err(Error::Fault(fault));
            }
            Ok(Err(error)) | Err(error) => return Err(error),
        }
        loop {
            let Call { raw, machine: Some(machine), .. } = self else { return Err(Error::Fault(Fault::NotPending)) };
            let stepped = raw.step(|mc| Ran::of(mc, machine.run(mc)))?;
            match stepped {
                Ran::More => {}
                Ran::Done(value) => return Ok(Ended::Value(value)),
                Ran::Raised(error) => return Err(error),
                Ran::OutOfFuel => return Ok(Ended::OutOfFuel),
                Ran::Cancelled => return Ok(Ended::Cancelled),
                Ran::OutOfMemory => return Err(self.raw.out_of_memory()),
                // The machine stopped in the middle of its task, and only a run out of fuel can be unwound.
                Ran::Fault(fault) => {
                    self.machine = None;
                    return Err(Error::Fault(fault));
                }
            }
        }
    }

    /// Ends a run that ran out of fuel or was cancelled. Its `dynamic-wind` exits run with what is left of the top level's
    /// cleanup fuel, which nested runs share. So a run inside an exit that runs out of fuel has none for exits of its own.
    /// Fails with `stopped`, the error of the run, once the exits have all run.
    fn clean_up(&mut self, stopped: Error) -> Result<Value, Error> {
        let cleanup_fuel = self.raw.cleanup.replace(0);
        self.unwind(cleanup_fuel)?;
        if let Some(machine) = &self.machine {
            self.raw.cleanup.set(machine.fuel().min(cleanup_fuel));
        }
        Err(stopped)
    }

    /// Runs the exits of a run that stopped, with `cleanup_fuel`.
    fn unwind(&mut self, cleanup_fuel: u64) -> Result<(), Error> {
        let mut first = true;
        loop {
            let Call { raw, machine: Some(machine), .. } = self else { return Err(Error::Fault(Fault::NotPending)) };
            let stepped = raw.step(|mc| {
                let outcome = if first {
                    machine.unwind(mc, cleanup_fuel)
                } else {
                    machine.run(mc)
                };
                match outcome {
                    Ok(Outcome::Paused) => Cleaned::More,
                    // An unwind ends by raising the fault that stopped the run.
                    Ok(Outcome::Raised(_)) => Cleaned::Done,
                    _ => Cleaned::Failed,
                }
            })?;
            first = false;
            match stepped {
                Cleaned::More => {}
                Cleaned::Done => return Ok(()),
                Cleaned::Failed => {
                    self.raw.poisoned.set(true);
                    return Err(Error::Poisoned);
                }
            }
        }
    }
}
