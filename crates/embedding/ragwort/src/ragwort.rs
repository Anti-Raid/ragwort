//! The runtime: an arena, its bundle of prebuilt modules and the machine that runs its code.

use std::cell::{Cell, RefCell, RefMut};
use std::rc::Rc;

use ragwort_front::bundle::Bundle;
use ragwort_modules_core::bundle::{BundleError, PrebuiltModule, SchemeLoader};
use ragwort_printer_scheme::render;
use ragwort_static_types::Value;
use ragwort_types::gc::{Arena, Handle, Mutation};
use ragwort_vm::report::Report;
use ragwort_vm::{Fault, Groups, MIN_SEGMENT, Machine, MachineRunner, Outcome};

use crate::Error;

/// The arena root that holds the shelf of loaded prebuilt modules.
pub(crate) const SHELF: usize = 0;
const ROOTS: usize = 1;
/// The longest report of a raised value, in bytes.
const REPORT: usize = 1 << 16;

/// The limits of a [`Ragwort`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most memory the arena may use, in bytes.
    pub heap: usize,
    /// The fuel of one top level. The run fails with [`Error::OutOfFuel`] when it is used up.
    pub fuel: u64,
    /// The fuel for the `dynamic-wind` exits of a run that ran out of fuel.
    pub cleanup_fuel: u64,
    /// The fuel of one compile of a module: reading, macro expansion and the compiler's passes. The compile fails with
    /// [`Error::Compile`] when it is used up. The compiler's own memory is checked against `heap` as it grows.
    pub compile_fuel: u64,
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
/// The arena and the machine have cells of their own. A step borrows the arena shared, so steps nest, and only the collector's
/// work between steps borrows it mutably. See [`RawRagwort::step`].
pub(crate) struct RawRagwort {
    pub(crate) bundle: Rc<Bundle>,
    pub(crate) groups: Groups,
    limits: Limits,
    arena: RefCell<Arena>,
    /// The machine that runs every top level. A run that stops in the middle of its task leaves it to a new one.
    machine: RefCell<Machine>,
    /// Set when the arena ran out of memory, a stopped run was not cleaned up, or a call panicked. Every later call fails.
    poisoned: Cell<bool>,
}

/// One call of the API, which borrows the machine until it returns. A panic during the call poisons the runtime: a host function
/// that panics can leave the machine in the middle of a run.
pub(crate) struct Call<'a> {
    raw: &'a RawRagwort,
    machine: RefMut<'a, Machine>,
}

impl Drop for Call<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.raw.poisoned.set(true);
        }
    }
}

impl Ragwort {
    /// Builds `modules` and the prebuilt modules they require into a bundle.
    /// 
    /// Bundles are compiled in a temporary arena with a heap limit of `heap`. Once compiled, bundles
    /// can be shared across instances
    pub fn build_bundle(modules: &[&'static PrebuiltModule], heap: usize) -> Result<Bundle, BundleError> {
        Bundle::build(&SchemeLoader, modules, heap, MachineRunner::boxed)
    }

    /// Like [`Ragwort::build_bundle`], for runtimes with the intrinsic groups `groups`. See [`Ragwort::with_groups`].
    pub fn build_bundle_with(modules: &[&'static PrebuiltModule], heap: usize, groups: Groups) -> Result<Bundle, BundleError> {
        Bundle::build_with(&SchemeLoader, modules, heap, groups, MachineRunner::boxed)
    }

    /// Creates a runtime whose code can require the prebuilt modules of `bundle`. It runs with the standard intrinsic groups.
    pub fn new(bundle: impl Into<Rc<Bundle>>, limits: Limits) -> Result<Self, Error> {
        Self::with_groups(bundle, ragwort_vm::STANDARD, limits)
    }

    /// Like [`Ragwort::new`], with the intrinsic groups `groups`. The bundle must have been built for the same groups.
    pub fn with_groups(bundle: impl Into<Rc<Bundle>>, groups: Groups, limits: Limits) -> Result<Self, Error> {
        let bundle = bundle.into();
        let mut arena = Arena::new(limits.heap, ROOTS);
        let started = arena.step(|mc| {
            let shelf = bundle.start(mc).map_err(|_| Fault::OutOfMemory)?;
            mc.set_root(SHELF, shelf.value(mc));
            Machine::empty(mc, groups, MIN_SEGMENT)
        });
        let Ok(Ok(machine)) = started else { return Err(Error::OutOfMemory) };
        let (arena, machine, poisoned) = (RefCell::new(arena), RefCell::new(machine), Cell::new(false));
        Ok(Self { raw: Rc::new(RawRagwort { bundle, groups, limits, arena, machine, poisoned }) })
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
}

/// How a step of a run ended.
enum Ran {
    More,
    Done(Value),
    Raised(Error),
    OutOfFuel,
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
                let message = render(mc, &Report::of(mc, raised), REPORT);
                match Value::from_gc(mc, raised) {
                    Ok(value) => Ran::Raised(Error::Raised { message, value }),
                    Err(_) => Ran::OutOfMemory,
                }
            }
            // The machine's first task never yields: a yield there raises an error in the program.
            Ok(Outcome::Yielded(_)) => Ran::Fault(Fault::NoCoroutine),
            // The runtime does not answer host calls between steps yet.
            Ok(Outcome::HostCall) => Ran::Fault(Fault::NotPending),
            Err(Fault::OutOfFuel) => Ran::OutOfFuel,
            Err(Fault::OutOfMemory) => Ran::OutOfMemory,
            Err(fault) => Ran::Fault(fault),
        }
    }
}

/// How a step of a cleanup ended.
enum Cleaned {
    More,
    Done,
    Failed,
}

impl RawRagwort {
    /// Returns the fuel of one compile. See [`Limits::compile_fuel`].
    pub(crate) fn compile_fuel(&self) -> u64 {
        self.limits.compile_fuel
    }

    /// Starts one call of the API. Fails with [`Error::Busy`] while another call runs, such as the run that called a host function.
    pub(crate) fn call(&self) -> Result<Call<'_>, Error> {
        if self.poisoned.get() {
            return Err(Error::Poisoned);
        }
        let machine = self.machine.try_borrow_mut().map_err(|_| Error::Busy)?;
        Ok(Call { raw: self, machine })
    }

    /// Runs `body` in a step of the arena, and lets the collector work after it.
    ///
    /// The body borrows the arena shared, so it can run steps of its own, which never collect. The collector's work borrows the
    /// arena mutably. So it fails with [`Error::Busy`] while a step is alive, and touches nothing. An allocation that failed, in
    /// the body or a step inside it, poisons the runtime.
    pub(crate) fn step<R>(&self, body: impl for<'gc> FnOnce(&Mutation<'gc>) -> R) -> Result<R, Error> {
        let arena = &self.arena;
        let begun = arena.try_borrow_mut().map_err(|_| Error::Busy)?.begin_step();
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

    /// Marks the runtime unusable after the arena ran out of memory, and returns the error.
    pub(crate) fn out_of_memory(&self) -> Error {
        self.poisoned.set(true);
        Error::OutOfMemory
    }
}

impl Call<'_> {
    /// Replaces a machine that stopped in the middle of a task with a new one. A machine that cannot be made poisons the runtime.
    fn replace_machine(&mut self) {
        let groups = self.raw.groups;
        match self.raw.step(|mc| Machine::empty(mc, groups, MIN_SEGMENT)) {
            Ok(Ok(machine)) => *self.machine = machine,
            _ => self.raw.poisoned.set(true),
        }
    }

    /// Runs `thunks` in order with one budget of fuel. Returns the value of the last one, or void if there is none.
    pub(crate) fn run(&mut self, thunks: &[Handle]) -> Result<Value, Error> {
        self.machine.set_fuel(self.raw.limits.fuel);
        let mut last = Value::Void;
        for thunk in thunks {
            last = self.run_one(thunk)?;
        }
        Ok(last)
    }

    /// Runs one thunk on the runtime's machine. The machine keeps the fuel left for the next thunk.
    fn run_one(&mut self, thunk: &Handle) -> Result<Value, Error> {
        let Call { raw, machine } = self;
        let started = raw.step(|mc| {
            let thunk = thunk.get(mc)?;
            machine.restart(mc, thunk, &[]).map_err(Error::Fault)
        });
        match started {
            Ok(Ok(())) => {}
            Ok(Err(Error::Fault(Fault::OutOfMemory))) => return Err(self.raw.out_of_memory()),
            Ok(Err(Error::Fault(fault))) => {
                self.replace_machine();
                return Err(Error::Fault(fault));
            }
            Ok(Err(error)) | Err(error) => return Err(error),
        }
        loop {
            let Call { raw, machine } = self;
            let stepped = raw.step(|mc| Ran::of(mc, machine.run(mc)))?;
            match stepped {
                Ran::More => {}
                Ran::Done(value) => return Ok(value),
                Ran::Raised(error) => return Err(error),
                Ran::OutOfFuel => return self.clean_up(),
                Ran::OutOfMemory => return Err(self.raw.out_of_memory()),
                Ran::Fault(fault) => {
                    self.replace_machine();
                    return Err(Error::Fault(fault));
                }
            }
        }
    }

    /// Ends a run that ran out of fuel. Its `dynamic-wind` exits run with the cleanup fuel.
    fn clean_up(&mut self) -> Result<Value, Error> {
        let cleanup_fuel = self.raw.limits.cleanup_fuel;
        let mut first = true;
        loop {
            let Call { raw, machine } = self;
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
                Cleaned::Done => return Err(Error::OutOfFuel),
                Cleaned::Failed => {
                    self.raw.poisoned.set(true);
                    return Err(Error::Poisoned);
                }
            }
        }
    }
}
