//! The runtime: an arena, its bundle of prebuilt modules and the machine that runs its code.

use std::cell::{RefCell, RefMut};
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
}

/// A runtime: one arena, the prebuilt modules its code can require, and the machine that runs the code.
///
/// It is a reference-counted handle. A clone refers to the same runtime.
#[derive(Clone)]
pub struct Ragwort {
    raw: Rc<RawRagwort>,
}

/// The state behind a [`Ragwort`]. A [`Module`](crate::Module) refers to it weakly.
pub(crate) struct RawRagwort {
    pub(crate) bundle: Rc<Bundle>,
    pub(crate) groups: Groups,
    limits: Limits,
    state: RefCell<State>,
}

/// The parts of a runtime that change.
pub(crate) struct State {
    pub(crate) arena: Arena,
    /// The machine that runs every top level. A run that stops in the middle of its task leaves it to a new one.
    machine: Machine,
    /// Set when the arena ran out of memory or a stopped run was not cleaned up. Every later call fails.
    poisoned: bool,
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
        let state = RefCell::new(State { arena, machine, poisoned: false });
        Ok(Self { raw: Rc::new(RawRagwort { bundle, groups, limits, state }) })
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

impl State {
    /// Marks the runtime unusable after the arena ran out of memory, and returns the error.
    pub(crate) fn out_of_memory(&mut self) -> Error {
        self.poisoned = true;
        Error::OutOfMemory
    }

    /// Replaces a machine that stopped in the middle of a task with a new one. A machine that cannot be made poisons the runtime.
    fn replace_machine(&mut self, groups: Groups) {
        match self.arena.step(|mc| Machine::empty(mc, groups, MIN_SEGMENT)) {
            Ok(Ok(machine)) => self.machine = machine,
            _ => self.poisoned = true,
        }
    }
}

impl RawRagwort {
    /// Borrows the state for one call of the API.
    pub(crate) fn state(&self) -> Result<RefMut<'_, State>, Error> {
        let state = self.state.try_borrow_mut().map_err(|_| Error::Busy)?;
        if state.poisoned {
            return Err(Error::Poisoned);
        }
        Ok(state)
    }

    /// Runs `thunks` in order with one budget of fuel. Returns the value of the last one, or void if there is none.
    pub(crate) fn run(&self, state: &mut State, thunks: &[Handle]) -> Result<Value, Error> {
        state.machine.set_fuel(self.limits.fuel);
        let mut last = Value::Void;
        for thunk in thunks {
            last = self.run_one(state, thunk)?;
        }
        Ok(last)
    }

    /// Runs one thunk on the runtime's machine. The machine keeps the fuel left for the next thunk.
    fn run_one(&self, state: &mut State, thunk: &Handle) -> Result<Value, Error> {
        let State { arena, machine, .. } = &mut *state;
        let started = arena.step(|mc| {
            let thunk = thunk.get(mc)?;
            machine.restart(mc, thunk, &[]).map_err(Error::Fault)
        });
        match started {
            Ok(Ok(())) => {}
            Ok(Err(Error::Fault(Fault::OutOfMemory))) | Err(_) => return Err(state.out_of_memory()),
            Ok(Err(Error::Fault(fault))) => {
                state.replace_machine(self.groups);
                return Err(Error::Fault(fault));
            }
            Ok(Err(error)) => return Err(error),
        }
        loop {
            let State { arena, machine, .. } = &mut *state;
            let Ok(stepped) = arena.step(|mc| Ran::of(mc, machine.run(mc))) else {
                return Err(state.out_of_memory());
            };
            match stepped {
                Ran::More => {}
                Ran::Done(value) => return Ok(value),
                Ran::Raised(error) => return Err(error),
                Ran::OutOfFuel => return self.clean_up(state),
                Ran::OutOfMemory => return Err(state.out_of_memory()),
                Ran::Fault(fault) => {
                    state.replace_machine(self.groups);
                    return Err(Error::Fault(fault));
                }
            }
        }
    }

    /// Ends a run that ran out of fuel. Its `dynamic-wind` exits run with the cleanup fuel.
    fn clean_up(&self, state: &mut State) -> Result<Value, Error> {
        let cleanup_fuel = self.limits.cleanup_fuel;
        let mut first = true;
        loop {
            let State { arena, machine, .. } = &mut *state;
            let stepped = arena.step(|mc| {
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
            });
            first = false;
            match stepped {
                Ok(Cleaned::More) => {}
                Ok(Cleaned::Done) => return Err(Error::OutOfFuel),
                Ok(Cleaned::Failed) => {
                    state.poisoned = true;
                    return Err(Error::Poisoned);
                }
                Err(_) => return Err(state.out_of_memory()),
            }
        }
    }
}
