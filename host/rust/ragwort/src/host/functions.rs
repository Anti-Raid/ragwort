//! Host functions: Rust functions that a script calls with `(rg/host name arg ...)`. See
//! `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.

use std::rc::Rc;

use ragwort_wasm_engine::layout::{
    HOST_ARITY_AT_LEAST, HOST_ARITY_EXACTLY, HOST_ARITY_RANGE, HOST_FLAG_DISCARD, HOST_FLAG_REORDER,
};
use ragwort_wasm_engine::{Engine, EngineError, MAX_FLAT_HOST};

use crate::host::base::{Export, Slot, Word};
use crate::host::{ErrorKind, Fault, Host, HostCall, Immediate};

#[cfg(test)]
#[path = "tests/functions.rs"]
mod tests;

/// How many arguments a host function takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arity {
    Exactly(u32),
    /// From `min` to `max` arguments.
    Range { min: u32, max: u32 },
    AtLeast(u32),
}

impl Arity {
    /// Returns the kind of this arity and its two numbers, as `gch_set_hosts` takes them.
    fn parts(self) -> (u32, u32, u32) {
        match self {
            Arity::Exactly(count) => (HOST_ARITY_EXACTLY, count, 0),
            Arity::Range { min, max } => (HOST_ARITY_RANGE, min, max),
            Arity::AtLeast(min) => (HOST_ARITY_AT_LEAST, min, 0),
        }
    }
}

bitflags::bitflags! {
    /// What the compiler may assume about the calls of a host function. The runtime trusts these flags.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub struct HostFlags: u32 {
        /// A call whose result is unused can be dropped, and its error with it.
        const DISCARD = HOST_FLAG_DISCARD;
        /// A call has no effect that another call with this flag could see, so they can run in any order.
        const REORDER = HOST_FLAG_REORDER;
    }
}

/// Values next to each other on the stack: the arguments of a call of a host function, or what a [run](crate::host::RunResult) left. The
/// arguments of a host function stay on the stack while it runs, so whatever it calls, they stay valid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Args {
    first: Slot,
    count: u32,
}

impl Args {
    /// Returns the `count` arguments that start at `first`.
    pub const fn new(first: Slot, count: u32) -> Self {
        Self { first, count }
    }

    /// Returns the slot that the first argument has, or would have.
    pub const fn first(self) -> Slot {
        self.first
    }

    /// Returns the slot of argument `index`, from 0. Fails with [`Fault::OutOfRange`] if the call has fewer arguments.
    pub const fn at(self, index: u32) -> Result<Slot, Fault> {
        if index < self.count {
            Ok(self.first.above(index))
        } else {
            Err(Fault::OutOfRange)
        }
    }

    pub const fn len(self) -> u32 {
        self.count
    }

    pub const fn is_empty(self) -> bool {
        self.count == 0
    }
}

/// What a host function returns. What it pushed is popped after that, so it does not have to clean up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply {
    /// The call returns the value at this slot.
    Value(Slot),
    /// The call returns this value. Faster than [`Reply::Value`], since the function pushes nothing:
    ///
    /// ```
    /// use ragwort::host::{Failure, HostCall, Immediate, Reply};
    ///
    /// /// `(rg/host blank? text)`
    /// fn is_blank(call: HostCall<'_>) -> Result<Reply, Failure> {
    ///     let (mut host, args) = call.push_args()?;
    ///     let text = host.read_string(args.at(0)?)?;
    ///     Ok(Reply::Immediate(Immediate::from(text.trim().is_empty())))
    /// }
    /// ```
    Immediate(Immediate),
    /// The call becomes a call of a script's procedure, and returns what that returns. The arguments are the top `nargs` slots, the last
    /// one on top, and the procedure is in the slot below them:
    ///
    /// ```
    /// use ragwort::host::{Failure, HostCall, Reply};
    ///
    /// /// `(rg/host greet handler)` becomes `(handler "hello" 3)`.
    /// fn greet(call: HostCall<'_>) -> Result<Reply, Failure> {
    ///     let (mut host, args) = call.push_args()?;
    ///     host.base_mut().push_slot(args.at(0)?)?;
    ///     host.push_string("hello")?;
    ///     host.push_integer(3)?;
    ///     Ok(Reply::TailCall { nargs: 2 })
    /// }
    /// ```
    TailCall { nargs: u32 },
    /// The coroutine that called the function yields the top `nargs` slots, the last value on top, as `co/yield` does. They go to
    /// whoever resumed it: a script, or the host as [`RunResult::Yielded`](crate::host::RunResult::Yielded). What it is resumed with is the
    /// result of the call.
    ///
    /// ```
    /// use std::cell::RefCell;
    /// use std::rc::Rc;
    ///
    /// use ragwort::host::{Failure, HostCall, Immediate, Reply};
    ///
    /// /// `(rg/host next-line lines)` yields the number of lines that are left and the next line.
    /// fn next_line(call: HostCall<'_>) -> Result<Reply, Failure> {
    ///     let (mut host, args) = call.push_args()?;
    ///     let lines = host.read_external::<Rc<RefCell<Vec<String>>>>(args.at(0)?)?;
    ///     let Some(line) = lines.borrow_mut().pop() else { return Ok(Reply::Immediate(Immediate::from(false))) };
    ///     host.push_integer(lines.borrow().len() as i64)?;
    ///     host.push_string(&line)?;
    ///     Ok(Reply::Yield { nargs: 2 })
    /// }
    /// ```
    ///
    /// Raises `no-coroutine` on the main coroutine, and `not-pending` on one that is closing.
    Yield { nargs: u32 },
    /// The top `nargs` slots go to the host as [`RunResult::HostYielded`](crate::host::RunResult::HostYielded), past every script that
    /// resumed a coroutine on the way: the coroutine that the host resumed waits, with all those that it resumed. The host resumes that
    /// one with [`Host::resume`], and the values are the result of the call. [`Host::resume_error`] raises an error there instead.
    ///
    /// ```
    /// use std::cell::RefCell;
    /// use std::rc::Rc;
    ///
    /// use ragwort::host::{Failure, HostCall, Reply};
    ///
    /// /// The names of the users that scripts wait for.
    /// #[derive(Default)]
    /// struct Requests(RefCell<Vec<String>>);
    ///
    /// /// `(rg/host fetch-user requests name)` returns the user, once the host has it.
    /// fn fetch_user(call: HostCall<'_>) -> Result<Reply, Failure> {
    ///     let (mut host, args) = call.push_args()?;
    ///     let requests = host.read_external::<Rc<Requests>>(args.at(0)?)?;
    ///     let name = host.read_string(args.at(1)?)?;
    ///     let ticket = requests.0.borrow().len();
    ///     requests.0.borrow_mut().push(name);
    ///     host.push_integer(ticket as i64)?;
    ///     Ok(Reply::HostYield { nargs: 1 })
    /// }
    /// ```
    ///
    /// If another host function resumed the coroutine, that function is the host here. Raises `no-coroutine` if the main coroutine runs
    /// the script, and `not-pending` if a coroutine on the way is closing.
    HostYield { nargs: u32 },
}

/// Why a host function failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// Raises an error object that names the function, such as `send: wrong type of argument`. A script's `guard` can catch every fault
    /// but [`Fault::OutOfMemory`], [`Fault::OutOfFuel`] and [`Fault::Malformed`], which end the run.
    Fault(Fault),
    /// Raises the value at this slot. See [`Host::failure`].
    Raise(Slot),
}

impl From<Fault> for Failure {
    fn from(fault: Fault) -> Self {
        Failure::Fault(fault)
    }
}

impl Host<'_> {
    /// Returns a failure that raises an error object with the message `message` and the values at `irritants`, as `error` does in a
    /// script. May collect. Leaves values on the stack, so it is only for a host function that returns the failure.
    pub fn failure(&mut self, message: &str, irritants: &[Slot]) -> Result<Failure, Fault> {
        Ok(Failure::Raise(self.new_error_above(ErrorKind::Error, Some(message), irritants, &[])?))
    }

    /// Spends `units` units of work, of which one unit of fuel has
    /// [`WORK_PER_FUEL`](ragwort_wasm_engine::layout::WORK_PER_FUEL). A host function calls it for work that grows with its arguments.
    /// Fails with [`Fault::OutOfFuel`] if fewer are left, and spends those.
    pub fn spend_work(&mut self, units: u64) -> Result<(), Fault> {
        self.base.spend_work(units)
    }
}

/// The host functions that a runtime starts with. One set serves any number of runtimes.
///
/// ```
/// use ragwort::host::{Arity, HostFunctions, Immediate, Reply};
///
/// fn functions() -> HostFunctions {
///     let mut functions = HostFunctions::new();
///     functions.define("void?", Arity::Exactly(1), |mut call| {
///         let value = call.values()?.at(0)?;
///         Ok(Reply::Immediate(Immediate::from(value.word() == Immediate::VOID.word())))
///     });
///     functions.define("log", Arity::AtLeast(1), |call| {
///         let (mut host, args) = call.push_args()?;
///         for index in 0..args.len() {
///             println!("{}", host.read_string(args.at(index)?)?);
///         }
///         Ok(Reply::Immediate(Immediate::VOID))
///     });
///     functions
/// }
/// ```
///
/// A script calls the second one as `(rg/host log "hello")`. `rg/host` is a form and not a procedure, so a library usually wraps it:
///
/// ```scheme
/// (provide log)
/// (define (log text . more) (rg/host/apply log text more))
/// ```
///
/// `rg/host/apply` takes a list as its last argument and passes its elements as the last arguments of the call.
///
/// See [`HostCall`] for what a function can do.
#[derive(Clone, Default)]
pub struct HostFunctions {
    /// Each function's number is its position.
    all: Vec<Defined>,
}

/// A function of [`HostFunctions`].
#[derive(Clone)]
pub struct Defined {
    name: &'static str,
    arity: Arity,
    flags: HostFlags,
    run: Rc<Run>,
}

/// What runs a host function.
pub type Run = dyn Fn(HostCall<'_>) -> Result<Reply, Failure>;

impl Defined {
    /// Gives the function the flags `flags`.
    pub fn flags(&mut self, flags: HostFlags) {
        self.flags = flags;
    }
}

impl HostFunctions {
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds the function `run` as `name`, which has at most 4,096 characters. A call with a number of arguments that `arity` does not allow
    /// does not compile, or raises `arity` in place of the call if the number is only known when it runs (`rg/host/apply`).
    ///
    /// Compiled code passes the arguments of a function of [`Arity::Exactly`] [`MAX_FLAT_HOST`] or fewer as parameters. It pushes those of
    /// any other one, which makes the calls slower.
    pub fn define<F>(&mut self, name: &'static str, arity: Arity, run: F) -> &mut Defined
    where
        F: Fn(HostCall<'_>) -> Result<Reply, Failure> + 'static,
    {
        let position = self.all.len();
        self.all.push(Defined { name, arity, flags: HostFlags::empty(), run: Rc::new(run) });
        &mut self.all[position]
    }

    /// Returns the function of number `number`.
    #[inline]
    pub fn get(&self, number: u32) -> Option<&Run> {
        let defined = self.all.get(number as usize)?;
        Some(&*defined.run)
    }

    /// Defines the imports of the functions in `instance`. Their names must be different, which [`HostFunctions::declare`] checks.
    pub fn link<E: Engine>(&self, instance: &mut E::Instance) -> Result<(), EngineError> {
        for (number, function) in (0..).zip(&self.all) {
            if let Arity::Exactly(arity) = function.arity
                && arity <= MAX_FLAT_HOST
            {
                E::define(instance, function.name, arity, number)?;
            }
        }
        Ok(())
    }

    /// Declares the functions to the runtime of `host`, which must not have loaded anything. Leaves values on the stack.
    ///
    /// Fails with [`EngineError::HostName`] if two functions have the same name.
    pub fn declare(&self, host: &mut Host<'_>) -> Result<(), EngineError> {
        if self.all.is_empty() {
            return Ok(());
        }
        let declarations = self.push_declarations(host).map_err(not_declared)?;
        let declarations = host.base.slot(declarations).map_err(not_declared)?.word().bits();
        let status = host.base.call(Export::SetHosts, &[declarations]).map_err(not_declared)? as i32;
        if status == 0 {
            return Ok(());
        }
        let clash = host.base.call(Export::HostClash, &[]).map_err(not_declared)? as i32;
        match usize::try_from(clash).ok().and_then(|number| self.all.get(number)) {
            Some(function) => Err(EngineError::HostName(function.name)),
            None => Err(EngineError::Start(status.saturating_neg())),
        }
    }

    /// Pushes the vector that `gch_set_hosts` takes, with all functions as one library.
    fn push_declarations(&self, host: &mut Host<'_>) -> Result<Slot, Fault> {
        let mut entries = Vec::with_capacity(self.all.len());
        for function in &self.all {
            let (kind, first, second) = function.arity.parts();
            let name = host.push_string(function.name)?;
            let numbers = [kind, first, second, function.flags.bits()].map(Word::from_u32);
            let kind = host.base.push_args(&numbers)?;
            entries.push(host.push_vector(&[name, kind, kind.above(1), kind.above(2), kind.above(3)])?);
        }
        let library = host.push_vector(&entries)?;
        host.push_vector(&[library])
    }
}

/// Returns the error of a runtime that could not take its host functions.
fn not_declared(_fault: Fault) -> EngineError {
    EngineError::Start(-1)
}
