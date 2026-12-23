//! Host functions: Rust functions that a script calls with `(rg/host name arg ...)`. See
//! `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.

use std::collections::HashSet;

use ragwort_wasm_engine::layout::{
    HOST_ARITY_AT_LEAST, HOST_ARITY_EXACTLY, HOST_ARITY_RANGE, HOST_FLAG_DISCARD, HOST_FLAG_REORDER,
};
use ragwort_wasm_engine::{EngineError, MAX_FLAT_HOST, TypedImport};

use crate::host::base::{Export, Slot, Word};
use crate::host::{ErrorKind, Fault, Host, Immediate};

#[cfg(test)]
#[path = "tests/functions.rs"]
mod tests;

/// A Rust function that a script calls by its name.
///
/// It is a plain `fn`, so one static table serves any number of runtimes. State arrives as an argument, as an external:
///
/// ```
/// use std::cell::RefCell;
///
/// use ragwort::host::{Args, Arity, Failure, Host, HostFunction, Immediate, Reply};
///
/// /// The messages that a script sends.
/// #[derive(Default)]
/// struct Outbox(RefCell<Vec<String>>);
///
/// fn send(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
///     let outbox = host.read_external::<Outbox>(args.at(0)?)?;
///     let text = host.read_string(args.at(1)?)?;
///     if text.len() > 2000 {
///         return Err(host.failure("message is too long", &[args.at(1)?])?);
///     }
///     outbox.0.borrow_mut().push(text);
///     Ok(Reply::Immediate(Immediate::VOID))
/// }
///
/// static BOT: &[HostFunction] = &[HostFunction::new("send", Arity::Exactly(2), send)];
/// ```
///
/// A script calls it as `(rg/host send outbox "hello")`. `rg/host` is a form and not a procedure, so a library usually wraps it:
///
/// ```scheme
/// (provide send)
/// (define (send outbox text) (rg/host send outbox text))
/// ```
///
/// [`Runtime::start`](crate::host::Runtime::start) takes the tables of functions. A call spends one unit of work.
///
/// The function can load and run code on another coroutine with [`Host::load`], [`Host::run_on`] and [`Host::resume`]. That code shares the
/// fuel of the run that called the function. If it yields, the function gets the values, and can resume it later. On the coroutine that
/// called the function, these fail with [`Fault::Busy`]: [`Reply::TailCall`] calls a script's procedure there, in the function's place,
/// and [`Reply::Yield`] and [`Reply::HostYield`] suspend it.
///
/// ```
/// use ragwort::host::{Args, Failure, Host, Immediate, Reply, Resumed};
///
/// /// `(rg/host try handler event)` returns what `(handler event)` returns, or the message of its error.
/// fn try_handler(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
///     let co = host.new_coroutine()?;
///     match host.run_on(&co, args.at(0)?, &[args.at(1)?])? {
///         Resumed::Returned(values) => {
///             let values = host.push_root(&values)?;
///             match host.read_list(values)?.first() {
///                 Some(value) => Ok(Reply::Value(host.push_root(value)?)),
///                 None => Ok(Reply::Immediate(Immediate::VOID)),
///             }
///         }
///         Resumed::Raised(error) => {
///             let error = host.push_root(&error)?;
///             let message = host.render_error(error)?;
///             Ok(Reply::Value(host.push_string(&message)?))
///         }
///         Resumed::Yielded(_) | Resumed::HostYielded(_) => Err(host.failure("the handler yielded", &[])?),
///     }
/// }
/// ```
///
/// The function cannot wait with that code, as a Rust function cannot be suspended. So if a function that the code calls replies with
/// [`Reply::HostYield`], the values stop here, as [`Resumed::HostYielded`](crate::host::Resumed::HostYielded), and do not reach the host
/// that runs the outer script. To let them pass, leave the call of the procedure to the script: in `(rg/host finish (handler event))`,
/// the handler can wait, and `finish` gets its result.
///
/// A panic of the function goes on to whoever started the run. The runtime then refuses all later work.
#[derive(Clone, Copy, Debug)]
pub struct HostFunction {
    /// The name that scripts call it by. No longer than 4,096 characters.
    pub name: &'static str,
    /// How many arguments it takes. A call with another number of arguments does not compile.
    pub arity: Arity,
    pub flags: HostFlags,
    pub run: fn(&mut Host<'_>, Args) -> Result<Reply, Failure>,
}

impl HostFunction {
    /// Returns the function `run` under the name `name`, with no flags.
    pub const fn new(name: &'static str, arity: Arity, run: fn(&mut Host<'_>, Args) -> Result<Reply, Failure>) -> Self {
        Self { name, arity, flags: HostFlags::empty(), run }
    }

    /// Returns this function with the flags `flags`.
    pub const fn with_flags(self, flags: HostFlags) -> Self {
        Self { flags, ..self }
    }
}

/// How many arguments a [`HostFunction`] takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arity {
    Exactly(u32),
    /// From `min` to `max` arguments.
    Range { min: u32, max: u32 },
    AtLeast(u32),
}

impl Arity {
    /// Returns the kind of this arity and its two numbers, as `gc_set_hosts` takes them.
    fn parts(self) -> (u32, u32, u32) {
        match self {
            Arity::Exactly(count) => (HOST_ARITY_EXACTLY, count, 0),
            Arity::Range { min, max } => (HOST_ARITY_RANGE, min, max),
            Arity::AtLeast(min) => (HOST_ARITY_AT_LEAST, min, 0),
        }
    }
}

bitflags::bitflags! {
    /// What the compiler may assume about the calls of a [`HostFunction`]. The runtime trusts these flags.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub struct HostFlags: u32 {
        /// A call whose result is unused can be dropped, and its error with it.
        const DISCARD = HOST_FLAG_DISCARD;
        /// A call has no effect that another call with this flag could see, so they can run in any order.
        const REORDER = HOST_FLAG_REORDER;
    }
}

/// The arguments of a call of a [`HostFunction`]. They stay on the stack while the function runs, so whatever it calls, they stay
/// valid.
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

/// What a [`HostFunction`] returns. What it pushed is popped after that, so it does not have to clean up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply {
    /// The call returns the value at this slot.
    Value(Slot),
    /// The call returns this value. Faster than [`Reply::Value`], since the function pushes nothing:
    ///
    /// ```
    /// use ragwort::host::{Args, Failure, Host, Immediate, Reply};
    ///
    /// /// `(rg/host blank? text)`
    /// fn is_blank(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    ///     let text = host.read_string(args.at(0)?)?;
    ///     Ok(Reply::Immediate(Immediate::from(text.trim().is_empty())))
    /// }
    /// ```
    Immediate(Immediate),
    /// The call becomes a call of a script's procedure, and returns what that returns. The arguments are the top `nargs` slots, the last
    /// one on top, and the procedure is in the slot below them:
    ///
    /// ```
    /// use ragwort::host::{Args, Failure, Host, Reply};
    ///
    /// /// `(rg/host greet handler)` becomes `(handler "hello" 3)`.
    /// fn greet(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    ///     host.base_mut().push_slot(args.at(0)?)?;
    ///     host.push_string("hello")?;
    ///     host.push_integer(3)?;
    ///     Ok(Reply::TailCall { nargs: 2 })
    /// }
    /// ```
    TailCall { nargs: u32 },
    /// The coroutine that called the function yields the top `nargs` slots, the last value on top, as `co/yield` does. They go to
    /// whoever resumed it: a script, or the host as [`Resumed::Yielded`](crate::host::Resumed::Yielded). What it is resumed with is the
    /// result of the call.
    ///
    /// ```
    /// use std::cell::RefCell;
    ///
    /// use ragwort::host::{Args, Failure, Host, Immediate, Reply};
    ///
    /// /// `(rg/host next-line lines)` yields the number of lines that are left and the next line.
    /// fn next_line(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    ///     let lines = host.read_external::<RefCell<Vec<String>>>(args.at(0)?)?;
    ///     let Some(line) = lines.borrow_mut().pop() else { return Ok(Reply::Immediate(Immediate::from(false))) };
    ///     host.push_integer(lines.borrow().len() as i64)?;
    ///     host.push_string(&line)?;
    ///     Ok(Reply::Yield { nargs: 2 })
    /// }
    /// ```
    ///
    /// Raises `no-coroutine` on the main coroutine, and `not-pending` on one that is closing.
    Yield { nargs: u32 },
    /// The top `nargs` slots go to the host as [`Resumed::HostYielded`](crate::host::Resumed::HostYielded), past every script that
    /// resumed a coroutine on the way: the coroutine that the host resumed waits, with all those that it resumed. The host resumes that
    /// one with [`Host::resume`], and the values are the result of the call. [`Host::resume_error`] raises an error there instead.
    ///
    /// ```
    /// use std::cell::RefCell;
    ///
    /// use ragwort::host::{Args, Failure, Host, Reply};
    ///
    /// /// The names of the users that scripts wait for.
    /// #[derive(Default)]
    /// struct Requests(RefCell<Vec<String>>);
    ///
    /// /// `(rg/host fetch-user requests name)` returns the user, once the host has it.
    /// fn fetch_user(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    ///     let requests = host.read_external::<Requests>(args.at(0)?)?;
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

/// Why a [`HostFunction`] failed.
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
    /// script. May collect. Leaves values on the stack, so it is only for a [`HostFunction`] that returns the failure.
    pub fn failure(&mut self, message: &str, irritants: &[Slot]) -> Result<Failure, Fault> {
        Ok(Failure::Raise(self.new_error_above(ErrorKind::Error, Some(message), irritants, &[])?))
    }

    /// Spends `units` units of work, of which one unit of fuel has
    /// [`WORK_PER_FUEL`](ragwort_wasm_engine::layout::WORK_PER_FUEL). A [`HostFunction`] calls it for work that grows with its arguments.
    /// Fails with [`Fault::OutOfFuel`] if fewer are left, and spends those.
    pub fn spend_work(&mut self, units: u64) -> Result<(), Fault> {
        self.base.spend_work(units)
    }
}

/// The host functions of one runtime. Each one's number is its position over all tables, in order.
#[derive(Default)]
pub struct Functions {
    all: Vec<&'static HostFunction>,
    /// The functions of a fixed number of arguments, which compiled code imports by name.
    typed: Vec<TypedImport>,
    /// The number of the function at each position of `typed`.
    typed_numbers: Vec<u32>,
}

impl Functions {
    pub fn new(tables: &[&'static [HostFunction]]) -> Self {
        let mut functions = Self::default();
        // An engine refuses two imports of one name. The runtime refuses the functions then, and says which name it is.
        let mut names = HashSet::new();
        for function in tables.iter().copied().flatten() {
            let first = names.insert(function.name);
            if let Arity::Exactly(arity) = function.arity
                && first
                && arity <= MAX_FLAT_HOST
            {
                functions.typed.push(TypedImport { name: function.name.to_string(), arity });
                functions.typed_numbers.push(functions.all.len() as u32);
            }
            functions.all.push(function);
        }
        functions
    }

    pub fn typed(&self) -> &[TypedImport] {
        &self.typed
    }

    /// Returns the number of the function at `position` of [`Functions::typed`].
    pub fn typed_number(&self, position: usize) -> Option<u32> {
        self.typed_numbers.get(position).copied()
    }

    /// Returns the function of number `number`.
    pub fn get(&self, number: u32) -> Option<&'static HostFunction> {
        self.all.get(number as usize).copied()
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
        match u32::try_from(clash).ok().and_then(|number| self.get(number)) {
            Some(function) => Err(EngineError::HostName(function.name)),
            None => Err(EngineError::Start(status.saturating_neg())),
        }
    }

    /// Pushes the vector that `gc_set_hosts` takes, with all functions as one library.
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
