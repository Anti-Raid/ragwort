//! Running a host function for the compiled code that calls it. See
//! `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.

use ragwort_wasm_engine::layout::{
    HOST_STATUS_CO_YIELD, HOST_STATUS_FAULT, HOST_STATUS_HOST_YIELD, HOST_STATUS_RAISE, HOST_STATUS_TAIL_CALL, HOST_STATUS_VALUE,
    VALUE_VOID,
};

use crate::host::base::{BaseHost, Export, GcRef, MemoryView, Slot, Word};
use crate::host::functions::{Args, Failure, Reply, Run};
use crate::host::{Externals, Fault, Host, Roots};

/// What compiled code gets from a call of a host function: a status, and a word that depends on it.
///
/// With `HOST_STATUS_TAIL_CALL` the word is the procedure to call. It is also on the stack, where the call's arguments were, and the
/// arguments for it are above it. With `HOST_STATUS_CO_YIELD` and `HOST_STATUS_HOST_YIELD` the yielded values are there, and the word
/// says nothing.
pub struct Answer {
    status: i32,
    word: Word,
}

impl Answer {
    /// Returns the answer as the results of a typed import.
    pub fn results(self) -> (i32, i64) {
        (self.status, self.word.bits() as i64)
    }
}

/// What a host function left for the compiled code that called it.
enum Outcome {
    /// A status, and the slot of its word, which is still on the stack.
    Slot(i32, Slot),
    /// A status, and its word, which nothing keeps alive.
    Word(i32, Word),
    /// An answer whose values stay on the stack.
    Stack(Answer),
}

/// A call of a host function, which the function gets.
///
/// - [`HostCall::values`] reads the arguments where compiled code passed them.
/// - [`HostCall::host`] ends the call's hold on the arguments, and returns the [`Host`]: a collection may free them from then on.
/// - [`HostCall::push_args`] pushes the arguments, which keeps them alive, and returns the [`Host`] with their slots.
///
/// The first is the fastest and the last the slowest. The arguments are any values: a call checks and converts none of them.
///
/// ```
/// use std::cell::RefCell;
/// use std::rc::Rc;
///
/// use ragwort::host::{Failure, HostCall, Immediate, Reply};
///
/// /// `(rg/host send outbox text)` adds to the messages that a script sends.
/// fn send(call: HostCall<'_>) -> Result<Reply, Failure> {
///     let (mut host, args) = call.push_args()?;
///     let outbox: Rc<RefCell<Vec<String>>> = host.read_external(args.at(0)?)?;
///     let text = host.read_string(args.at(1)?)?;
///     if text.len() > 2000 {
///         return Err(host.failure("message is too long", &[args.at(1)?])?);
///     }
///     outbox.borrow_mut().push(text);
///     Ok(Reply::Immediate(Immediate::VOID))
/// }
/// ```
///
/// A call spends one unit of work: when the function first asks for its arguments or the host, or when it returns.
///
/// The function can load and run code on another coroutine with [`Host::load`], [`Host::run_on`] and [`Host::resume`]. That code shares the
/// fuel of the run that called the function. If it yields, the function gets the values, and can resume it later. On the coroutine that
/// called the function, these fail with [`Fault::Busy`]: [`Reply::TailCall`] calls a script's procedure there, in the function's place,
/// and [`Reply::Yield`] and [`Reply::HostYield`] suspend it.
///
/// ```
/// use ragwort::host::{Failure, HostCall, Immediate, Reply, Resumed};
///
/// /// `(rg/host try handler event)` returns what `(handler event)` returns, or the report of its error.
/// fn try_handler(call: HostCall<'_>) -> Result<Reply, Failure> {
///     let (mut host, args) = call.push_args()?;
///     let co = host.new_coroutine()?;
///     match host.run_on(&co, args.at(0)?, &[args.at(1)?])? {
///         Resumed::Returned(values) => {
///             let values = host.push_root(&values)?;
///             match host.read_list(values)?.first() {
///                 Some(value) => Ok(Reply::Value(host.push_root(value)?)),
///                 None => Ok(Reply::Immediate(Immediate::VOID)),
///             }
///         }
///         Resumed::Raised(raised) => {
///             let message = host.render_raised(&raised)?;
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
pub struct HostCall<'c> {
    base: BaseHost<'c>,
    roots: &'c Roots,
    externals: &'c Externals,
    /// How many runs of code are under way.
    runs: u32,
    args: Passed<'c>,
    progress: &'c mut Progress,
}

/// Where the arguments of a [`HostCall`] are.
#[derive(Clone, Copy)]
enum Passed<'c> {
    /// The parameters of an import, as value words. They are not on the stack.
    Import(&'c [u64]),
    Stack(Args),
}

/// What a host function did with its [`HostCall`].
#[derive(Default)]
struct Progress {
    /// The first slot that the call can use, once the unit of work that the call costs is spent.
    first: Option<Slot>,
}

/// The arguments of a [`HostCall`], read where they are. They borrow the call, so they cannot be used once the function has the host.
#[derive(Clone, Copy)]
pub struct Values<'h> {
    words: Words<'h>,
    memory: MemoryView<'h>,
}

#[derive(Clone, Copy)]
enum Words<'h> {
    Import(&'h [u64]),
    Stack(&'h [[u8; 8]]),
}

impl<'h> Values<'h> {
    /// Returns argument `index`, from 0. Fails with [`Fault::OutOfRange`] if the call has fewer arguments.
    #[inline]
    pub fn at(self, index: usize) -> Result<GcRef<'h>, Fault> {
        let bits = match self.words {
            Words::Import(words) => words.get(index).copied(),
            Words::Stack(slots) => slots.get(index).copied().map(u64::from_le_bytes),
        };
        Ok(GcRef::new(Word::from_bits(bits.ok_or(Fault::OutOfRange)?), self.memory))
    }

    #[inline]
    pub fn len(self) -> usize {
        match self.words {
            Words::Import(words) => words.len(),
            Words::Stack(slots) => slots.len(),
        }
    }

    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
}

impl<'c> HostCall<'c> {
    /// Returns the arguments where they are.
    // Without `always`, this is a call once two functions use it, which costs 3 to 4 ns.
    #[inline(always)]
    pub fn values(&mut self) -> Result<Values<'_>, Fault> {
        match self.args {
            Passed::Import(words) => {
                let memory = if self.progress.first.is_some() {
                    self.base.view()?
                } else {
                    let (memory, first) = self.base.enter_call()?;
                    self.progress.first = Some(first);
                    memory
                };
                Ok(Values { words: Words::Import(words), memory })
            }
            Passed::Stack(args) => {
                let (memory, slots) = self.base.slots_in_place(args.first(), args.len())?;
                Ok(Values { words: Words::Stack(slots), memory })
            }
        }
    }

    /// Returns the values that the externals of the runtime stand for.
    #[inline]
    pub fn externals(&self) -> &'c Externals {
        self.externals
    }

    /// Returns the host. It takes the call, since nothing keeps the arguments alive after that.
    #[inline]
    pub fn host(mut self) -> Result<Host<'c>, Fault> {
        if self.progress.first.is_none() {
            self.enter(&[])?;
        }
        self.into_host()
    }

    /// Returns the host, and the arguments on its stack.
    #[inline]
    pub fn push_args(mut self) -> Result<(Host<'c>, Args), Fault> {
        let args = match self.args {
            Passed::Import(words) => Args::new(self.enter(words)?, words.len() as u32),
            Passed::Stack(args) => args,
        };
        Ok((self.into_host()?, args))
    }

    /// Pushes `words` for the function of an import, and spends the unit of work if the function has not. Returns the first slot.
    #[inline]
    fn enter(&mut self, words: &[u64]) -> Result<Slot, Fault> {
        let first = self.base.push_call(words, u64::from(self.progress.first.is_none()))?;
        self.progress.first = Some(first);
        Ok(first)
    }

    #[inline]
    fn into_host(self) -> Result<Host<'c>, Fault> {
        Ok(Host::new(self.base, self.roots, self.externals)?.inside(self.runs))
    }
}

/// Runs a host function for the compiled code that calls it.
pub struct Caller<'c> {
    base: BaseHost<'c>,
    roots: &'c Roots,
    externals: &'c Externals,
    /// How many runs of code are under way.
    runs: u32,
}

impl<'c> Caller<'c> {
    #[inline]
    pub fn new(base: BaseHost<'c>, roots: &'c Roots, externals: &'c Externals, runs: u32) -> Self {
        Self { base, roots, externals, runs }
    }

    #[inline]
    fn call(&mut self, run: &Run, args: Passed<'_>, progress: &mut Progress) -> Result<Reply, Failure> {
        let Self { base, roots, externals, runs } = self;
        run(HostCall { base: base.reborrow(), roots, externals, runs: *runs, args, progress })
    }

    /// Runs `run`, the function of number `number`, on the arguments `words` of an import, and returns the import's results.
    #[inline]
    pub fn import(&mut self, words: &[u64], number: u32, run: &Run) -> (i32, i64) {
        let mut progress = Progress::default();
        let mut reply = self.call(run, Passed::Import(words), &mut progress);
        if progress.first.is_none()
            && let Err(fault) = self.base.spend_work(1)
        {
            reply = Err(Failure::Fault(fault));
        }
        if let Ok(Reply::Immediate(value)) = &reply {
            // Compiled code sets the stack to its own record when it goes on, so what the function pushed can stay.
            return (HOST_STATUS_VALUE, value.word().bits() as i64);
        }
        let answer = self.finish(progress.first, number, reply);
        self.settle(answer).results()
    }

    /// Returns the answer for `reply`, and pops the slots from `first` on unless the answer has its values there. Without `first`, the
    /// function did not ask for the arguments or the host.
    fn finish(&mut self, first: Option<Slot>, number: u32, reply: Result<Reply, Failure>) -> Result<Answer, Fault> {
        let first = match first {
            Some(first) => first,
            None => self.base.stack_top()?,
        };
        let fault = match self.outcome(number, first, reply) {
            Ok(Outcome::Slot(status, value)) => match self.base.pop_result(first, value) {
                Ok(word) => return Ok(Answer { status, word }),
                Err(fault) => fault,
            },
            Ok(Outcome::Word(status, word)) => {
                self.base.pop_to(first)?;
                return Ok(Answer { status, word });
            }
            Ok(Outcome::Stack(answer)) => return Ok(answer),
            Err(fault) => fault,
        };
        self.base.pop_to(first)?;
        Err(fault)
    }

    /// Runs `run`, the function of number `number`, on the arguments `args`, which are the top slots, and leaves the word of the answer
    /// there in their place. Returns the status. A fault leaves the arguments.
    pub fn on_stack(&mut self, args: Args, number: u32, run: &Run) -> i32 {
        let answer = self.on_stack_above(args, number, run);
        self.settle(answer).status
    }

    fn on_stack_above(&mut self, args: Args, number: u32, run: &Run) -> Result<Answer, Fault> {
        if args.is_empty() {
            // Makes room for the answer while nothing has to be kept.
            let room = self.base.push_args(&[Word::from_bits(VALUE_VOID)])?;
            self.base.pop_to(room)?;
        }
        self.base.spend_work(1)?;
        let reply = self.call(run, Passed::Stack(args), &mut Progress { first: Some(args.first()) });
        let ran = match self.outcome(number, args.first(), reply) {
            Ok(Outcome::Slot(status, value)) => self.base.slot(value).map(|value| (status, value.word())),
            Ok(Outcome::Word(status, word)) => Ok((status, word)),
            Ok(Outcome::Stack(answer)) => return Ok(answer),
            Err(fault) => Err(fault),
        };
        match ran {
            Ok((status, word)) => {
                self.base.set_top(args.first(), word)?;
                Ok(Answer { status, word })
            }
            Err(fault) => {
                self.base.pop_to(args.first().above(args.len()))?;
                Err(fault)
            }
        }
    }

    /// Returns what `reply` leaves for the compiled code. The arguments of the call start at `first`, if they are on the stack.
    #[inline]
    fn outcome(&mut self, number: u32, first: Slot, reply: Result<Reply, Failure>) -> Result<Outcome, Fault> {
        let fault = match reply {
            Ok(Reply::Value(value)) => return Ok(Outcome::Slot(HOST_STATUS_VALUE, value)),
            Ok(Reply::Immediate(value)) => return Ok(Outcome::Word(HOST_STATUS_VALUE, value.word())),
            Ok(Reply::TailCall { nargs }) => return self.tail_call(first, nargs),
            Ok(Reply::Yield { nargs }) => return self.yielded(HOST_STATUS_CO_YIELD, first, nargs),
            Ok(Reply::HostYield { nargs }) => return self.yielded(HOST_STATUS_HOST_YIELD, first, nargs),
            Err(Failure::Raise(raised)) => return Ok(Outcome::Slot(HOST_STATUS_RAISE, raised)),
            Err(Failure::Fault(fault)) => fault,
        };
        if fault.ends_run() {
            return Err(fault);
        }
        let error = self.base.call_value(Export::HostFault, &[u64::from(number), fault.kind() as u64])?.word();
        Ok(Outcome::Word(HOST_STATUS_RAISE, error))
    }

    /// Returns the answer for a call of the procedure below the top `nargs` slots with the values in them. They move down to `first`, so that
    /// a loop of such calls does not grow the stack.
    fn tail_call(&mut self, first: Slot, nargs: u32) -> Result<Outcome, Fault> {
        self.base.move_down(first, nargs.saturating_add(1))?;
        self.base.set_value_count(nargs)?;
        Ok(Outcome::Stack(Answer { status: HOST_STATUS_TAIL_CALL, word: self.base.slot(first)?.word() }))
    }

    /// Returns the answer that yields the top `nargs` slots. They move down to `first`, as for a call.
    fn yielded(&mut self, status: i32, first: Slot, nargs: u32) -> Result<Outcome, Fault> {
        self.base.move_down(first, nargs)?;
        self.base.set_value_count(nargs)?;
        Ok(Outcome::Stack(Answer { status, word: Word::from_bits(VALUE_VOID) }))
    }

    /// Turns a fault into the answer that raises it, or that ends the run.
    #[inline]
    fn settle(&mut self, answer: Result<Answer, Fault>) -> Answer {
        let fault = match answer {
            Ok(answer) => return answer,
            Err(fault) => fault,
        };
        // Compiled code takes a status word of 0 as `malformed`, so a failed write still ends the run.
        let _written = self.base.set_last_status(-(fault.kind() as i32 + 2));
        Answer { status: HOST_STATUS_FAULT, word: Word::from_bits(0) }
    }
}
