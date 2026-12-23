//! Running a host function for the compiled code that calls it. See
//! `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.

use ragwort_wasm_engine::layout::{
    HOST_STATUS_CO_YIELD, HOST_STATUS_FAULT, HOST_STATUS_HOST_YIELD, HOST_STATUS_RAISE, HOST_STATUS_TAIL_CALL, HOST_STATUS_VALUE,
    VALUE_VOID,
};

use crate::host::base::{Export, Slot, Word};
use crate::host::functions::{Args, Failure, Functions, Reply};
use crate::host::{Fault, Host};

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

/// A call of host function `number` of `functions`.
pub struct Call<'f> {
    pub functions: &'f Functions,
    pub number: u32,
}

impl Call<'_> {
    /// Runs the function on the arguments `args`, which are not on the stack yet.
    pub fn typed(&self, host: &mut Host<'_>, args: &[u64]) -> Answer {
        let answer = self.typed_above(host, args);
        Self::settle(host, answer)
    }

    fn typed_above(&self, host: &mut Host<'_>, args: &[u64]) -> Result<Answer, Fault> {
        let first = host.base.push_call(args)?;
        let fault = match self.run(host, first, args.len() as u32) {
            Ok(Outcome::Slot(status, value)) => match host.base.pop_result(first, value) {
                Ok(word) => return Ok(Answer { status, word }),
                Err(fault) => fault,
            },
            Ok(Outcome::Word(status, word)) => {
                host.base.pop_to(first)?;
                return Ok(Answer { status, word });
            }
            Ok(Outcome::Stack(answer)) => return Ok(answer),
            Err(fault) => fault,
        };
        host.base.pop_to(first)?;
        Err(fault)
    }

    /// Runs the function on the top `count` slots, which start at `first`, and leaves the word of the answer there in their place. Returns
    /// the status. A fault leaves the arguments.
    pub fn on_stack(&self, host: &mut Host<'_>, first: Slot, count: u32) -> i32 {
        let answer = self.on_stack_above(host, first, count);
        Self::settle(host, answer).status
    }

    fn on_stack_above(&self, host: &mut Host<'_>, first: Slot, count: u32) -> Result<Answer, Fault> {
        if count == 0 {
            // Makes room for the answer while nothing has to be kept.
            let room = host.base.push_args(&[Word::from_bits(VALUE_VOID)])?;
            host.base.pop_to(room)?;
        }
        host.spend_work(1)?;
        let ran = match self.run(host, first, count) {
            Ok(Outcome::Slot(status, value)) => host.base.slot(value).map(|value| (status, value.word())),
            Ok(Outcome::Word(status, word)) => Ok((status, word)),
            Ok(Outcome::Stack(answer)) => return Ok(answer),
            Err(fault) => Err(fault),
        };
        match ran {
            Ok((status, word)) => {
                host.base.set_top(first, word)?;
                Ok(Answer { status, word })
            }
            Err(fault) => {
                host.base.pop_to(first.above(count))?;
                Err(fault)
            }
        }
    }

    /// Runs the function on the `count` slots from `first`, and leaves what it pushed on the stack.
    fn run(&self, host: &mut Host<'_>, first: Slot, count: u32) -> Result<Outcome, Fault> {
        let function = self.functions.get(self.number).ok_or(Fault::Malformed)?;
        let fault = match (function.run)(host, Args::new(first, count)) {
            Ok(Reply::Value(value)) => return Ok(Outcome::Slot(HOST_STATUS_VALUE, value)),
            Ok(Reply::Immediate(value)) => return Ok(Outcome::Word(HOST_STATUS_VALUE, value.word())),
            Ok(Reply::TailCall { nargs }) => return Self::call(host, first, nargs),
            Ok(Reply::Yield { nargs }) => return Self::yielded(host, HOST_STATUS_CO_YIELD, first, nargs),
            Ok(Reply::HostYield { nargs }) => return Self::yielded(host, HOST_STATUS_HOST_YIELD, first, nargs),
            Err(Failure::Raise(raised)) => return Ok(Outcome::Slot(HOST_STATUS_RAISE, raised)),
            Err(Failure::Fault(fault)) => fault,
        };
        if fault.ends_run() {
            return Err(fault);
        }
        let error = host.base.call_value(Export::HostFault, &[u64::from(self.number), fault.kind() as u64])?.word();
        Ok(Outcome::Word(HOST_STATUS_RAISE, error))
    }

    /// Returns the answer for a call of the procedure below the top `nargs` slots with the values in them. They move down to `first`, so that
    /// a loop of such calls does not grow the stack.
    fn call(host: &mut Host<'_>, first: Slot, nargs: u32) -> Result<Outcome, Fault> {
        host.base.move_down(first, nargs.saturating_add(1))?;
        host.base.set_value_count(nargs)?;
        Ok(Outcome::Stack(Answer { status: HOST_STATUS_TAIL_CALL, word: host.base.slot(first)?.word() }))
    }

    /// Returns the answer that yields the top `nargs` slots. They move down to `first`, as for a call.
    fn yielded(host: &mut Host<'_>, status: i32, first: Slot, nargs: u32) -> Result<Outcome, Fault> {
        host.base.move_down(first, nargs)?;
        host.base.set_value_count(nargs)?;
        Ok(Outcome::Stack(Answer { status, word: Word::from_bits(VALUE_VOID) }))
    }

    /// Turns a fault into the answer that raises it, or that ends the run.
    fn settle(host: &mut Host<'_>, answer: Result<Answer, Fault>) -> Answer {
        let fault = match answer {
            Ok(answer) => return answer,
            Err(fault) => fault,
        };
        // Compiled code takes a status word of 0 as `malformed`, so a failed write still ends the run.
        let _written = host.base.set_last_status(-(fault.kind() as i32 + 2));
        Answer { status: HOST_STATUS_FAULT, word: Word::from_bits(0) }
    }
}
