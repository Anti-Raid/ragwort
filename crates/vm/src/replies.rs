//! Reply operations that call a procedure and go on when it returns. See [`Reply::CallThen`].
//!
//! The call is made in the outer loop. A [`Native`](crate::objects::Native) record of kind [`Kind::Reply`] is pushed first, as the
//! place that the procedure returns to. It holds the index of the operation to go on with, and the state. When the procedure
//! returns, the record runs that operation with the state and the returned values, and handles its reply.
//!
//! The record also holds the index of the operation that the program called. A fault of an operation that goes on is reported
//! as a fault of that one, with the values that the procedure returned: a program wrote that call, and never the later ones.
//!
//! A [`Reply::TryCallThen`] pushes a record of kind [`Kind::TryReply`] instead. It also holds the number of a third operation and
//! the winders of the call. A raise stops at it as at a guard, and that operation runs with the state and the raised value.

use ragwort_types::gc::{Gc, Value};
use ragwort_types::pair::{Pair, Pairs};

use crate::frame::ARGS;
use crate::machine::Called;
use crate::outer::{Outer, Step, Then};
use crate::passed::Passed;
use crate::frame::MAX_ARGS;
use crate::wind::Kind;
use crate::objects::{Native, NativeFields, TaskFields};
use crate::{Fault, HostArgs, HostContext, Reply};

impl<'gc> Outer<'_, 'gc> {
    /// Makes the call of a [`Reply::CallThen`]. The operation at `index` replied with it, to a call at register `base`. The
    /// registers from `base` hold the procedure, the list of its arguments and the state. `then` is the number of the operation to
    /// go on with, in the group of the operation at `index`. `tail` is as for [`Outer::keep`]. `catch` is the number of the
    /// operation that catches a raise, for a [`Reply::TryCallThen`].
    pub(crate) fn call_then(&mut self, base: u8, tail: bool, index: u16, then: u16, catch: Option<u16>) -> Step<'gc> {
        let held = self.registers(base, 3)?;
        let (procedure, args, state) = (held.get(0), held.get(1), held.get(2));
        self.keep(base, tail)?;
        self.push_then(index, index, then, catch, state)?;
        self.trampoline(Then::Call(procedure, Passed::list(args)))
    }

    /// Pushes the record that the procedure of a [`Reply::CallThen`] or [`Reply::TryCallThen`] returns to. The operation at `index`
    /// replied, and `called` is the operation that the program called. `then` and `catch` are numbers of operations in the group
    /// of the operation at `index`.
    fn push_then(&self, called: u16, index: u16, then: u16, catch: Option<u16>, state: Value<'gc>) -> Result<(), Fault> {
        let next = self.sibling(index, then)?;
        let Some(catch) = catch else { return self.push(Kind::Reply, Self::indexes(called, next)?, state) };
        let caught = self.sibling(index, catch)?;
        let packed = Value::fixnum(i64::from(called) << 32 | i64::from(next) << 16 | i64::from(caught)).ok_or(Fault::Malformed)?;
        // The record catches only while the task is inside the winders of the call. See `Chains::catcher_in`.
        let mc = self.mc();
        let held = Pairs::new(mc).cons(packed, self.task().winders(mc))?.value(mc);
        self.push(Kind::TryReply, held, state)
    }

    /// Returns the three indexes that a [`Kind::TryReply`] record holds in `held`: the operation that the program called, the
    /// operation to go on with, and the operation that catches.
    fn try_indexes(&self, held: Value<'gc>) -> Result<(u16, u16, u16), Fault> {
        let packed = Pair::of(held).and_then(|pair| pair.head(self.mc()).as_fixnum()).and_then(|packed| u64::try_from(packed).ok()).ok_or(Fault::Malformed)?;
        Ok(((packed >> 32) as u16, (packed >> 16) as u16, packed as u16))
    }

    /// Goes on after the procedure of a [`Reply::TryCallThen`] returned. See [`Outer::go_on`].
    pub(crate) fn go_on_try(&mut self, held: Value<'gc>, state: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let (called, next, _) = self.try_indexes(held)?;
        self.run_then(called, next, state, None)
    }

    /// Runs the operation that catches for the [`Kind::TryReply`] record `record`, with the state and `raised`. The chain is cut
    /// below the record already, and the `after` thunks have run.
    pub(crate) fn caught(&mut self, record: Gc<'gc, Native>, raised: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let (called, _, caught) = self.try_indexes(record.a(mc))?;
        self.run_then(called, caught, record.b(mc), Some(raised))
    }

    /// Returns the index of operation `number` of the group that holds the operation at `index`. Fails with [`Fault::Malformed`] if
    /// the group has no such operation: the operation at `index` named it wrongly.
    ///
    /// No operation has one until host calls replace intrinsic groups.
    fn sibling(&self, _index: u16, _number: u16) -> Result<u16, Fault> {
        Err(Fault::Malformed)
    }

    /// Goes on after the procedure of a [`Reply::CallThen`] returned. `record` holds two indexes, as [`indexes`] packs them. Runs
    /// the reply operation at the second one with `state` and the values in the accumulator, and returns what its reply asks for.
    ///
    /// The arguments are written to the bottom frame, which is free: the frames of the first operation's caller are on the chain.
    ///
    /// A fault of the operation is reported for the operation that the program called, with the values that the procedure
    /// returned. An operation that does not take that many values fails with [`Fault::ValueCount`].
    pub(crate) fn go_on(&mut self, record: Value<'gc>, state: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let packed = record.as_fixnum().and_then(|packed| u32::try_from(packed).ok()).ok_or(Fault::Malformed)?;
        let (called, index) = ((packed >> 16) as u16, packed as u16);
        self.run_then(called, index, state, None)
    }

    /// Runs the reply operation at `index` with `state`, then `raised` if there is one, or else the values in the accumulator.
    /// Returns what its reply asks for. `called` is the operation that the program called. See [`Outer::go_on`].
    fn run_then(&mut self, called: u16, index: u16, state: Value<'gc>, raised: Option<Value<'gc>>) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let fp = self.segments.bottom(0)?;
        let frame = self.segments.frame(fp)?;
        frame.set(ARGS, state);
        let mut count = 1;
        if let Some(raised) = raised {
            frame.set(ARGS + 1, raised);
            count = 2;
        } else if self.regs.acc == Value::VALUES {
            for value in Pairs::new(mc).elements(self.regs.values) {
                // An operation takes no more arguments than a procedure does.
                if count >= MAX_ARGS {
                    return Err(Fault::Arity);
                }
                frame.set(ARGS + count as u8, value);
                count += 1;
            }
        } else {
            frame.set(ARGS + 1, self.regs.acc);
            count = 2;
        }
        let reply = HostReplies::run(index, &mut HostContext { mc, fuel: self.fuel }, HostArgs::registers(frame, ARGS, count as u8));
        let reply = match reply {
            Ok(reply) => reply,
            Err(fault) => {
                let values = match raised {
                    Some(raised) => Pairs::new(mc).cons(raised, Value::NULL)?.value(mc),
                    None => self.regs.list(mc)?,
                };
                self.replying = Some((called, values));
                let fault = if fault == Fault::Arity {
                    Fault::ValueCount
                } else {
                    fault
                };
                return Err(fault);
            }
        };
        // The arguments wait in the bottom frame. Its window stays on the stack while the machine waits.
        if let Reply::HostCall = reply {
            return Ok(Then::HostCall(Called { index, called, fp, base: ARGS, len: count as u8, tail: false, kept: true }));
        }
        self.reply_then(called, index, reply)
    }

    /// Returns what `reply` asks for, the reply of the operation at `index`. `called` is the operation that the program called,
    /// which a record of a [`Reply::CallThen`] names. A [`Reply::HostCall`] needs the place of its arguments, so callers handle
    /// it first, and here it fails with [`Fault::WrongType`].
    pub(crate) fn reply_then(&mut self, called: u16, index: u16, reply: Reply<'gc>) -> Result<Then<'gc>, Fault> {
        Ok(match reply {
            // As in the inner loop: the marker is not a value.
            Reply::Value(Value::VALUES) => return Err(Fault::WrongType),
            Reply::Value(value) => Then::Return(value),
            Reply::Call(procedure, args) => Then::Call(procedure, Passed::list(args)),
            Reply::Raise(raised) => Then::Raise(raised),
            Reply::HostYield(values) => Then::HostYield(values),
            Reply::Yield(values) => Then::Yield(values),
            Reply::CallThen { procedure, args, then, state } => {
                self.push_then(called, index, then, None, state)?;
                Then::Call(procedure, Passed::list(args))
            }
            Reply::TryCallThen { procedure, args, then, catch, state } => {
                self.push_then(called, index, then, Some(catch), state)?;
                Then::Call(procedure, Passed::list(args))
            }
            Reply::HostCall => return Err(Fault::WrongType),
        })
    }

    /// Applies the host's answer to the host call `call`. See [`Machine::answer`](crate::Machine::answer).
    ///
    /// A fault is reported for the operation that the program called, as one of an operation that goes on after a call is.
    pub(crate) fn answer(&mut self, call: Called, reply: Reply<'gc>) -> Step<'gc> {
        // The run ended in the caller's frame, as a pause does. A value returns there, as a reply in the loop does.
        if !call.kept
            && !call.tail
            && let Reply::Value(value) = reply
            && value != Value::VALUES
        {
            self.regs.acc = value;
            return Ok(None);
        }
        if !call.kept {
            self.keep(call.base, call.tail)?;
        }
        self.tailed = call.tail;
        self.replying = Some((call.called, Value::NULL));
        let then = self.reply_then(call.called, call.index, reply)?;
        self.trampoline(then)
    }

    /// Packs two indexes of operations into the fixnum that a [`Kind::Reply`] record holds: `called`, the operation that the program
    /// called, and `next`, the operation to go on with.
    fn indexes(called: u16, next: u16) -> Result<Value<'gc>, Fault> {
        Value::fixnum(i64::from(called) << 16 | i64::from(next)).ok_or(Fault::Malformed)
    }
}

/// Runs the reply operations: the host calls that reply with a [`Reply`].
pub(crate) struct HostReplies;

impl HostReplies {
    /// Runs the reply operation at `index` on `args`.
    ///
    /// Fails with [`Fault::Malformed`], because no operation replies until host calls replace intrinsic groups.
    pub(crate) fn run<'gc>(_index: u16, _cx: &mut HostContext<'_, 'gc>, _args: HostArgs<'_, 'gc>) -> Result<Reply<'gc>, Fault> {
        Err(Fault::Malformed)
    }
}
