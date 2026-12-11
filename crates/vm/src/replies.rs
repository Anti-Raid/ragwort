//! Reply operations that call a procedure and go on when it returns. See [`Reply::CallThen`].
//!
//! The call is made in the outer loop. A [`Native`](crate::objects::Native) record of kind [`Kind::Reply`] is pushed first, as the
//! place that the procedure returns to. It holds the index of the operation to go on with, and the state. When the procedure
//! returns, the record runs that operation with the state and the returned values, and handles its reply.
//!
//! The record also holds the index of the operation that the program called. A fault of an operation that goes on is reported
//! as a fault of that one, with the values that the procedure returned: a program wrote that call, and never the later ones.

use ragwort_types::gc::Value;
use ragwort_types::pair::Pairs;

use crate::frame::ARGS;
use crate::intrinsics::OpFns;
use crate::machine::{Outer, Step, Then};
use crate::passed::Passed;
use crate::frame::MAX_ARGS;
use crate::wind::Kind;
use crate::{Fault, HostArgs, HostContext, Reply};

impl<'gc> Outer<'_, 'gc> {
    /// Makes the call of a [`Reply::CallThen`]. The operation at `index` replied with it, to a call at register `base`. The
    /// registers from `base` hold the procedure, the list of its arguments and the state. `then` is the number of the operation to
    /// go on with, in the group of the operation at `index`. `tail` is as for [`Outer::keep`].
    pub(crate) fn call_then(&mut self, base: u8, tail: bool, index: u16, then: u16) -> Step<'gc> {
        let held = self.registers(base, 3)?;
        let (procedure, args, state) = (held.get(0), held.get(1), held.get(2));
        self.keep(base, tail)?;
        let next = self.sibling(index, then)?;
        self.push(Kind::Reply, Self::indexes(index, next)?, state)?;
        self.then(Then::Call(procedure, Passed::list(args)))
    }

    /// Returns the index of operation `number` of the group that holds the operation at `index`. Fails with [`Fault::Malformed`] if
    /// the group has no such operation: the operation at `index` named it wrongly.
    fn sibling(&self, index: u16, number: u16) -> Result<u16, Fault> {
        let running = self.groups.at(index).ok_or(Fault::Malformed)?;
        if usize::from(number) >= running.table().ops.len() {
            return Err(Fault::Malformed);
        }
        Ok(index - running.op() + number)
    }

    /// Goes on after the procedure of a [`Reply::CallThen`] returned. `record` holds two indexes, as [`indexes`] packs them. Runs
    /// the reply operation at the second one with `state` and the values in the accumulator, and returns what its reply asks for.
    ///
    /// The arguments are written to the bottom frame, which is free: the frames of the first operation's caller are on the chain.
    ///
    /// A fault of the operation is reported for the operation that the program called, with the values that the procedure
    /// returned. An operation that does not take that many values fails with [`Fault::ValueCount`].
    pub(crate) fn go_on(&mut self, record: Value<'gc>, state: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let packed = record.as_fixnum().and_then(|packed| u32::try_from(packed).ok()).ok_or(Fault::Malformed)?;
        let (called, index) = ((packed >> 16) as u16, packed as u16);
        let fp = self.segments.bottom(0)?;
        let frame = self.segments.frame(fp)?;
        frame.set(ARGS, state);
        let mut count = 1;
        if self.regs.acc == Value::VALUES {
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
        let task = self.segments.task;
        let reply = OpFns::reply(self.intrinsics, index, &mut HostContext { mc, fuel: self.fuel, task: Some(task) }, HostArgs::registers(frame, ARGS, count as u8));
        let reply = match reply {
            Ok(reply) => reply,
            Err(fault) => {
                self.replying = Some((called, self.regs.list(mc)?));
                let fault = if fault == Fault::Arity {
                    Fault::ValueCount
                } else {
                    fault
                };
                return Err(fault);
            }
        };
        Ok(match reply {
            // As in the inner loop: the marker is not a value.
            Reply::Value(Value::VALUES) => return Err(Fault::WrongType),
            Reply::Value(value) => Then::Return(value),
            Reply::Call(procedure, args) => Then::Call(procedure, Passed::list(args)),
            Reply::Raise(raised) => Then::Raise(raised),
            Reply::HostYield(values) => Then::HostYield(values),
            Reply::Yield(values) => Then::Yield(values),
            Reply::CallThen { procedure, args, then, state } => {
                let next = self.sibling(index, then)?;
                self.push(Kind::Reply, Self::indexes(called, next)?, state)?;
                Then::Call(procedure, Passed::list(args))
            }
        })
    }

    /// Packs two indexes of operations into the fixnum that a [`Kind::Reply`] record holds: `called`, the operation that the program
    /// called, and `next`, the operation to go on with.
    fn indexes(called: u16, next: u16) -> Result<Value<'gc>, Fault> {
        Value::fixnum(i64::from(called) << 16 | i64::from(next)).ok_or(Fault::Malformed)
    }
}

