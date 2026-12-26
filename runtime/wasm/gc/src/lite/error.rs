//! Raises: the error objects that operations make, and the search for a guard.

use super::*;
use crate::coroutines::records;

impl<'gc> Machine<'_, 'gc> {
    /// Returns the raise for a call that wants `want` values, which is a number, and gets another number of them.
    pub(super) fn wrong_count(&self, want: u8) -> Stop<'gc> {
        let fault = if want == 1 {
            Fault::ValueCount
        } else {
            Fault::Arity
        };
        self.fault(fault)
    }

    /// Raises `raised` as [`Next::Raise`] says. Goes on in the handler of the nearest guard, also in a program that waits for this one.
    #[cold]
    #[inline(never)]
    pub(super) fn catch(&mut self, mut base: usize, mut at: Option<usize>, raised: Value<'gc>) -> Run<'gc, Next<'gc>> {
        self.open_end = 0;
        loop {
            if let Some(at) = at {
                let frame = self.frame(base).map_err(Stop::status)?;
                for guard in &frame.body.guards {
                    if (guard.start as usize..guard.end as usize).contains(&at) {
                        frame.set(guard.caught, raised);
                        return Ok(Next::Run(frame, guard.handler as usize));
                    }
                }
            }
            let (next, distance) = Self::split(self.slots[base - 1].get());
            if next != 0 {
                (base, at) = (base - distance, Some(next - 1));
            } else if distance != 0 {
                // A finalizer raised this. It takes the place of the outcome, and the other finalizers do not run.
                (base, at) = (base - distance, None);
            } else if self.stacks.current == self.home {
                return Ok(Next::Finished(Finished::Raised(raised.to_bits())));
            } else {
                match self.failed_coroutine(raised)? {
                    Next::Raise { base: waiting, .. } => (base, at) = (waiting, None),
                    next => return Ok(next),
                }
            }
        }
    }

    /// Returns the raise of an error object made with `made`.
    pub(super) fn raise(made: Result<Value<'gc>, i32>) -> Stop<'gc> {
        match made {
            Ok(condition) => Stop::Raise(condition),
            Err(status) => Stop::status(status),
        }
    }

    #[cold]
    #[inline(never)]
    pub(super) fn fault(&self, fault: Fault) -> Stop<'gc> {
        Self::raise(records::blamed_condition(self.mc, fault, None, Value::NULL))
    }

    /// Returns the raise for a call of `procedure` that cannot be made.
    #[cold]
    #[inline(never)]
    pub(super) fn refused(&self, fault: Fault, procedure: Value<'gc>, count: usize) -> Stop<'gc> {
        let pairs = Pairs::new(self.mc);
        let irritants = if fault == Fault::Arity {
            pairs.list(&[procedure, Value::fixnum(count as i64).unwrap_or(Value::FALSE)])
        } else {
            pairs.list(&[procedure])
        };
        match irritants {
            Ok(irritants) => Self::raise(records::blamed_condition(self.mc, fault, None, irritants)),
            Err(error) => error.into(),
        }
    }

    /// Returns the stop for a failure of `intrinsic` on `args`.
    #[cold]
    #[inline(never)]
    pub(super) fn failed(&self, intrinsic: Intrinsic, fault: Fault, args: &[Value<'gc>]) -> Stop<'gc> {
        if fault == Fault::OutOfMemory {
            return Stop::Exit(Exit::Full);
        }
        if fault == Fault::OutOfFuel {
            return Stop::Exit(Exit::Fatal(ERR_OUT_OF_WORK));
        }
        let mut bits = Vec::with_capacity(args.len());
        for arg in args {
            bits.push(arg.to_bits());
        }
        crate::intrinsics::note_inline_failure(intrinsic, fault, &bits);
        Self::raise(records::code_condition(self.mc, crate::code(fault)))
    }
}
