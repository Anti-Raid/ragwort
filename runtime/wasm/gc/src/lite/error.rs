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
    ///
    /// If memory runs out, `raise` is where the raise goes on after a collection.
    #[cold]
    #[inline(never)]
    pub(super) fn catch(&mut self, raise: &mut Raise<'gc>) -> Run<'gc, Next<'gc>> {
        self.open_end = 0;
        let raised = raise.raised;
        let (mut base, mut at) = (raise.base, raise.at);
        loop {
            if let Some(at) = at {
                let frame = self.frame(base).map_err(Stop::status)?;
                for guard in &frame.body.guards {
                    if (guard.start as usize..guard.end as usize).contains(&at) {
                        let is_error = raised.downcast::<Condition>(self.mc).is_some();
                        if guard.traced && (is_error || guard.takes_trace) {
                            raise.trace = self.record(raise.base, raise.at, raised, raise.trace)?;
                        }
                        if guard.takes_trace {
                            self.stacks.raise_trace = raise.trace.to_bits();
                        }
                        self.slots[base + guard.caught as usize].set(raised.to_bits());
                        return Ok(Next::Run(frame, guard.handler as usize));
                    }
                }
            }
            let (next, distance) = Self::split(self.slots[base - 1].get());
            if next != 0 {
                (base, at) = (base - distance, Some(next - 1));
                continue;
            }
            // The frames up to here are left, so the calls are recorded now.
            raise.trace = self.record(raise.base, raise.at, raised, raise.trace)?;
            if distance != 0 {
                // A finalizer raised this. It takes the place of the outcome, and the other finalizers do not run.
                (base, at) = (base - distance, None);
            } else if self.stacks.current == self.home {
                self.stacks.raise_trace = raise.trace.to_bits();
                return Ok(Next::Finished(Finished::Raised(raised.to_bits())));
            } else {
                match self.failed_coroutine(raised, raise.trace)? {
                    Next::Raise(next) => (base, at) = (next.base, None),
                    next => return Ok(next),
                }
            }
            (raise.base, raise.at) = (base, at);
        }
    }

    /// Does [`Machine::catch`]. A stress build collects before each raise, except for one that goes on after a collection, which `goes_on`
    /// says and which this clears.
    pub(super) fn catch_or_stress(&mut self, raise: &mut Raise<'gc>, goes_on: &mut bool) -> Run<'gc, Next<'gc>> {
        if cfg!(feature = "stress") && !std::mem::take(goes_on) {
            return Err(Stop::Exit(Exit::Due));
        }
        self.catch(raise)
    }

    /// Returns the stop for operation `at` of the frame at `base`, which raises the value in slot `from` again. Its trace is in the next slot.
    #[cold]
    #[inline(never)]
    pub(super) fn raise_again(&mut self, base: usize, at: usize, from: usize) -> Stop<'gc> {
        let (raised, trace) = (Value::from_bits(self.slots[from].get()), Value::from_bits(self.slots[from + 1].get()));
        self.go_to(Next::Raise(Raise { base, at: Some(at), raised, trace }))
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
