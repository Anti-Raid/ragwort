//! Raises, and the error objects that operations make.

use super::*;
use crate::coroutines::records::{self, Begin};

/// The bytes that a raise makes sure of before it changes anything.
const RAISE_ROOM: usize = 1024;

impl<'gc> Machine<'_, 'gc> {
    /// Raises `raised` in the operation at which `stopped` is, and goes on where the raise lands. If the value is raised `again`,
    /// `Stacks::raise_trace` has the calls that led to its first raise.
    #[cold]
    #[inline(never)]
    pub(super) fn raise(&mut self, stopped: &Stopped, raised: Value<'gc>, again: bool) -> Run<'gc, Next<'gc>> {
        if !self.mc.fits_before_reserve(RAISE_ROOM) {
            return Err(Stop::full());
        }
        let frame = self.frame(stopped.base).map_err(Stop::fatal)?;
        self.open_end = 0;
        self.top(stopped.base, stopped.pc, stopped.base + frame.body.registers as usize);
        self.raise_above(raised, again)
    }

    /// Raises `raised` above the top record. A stress build collects first.
    pub(super) fn raise_above(&mut self, raised: Value<'gc>, again: bool) -> Run<'gc, Next<'gc>> {
        if cfg!(feature = "stress") {
            self.stacks.window.value.set(raised.to_bits());
            self.later = Some(Go::Raise { again });
            return Err(Stop::Exit(Exit::Due));
        }
        self.jump_raise(raised, again)
    }

    /// Does the work of [`Machine::raise_above`].
    pub(super) fn jump_raise(&mut self, raised: Value<'gc>, again: bool) -> Run<'gc, Next<'gc>> {
        let begin = if again {
            Begin::RaiseAgain { value: raised.to_bits(), trace: self.stacks.raise_trace }
        } else {
            Begin::Raise(raised.to_bits())
        };
        let landed = self.stacks.begin_jump(self.mc, begin);
        self.landed(landed)
    }

    /// Returns the raise for a call that wants `want` values, which is a number, and gets another number of them.
    pub(super) fn wrong_count(&self, want: u8) -> Stop<'gc> {
        let fault = if want == 1 {
            Fault::ValueCount
        } else {
            Fault::Arity
        };
        self.fault(fault)
    }

    /// Returns the raise of an error object made with `made`.
    pub(super) fn raise_made(made: Result<Value<'gc>, i32>) -> Stop<'gc> {
        match made {
            Ok(condition) => Stop::Raise(condition),
            Err(status) => Stop::status(status),
        }
    }

    #[cold]
    #[inline(never)]
    pub(super) fn fault(&self, fault: Fault) -> Stop<'gc> {
        Self::raise_made(records::blamed_condition(self.mc, fault, None, Value::NULL))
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
            Ok(irritants) => Self::raise_made(records::blamed_condition(self.mc, fault, None, irritants)),
            Err(error) => error.into(),
        }
    }

    /// Returns the stop for a failure of `intrinsic` on `args`.
    #[cold]
    #[inline(never)]
    pub(super) fn failed(&self, intrinsic: Intrinsic, fault: Fault, args: &[Value<'gc>]) -> Stop<'gc> {
        if fault == Fault::OutOfMemory {
            return Stop::full();
        }
        if fault == Fault::OutOfFuel {
            return Stop::fatal(ERR_OUT_OF_WORK);
        }
        let mut bits = Vec::with_capacity(args.len());
        for arg in args {
            bits.push(arg.to_bits());
        }
        crate::intrinsics::note_inline_failure(intrinsic, fault, &bits);
        Self::raise_made(records::code_condition(self.mc, crate::code(fault)))
    }
}
