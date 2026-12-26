//! The calls that are in progress, for the traceback of a raise and for the debug library.

use super::switch::Gives;
use super::*;
use crate::coroutines::records::debug::{Inspect, Request, Trace};
use crate::{WasmCoroutine, WasmCoroutineFields};

/// One step from the inside out through the calls of a program.
pub(crate) enum Step<'gc> {
    /// A function and the operation that is in progress in it.
    Call(Gc<'gc, LiteCode>, usize),
    /// Calls that a tail call replaced.
    Gap,
}

/// The calls of one program, from the inside out. A function without sites stands for no call.
#[derive(Clone, Copy)]
pub(crate) struct Calls<'gc> {
    slots: &'gc [Cell<u64>],
    /// The first register of the next frame, or the slot after the link that leads to it.
    base: usize,
    /// The operation of the frame at `base`.
    at: Option<usize>,
    /// Whether a tail call replaced the frame below the next one.
    gap: bool,
}

impl<'gc> Calls<'gc> {
    /// Returns the calls of the program with `slots`, from operation `at` of the frame at `base` on, or with no `at` from the link before
    /// slot `base` on.
    pub(super) fn new(slots: &'gc [Cell<u64>], base: usize, at: Option<usize>) -> Self {
        Calls { slots, base, at, gap: false }
    }

    /// Returns the calls of a program that waits with `top` slots in use.
    pub(crate) fn waiting(slots: &'gc [Cell<u64>], top: usize) -> Self {
        // The last slot is the link. Only a program that closes a coroutine has one more, the new body or `#f`, which no link looks like.
        let last = top.checked_sub(1).and_then(|last| slots.get(last)).map(|slot| Value::from_bits(slot.get()));
        let base = if last.is_some_and(Value::is_fixnum) {
            top
        } else {
            top.saturating_sub(1)
        };
        Self::new(slots, base, None)
    }

    /// Returns the next step, or `None` after the outermost call.
    pub(crate) fn next(&mut self, mc: &Mutation<'gc>) -> Option<Step<'gc>> {
        loop {
            if let Some(at) = self.at {
                let closure = Value::from_bits(self.slots.get(self.base.checked_sub(2)?)?.get()).downcast::<LiteClosure>(mc)?;
                let code = closure.code(mc)?;
                let gap = std::mem::take(&mut self.gap);
                if code.body(mc)?.sites.is_some() {
                    if gap {
                        return Some(Step::Gap);
                    }
                    self.at = None;
                    return Some(Step::Call(code, at));
                }
                self.at = None;
            }
            let link = self.slots.get(self.base.checked_sub(1)?)?.get();
            let (next, distance) = Machine::split(link);
            if distance == 0 {
                return None;
            }
            self.base = self.base.checked_sub(distance)?;
            self.at = next.checked_sub(1);
            self.gap = Machine::is_tail(link);
        }
    }
}

impl<'gc> Machine<'_, 'gc> {
    /// Records the calls that led to the raise of `raised`, which starts as [`Next::Raise`] says. An error object gets them at its first
    /// raise, after the calls that it was made with. For any other value, returns them, or `trace` if that has them already.
    pub(super) fn record(&self, base: usize, at: Option<usize>, raised: Value<'gc>, trace: Value<'gc>) -> Run<'gc, Value<'gc>> {
        let mc = self.mc;
        let condition = raised.downcast::<Condition>(mc);
        let held = condition.map_or(trace, |condition| condition.trace(mc));
        if Trace::is_recorded(held) {
            return Ok(trace);
        }
        let mut made = Trace::new();
        let complete = (held == Value::FALSE || made.given(mc, held).map_err(Stop::status)?) && self.record_calls(base, at, &mut made)?;
        let made = made.finish(mc, complete).map_err(Stop::status)?;
        match condition {
            Some(condition) => {
                condition.set_trace(mc, made);
                Ok(trace)
            }
            None => Ok(made),
        }
    }

    /// Adds the calls of the running program to `trace`, then those of the programs that resumed it, up to the one that the run started
    /// in. Returns `false` if the trace filled up first.
    fn record_calls(&self, base: usize, at: Option<usize>, trace: &mut Trace<'gc>) -> Run<'gc, bool> {
        let mc = self.mc;
        let mut calls = Calls::new(self.slots, base, at);
        let mut owner = self.stacks.current;
        loop {
            while let Some(step) = calls.next(mc) {
                mc.spend_work(1)?;
                let added = match step {
                    Step::Call(code, at) => trace.call(Value::object(mc, code), at),
                    Step::Gap => trace.gap(),
                };
                if !added {
                    return Ok(false);
                }
            }
            if owner == self.home {
                return Ok(true);
            }
            let co = Value::from_bits(owner).downcast::<WasmCoroutine>(mc).ok_or(Stop::malformed())?;
            let resumer = co.resumer(mc);
            let (slots, top) = self.away(resumer)?;
            calls = Calls::waiting(slots, top);
            owner = resumer.to_bits();
        }
    }

    /// Runs `op`, a debug request with its arguments from slot `at + 2` up. Its link is written.
    pub(super) fn inspect(&mut self, op: Op, at: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let base = at + 2;
        let (name, count, want) = match op {
            Op::DebugInfo { count, want, .. } => ("info", count as usize, want),
            Op::DebugTraceback { count, want, .. } => ("traceback", count as usize, want),
            _ => return Err(Stop::malformed()),
        };
        let (next, distance) = Self::split(self.slots[at + 1].get());
        let tail = want == WANT_TAIL;
        let place = if tail {
            None
        } else {
            next.checked_sub(1)
        };
        let mut args = Vec::with_capacity(count);
        for slot in &self.slots[base..base + count] {
            args.push(Value::from_bits(slot.get()));
        }
        let calls = Calls::new(self.slots, base - distance, place);
        let inspect = Inspect { mc, stacks: self.stacks, request: Request { name, site: Value::FALSE, tail, calls: Some(calls) } };
        let made = if name == "info" {
            inspect.info(&args)
        } else {
            inspect.traceback(&args).map(|text| vec![text])
        };
        let values = match made {
            Ok(values) => values,
            Err(fault @ (Fault::OutOfMemory | Fault::OutOfFuel)) => return Err(Stop::status(code(fault))),
            Err(fault) => return Err(self.fault(fault)),
        };
        if let Some(raised) = self.misfit(self.slots, base, values.len())? {
            return Err(Stop::Raise(raised));
        }
        self.reserve(base + count, values.len())?;
        self.deliver(base, values.len(), values.into_iter().map(Value::to_bits), Gives::Returned)
    }
}
