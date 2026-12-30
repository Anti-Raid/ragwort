//! The operations that leave the running function for something else than a call: coroutines, host functions, captures, marks and the debug
//! library. They make the frame the top record, and then do what compiled code does with the runtime's functions.

use ragwort_wasm_layout::{ContinuationKind, HOST_CO_YIELD, HOST_RAISE, HOST_TAIL_CALL, HOST_VALUE, HOST_YIELD};

use super::*;
use crate::coroutines::records::debug::{Inspect, Request};
use crate::coroutines::{DEFAULT_SLOTS, Switch, records};
use crate::marks::Marks;
use crate::{WasmCoroutine, WasmCoroutineFields};

/// The bytes that a capture makes sure of before it changes anything. The records that it copies are in addition to them.
const CAPTURE_ROOM: usize = 1024;

impl<'gc> Machine<'_, 'gc> {
    /// Runs `op`, one that has its registers as a call has them, with the first one at slot `at`. The frame at `base` goes on with operation
    /// `pc`. `one` says that it wants exactly one value.
    pub(super) fn switch(&mut self, op: Op, one: bool, base: usize, pc: usize, at: usize) -> Run<'gc, Next<'gc>> {
        let (mc, first) = (self.mc, at + HEAD);
        let open = self.open_end;
        let co = Value::from_bits(self.slots[first - 1].get());
        self.top(base, pc, at);
        if one {
            self.want_one(base);
        }
        let landed = match op {
            Op::Resume { count, .. } => {
                let value = self.lower(first, count as usize, at)?;
                self.stacks.switch(mc, Switch::Resume(co.to_bits()), value)
            }
            Op::ResumeTop { .. } => {
                let value = self.lower(first, open - first, at)?;
                self.stacks.switch(mc, Switch::Resume(co.to_bits()), value)
            }
            Op::Yield { count, .. } => {
                let value = self.lower(first, count as usize, at)?;
                self.stacks.suspend(mc, value)
            }
            Op::YieldTop { .. } => {
                let value = self.lower(first, open - first, at)?;
                self.stacks.suspend(mc, value)
            }
            Op::ResumeError { .. } => self.stacks.resume_error(mc, co, Value::from_bits(self.slots[first].get())),
            Op::YieldTo { .. } => {
                let (tag, value) = (Value::from_bits(self.slots[first].get()), Value::from_bits(self.slots[first + 1].get()));
                self.stacks.yield_to(mc, tag, value)
            }
            Op::Close { .. } => self.stacks.close_coroutine(mc, co, Value::from_bits(self.slots[first].get())),
            _ => return Err(Stop::malformed()),
        };
        self.landed(landed)
    }

    /// Runs `op`, a debug request. The rest is as for [`Machine::switch`].
    pub(super) fn inspect(&mut self, op: Op, frame: Frame<'gc>, pc: usize, at: usize) -> Run<'gc, Next<'gc>> {
        let (mc, first) = (self.mc, at + HEAD);
        let (name, count, want) = match op {
            Op::DebugInfo { count, want, .. } => ("info", count as usize, want),
            Op::DebugTraceback { count, want, .. } => ("traceback", count as usize, want),
            _ => return Err(Stop::malformed()),
        };
        let tail = want == WANT_TAIL;
        self.top(frame.base, pc, at);
        if tail {
            // The request takes the place of the frame.
            self.stacks.window.frame.set(self.parent(frame.base));
        }
        self.stacks.set_used(first + count);
        let mut args = Vec::with_capacity(count);
        for slot in &self.slots[first..first + count] {
            args.push(Value::from_bits(slot.get()));
        }
        let inspect = Inspect { mc, stacks: self.stacks, request: Request { name, site: Value::FALSE, tail } };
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
        self.reserve(first + count, values.len())?;
        let frame = self.frame(frame.base).map_err(Stop::fatal)?;
        let next = self.settle(frame, pc, at, values.len())?;
        for (slot, value) in self.slots[at..].iter().zip(values) {
            slot.set(value.to_bits());
        }
        Ok(next)
    }

    /// Sets a mark for the call that comes next: slot `at` has the key, and the next one the value. A call in `tail` position takes the
    /// place of the frame at `base`, so the mark is for the continuation of that one.
    pub(super) fn mark(&mut self, base: usize, pc: usize, at: usize, tail: bool) -> Run<'gc, ()> {
        let (key, value) = (Value::from_bits(self.slots[at].get()), Value::from_bits(self.slots[at + 1].get()));
        self.top(base, pc, at);
        if tail {
            self.stacks.window.frame.set(self.parent(base));
        }
        self.stacks.set_mark(self.mc, key, value).map_err(Stop::status)?;
        Ok(())
    }

    /// Captures a continuation, an escape continuation with `escape`, and calls the procedure of the record at slot `at` with it. The
    /// continuation is that of the frame at `base` from operation `pc` on, or what this frame returns into if `want` is [`WANT_TAIL`].
    pub(super) fn capture(&mut self, base: usize, pc: usize, at: usize, escape: bool, want: u8) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let procedure = Value::from_bits(self.slots[at + HEAD - 1].get());
        if !WasmCode.is_procedure(mc, procedure) {
            return Err(self.refused(Fault::NotProcedure, procedure, 1));
        }
        // After the capture the operation cannot run again.
        if !mc.fits_before_reserve(at * SLOT + CAPTURE_ROOM) {
            return Err(Stop::full());
        }
        self.top(base, pc, at);
        if want == WANT_TAIL {
            self.mark_tail(base);
            self.stacks.window.frame.set(self.parent(base));
            self.stacks.set_used(base - HEAD);
        }
        let kind = if escape {
            ContinuationKind::Escape
        } else {
            ContinuationKind::Full
        };
        let k = self.stacks.capture(mc, kind).map_err(Stop::fatal)?;
        self.slots = self.stacks.words(mc);
        let above = self.stacks.used().map_err(Stop::fatal)?;
        self.reserve(above, HEAD + 1).map_err(Self::cannot_run_again)?;
        for slot in &self.slots[above..above + HEAD] {
            slot.set(0);
        }
        self.slots[above + HEAD - 1].set(procedure.to_bits());
        self.slots[above + HEAD].set(k.to_bits());
        self.stacks.set_used(above + HEAD + 1);
        self.call_above(above, 1)
    }

    /// Returns `stop` for an operation that cannot run again.
    fn cannot_run_again(stop: Stop<'gc>) -> Stop<'gc> {
        match stop {
            Stop::Exit(Exit::Full { .. }) => Stop::fatal(ERR_OUT_OF_MEMORY),
            stop => stop,
        }
    }

    /// Leaves the loop to call host function `number` with the `count` arguments of the record at slot `at`. The frame at `base` goes on with
    /// operation `pc`.
    pub(super) fn call_host(&mut self, number: u16, base: usize, pc: usize, at: usize, count: usize) -> Stop<'gc> {
        self.open_end = 0;
        self.top(base, pc, at);
        // Nothing uses these slots, but a collection reads them.
        for slot in &self.slots[at..at + HEAD] {
            slot.set(0);
        }
        self.stacks.set_used(at + HEAD + count);
        Stop::Exit(Exit::Host { number, first: at + HEAD, count })
    }

    /// Goes on after a host function. See [`Go::Reply`].
    pub(super) fn reply(&mut self, status: i32, fault: i32) -> Run<'gc, Next<'gc>> {
        let record = self.stacks.window.frame.get() / SLOT;
        let size = self.slots[record + SIZE].get();
        let at = record + Self::length(size);
        let first = at + HEAD;
        let out_of_bounds = Stop::fatal(ERR_OUT_OF_BOUNDS);
        let answer = Value::from_bits(self.slots.get(first).ok_or(out_of_bounds)?.get());
        if status == HOST_VALUE {
            self.stacks.set_used(at);
            self.stacks.window.value.set(answer.to_bits());
            return self.arrive();
        }
        let count = usize::try_from(self.stacks.window.count.get()).unwrap_or(usize::MAX);
        let used = self.stacks.used().map_err(Stop::fatal)?;
        // The values of the last three are below `sp`.
        let counted = used.checked_sub(first).is_some_and(|room| count <= room);
        match status {
            HOST_RAISE => {
                self.stacks.set_used(at);
                self.raise_above(answer, false)
            }
            HOST_TAIL_CALL if counted && first + 1 + count <= self.slots.len() => {
                self.mc.spend_work(count as u64)?;
                let frame = self.frame(record + HEAD).map_err(Stop::fatal)?;
                let mut to = at;
                if frame.want((size >> FRAME_PC_SHIFT) as usize) == Some(WANT_TAIL) {
                    // The call takes the place of the frame.
                    to = record;
                    self.mark_tail(frame.base);
                    self.stacks.window.frame.set(self.parent(frame.base));
                }
                self.shift_down(first, count + 1, to + HEAD - 1);
                self.stacks.set_used(to + HEAD + count);
                self.call_above(to, count)
            }
            HOST_CO_YIELD | HOST_YIELD if counted => {
                let value = self.lower(first, count, at)?;
                let landed = if status == HOST_CO_YIELD {
                    self.stacks.suspend(self.mc, value)
                } else {
                    self.stacks.host_yield(self.mc, value)
                };
                self.landed(landed)
            }
            _ => {
                let mut code = fault;
                if code == 0 {
                    code = -(Fault::Malformed.kind() as i32 + 2);
                }
                let condition = records::code_condition(self.mc, code).map_err(Stop::status)?;
                self.stacks.set_used(at);
                self.raise_above(condition, false)
            }
        }
    }

    /// Raises an arity error if host function `number` does not take the `count` arguments from slot `first` up.
    pub(super) fn check_host_arity(&self, number: u16, first: usize, count: usize) -> Run<'gc, ()> {
        let declared = crate::compile::hosts().def(number).ok_or(Stop::malformed())?;
        if declared.arity.takes(count) {
            return Ok(());
        }
        self.mc.spend_work(count as u64)?;
        let arguments = self.slots[first..first + count].iter();
        let arguments = Pairs::new(self.mc).list_with_tail(arguments.map(|value| Value::from_bits(value.get())), Value::NULL)?;
        records::refuse_host_call(number, Vec::new(), arguments.to_bits());
        Err(Self::raise_made(records::code_condition(self.mc, records::REFUSED_FAULT)))
    }

    /// Returns the value of the nearest mark for `key`, or `default` if there is none.
    pub(super) fn mark_value(&self, key: Value<'gc>, default: Value<'gc>) -> Run<'gc, Value<'gc>> {
        let found = Marks::from_bits(self.stacks.window.marks.get()).get(self.mc, key).map_err(Stop::status)?;
        Ok(found.unwrap_or(default))
    }

    /// Returns the innermost running coroutine without tags, or the one that stands for the main program.
    pub(super) fn running(&mut self) -> Run<'gc, Value<'gc>> {
        for running in [self.stacks.untagged(self.mc).map_err(Stop::status)?, Value::from_bits(self.stacks.main_coro)] {
            if running != Value::FALSE {
                return Ok(running);
            }
        }
        self.stacks.make_main_coroutine(self.mc).map_err(Stop::status)
    }

    /// Returns a new coroutine that runs the procedure `body` and catches the tags in the list `tags`. It starts with the inherited marks of
    /// the running program.
    pub(super) fn make_coroutine(&self, body: Value<'gc>, tags: Value<'gc>) -> Run<'gc, Value<'gc>> {
        if Kind::of_in(body, &KINDS) != Kind::Procedure || Pairs::new(self.mc).list_len(tags).is_none() {
            return Err(self.fault(Fault::WrongType));
        }
        let marks = Marks::from_bits(self.stacks.window.marks.get()).inherited(self.mc).map_err(Stop::status)?;
        crate::note_allocated(DEFAULT_SLOTS as usize * SLOT);
        Stacks::coroutine(self.mc, body, DEFAULT_SLOTS, marks, tags).map_err(Stop::status)
    }

    /// Returns the number that stands for the state of the coroutine `co`. See [`MachineOp::CoroutineState`].
    pub(super) fn coroutine_state(&self, co: Value<'gc>) -> Run<'gc, Value<'gc>> {
        let Some(co) = co.downcast::<WasmCoroutine>(self.mc) else { return Err(self.fault(Fault::WrongType)) };
        // A fixnum is its number shifted left by one.
        Ok(Value::from_bits(u64::from(co.state(self.mc)) << 1))
    }
}
