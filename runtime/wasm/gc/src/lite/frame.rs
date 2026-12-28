//! Frames: calls and returns between procedures of one program.

use super::*;

/// A procedure that is about to be called.
struct Callee<'gc> {
    clause: LiteClause,
    /// The list of the arguments past the parameters.
    rest: Value<'gc>,
}

impl<'gc> Frame<'gc> {
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(super) fn get(&self, register: u8) -> Value<'gc> {
        // SAFETY: a call reserves the registers of the function, and the emitter counts every register that an operation names.
        Value::from_bits(unsafe { self.registers.get_unchecked(register as usize) }.get())
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    pub(super) fn set(&self, register: u8, value: Value<'gc>) {
        // SAFETY: as in `get`.
        unsafe { self.registers.get_unchecked(register as usize) }.set(value.to_bits());
    }

    #[inline(always)]
    pub(super) fn slot(&self, register: u8) -> usize {
        self.window + register as usize
    }

    /// Returns the operation to go on with after a test whose jump is operation `pc`: the one after the jump if the test `holds`, or else
    /// the target of the jump.
    #[inline(always)]
    pub(super) fn after_test(&self, pc: usize, holds: bool) -> usize {
        if holds {
            return pc + 1;
        }
        match Op::unpack(self.ops[pc]) {
            Some(Op::Jump { offset }) => (pc + 1).wrapping_add_signed(offset.get() as isize),
            // The emitter writes only jumps forward here.
            _ => pc,
        }
    }

    /// Returns how many results the operation before `next` wants, one that a link can name.
    pub(super) fn want(&self, next: usize) -> Option<u8> {
        let mut op = Op::unpack(self.ops[next - 1]);
        if let Some(Op::Number { .. }) = op {
            op = Op::unpack(self.ops[next - 2]);
        }
        match op? {
            Op::Call { want, .. }
            | Op::CallTop { want, .. }
            | Op::Resume { want, .. }
            | Op::ResumeTop { want, .. }
            | Op::Yield { want, .. }
            | Op::YieldTop { want, .. }
            | Op::ResumeError { want, .. }
            | Op::Close { want, .. }
            | Op::DebugInfo { want, .. }
            | Op::DebugTraceback { want, .. }
            | Op::HostCall { want, .. }
            | Op::HostCallTop { want, .. } => Some(want),
            _ => None,
        }
    }

    /// Returns the cell that operation `pc`, a [`Op::Site`], names.
    #[inline(always)]
    pub(super) fn cell(&self, pc: usize) -> Run<'gc, &'gc LiteCell> {
        let malformed = Stop::malformed();
        let Some(Op::Site { cell }) = Op::unpack(self.ops[pc]) else { return Err(malformed) };
        self.body.cells.get(cell as usize).ok_or(malformed)
    }
}

impl<'gc> Machine<'_, 'gc> {
    /// Returns the body of `code`. Every call and every return needs one, so the last ones are remembered.
    #[inline(always)]
    fn body(&self, code: Gc<'gc, LiteCode>) -> Option<&'gc LiteBody> {
        let place = &self.recent[(Value::object(self.mc, code).to_bits() >> 35) as usize % 8];
        if let Some((known, body)) = place.get()
            && known == code
        {
            return Some(body);
        }
        let body = code.body(self.mc)?;
        place.set(Some((code, body)));
        Some(body)
    }

    /// Returns `frame` with its window at register `shift`.
    pub(super) fn shifted(&self, frame: Frame<'gc>, shift: usize) -> Frame<'gc> {
        let window = frame.base + shift;
        Frame { window, registers: &self.slots[window..], ..frame }
    }

    /// Returns the frame whose first register is slot `base`.
    pub(super) fn frame(&self, base: usize) -> Result<Frame<'gc>, i32> {
        self.frame_in(self.slots, base)
    }

    /// Returns the frame whose first register is slot `base` of the segment `slots`.
    pub(super) fn frame_in(&self, slots: &'gc [Cell<u64>], base: usize) -> Result<Frame<'gc>, i32> {
        let closure = Value::from_bits(slots[base - 2].get()).downcast_tag(self.closures).ok_or(ERR_INVALID_ARG)?;
        let code = closure.code(self.mc).ok_or(ERR_INVALID_ARG)?;
        let body = self.body(code).ok_or(ERR_INVALID_ARG)?;
        Ok(Frame { base, window: base, registers: &slots[base..], ops: &body.ops, body, code, closure })
    }

    /// Returns the link for a call from the frame at `caller`, which goes on with operation `pc`, to a frame at `base`.
    pub(super) fn link(caller: usize, pc: usize, base: usize) -> u64 {
        ((base - caller) as u64) << 33 | (pc as u64) << 1
    }

    /// The bit of a link that says that a tail call replaced the frame that was called with it. Tracebacks show this.
    const TAIL: u64 = 1 << 32;

    /// Returns whether `link` has [`Machine::TAIL`].
    pub(super) fn is_tail(link: u64) -> bool {
        link & Self::TAIL != 0
    }

    /// Returns the operation in `link` that the caller goes on with, and the distance to its registers. No operation is 0, as a call is
    /// always before the one that the caller goes on with.
    #[inline(always)]
    pub(super) fn split(link: u64) -> (usize, usize) {
        ((link as u32 >> 1) as usize, (link >> 33) as usize)
    }

    /// Makes sure that the segment has `count` slots after the first `used` ones.
    pub(super) fn reserve(&mut self, used: usize, count: usize) -> Run<'gc, ()> {
        if used + count <= self.slots.len() {
            return Ok(());
        }
        self.stacks.set_used(used);
        self.stacks.grow(self.mc, count).map_err(Stop::status)?;
        self.show()
    }

    /// Reads the slots of the running segment again, after it was replaced or another program became the running one.
    pub(super) fn show(&mut self) -> Run<'gc, ()> {
        (self.slots, _) = self.stacks.arguments(self.mc, 0).map_err(Stop::status)?;
        Ok(())
    }

    /// Finds the code for a call of the procedure in slot `at` with the `count` arguments from slot `at + 2` up, and makes sure that
    /// its frame has room there. Changes nothing that the call needs to run again.
    fn callee(&mut self, at: usize, count: usize) -> Run<'gc, Callee<'gc>> {
        let mc = self.mc;
        let procedure = Value::from_bits(self.slots[at].get());
        let Some(closure) = procedure.downcast_tag(self.closures) else {
            return Err(self.refused(Fault::NotProcedure, procedure, count));
        };
        let body = closure.code(mc).and_then(|code| self.body(code)).ok_or(Stop::malformed())?;
        let mut found = None;
        for clause in &body.clauses {
            let most = clause.required as usize + clause.optional as usize;
            if count >= clause.required as usize && (count <= most || clause.rest) {
                found = Some((*clause, most));
                break;
            }
        }
        let Some((clause, most)) = found else {
            return Err(self.refused(Fault::Arity, procedure, count));
        };
        let mut rest = Value::NULL;
        if count > most {
            self.mc.spend_work((count - most) as u64)?;
            let extra = self.slots[at + 2 + most..at + 2 + count].iter();
            rest = Pairs::new(mc).list_with_tail(extra.map(|slot| Value::from_bits(slot.get())), Value::NULL)?;
        }
        self.reserve(at + 2 + count, body.registers as usize)?;
        Ok(Callee { clause, rest })
    }

    /// Starts `callee`, whose procedure is in slot `at` with `count` arguments, and returns its frame and first operation.
    #[inline]
    fn start(&mut self, callee: &Callee<'gc>, at: usize, count: usize) -> Run<'gc, (Frame<'gc>, usize)> {
        let clause = callee.clause;
        let most = clause.required as usize + clause.optional as usize;
        let base = at + 2;
        for slot in count..most {
            self.slots[base + slot].set(Value::UNSUPPLIED.to_bits());
        }
        if clause.rest {
            self.slots[base + most].set(callee.rest.to_bits());
        }
        let frame = self.frame(base).map_err(Stop::status)?;
        Ok((frame, clause.entry as usize))
    }

    /// Calls the procedure in slot `at` with the `count` arguments after its link.
    #[inline]
    pub(super) fn enter(&mut self, at: usize, count: usize) -> Run<'gc, (Frame<'gc>, usize)> {
        let callee = self.callee(at, count)?;
        self.start(&callee, at, count)
    }

    /// Calls the procedure in slot `at` with `count` arguments in place of the running frame, whose registers start at slot `base`.
    #[inline]
    pub(super) fn enter_tail(&mut self, base: usize, at: usize, count: usize) -> Run<'gc, (Frame<'gc>, usize)> {
        let callee = self.callee(at, count)?;
        let to = base - 2;
        self.slots[to].set(self.slots[at].get());
        let link = &self.slots[to + 1];
        link.set(link.get() | Self::TAIL);
        let kept = count.min(callee.clause.required as usize + callee.clause.optional as usize);
        for index in 0..kept {
            self.slots[to + 2 + index].set(self.slots[at + 2 + index].get());
        }
        self.start(&callee, to, count)
    }

    /// Returns the frame of a call whose procedure takes exactly `count` arguments and has room, and its first operation.
    #[inline(always)]
    pub(super) fn quick(&self, at: usize, count: usize) -> Option<(Frame<'gc>, usize)> {
        let base = at + 2;
        let frame = self.quick_frame(base)?;
        if frame.body.exact as usize != count || base + count + frame.body.registers as usize > self.slots.len() {
            return None;
        }
        Some((frame, frame.body.clauses.first()?.entry as usize))
    }

    #[inline(always)]
    fn quick_frame(&self, base: usize) -> Option<Frame<'gc>> {
        let closure = Value::from_bits(self.slots[base - 2].get()).downcast_tag(self.closures)?;
        let code = closure.code(self.mc)?;
        let body = self.body(code)?;
        Some(Frame { base, window: base, registers: &self.slots[base..], ops: &body.ops, body, code, closure })
    }

    /// Returns one value to a call that wants one. Returns the frame of the call and the operation after it, or `None` for other returns.
    #[inline(always)]
    pub(super) fn return_one(&mut self, frame: &Frame<'gc>, from: u8) -> Option<(Frame<'gc>, usize)> {
        let (next, distance) = Self::split(self.slots[frame.base - 1].get());
        if next == 0 {
            return None;
        }
        let caller = self.quick_frame(frame.base - distance)?;
        // The top byte of a call operation is `want`.
        let Some(Op::Call { want: 1, .. }) = Op::unpack(caller.ops[next - 1]) else { return None };
        self.slots[frame.base - 2].set(frame.get(from).to_bits());
        self.open_end = 0;
        Some((caller, next))
    }

    /// Returns the `count` values from slot `from` up from the frame at slot `base`. The result is the frame of the caller and the
    /// operation to go on with there.
    #[inline]
    pub(super) fn returned(&mut self, base: usize, from: usize, count: usize) -> Run<'gc, (Frame<'gc>, usize)> {
        let to = base - 2;
        if count > ON_STACK {
            self.mc.spend_work(count as u64)?;
        }
        let (next, distance) = Self::split(self.slots[base - 1].get());
        if next == 0 {
            let ended = self.returned_first(base, distance, from, count)?;
            return Err(self.go_to(ended));
        }
        let caller = self.frame(base - distance).map_err(Stop::status)?;
        let want = caller.want(next).ok_or(Stop::malformed())?;
        let mut open_end = 0;
        if want == WANT_ALL || want == WANT_TAIL {
            open_end = to + count;
        } else if !takes(want, count) {
            // The error belongs to the call. Until it is made, the return can run again.
            return Err(match self.wrong_count(want) {
                Stop::Raise(raised) => self.go_to(Next::Raise(Raise::new(caller.base, Some(next - 1), raised))),
                stop => stop,
            });
        }
        for index in 0..count {
            self.slots[to + index].set(self.slots[from + index].get());
        }
        self.open_end = open_end;
        Ok((caller, next))
    }
}
