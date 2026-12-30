//! Frames: calls and returns.

use super::*;

/// A bytecode function that is about to be called.
pub(super) struct Callee<'gc> {
    code: Gc<'gc, LiteCode>,
    body: &'gc LiteBody,
    clause: LiteClause,
    /// The list of the arguments past the parameters.
    rest: Value<'gc>,
}

impl<'gc> Frame<'gc> {
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(super) fn get(&self, register: u8) -> Value<'gc> {
        // SAFETY: a frame has room for the registers of the function before it runs, and the emitter counts every register that an
        // operation names.
        Value::from_bits(unsafe { self.registers.get_unchecked(register as usize) }.get())
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    pub(super) fn set(&self, register: u8, value: Value<'gc>) {
        // SAFETY: as in `get`.
        unsafe { self.registers.get_unchecked(register as usize) }.set(value.to_bits());
    }

    /// Returns operation `pc`, one that the function has.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(super) fn op(&self, pc: usize) -> Option<Op> {
        debug_assert!(pc < self.ops.len());
        // SAFETY: the emitter ends every path with a jump, a tail call, a return or a raise, so the operation after one that runs exists. It
        // also writes the operations that belong to another one right after it.
        Op::unpack(unsafe { *self.ops.get_unchecked(pc) })
    }

    /// Returns whether the function runs as compiled code by now, so that this frame can go on there.
    #[inline(always)]
    fn hands_over(&self) -> bool {
        HAND_OVER || self.body.replaced.get()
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
        match self.op(pc) {
            Some(Op::Jump { offset }) => (pc + 1).wrapping_add_signed(offset.get() as isize),
            // The emitter writes only jumps forward here.
            _ => pc,
        }
    }

    /// Returns how many results the operation before `next` wants, one that a record can wait at.
    pub(super) fn want(&self, next: usize) -> Option<u8> {
        let mut op = Op::unpack(*self.ops.get(next.checked_sub(1)?)?);
        if let Some(Op::Number { .. }) = op {
            op = Op::unpack(*self.ops.get(next.checked_sub(2)?)?);
        }
        match op? {
            Op::Call { want, .. }
            | Op::CallTop { want, .. }
            | Op::Capture { want, .. }
            | Op::Resume { want, .. }
            | Op::ResumeTop { want, .. }
            | Op::Yield { want, .. }
            | Op::YieldTop { want, .. }
            | Op::ResumeError { want, .. }
            | Op::YieldTo { want, .. }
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
        let Some(Op::Site { cell }) = self.op(pc) else { return Err(malformed) };
        self.body.cells.get(cell as usize).ok_or(malformed)
    }
}

impl<'gc> Machine<'_, 'gc> {
    /// Returns the body and the code of `procedure`, or `None` if it is no closure of a bytecode function.
    #[inline(always)]
    fn known(&self, procedure: Value<'gc>) -> Option<(&'gc LiteBody, Gc<'gc, LiteCode>)> {
        if procedure.downcast::<WasmClosure>(self.mc).is_none() {
            return self.known_case(procedure);
        }
        self.known_closure(procedure)
    }

    /// Does the work of [`Machine::known`] for a function with one clause.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn known_closure(&self, procedure: Value<'gc>) -> Option<(&'gc LiteBody, Gc<'gc, LiteCode>)> {
        procedure.downcast::<WasmClosure>(self.mc)?;
        // SAFETY: it is a closure.
        let body = self.stacks.functions.body(unsafe { self.words.function(procedure) })?;
        // SAFETY: the function is one of bytecode.
        Some((body, unsafe { self.words.code(procedure, body) }))
    }

    /// Returns whether the segment has room for the registers of a frame of `body` whose first one is slot `base`.
    #[inline(always)]
    fn has_room(&self, base: usize, body: &LiteBody) -> bool {
        base + body.registers as usize <= self.slots.len()
    }

    /// Returns the frame of the function with `body` and `code` whose first register is slot `base`, or `None` if the segment has no room for it.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn fitting(&self, base: usize, body: &'gc LiteBody, code: Gc<'gc, LiteCode>) -> Option<Frame<'gc>> {
        if !self.has_room(base, body) {
            return None;
        }
        // SAFETY: the segment has the slots from `base` on that the registers take.
        let registers = unsafe { self.slots.get_unchecked(base..) };
        Some(Frame { base, window: base, registers, ops: &body.ops, body, code })
    }

    /// Returns the frame whose first register is slot `base`, one that waits for a call and has the link of a frame. Returns `None` if it cannot go on
    /// right away: the segment has no room for it, or the function runs as compiled code by now.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn waiting(&self, base: usize) -> Option<Frame<'gc>> {
        let closure = self.closure(base);
        // SAFETY: only the loop writes that link, into the record of a closure of a bytecode function.
        let body = self.stacks.functions.running(unsafe { self.words.function(closure) });
        // SAFETY: as in `known`.
        let code = unsafe { self.words.code(closure, body) };
        self.fitting(base, body, code).filter(|frame| !frame.hands_over())
    }

    /// Does the work of [`Machine::known`] for a function with several clauses.
    #[inline(never)]
    fn known_case(&self, procedure: Value<'gc>) -> Option<(&'gc LiteBody, Gc<'gc, LiteCode>)> {
        let closure = procedure.downcast::<WasmCaseClosure>(self.mc)?;
        let body = self.stacks.functions.body(closure.table_base(self.mc))?;
        let code = closure.item(self.mc, body.upvalues as usize)?.downcast::<LiteCode>(self.mc)?;
        Some((body, code))
    }

    /// Returns the captured variables of `closure`.
    #[inline(always)]
    pub(super) fn upvalues(&self, closure: Value<'gc>) -> Option<Slots<'gc>> {
        if let Some(closure) = closure.downcast::<WasmClosure>(self.mc) {
            return Some(closure.items(self.mc));
        }
        Some(closure.downcast::<WasmCaseClosure>(self.mc)?.items(self.mc))
    }

    /// Returns `frame` with its window at register `shift`.
    pub(super) fn shifted(&self, frame: Frame<'gc>, shift: usize) -> Frame<'gc> {
        let window = frame.base + shift;
        Frame { window, registers: &self.slots[window..], ..frame }
    }

    /// Returns the closure of the function whose first register is slot `base`.
    #[inline(always)]
    pub(super) fn closure(&self, base: usize) -> Value<'gc> {
        Value::from_bits(self.header(base - HEAD, HEAD - 1).get())
    }

    /// Returns slot `index` of the header of the record at slot `record`, that of a function which runs, that one is about to call, or that
    /// waits for its result.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn header(&self, record: usize, index: usize) -> &'gc Cell<u64> {
        debug_assert!(index < HEAD && record + index < self.slots.len());
        // SAFETY: the segment has every record that is in use, with its header. The header of a called function is in registers of its
        // caller, which the emitter counts.
        unsafe { self.slots.get_unchecked(record + index) }
    }

    /// Returns the frame whose first register is slot `base`. Its registers may have no room yet.
    #[inline(always)]
    fn frame_at(&self, base: usize) -> Option<Frame<'gc>> {
        let (body, code) = self.known(self.closure(base))?;
        Some(Frame { base, window: base, registers: &self.slots[base..], ops: &body.ops, body, code })
    }

    /// Returns the frame whose first register is slot `base`, one that has room.
    pub(super) fn frame(&self, base: usize) -> Result<Frame<'gc>, i32> {
        self.frame_at(base).ok_or(ERR_INVALID_ARG)
    }

    /// Returns the size word of a record that ends after `slots` slots and goes on with operation `pc`.
    #[inline(always)]
    fn size_word(slots: usize, pc: usize) -> u64 {
        (pc as u64) << FRAME_PC_SHIFT | (slots as u64) << RECORD_SLOTS_SHIFT
    }

    /// Returns how many slots a record with the size word `size` has.
    #[inline(always)]
    pub(super) fn length(size: u64) -> usize {
        ((size & LOW_HALF) >> RECORD_SLOTS_SHIFT) as usize
    }

    /// Makes the record at slot `at` that of a function which the frame at `base` calls. This frame then goes on with operation `pc`. `one` says
    /// that it wants exactly one value.
    #[inline(always)]
    pub(super) fn connect(&self, base: usize, pc: usize, at: usize, one: bool) {
        let caller = base - HEAD;
        self.header(at, 0).set(self.link | (caller * SLOT) as u64);
        self.header(caller, SIZE).set(Self::size_word(at - caller, pc) | u64::from(one) << FRAME_WANTS_ONE.trailing_zeros());
    }

    /// Makes the running frame, the one at `base`, the top record. It goes on with operation `pc`, and it ends at slot `end`.
    pub(super) fn top(&self, base: usize, pc: usize, end: usize) {
        let record = base - HEAD;
        self.slots[record + SIZE].set(Self::size_word(end - record, pc));
        self.stacks.window.frame.set(record * SLOT);
        self.stacks.set_used(end);
    }

    /// Notes that the frame at `base`, the top record, wants exactly one value.
    pub(super) fn want_one(&self, base: usize) {
        let size = self.header(base - HEAD, SIZE);
        size.set(size.get() | FRAME_WANTS_ONE);
    }

    /// Returns the byte offset of the record that the frame at `base` returns into.
    #[inline(always)]
    pub(super) fn parent(&self, base: usize) -> usize {
        (self.header(base - HEAD, 0).get() & RECORD_PARENT_MASK) as usize
    }

    /// Notes that a tail call replaces the frame at `base`, for tracebacks.
    #[inline(always)]
    pub(super) fn mark_tail(&self, base: usize) {
        let link = &self.slots[self.parent(base) / SLOT];
        link.set(link.get() | RECORD_TAIL);
    }

    /// Makes sure that the segment has `count` slots after the first `used` ones.
    pub(super) fn reserve(&mut self, used: usize, count: usize) -> Run<'gc, ()> {
        if used + count <= self.slots.len() {
            return Ok(());
        }
        self.stacks.set_used(used);
        self.stacks.grow(self.mc, count).map_err(Stop::status)?;
        self.slots = self.stacks.words(self.mc);
        Ok(())
    }

    /// Grows the segment by `count` slots for a call or a return that has changed nothing yet, so it can run again after a collection. A stress
    /// build collects first.
    fn grow_again(&mut self, count: usize) -> Run<'gc, ()> {
        if cfg!(feature = "stress") && !self.collected && self.mc.may_collect_nonmoving() {
            return Err(Stop::full());
        }
        self.stacks.grow(self.mc, count).map_err(Stop::status)?;
        self.slots = self.stacks.words(self.mc);
        Ok(())
    }

    /// Finds the function for a call of the procedure of the record at slot `at` with `count` arguments, and makes sure that its frame has room
    /// there. Returns `None` for a procedure of compiled code. Changes nothing that the call needs to run again.
    pub(super) fn callee(&mut self, at: usize, count: usize) -> Run<'gc, Option<Callee<'gc>>> {
        let (mc, base) = (self.mc, at + HEAD);
        let closure = Value::from_bits(self.slots[base - 1].get());
        let Some((body, code)) = self.known(closure) else {
            if !WasmCode.is_procedure(mc, closure) {
                return Err(self.refused(Fault::NotProcedure, closure, count));
            }
            return Ok(None);
        };
        if body.replaced.get() {
            return Ok(None);
        }
        let mut found = None;
        for clause in &body.clauses {
            let most = clause.required as usize + clause.optional as usize;
            if count >= clause.required as usize && (count <= most || clause.rest) {
                found = Some((*clause, most));
                break;
            }
        }
        let Some((clause, most)) = found else {
            return Err(self.refused(Fault::Arity, closure, count));
        };
        let mut rest = Value::NULL;
        if count > most {
            mc.spend_work((count - most) as u64)?;
            let extra = self.slots[base + most..base + count].iter();
            rest = Pairs::new(mc).list_with_tail(extra.map(|slot| Value::from_bits(slot.get())), Value::NULL)?;
        }
        self.reserve(base + count, body.registers as usize)?;
        Ok(Some(Callee { code, body, clause, rest }))
    }

    /// Starts `callee`, whose record is at slot `at` with `count` arguments, and returns its frame and first operation.
    #[inline]
    fn start(&self, callee: &Callee<'gc>, at: usize, count: usize) -> Next<'gc> {
        let Callee { code, body, clause, rest } = *callee;
        let most = clause.required as usize + clause.optional as usize;
        let base = at + HEAD;
        for slot in count..most {
            self.slots[base + slot].set(Value::UNSUPPLIED.to_bits());
        }
        if clause.rest {
            self.slots[base + most].set(rest.to_bits());
        }
        let frame = Frame { base, window: base, registers: &self.slots[base..], ops: &body.ops, body, code };
        (frame, clause.entry as usize)
    }

    /// Leaves the loop to call the compiled procedure of the record at slot `at` with `count` arguments. It returns into the top record.
    fn call_compiled(&self, at: usize, count: usize) -> Stop<'gc> {
        self.stacks.window.value.set(self.slots[at + HEAD - 1].get());
        self.stacks.window.count.set(count as u64);
        self.stacks.set_used(at + HEAD + count);
        Stop::Exit(Exit::Call)
    }

    /// Calls the procedure of the record at slot `at` with `count` arguments from the frame at `base`, which then goes on with operation `pc`.
    /// `one` says that it wants exactly one value.
    #[inline]
    pub(super) fn call(&mut self, base: usize, pc: usize, at: usize, count: usize, one: bool) -> Run<'gc, Next<'gc>> {
        let callee = self.callee(at, count)?;
        self.open_end = 0;
        self.connect(base, pc, at, one);
        let Some(callee) = callee else {
            self.stacks.window.frame.set((base - HEAD) * SLOT);
            return Err(self.call_compiled(at, count));
        };
        Ok(self.start(&callee, at, count))
    }

    /// Calls the procedure of the record at slot `at` with `count` arguments in place of the running frame, the one at `base`.
    #[inline]
    pub(super) fn tail_call(&mut self, base: usize, at: usize, count: usize) -> Run<'gc, Next<'gc>> {
        if let Some((called, entry)) = self.quick(at, count) {
            self.open_end = 0;
            self.mark_tail(base);
            self.header(base - HEAD, HEAD - 1).set(self.closure(called.base).to_bits());
            self.shift_down(called.base, count, base);
            return Ok((Frame { base, window: base, registers: &self.slots[base..], ..called }, entry));
        }
        let callee = self.callee(at, count)?;
        self.open_end = 0;
        self.mark_tail(base);
        let to = base - HEAD;
        self.slots[base - 1].set(self.slots[at + HEAD - 1].get());
        let mut kept = count;
        if let Some(callee) = &callee {
            kept = count.min(callee.clause.required as usize + callee.clause.optional as usize);
        }
        for index in 0..kept {
            self.slots[base + index].set(self.slots[at + HEAD + index].get());
        }
        let Some(callee) = callee else {
            self.stacks.window.frame.set(self.parent(base));
            return Err(self.call_compiled(to, count));
        };
        Ok(self.start(&callee, to, count))
    }

    /// Calls the procedure of the record at slot `at` with `count` arguments. They are the last slots in use, and the call returns into the top
    /// record.
    pub(super) fn call_above(&mut self, at: usize, count: usize) -> Run<'gc, Next<'gc>> {
        self.slots[at].set(self.link | self.stacks.window.frame.get() as u64);
        match self.callee(at, count) {
            Ok(Some(callee)) => Ok(self.start(&callee, at, count)),
            Ok(None) => Err(self.call_compiled(at, count)),
            Err(Stop::Raise(raised)) => {
                self.stacks.set_used(at);
                self.raise_above(raised, false)
            }
            Err(stop) => Err(self.full_then(stop, Go::CallAbove { count })),
        }
    }

    /// Makes the frame for a call of `closure` that compiled code made with `args`. See [`Go::Call`].
    pub(super) fn called(&mut self, closure: Value<'gc>, args: &[u64], rest: bool) -> Run<'gc, Next<'gc>> {
        let (mc, pairs) = (self.mc, Pairs::new(self.mc));
        let (body, code) = self.known(closure).ok_or(Stop::malformed())?;
        let (args, mut list) = match args.split_last() {
            Some((last, args)) if rest => (args, Value::from_bits(*last)),
            _ => (args, Value::NULL),
        };
        // Compiled code looked for the clause, so one takes the arguments. An optional parameter without one is at the end.
        let mut count = args.len();
        while count > 0 && args[count - 1] == Value::UNSUPPLIED.to_bits() {
            count -= 1;
        }
        let listed = pairs.list_len(list).and_then(|length| usize::try_from(length).ok()).ok_or(Stop::malformed())?;
        let mut found = None;
        for clause in &body.clauses {
            let most = clause.required as usize + clause.optional as usize;
            if count + listed >= clause.required as usize && (count + listed <= most || clause.rest) {
                found = Some((*clause, most));
                break;
            }
        }
        let (clause, most) = found.ok_or(Stop::malformed())?;
        let at = self.stacks.used().map_err(Stop::fatal)?;
        let base = at + HEAD;
        let end = base + (body.registers as usize).max(most + 1);
        if end > self.slots.len() {
            self.grow_again(end - at)?;
        }
        self.slots[at].set(self.link | self.stacks.window.frame.get() as u64);
        self.slots[base - 1].set(closure.to_bits());
        for (slot, arg) in self.slots[base..].iter().zip(&args[..count]) {
            slot.set(*arg);
        }
        while count < most
            && let Some(pair) = Pair::of(list)
        {
            self.slots[base + count].set(pair.head(mc).to_bits());
            list = pair.tail(mc);
            count += 1;
        }
        let callee = Callee { code, body, clause, rest: list };
        Ok(self.start(&callee, at, count))
    }

    /// Returns the frame of a call whose procedure takes exactly `count` arguments and has room, and its first operation.
    #[inline(always)]
    pub(super) fn quick(&self, at: usize, count: usize) -> Option<Next<'gc>> {
        let base = at + HEAD;
        let (body, code) = self.known_closure(self.closure(base))?;
        if body.exact.get() as usize != count {
            return None;
        }
        Some((self.fitting(base, body, code)?, body.entry as usize))
    }

    /// Returns one value to a call that wants one. Returns the frame of the call and the operation after it, or `None` for other returns.
    #[inline(always)]
    pub(super) fn return_one(&mut self, frame: &Frame<'gc>, from: u8) -> Option<Next<'gc>> {
        let parent = self.parent(frame.base);
        let record = parent / SLOT;
        // The frame below is one of the loop, has no marks to restore, and no tail call was made above it.
        if self.header(record, 0).get() & !RECORD_PARENT_MASK != self.link {
            return None;
        }
        let size = self.header(record, SIZE).get();
        if size & FRAME_WANTS_ONE == 0 {
            return None;
        }
        // The segment may have been replaced by a smaller one since the caller ran.
        let caller = self.waiting(record + HEAD)?;
        self.header(frame.base - HEAD, 0).set(frame.get(from).to_bits());
        self.open_end = 0;
        Some((caller, (size >> FRAME_PC_SHIFT) as usize))
    }

    /// Returns the `count` values from slot `from` up from the frame at `base`.
    #[inline]
    pub(super) fn returned(&mut self, base: usize, from: usize, count: usize) -> Run<'gc, Next<'gc>> {
        let parent = self.parent(base);
        if count == 1 && self.header(parent / SLOT, 0).get() >> RECORD_RESUME_SHIFT != self.link >> RECORD_RESUME_SHIFT {
            // Compiled code takes the value.
            self.stacks.window.value.set(self.slots[from].get());
            self.stacks.window.frame.set(parent);
            self.stacks.set_used(base - HEAD);
            return Err(Stop::Exit(Exit::Return(parent as u32)));
        }
        let value = self.lower(from, count, base - HEAD)?;
        self.stacks.window.frame.set(parent);
        self.stacks.window.value.set(value.to_bits());
        self.arrive()
    }

    /// Makes the `count` values from slot `from` up those of a return above slot `to`, which nothing uses any more: a single one is returned,
    /// and others are the last slots in use, from `to` up, for the returned `VALUES`.
    pub(super) fn lower(&mut self, from: usize, count: usize, to: usize) -> Run<'gc, Value<'gc>> {
        self.open_end = 0;
        if count == 1 {
            self.stacks.set_used(to);
            return Ok(Value::from_bits(self.slots[from].get()));
        }
        self.mc.spend_work(count as u64)?;
        self.shift_down(from, count, to);
        self.stacks.set_used(to + count);
        self.stacks.window.count.set(count as u64);
        Ok(Value::VALUES)
    }

    /// Copies the `count` slots from `from` up to `to`, which is no higher.
    pub(super) fn shift_down(&self, from: usize, count: usize, to: usize) {
        for index in 0..count {
            self.slots[to + index].set(self.slots[from + index].get());
        }
    }

    /// Goes on after a function of the runtime that made a record the top one, for the window's `value` to be returned into, or that failed
    /// for good.
    #[inline(always)]
    pub(super) fn landed(&mut self, landed: Result<i32, i32>) -> Run<'gc, Next<'gc>> {
        landed.map_err(Stop::fatal)?;
        self.slots = self.stacks.words(self.mc);
        self.open_end = 0;
        match self.arrive_one() {
            Some(next) => Ok(next),
            None => self.arrive(),
        }
    }

    /// Does the work of [`Machine::arrive`] for one value and a call that wants one, into a frame that has room and no marks to restore, and
    /// above which no tail call was made. Returns `None` for other returns.
    #[inline(always)]
    pub(super) fn arrive_one(&mut self) -> Option<Next<'gc>> {
        let record = self.stacks.window.frame.get() / SLOT;
        let value = self.stacks.window.value.get();
        let size = self.header(record, SIZE).get();
        if self.header(record, 0).get() & !RECORD_PARENT_MASK != self.link
            || size & (FRAME_WANTS_ONE | FRAME_GOES_ON) != FRAME_WANTS_ONE
            || value == Value::VALUES.to_bits()
        {
            return None;
        }
        let frame = self.waiting(record + HEAD)?;
        self.slots[record + Self::length(size)].set(value);
        Some((frame, (size >> FRAME_PC_SHIFT) as usize))
    }

    /// Does the work of [`Machine::called`] for a function that takes exactly `params` arguments and has room. Returns `None` for other calls.
    #[inline(always)]
    pub(super) fn called_exactly(&mut self, closure: Value<'gc>, params: usize, rest: bool, args: &[u64; PARAMS_MAX as usize]) -> Option<Next<'gc>> {
        let (body, code) = self.known(closure)?;
        let at = self.stacks.used().ok()?;
        let base = at + HEAD;
        if rest || body.exact.get() as usize != params || base + (body.registers as usize).max(args.len()) > self.slots.len() {
            return None;
        }
        let entry = body.entry as usize;
        self.header(at, 0).set(self.link | self.stacks.window.frame.get() as u64);
        self.header(at, HEAD - 1).set(closure.to_bits());
        let registers = &self.slots[base..];
        // All of them: a fixed number needs no loop, and nothing reads a register before the function writes it.
        for (slot, arg) in registers.iter().zip(args) {
            slot.set(*arg);
        }
        Some((Frame { base, window: base, registers, ops: &body.ops, body, code }, entry))
    }

    /// Returns the window's `value` into the top record.
    pub(super) fn arrive(&mut self) -> Run<'gc, Next<'gc>> {
        self.slots = self.stacks.words(self.mc);
        let window = &self.stacks.window;
        let record = window.frame.get() / SLOT;
        let link = &self.slots[record];
        if link.get() >> RECORD_RESUME_SHIFT != self.link >> RECORD_RESUME_SHIFT {
            return Err(Stop::Exit(Exit::Return((record * SLOT) as u32)));
        }
        let mut frame = self.frame(record + HEAD).map_err(Stop::fatal)?;
        let used = self.stacks.used().map_err(Stop::fatal)?;
        if frame.hands_over() && self.hand_over(&frame, used)? {
            return Err(Stop::Exit(Exit::Return((record * SLOT) as u32)));
        }
        let end = frame.base + frame.body.registers as usize;
        if end > self.slots.len() {
            if let Err(stop) = self.grow_again(end.saturating_sub(used)) {
                return Err(self.full_then(stop, Go::Return));
            }
            frame = self.frame(record + HEAD).map_err(Stop::fatal)?;
        }
        let link = &self.slots[record];
        if link.get() & RECORD_MARKED != 0 {
            self.stacks.window.marks.set(self.slots[record + MARKS].get());
        }
        link.set(link.get() & !(RECORD_MARKED | RECORD_TAIL));
        let size = self.slots[record + SIZE].get();
        let pc = (size >> FRAME_PC_SHIFT) as usize;
        self.open_end = 0;
        if size & FRAME_GOES_ON != 0 {
            return Ok((frame, pc));
        }
        let to = record + Self::length(size);
        let value = self.stacks.window.value.get();
        let mut count = 1;
        if value == Value::VALUES.to_bits() {
            count = self.stacks.window.count.get() as usize;
        }
        match self.settle(frame, pc, to, count) {
            Ok(next) => {
                if value == Value::VALUES.to_bits() {
                    // They are the last slots in use.
                    self.shift_down(used - count, count, to);
                } else {
                    self.slots[to].set(value);
                }
                Ok(next)
            }
            // The error belongs to the call.
            Err(Stop::Raise(raised)) => {
                self.raise(&Stopped { base: frame.base, shift: 0, pc }, raised, false).map_err(|stop| self.full_then(stop, Go::Return))
            }
            Err(stop) => Err(self.full_then(stop, Go::Return)),
        }
    }

    /// Makes the waiting `frame`, the top record, that of the same call in compiled code, which then takes the window's `value`. `used` slots are in use. Returns `false` if
    /// the frame has to go on as bytecode: compiled code has no record for this call, or the segment has no room for it.
    #[cold]
    #[inline(never)]
    fn hand_over(&mut self, frame: &Frame<'gc>, used: usize) -> Run<'gc, bool> {
        let (mc, record) = (self.mc, frame.base - HEAD);
        let size = self.slots[record + SIZE].get();
        if size & FRAME_GOES_ON != 0 {
            return Ok(false);
        }
        let Some(handovers) = Handovers::from_value(frame.code.handovers(mc)) else { return Ok(false) };
        let found = match handovers.find(mc, (size >> FRAME_PC_SHIFT) as u32) {
            Ok(Some(found)) => found,
            Ok(None) => return Ok(false),
            Err(_) => return Err(Stop::fatal(ERR_OUT_OF_WORK)),
        };
        let upvalues = self.upvalues(self.closure(frame.base)).ok_or(Stop::malformed())?;
        let first = record + RECORD_HEADER_SLOTS as usize;
        let mut values = Vec::with_capacity(found.values.len());
        for held in found.values {
            values.push(match held {
                Held::Register(register) => {
                    debug_assert!(first + register < record + Self::length(size));
                    self.slots[first + register].get()
                }
                Held::Upvalue(index) => upvalues.get(index).to_bits(),
                Held::Constant(value) => value.to_bits(),
            });
        }
        // Several returned values are the last slots in use, and the record can be longer than the frame was.
        let end = first + values.len();
        let (mut returned, mut top) = (0, end);
        if self.stacks.window.value.get() == Value::VALUES.to_bits() {
            returned = self.stacks.window.count.get() as usize;
            top = end.max(used - returned);
        }
        if top + returned > self.slots.len() {
            return Ok(false);
        }
        if returned > 0 && top > used - returned {
            mc.spend_work(returned as u64)?;
            for index in (0..returned).rev() {
                self.slots[top + index].set(self.slots[used - returned + index].get());
            }
        }
        for (slot, value) in self.slots[first..].iter().zip(&values) {
            slot.set(*value);
        }
        let link = &self.slots[record];
        link.set(link.get() & !(u64::from(u32::MAX) << RECORD_RESUME_SHIFT) | u64::from(found.resume) << RECORD_RESUME_SHIFT);
        self.slots[record + SIZE].set(RecordKind::Call.size_word((end - record) as u32));
        self.stacks.set_used(top + returned);
        Ok(true)
    }

    /// Goes on in `frame` with operation `pc`, whose results are the `count` values from slot `to` up. Raises if it wants another number of
    /// them.
    pub(super) fn settle(&mut self, frame: Frame<'gc>, pc: usize, to: usize, count: usize) -> Run<'gc, Next<'gc>> {
        let want = frame.want(pc).ok_or(Stop::malformed())?;
        if matches!(want, WANT_ALL | WANT_TAIL) {
            self.open_end = to + count;
        } else if !takes(want, count) {
            return Err(self.wrong_count(want));
        }
        Ok((frame, pc))
    }
}
