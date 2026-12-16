//! Calls that the inner loop lays out itself: `call-with-values`, `with-mark` and `apply`.

use super::*;

impl<'s, 'gc> Run<'s, 'gc> {
    /// Closes or resets the coroutine in register `base` if it has ended. Such a coroutine holds nothing,
    /// so there is nothing to unwind and no task to switch to. Returns the result of the request, which
    /// is void for a close and the coroutine for a reset. Returns `None` if the outer loop has to
    /// handle the request.
    #[inline(never)]
    pub(super) fn ended(&mut self, base: u8, args: u8, request: Request) -> Option<Value<'gc>> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        let coroutine = frame.get(base);
        let task = Coroutine::task_of(mc, coroutine)?;
        if !matches!(Coroutine(task).state(mc), coroutine::DEAD | coroutine::FAILED) {
            return None;
        }
        if request == Request::Close {
            return if args == 1 {
                Some(Value::VOID)
            } else {
                None
            };
        }
        let thunk = frame.get(base + 1);
        if args != 2 || !ragwort_bytecode_core::Procedures(mc).is_procedure(thunk) {
            return None;
        }
        Coroutine(task).reset(mc, thunk);
        Some(coroutine)
    }

    /// Calls the procedure in register `base` with the values in the accumulator, which the last call
    /// returned. One value is moved into the first argument register. A list of values becomes the
    /// call's rest list, and argument binding spreads it.
    #[inline(never)]
    pub(super) fn received(&mut self, base: u8, tail: bool) -> Result<(), Exit<'gc>> {
        let acc = self.cx.acc;
        let call = if acc == Value::VALUES {
            let values = std::mem::replace(&mut self.cx.values, Value::NULL);
            match Context::placed(values) {
                // The last call left its values in registers. They are the arguments, and mostly they are in place already.
                Some((first, count)) => {
                    let call = Call { base, argc: count, rest: Value::NULL };
                    call.fits()?;
                    let frame = self.cx.frame;
                    let args = base + ARGS;
                    if first > args {
                        for index in 0..count {
                            frame.set(args + index, frame.get(first + index));
                        }
                    } else if first < args {
                        for index in (0..count).rev() {
                            frame.set(args + index, frame.get(first + index));
                        }
                    }
                    self.cx.acc = Value::VOID;
                    call
                }
                None => Call { base, argc: 0, rest: values },
            }
        } else {
            let call = Call { base, argc: 1, rest: Value::NULL };
            call.fits()?;
            self.cx.frame.set(base + ARGS, acc);
            call
        };
        if tail {
            self.tail_call(call)
        } else {
            self.call(call, false)
        }
    }

    /// Fast-path `with-mark` in tail position when the current frame already owns a mark boundary
    /// (bottom frame or `link.marks` set). Returns `None` otherwise so the outer loop can reify
    /// caller frames first.
    #[inline(never)]
    pub(super) fn tail_mark(&mut self, base: u8, args: u8) -> Result<Option<Call<'gc>>, Fault> {
        let (mc, frame, task) = (self.cx.mc, self.cx.frame, self.cx.task);
        let link = Link::of(frame.get(self.cx.loaded.link())).ok_or(Fault::Malformed)?;
        let under = if link.is_bottom() {
            Chains(mc).restored(task.chain(mc))
        } else if link.marks {
            let caller = self.fp.checked_sub(usize::from(link.base)).and_then(|caller| self.frames.frame(caller)).ok_or(Fault::Malformed)?;
            caller.get(Kept::under(usize::from(link.base), 0)?.marks as u8)
        } else {
            return Ok(None);
        };
        let (key, value, call) = (frame.get(base), frame.get(base + 1), Call { base: base + 2, argc: args - 3, rest: Value::NULL });
        task.set_attachments(mc, Chains(mc).marked(task.attachments(mc), under, key, value)?);
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        Ok(Some(call))
    }

    /// Returns the arguments that the first-class `apply` passes on, as one list. `operands` is the list of its arguments after the procedure: some leading arguments, then a proper list. The result is the leading arguments followed by the elements of that list.
    ///
    /// Returns `None` for operands of any other shape, and for more than [`LEADING`] leading arguments. The outer loop then runs the request and reports any error.
    #[inline(never)]
    pub(super) fn applied(&mut self, operands: Value<'gc>) -> Result<Option<Value<'gc>>, Fault> {
        let (mc, pairs) = (self.cx.mc, Pairs::new(self.cx.mc));
        let Some(mut cell) = Pair::of(operands) else { return Ok(None) };
        let mut leading = [Value::VOID; LEADING];
        let mut count = 0;
        while let Some(next) = Pair::of(cell.tail(mc)) {
            if count == LEADING {
                return Ok(None);
            }
            leading[count] = cell.head(mc);
            count += 1;
            cell = next;
        }
        let mut rest = cell.head(mc);
        if cell.tail(mc) != Value::NULL || !pairs.is_list(rest) {
            return Ok(None);
        }
        for &value in leading[..count].iter().rev() {
            rest = pairs.cons(value, rest)?.value(mc);
        }
        if count > 0 && mc.step_due() {
            self.cx.fuel.pause();
        }
        Ok(Some(rest))
    }

    /// Performs a non-tail marked call for `with-mark`. Sets the active mark, and offsets the new frame by `SAVED_MARKS` past `base`
    /// to save the previous marks below it. Marked `#[inline(never)]` to prevent bloat in the common call path.
    #[inline(never)]
    pub(super) fn marked_call(&mut self, base: u8, args: u8, request: Request) -> Result<(), Exit<'gc>> {
        let (mc, frame, task) = (self.cx.mc, self.cx.frame, self.cx.task);
        let (procedure, argc) = (frame.get(base + 2), args - 3);
        let call = Call { base: base + SAVED_MARKS, argc, rest: Value::NULL };
        call.fits()?;
        let takes = procedure.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)).is_some_and(|code| code.arity(mc) == i64::from(argc));
        if !takes || self.fp + usize::from(call.base) > self.limit {
            return Err(Exit::Request { base, args, request, spread: false, tail: false });
        }
        let (pairs, saved) = (Pairs::new(mc), task.attachments(mc));
        let (key, value) = (frame.get(base), frame.get(base + 1));
        let mark = pairs.cons(key, value).map_err(Fault::from)?.value(mc);
        let marks = pairs.cons(mark, saved).map_err(Fault::from)?.value(mc);
        let kept = Kept::under(usize::from(call.base), 0)?;
        frame.set(call.base, procedure);
        frame.set(kept.marks as u8, saved);
        task.set_attachments(mc, marks);
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        self.call(call, true)
    }
}
