//! Calls that the inner loop lays out itself: `call-with-values`, `with-mark`, `keyword-apply` and `apply`.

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

    /// Fast-path `keyword-apply` lowering to a direct call to the keyword procedure's core closure
    /// (keyword values in canonical order with [`Value::UNSUPPLIED`] for omitted optionals, followed
    /// by positional arguments). Returns `None` without modifying registers if validation fails,
    /// keywords exceed [`KEYWORDS`], or the laid-out call exceeds `WINDOW`.
    #[inline(never)]
    pub(super) fn keyword_call(&mut self, base: u8, args: u8) -> Option<Call<'gc>> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        let callee = frame.get(base).downcast::<KeywordProcedure>(mc)?;
        let core = callee.core(mc);
        let closure = core.downcast::<Closure>(mc)?;
        let pairs = Pairs::new(mc);
        let (mut given, mut values) = (frame.get(base + 1), frame.get(base + 2));
        let mut passed = [Value::UNSUPPLIED; KEYWORDS];
        let mut count = 0;
        for accepted in pairs.elements(callee.keywords(mc)) {
            if count == KEYWORDS {
                return None;
            }
            match (Pair::of(given), Pair::of(values)) {
                (Some(keyword), Some(value)) if keyword.head(mc) == accepted => {
                    passed[count] = value.head(mc);
                    (given, values) = (keyword.tail(mc), value.tail(mc));
                }
                _ if pairs.elements(callee.required(mc)).any(|required| required == accepted) => return None,
                _ => {}
            }
            count += 1;
        }
        // Keywords that are left over are unknown to the procedure or out of order.
        if given != Value::NULL || values != Value::NULL {
            return None;
        }
        // The positional arguments are in the registers after the three operands, and the last register holds the list of the rest.
        let positional = usize::from(args) - 4;
        let rest = frame.get(base + args - 1);
        if !self.takes(closure, (count + positional) as u8, rest) {
            return None;
        }
        // The core is placed in the register just below its first argument. Up to two keyword values fit in the registers of the `keyword-apply` operands. Each further keyword value shifts the positional arguments up by one register.
        let shift = count.saturating_sub(2);
        let core_at = usize::from(base) + 2 + shift - count;
        if core_at + 1 + count + positional > WINDOW {
            return None;
        }
        let first = usize::from(base) + 3;
        if shift > 0 {
            for i in (0..positional).rev() {
                frame.set((first + shift + i) as u8, frame.get((first + i) as u8));
            }
        }
        frame.set(core_at as u8, core);
        for (i, &value) in passed[..count].iter().enumerate() {
            frame.set((core_at + 1 + i) as u8, value);
        }
        Some(Call { base: core_at as u8, argc: (count + positional) as u8, rest })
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
