//! Requests that the inner loop handles without leaving: continuation capture, prompts, aborts and coroutine switches.

use super::*;

impl<'s, 'gc> Run<'s, 'gc> {
    /// Handles the requests that the inner loop can complete by itself. Every other request exits to
    /// the outer loop.
    ///
    /// - `apply` and `keyword-apply` are laid out as a direct call.
    /// - A non-tail `with-mark` sets its continuation mark and calls its procedure in a
    ///   frame above the saved marks. The return restores the saved marks.
    /// - A `with-mark` in tail position sets its mark on the current frame, if that frame can hold
    ///   marks.
    /// - A close or reset of a coroutine that has ended completes here.
    /// - `(call/cc f)`, `(call/ec f)` and `(call/1cc f)` with a closure `f` capture the continuation and call `f`. See
    ///   [`Run::capture`].
    /// - `(call-with-prompt tag handler f)` with a closure `f` pushes its prompt and calls `f`. See [`Run::prompt_call`].
    /// - An abort that runs no winder calls the handler of its prompt. See [`Run::abort_call`].
    ///
    /// Kept out of line. Inlined into the instruction loop, it made every plain call measurably slower.
    #[inline(never)]
    pub(super) fn request(&mut self, base: u8, args: u8, request: Request, spread: bool, tail: bool) -> Result<(), Exit<'gc>> {
        let frame = self.cx.frame;
        let call = match request {
            // An unspread `(apply f x ... list)` call is already laid out as a call frame starting at `base`, with
            // the trailing list ready to spread.
            Request::Apply if !spread => Call { base, argc: args - 2, rest: frame.get(base + args - 1) },
            // The first-class `apply` procedure passes `f` and the list of its other arguments. In `(apply f list)`
            // that list holds only `list`, so the call is `f` with `list` spread. Leading arguments are put in
            // front of it. A last argument that is not a proper list exits to the outer loop.
            Request::Apply if spread && args == 2 => match self.applied(frame.get(base + 1))? {
                Some(rest) => Call { base, argc: 0, rest },
                None => return Err(Exit::Request { base, args, request, spread, tail }),
            },
            Request::KeywordApply if !spread => match self.keyword_call(base, args) {
                Some(call) => call,
                None => return Err(Exit::Request { base, args, request, spread, tail }),
            },
            Request::WithMark if !spread && !tail && args >= 3 => return self.marked_call(base, args, request),
            Request::WithMark if !spread && tail => match self.tail_mark(base, args)? {
                Some(call) => call,
                None => return Err(Exit::Request { base, args, request, spread, tail }),
            },
            Request::CallCc | Request::CallEc | Request::CallOneShot if !spread && args == 1 => return self.capture(base, request, tail),
            Request::CallWithPrompt if !spread && args == 3 => return self.prompt_call(base, tail),
            Request::Abort if !spread && (1..=MAX_PARAMS + 1).contains(&args) => return self.abort_call(base, args, tail),
            Request::Resume | Request::Yield if !spread => return self.switch_task(base, args, request, tail),
            Request::Close | Request::Reset if !spread => match self.ended(base, args, request) {
                Some(value) => {
                    self.cx.acc = value;
                    return if tail {
                        self.return_one()
                    } else {
                        Ok(())
                    };
                }
                None => return Err(Exit::Request { base, args, request, spread, tail }),
            },
            _ => return Err(Exit::Request { base, args, request, spread, tail }),
        };
        if tail {
            self.tail_call(call)
        } else {
            self.call(call, false)
        }
    }

    /// Inner-loop fast path for `(call/cc f)`, `(call/ec f)`, and `(call/1cc f)` when `f` is a
    /// closure and space permits (exiting to the outer loop otherwise). Reifies frames below the
    /// call, captures the continuation (moving to a spare segment for `call/1cc` as in
    /// [`segments::Segments::split`], or pushing a prompt for [`Request::CallEc`]), and invokes `f`
    /// as the new bottom frame.
    ///
    /// Frames below `end` become heap-visible after [`Stack::capture_running`]; the loop must only
    /// write to the new callee frame at or above the new base.
    #[inline(never)]
    pub(super) fn capture(&mut self, base: u8, request: Request, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, task, frame) = (self.cx.mc, self.cx.task, self.cx.frame);
        let exit = Exit::Request { base, args: 1, request, spread: false, tail };
        let procedure = frame.get(base);
        let Some(closure) = procedure.downcast::<Closure>(mc) else { return Err(exit) };
        let (end, link) = self.bottom_call(base, tail)?;
        if end > self.limit {
            return Err(exit);
        }
        // The spare segment that `call/1cc` moves to, if it needs one.
        let spare = if request == Request::CallOneShot && (end > self.stack.base() || matches!(Chains(mc).head(self.stack, task), segments::Head::Split(_))) {
            let current = self.stack.segment(mc);
            let at = task.spare_base(mc) as usize;
            match task.spare(mc) {
                Some(spare) if spare != current && at + segments::SPLIT <= spare.len(mc) => Some((spare, at)),
                _ => return Err(exit),
            }
        } else {
            None
        };
        Chains(mc).reify_running(self.stack, task, end, link)?;
        let (continuation, at) = match request {
            Request::CallEc => (Delimited(mc).exit(task)?, end),
            Request::CallOneShot => match spare {
                Some((spare, at)) => {
                    let len = Chains(mc).split_running(self.stack, task, spare, at)?;
                    self.limit = len.saturating_sub(WINDOW);
                    (Delimited(mc).capture(task, Delimited::default_tag(), prompts::ESCAPE, true)?, at)
                }
                None => {
                    let (kind, one_shot) = match Chains(mc).head(self.stack, task) {
                        segments::Head::Own => (prompts::ESCAPE, true),
                        _ => (prompts::ONCE, false),
                    };
                    (Delimited(mc).capture(task, Delimited::default_tag(), kind, one_shot)?, end)
                }
            },
            _ => (Delimited(mc).capture(task, Delimited::default_tag(), prompts::ESCAPE, false)?, end),
        };
        let callee = self.frames.frame(at).ok_or(Fault::Malformed)?;
        callee.set(CLOSURE, procedure);
        callee.set(ARGS, continuation);
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        let bottom = Link { tail, ..Link::BOTTOM }.value().ok_or(Fault::Malformed)?;
        self.enter(callee, at, closure, Call { base, argc: 1, rest: Value::NULL }, bottom)
    }

    /// Returns where the frames below a request at register `base` end, and the link that returns to them. A request in tail
    /// position replaces its frame, so the frames end below it.
    pub(super) fn bottom_call(&self, base: u8, tail: bool) -> Result<(usize, Link), Exit<'gc>> {
        if tail {
            Ok((self.fp, Link::of(self.cx.frame.get(self.cx.loaded.link())).ok_or(Fault::Malformed)?))
        } else if base > self.cx.loaded.link() {
            Ok((self.fp + usize::from(base), Link::to(self.pc, base)))
        } else {
            Err(Fault::Malformed.into())
        }
    }

    /// Inner-loop fast path for `(call-with-prompt tag handler f)`: reifies frames (like
    /// [`Run::capture`]), pushes the prompt ([`prompts::Delimited::push`]), and calls closure `f` as the new
    /// bottom frame (whose return pops the prompt in [`Run::underflow`]). Exits to the outer loop if
    /// `f` is not a closure, `tag` is invalid, or the segment lacks space.
    #[inline(never)]
    pub(super) fn prompt_call(&mut self, base: u8, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, task, frame) = (self.cx.mc, self.cx.task, self.cx.frame);
        let exit = Exit::Request { base, args: 3, request: Request::CallWithPrompt, spread: false, tail };
        let (tag, handler, procedure) = (frame.get(base), frame.get(base + 1), frame.get(base + 2));
        let Some(closure) = procedure.downcast::<Closure>(mc) else { return Err(exit) };
        if Delimited(mc).tag_of(tag).is_err() {
            return Err(exit);
        }
        let (end, link) = self.bottom_call(base, tail)?;
        if end > self.limit {
            return Err(exit);
        }
        Chains(mc).reify_running(self.stack, task, end, link)?;
        Delimited(mc).push(task, tag, handler)?;
        let callee = self.frames.frame(end).ok_or(Fault::Malformed)?;
        callee.set(CLOSURE, procedure);
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        let bottom = Link { tail, ..Link::BOTTOM }.value().ok_or(Fault::Malformed)?;
        self.enter(callee, end, closure, Call { base, argc: 0, rest: Value::NULL }, bottom)
    }

    /// Inner-loop fast path for `(abort tag value ...)` via [`prompts::Delimited::abortable`]: calls the
    /// prompt's closure handler at the stack base when no winders run. Exits to the outer loop
    /// otherwise.
    #[inline(never)]
    pub(super) fn abort_call(&mut self, base: u8, args: u8, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, task, frame) = (self.cx.mc, self.cx.task, self.cx.frame);
        let exit = Exit::Request { base, args, request: Request::Abort, spread: false, tail };
        if task.park_base(mc) != 0 {
            return Err(exit);
        }
        let Some(found) = Delimited(mc).abortable(task, frame.get(base))? else { return Err(exit) };
        let (handler, argc) = (found.handler, args - 1);
        // The abort drops this frame and its callers. A fault after it would be raised in a frame that is gone, so a handler
        // that refuses the values is left to the outer loop.
        if !self.takes(handler, argc, Value::NULL) {
            return Err(exit);
        }
        Delimited(mc).abort_to(task, &found);
        let at = self.stack.base();
        let callee = self.frames.frame(at).ok_or(Fault::Malformed)?;
        // The callee's registers are at or below the values. So each value is read before a write can reach it.
        for index in 0..argc {
            callee.set(ARGS + index, frame.get(base + 1 + index));
        }
        callee.set(CLOSURE, Value::object(mc, handler));
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        let bottom = Link::BOTTOM.value().ok_or(Fault::Malformed)?;
        self.enter(callee, at, handler, Call { base, argc, rest: Value::NULL }, bottom)
    }

    /// Inner-loop fast path for `co/resume` and `co/yield`: parks the current task in place (see
    /// [`Outer::park`](crate::outer::Outer)) and switches directly to the target's parked frame
    /// when passing 0–1 register values between plainly parked tasks. Exits to the outer loop
    /// otherwise.
    ///
    /// After [`Stack::resume_frame`], the previous task's segment is heap-visible and must not be
    /// written to through unbarriered frame writes.
    #[inline(never)]
    pub(super) fn switch_task(&mut self, base: u8, args: u8, request: Request, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, from, frame) = (self.cx.mc, self.cx.task, self.cx.frame);
        let exit = Exit::Request { base, args, request, spread: false, tail };
        let resuming = request == Request::Resume;
        let (to, passed) = if resuming && (1..=2).contains(&args) {
            let Some(co) = Coroutine::task_of(mc, frame.get(base)) else { return Err(exit) };
            if Coroutine(co).state(mc) != coroutine::PENDING || co.body(mc) != Value::FALSE || co.segment(mc).is_none() {
                return Err(exit);
            }
            (co, args - 1)
        } else if request == Request::Yield && args <= 1 && Coroutine(from).state(mc) == coroutine::RUNNING {
            let Some(to) = Coroutine::task_of(mc, from.resumer(mc)) else { return Err(exit) };
            (to, args)
        } else {
            return Err(exit);
        };
        let parked = to.park_base(mc);
        if parked == 0 {
            return Err(exit);
        }
        let caller = if tail {
            Some(Link::of(frame.get(self.cx.loaded.link())).ok_or(Fault::Malformed)?)
        } else {
            None
        };
        let Some((fp, at)) = Coroutine::place(self.fp, self.pc, base, caller) else { return Err(exit) };
        if fp.checked_sub(self.stack.base()).is_none_or(|below| below > coroutine::PARKED) {
            return Err(exit);
        }
        let value = if passed == 1 {
            Some(frame.get(base + args - 1))
        } else {
            None
        };
        if !Coroutine(from).park(mc, fp, at) {
            return Err(exit);
        }
        Coroutine(from).leave(mc, self.stack)?;
        let evicted = if resuming {
            Coroutine(to).mark_resumed(mc, from, coroutine::RUNNING);
            None
        } else {
            Coroutine(from).mark_suspended(mc, to);
            Coroutine(self.recent.root).keep_idle(mc, from, self.recent.idle).map_err(Fault::from)?
        };
        let segment = to.segment(mc).ok_or(Fault::Malformed)?;
        let (fp, pc) = (to.park_fp(mc) as usize, to.park_pc(mc) as usize);
        let (frame, len) = self.stack.resume_frame(mc, segment, to.base(mc) as usize, fp).ok_or(Fault::Malformed)?;
        // The stack is on the other task's segment now. The task and its frame follow at once, so a fault from here on is raised in the
        // task that the stack runs.
        to.set_park_base(mc, 0);
        (self.cx.frame, self.cx.task, self.fp, self.pc) = (frame, to, fp, pc);
        self.limit = len.saturating_sub(WINDOW);
        let closure = frame.get(CLOSURE).downcast::<Closure>(mc).ok_or(Fault::Malformed)?;
        self.switch(closure)?;
        match value {
            Some(value) => self.cx.acc = value,
            None => (self.cx.acc, self.cx.values) = (Value::VALUES, Value::NULL),
        }
        // Compacting an evicted coroutine allocates, so it can run out of memory. It comes last, when the other task is fully running.
        if let Some(task) = evicted
            && let Some(segment) = Coroutine(task).compact(mc)?
        {
            Coroutine(to).give(mc, segment);
        }
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        Ok(())
    }
}
