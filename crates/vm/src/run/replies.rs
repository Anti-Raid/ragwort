//! Reply operations that the inner loop calls: running them and handling their replies.

use super::*;

#[expect(dead_code, reason = "Disabled until host calls replace intrinsic groups.")]
impl<'s, 'gc> Run<'s, 'gc> {
    /// Runs the reply operation at `index` using `args` registers starting at `base`, and handles its reply.
    #[inline(never)]
    pub(super) fn intrinsic(&mut self, base: u8, args: u8, index: u16, tail: bool) -> Result<(), Exit<'gc>> {
        let mc = self.cx.mc;
        let reply = HostReplies::run(index, &mut HostContext { mc, fuel: &mut self.cx.fuel }, HostArgs::registers(self.cx.frame, base, args))?;
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        self.replied(reply, base, args, index, tail)
    }

    /// Leaves the inner loop for the call of a [`Reply::CallThen`] or [`Reply::TryCallThen`]. `held` is the procedure, the list of
    /// its arguments and the state.
    pub(super) fn call_then(&mut self, held: [Value<'gc>; 3], base: u8, tail: bool, then: HostThen<'gc>) -> Result<(), Exit<'gc>> {
        // The outer loop makes the call. The three values wait for it in the registers of this call, where a call's own
        // values go. A frame's window has room for them past any register.
        if usize::from(base) + 3 > WINDOW {
            return Err(Fault::Malformed.into());
        }
        let frame = self.cx.frame;
        frame.set(base, held[0]);
        frame.set(base + 1, held[1]);
        frame.set(base + 2, held[2]);
        Err(Exit::Host { base, tail, then })
    }

    /// Handles the reply of the reply operation at `index`, called with its `args` arguments at `base`.
    pub(super) fn replied(&mut self, reply: Reply<'gc>, base: u8, args: u8, index: u16, tail: bool) -> Result<(), Exit<'gc>> {
        match reply {
            // `Value::VALUES` is the multiple-values marker, not a value. If a host returned it, the accumulator would claim a list of values that does not exist.
            Reply::Value(Value::VALUES) => Err(Fault::WrongType.into()),
            Reply::Value(value) => {
                self.cx.acc = value;
                if tail {
                    self.return_one()
                } else {
                    Ok(())
                }
            }
            Reply::Call(procedure, args) => {
                let call = Call { base, argc: 0, rest: args };
                call.fits()?;
                self.cx.frame.set(base, procedure);
                if tail {
                    self.tail_call(call)
                } else {
                    self.call(call, false)
                }
            }
            Reply::Raise(raised) => Err(Exit::Host { base, tail, then: HostThen::Raise(raised) }),
            Reply::HostYield(values) => Err(Exit::Host { base, tail, then: HostThen::HostYield(values) }),
            Reply::HostCall => Err(Exit::Host { base, tail, then: HostThen::HostCall { index, args } }),
            Reply::Yield(values) => self.yield_reply(values, base, tail),
            Reply::CallThen { procedure, args, then, state } => self.call_then([procedure, args, state], base, tail, HostThen::Call { index, then, catch: None }),
            Reply::TryCallThen { procedure, args, then, catch, state } => {
                self.call_then([procedure, args, state], base, tail, HostThen::Call { index, then, catch: Some(catch) })
            }
        }
    }

    /// Yields the values in the list `values` from the running coroutine, for a reply operation whose registers start at `base`. It runs
    /// as `co/yield` does. Zero values or one value switch to the resumer without leaving the loop. Several values are spread from the
    /// list in the outer loop, as for `(apply co/yield values)`.
    pub(super) fn yield_reply(&mut self, values: Value<'gc>, base: u8, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        if Coroutine::task_of(mc, self.cx.task.resumer(mc)).is_none() {
            return Err(Fault::NoCoroutine.into());
        }
        if values == Value::NULL {
            return self.switch_task(base, 0, Request::Yield, tail);
        }
        if let Some(cell) = Pair::of(values)
            && cell.tail(mc) == Value::NULL
        {
            // As for `Reply::Value`: the marker is not a value.
            if cell.head(mc) == Value::VALUES {
                return Err(Fault::WrongType.into());
            }
            frame.set(base, cell.head(mc));
            return self.switch_task(base, 1, Request::Yield, tail);
        }
        frame.set(base, values);
        Err(Exit::Request { base, args: 1, request: Request::Yield, spread: true, tail })
    }
}
