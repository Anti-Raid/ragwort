//! Host calls that the inner loop runs, and their replies.

use super::*;

impl<'s, 'gc> Run<'s, 'gc> {
    /// Runs host call `host` on `args` registers starting at `base`, the last one spread as in `apply` if `spread` is set, and
    /// handles its reply.
    #[inline(never)]
    pub(super) fn host(&mut self, base: u8, args: u8, host: u16, spread: bool, tail: bool) -> Result<(), Exit<'gc>> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        if usize::from(base) + usize::from(args) > WINDOW || (spread && args == 0) {
            return Err(Fault::Malformed.into());
        }
        let (library, entry) = HostLib::locate(self.hosting.hosts, host).ok_or(Fault::Malformed)?;
        let arity = library.defs.get(usize::from(entry)).ok_or(Fault::Malformed)?.arity;
        let listed;
        let passed = if spread {
            let mut values = Vec::with_capacity(usize::from(args));
            for register in base..base + args - 1 {
                values.push(frame.get(register));
            }
            values.extend(self.cx.list_items(frame.get(base + args - 1))?);
            listed = values;
            Args::Listed(&listed)
        } else {
            Args::Registers(HostArgs::registers(frame, base, args))
        };
        let count = match passed {
            Args::Registers(_) => usize::from(args),
            Args::Listed(values) => values.len(),
        };
        if !arity.takes(count) {
            return Err(Fault::Arity.into());
        }
        let reply = library.run(entry, &mut VmCx::new(mc, &mut self.cx.fuel, passed, *self.hosting))?;
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        self.replied(reply, base, tail)
    }

    /// Handles the reply of a host call made at `base`.
    pub(super) fn replied(&mut self, reply: Reply<Value<'gc>>, base: u8, tail: bool) -> Result<(), Exit<'gc>> {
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
            Reply::Yield(values) => self.yield_reply(values, base, tail),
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
