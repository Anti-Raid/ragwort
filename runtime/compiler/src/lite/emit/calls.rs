//! Calls, multiple values, and what works like a call: coroutine switches and the other requests.

use super::*;

impl<'id, 'gc> Code<'_, '_, 'id, 'gc> {
    /// Pushes the tasks that put the procedure `parts[0]` into register `base` and its arguments, the rest of `parts`, from
    /// `base + 2` up.
    pub(super) fn push_call_row(&mut self, parts: &[Id<'id>], base: u32) {
        self.todo.push(Task::Expr { id: parts[0], dest: Dest::Fresh(base), free: base + 1 });
        self.push_row(&parts[1..], base + 2);
    }

    /// Emits a call. It is made outside the innermost `guards` guards, and its result goes to `dest`.
    pub(super) fn call(&mut self, callee: Id<'id>, args: Span<'id, Id<'id>>, dest: Dest, free: u32, guards: usize) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        let args = &l4[args];
        let first = Self::row(dest, free);
        let base = self.register(first)?;
        // The link needs its register even without arguments.
        self.register(first + 1)?;
        if args.len() > MAX_WANT {
            return Err(CompileError::TooLarge);
        }
        let count = field(args.len())?;
        let op = match dest {
            Dest::Tail => Op::TailCall { base, count },
            Dest::Returned => Op::Call { base, count, want: WANT_ALL },
            Dest::Drop => Op::Call { base, count, want: WANT_NONE },
            Dest::Fresh(_) | Dest::Variable(_) => Op::Call { base, count, want: 1 },
        };
        self.todo.push(Task::Expr { id: callee, dest: Dest::Fresh(first), free: first + 1 });
        self.push_row(args, first + 2);
        self.todo.push(Task::OutsideOp(op, guards));
        self.push_result(first, dest)
    }

    /// Pushes what comes after a call whose results start at `base`.
    fn push_result(&mut self, base: u32, dest: Dest) -> Result<(), CompileError> {
        match dest {
            Dest::Fresh(_) | Dest::Variable(_) => self.todo.push(Task::Finish { from: base, dest }),
            Dest::Returned => {
                let base = self.register(base)?;
                self.todo.push(Task::Op(Op::ReturnTop { base }));
            }
            Dest::Tail | Dest::Drop => {}
        }
        Ok(())
    }

    /// Returns the `want` of a call of a host function, or of a debug request, that would have `want` as another operation.
    pub(super) fn host_want(dest: Dest, want: u8) -> u8 {
        if dest == Dest::Tail {
            return WANT_TAIL;
        }
        want
    }

    /// Emits `(values arg ...)`.
    pub(super) fn values(&mut self, args: &[Id<'id>], dest: Dest, free: u32) -> Result<(), CompileError> {
        if let [only] = *args {
            // A tail call would give all of its values, and `values` takes one from each argument.
            let place = Self::row(dest, free);
            let (inner, free) = match dest {
                Dest::Tail | Dest::Returned => (Dest::Fresh(place), place + 1),
                _ => (dest, free),
            };
            self.todo.push(Task::Expr { id: only, dest: inner, free });
            if inner != dest {
                self.todo.push(Task::Finish { from: place, dest });
            }
            return Ok(());
        }
        match dest {
            Dest::Tail | Dest::Returned => {
                let base = self.register(free)?;
                self.push_row(args, free);
                self.todo.push(Task::Op(Op::ReturnValues { base, count: field(args.len())? }));
            }
            Dest::Drop => {
                for &id in args {
                    self.todo.push(Task::Expr { id, dest: Dest::Drop, free });
                }
            }
            Dest::Fresh(_) | Dest::Variable(_) => {
                self.push_row(args, free);
                self.todo.push(Task::Op(Op::Fault { kind: Fault::ValueCount.kind() as u16 }));
            }
        }
        Ok(())
    }

    /// Emits a request that the lite tier has.
    pub(super) fn request(&mut self, request: Request, args: &[Id<'id>], dest: Dest, free: u32) -> Result<(), CompileError> {
        match request {
            Request::Raise => {
                let from = self.register(free)?;
                self.push_row(args, free);
                self.todo.push(Task::Op(Op::Raise { from }));
                Ok(())
            }
            Request::RaiseAgain => {
                let from = self.register(free)?;
                self.register(free + 1)?;
                self.push_row(args, free);
                self.todo.push(Task::Op(Op::RaiseAgain { from }));
                Ok(())
            }
            Request::DebugInfo | Request::DebugTraceback => {
                let (first, base, want) = self.switch_row(dest, free)?;
                self.push_row(args, first + 2);
                let (count, want) = (field(args.len())?, Self::host_want(dest, want));
                let op = if request == Request::DebugInfo {
                    Op::DebugInfo { base, count, want }
                } else {
                    Op::DebugTraceback { base, count, want }
                };
                self.todo.push(Task::Op(op));
                self.push_switch_result(first, dest)
            }
            Request::Apply => {
                let first = Self::row(dest, free);
                let last = first + args.len() as u32;
                let at = self.register(last)?;
                self.push_call_row(args, first);
                self.todo.push(Task::Op(Op::Spread { at }));
                self.push_top_call(first, dest)
            }
            Request::Collect => {
                let first = Self::row(dest, free);
                let base = self.register(first)?;
                self.register(first + 1)?;
                self.push_call_row(args, first);
                self.todo.push(Task::Op(Op::Call { base, count: field(args.len() - 1)?, want: WANT_ALL }));
                self.todo.push(Task::Op(Op::List { base }));
                self.todo.push(Task::Finish { from: first, dest });
                Ok(())
            }
            Request::Receive => {
                // The values of the producer land where the arguments of the consumer go.
                let first = Self::row(dest, free);
                let producer = first + 2;
                let base = self.register(producer)?;
                self.register(producer + 1)?;
                self.todo.push(Task::Expr { id: args[0], dest: Dest::Fresh(first), free: first + 1 });
                self.push_call_row(&args[1..], producer);
                self.todo.push(Task::Op(Op::Call { base, count: field(args.len() - 2)?, want: WANT_ALL }));
                self.push_top_call(first, dest)
            }
            Request::Take => {
                // Only a `let` binds a take whose values are read. Here they are not.
                let first = Self::row(dest, free);
                self.push_take(args, first)?;
                self.push_quote(Value::VOID, dest, free)
            }
            Request::Resume => {
                let (first, base, want) = self.switch_row(dest, free)?;
                self.push_call_row(args, first);
                self.todo.push(Task::Op(Op::Resume { base, count: field(args.len() - 1)?, want }));
                self.push_switch_result(first, dest)
            }
            Request::Yield => {
                let (first, base, want) = self.switch_row(dest, free)?;
                self.push_row(args, first + 2);
                self.todo.push(Task::Op(Op::Yield { base, count: field(args.len())?, want }));
                self.push_switch_result(first, dest)
            }
            Request::ResumeError => {
                let (first, base, want) = self.switch_row(dest, free)?;
                self.push_call_row(args, first);
                self.todo.push(Task::Op(Op::ResumeError { base, want }));
                self.push_switch_result(first, dest)
            }
            Request::Close | Request::Reset => {
                let (first, base, want) = self.switch_row(dest, free)?;
                self.push_call_row(args, first);
                if request == Request::Close {
                    let to = self.register(first + 2)?;
                    let index = self.constant(Value::FALSE)?;
                    self.todo.push(Task::Op(Op::Constant { to, index }));
                }
                self.todo.push(Task::Op(Op::Close { base, want }));
                self.push_switch_result(first, dest)
            }
            Request::Finally => {
                let registers = self.operands(args, Dest::Drop, free)?;
                let [co, finalizer] = registers[..] else { return Err(CompileError::InvalidIrFound("a finalizer with other operands")) };
                self.todo.push(Task::Op(Op::Finally { co, finalizer }));
                self.push_quote(Value::VOID, dest, free)
            }
            _ => Err(CompileError::InvalidIrFound("a request that the lite tier does not have")),
        }
    }

    /// Returns the number and the name of the first register of an operation that has its registers as a call has them but is no call,
    /// and its `want`.
    pub(super) fn switch_row(&mut self, dest: Dest, free: u32) -> Result<(u32, u8, u8), CompileError> {
        let first = Self::row(dest, free);
        let base = self.register(first)?;
        self.register(first + 1)?;
        let want = match dest {
            Dest::Tail | Dest::Returned => WANT_ALL,
            Dest::Drop => WANT_NONE,
            Dest::Fresh(_) | Dest::Variable(_) => 1,
        };
        Ok((first, base, want))
    }

    /// Pushes what comes after an operation whose registers `switch_row` gave.
    pub(super) fn push_switch_result(&mut self, first: u32, dest: Dest) -> Result<(), CompileError> {
        if dest == Dest::Tail {
            // No other function takes the place of this one, so it gets the results and returns them.
            return self.push_result(first, Dest::Returned);
        }
        self.push_result(first, dest)
    }

    /// Pushes a call of the procedure in `first` with open values as its last arguments, and what comes after it.
    fn push_top_call(&mut self, first: u32, dest: Dest) -> Result<(), CompileError> {
        let base = self.register(first)?;
        self.register(first + 1)?;
        let op = match dest {
            Dest::Tail => Op::TailCallTop { base },
            Dest::Returned => Op::CallTop { base, want: WANT_ALL },
            Dest::Drop => Op::CallTop { base, want: WANT_NONE },
            Dest::Fresh(_) | Dest::Variable(_) => Op::CallTop { base, want: 1 },
        };
        self.todo.push(Task::Op(op));
        self.push_result(first, dest)
    }

    /// Emits a call of `prim` whose last argument is a list of more arguments.
    pub(super) fn spread(&mut self, prim: Prim, args: Span<'id, Id<'id>>, dest: Dest, free: u32) -> Result<(), CompileError> {
        let args = &self.form.l4[args];
        match prim {
            Prim::Request(Request::Resume) => {
                let (first, base, want) = self.switch_row(dest, free)?;
                let at = self.register(first + args.len() as u32)?;
                if args.len() == 1 {
                    // The coroutine is the first item of the list.
                    self.push_row(args, first + 1);
                    self.todo.push(Task::Op(Op::Spread { at }));
                    self.todo.push(Task::Op(Op::Move { to: base, from: at }));
                } else {
                    self.push_call_row(args, first);
                    self.todo.push(Task::Op(Op::Spread { at }));
                }
                self.todo.push(Task::Op(Op::ResumeTop { base, want }));
                return self.push_switch_result(first, dest);
            }
            Prim::Request(Request::Yield) | Prim::Host { .. } => {
                let (first, base, want) = self.switch_row(dest, free)?;
                let at = self.register(first + 1 + args.len() as u32)?;
                self.push_row(args, first + 2);
                self.todo.push(Task::Op(Op::Spread { at }));
                if let Prim::Host { index, .. } = prim {
                    self.todo.push(Task::Op(Op::HostCallTop { base, want: Self::host_want(dest, want) }));
                    self.todo.push(Task::Op(Op::Number { number: index }));
                } else {
                    self.todo.push(Task::Op(Op::YieldTop { base, want }));
                }
                return self.push_switch_result(first, dest);
            }
            _ => {}
        }
        let first = Self::row(dest, free);
        let base = self.register(first)?;
        let at = self.register(first + args.len() as u32 - 1)?;
        self.push_row(args, first);
        self.todo.push(Task::Op(Op::Spread { at }));
        match prim {
            Prim::Intrinsic(intrinsic) => {
                self.todo.push(Task::Op(Op::IntrinsicTop { base, number: intrinsic.to_u16() }));
                self.todo.push(Task::Finish { from: first, dest });
            }
            Prim::Values if dest.returns() => self.todo.push(Task::Op(Op::ReturnTop { base })),
            Prim::Values => {
                if dest != Dest::Drop {
                    self.todo.push(Task::Op(Op::Expect { base }));
                }
                self.todo.push(Task::Finish { from: first, dest });
            }
            _ => return Err(CompileError::InvalidIrFound("a spread call that the lite tier does not have")),
        }
        Ok(())
    }
}
