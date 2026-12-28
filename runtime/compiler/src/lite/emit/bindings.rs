//! `let` bindings and closures.

use super::*;

impl<'id, 'gc> Code<'_, '_, 'id, 'gc> {
    /// Binds the binding at `at` of `binds` and those after it, and goes on with `body`.
    pub(super) fn bindings(&mut self, binds: Span<'id, Bind<'id>>, at: usize, body: Id<'id>, dest: Dest, free: u32) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        let Some(&bind) = l4[binds].get(at) else {
            self.todo.push(Task::Expr { id: body, dest, free });
            return Ok(());
        };
        let mut next = free;
        match bind {
            Bind::Val(var, init) if !self.form.read.contains(&var) && !self.form.assigned.contains(&var) => {
                // A statement of a body is such a binding. It takes no register, so that a long body does not run out of them.
                self.todo.push(Task::Expr { id: init, dest: Dest::Drop, free });
                self.todo.push(Task::Let { binds, at: at + 1, body, dest, free });
            }
            Bind::Val(var, init) => {
                self.form.registers.insert(var, free);
                next += 1;
                if let Node::Intrinsic(Prim::Request(Request::Take), args) = l4[init] {
                    let count = self.push_take(&l4[args], free)?;
                    next = next.max(free + count);
                } else {
                    let to = if self.form.read.contains(&var) {
                        Dest::Fresh(free)
                    } else {
                        Dest::Drop
                    };
                    self.todo.push(Task::Expr { id: init, dest: to, free: free + 1 });
                }
                self.todo.push(Task::Let { binds, at: at + 1, body, dest, free: next });
            }
            Bind::Fix(group) => {
                for &(var, _) in &l4[group] {
                    self.form.registers.insert(var, next);
                    next += 1;
                }
                // Each closure can capture every other one, so all of them exist before the first is filled.
                for (register, &(_, fun)) in (free..).zip(&l4[group]) {
                    self.look_at(register);
                    let to = self.register(register)?;
                    self.closure(to, fun)?;
                }
                for (register, &(_, fun)) in (free..).zip(&l4[group]) {
                    self.look_at(register);
                    let to = self.register(register)?;
                    self.captures(to, fun)?;
                }
                self.todo.push(Task::Let { binds, at: at + 1, body, dest, free: next });
            }
        }
        Ok(())
    }

    /// Pushes a `take-values`, whose values go into the registers from `base` up. Returns how many it takes.
    pub(super) fn push_take(&mut self, args: &[Id<'id>], base: u32) -> Result<u32, CompileError> {
        let Some(Node::Quote(count)) = args.first().map(|&count| self.form.l4[count]) else {
            return Err(CompileError::InvalidIrFound("a take of an unknown number of values"));
        };
        let count = count.as_fixnum().and_then(|count| usize::try_from(count).ok()).ok_or(CompileError::InvalidIrFound("a take of an unknown number of values"))?;
        if count > MAX_WANT {
            return Err(CompileError::TooLarge);
        }
        for register in 0..count as u32 {
            self.count(base + register)?;
        }
        self.push_call_row(&args[1..], base);
        let want = if count == 1 {
            WANT_BOUND
        } else {
            field(count)?
        };
        let op = self.push_open(base, args.len() - 2, want)?;
        self.todo.push(Task::Op(op));
        Ok(count as u32)
    }

    /// Makes a closure of `fun` in `to`, with empty upvalues.
    pub(super) fn closure(&mut self, to: u8, fun: Fun<'id>) -> Result<(), CompileError> {
        self.form.funs.push(fun);
        // The form's own code is function 0.
        let index = self.add_constant(Constant::Code(self.form.funs.len()))?;
        self.emit(Op::Closure { to, index })
    }

    /// Fills the upvalues of the closure of `fun` in `closure`.
    pub(super) fn captures(&mut self, closure: u8, fun: Fun<'id>) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        let captures = &l4[l4[fun].captures];
        if captures.is_empty() {
            return Ok(());
        }
        self.emit(Op::Fill { closure, count: field(captures.len())? })?;
        for &capture in captures {
            let op = match capture {
                UpvalSource::Local(var) => {
                    let from = self.variable(var)?;
                    Op::CaptureLocal { from: self.count(from)? }
                }
                UpvalSource::Upvalue(index) => Op::CaptureUpvalue { index: field(index as usize)? },
                UpvalSource::SelfClosure => Op::CaptureSelf,
            };
            self.emit(op)?;
        }
        Ok(())
    }
}
