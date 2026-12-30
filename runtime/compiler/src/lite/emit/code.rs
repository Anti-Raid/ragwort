//! Operations, registers, constants and labels: what the rest of the emitter writes a function with.

use super::*;

impl<'id, 'gc> Code<'_, '_, 'id, 'gc> {
    /// Returns the number of the next operation.
    pub(super) fn at(&self) -> Result<u32, CompileError> {
        field(self.ops.len())
    }

    pub(super) fn emit(&mut self, op: Op) -> Result<(), CompileError> {
        if op.uses_window() {
            self.shift(self.window)?;
        }
        if op.needs_site() && self.sites.last().map_or(0, |&(_, site)| site) != self.site {
            self.sites.push((self.at()?, self.site));
        }
        self.ops.push(op.pack());
        if op.resets_window() {
            self.shown = 0;
        }
        Ok(())
    }

    /// Makes the window start at register `first`.
    fn shift(&mut self, first: u32) -> Result<(), CompileError> {
        if self.shown != first {
            // The frame must reach that far, even if no operation names a register there.
            let register = self.count(first)?;
            self.ops.push(Op::Shift { first: register }.pack());
            self.shown = first;
        }
        Ok(())
    }

    /// Chooses the window for a task whose first free register is `free`. Afterwards the window has the registers from `free - 1` up to
    /// `free + AHEAD`.
    pub(super) fn look_at(&mut self, free: u32) {
        if free + AHEAD >= self.window + WINDOW || self.window != 0 && free < self.window + BEHIND {
            // Few different windows mean few shifts.
            self.window = free.saturating_sub(BEHIND) / BEHIND * BEHIND;
        }
    }

    /// Returns whether an operation that is emitted now can name register `number`.
    pub(super) fn is_near(&self, number: u32) -> bool {
        (self.window..self.window + WINDOW).contains(&number)
    }

    /// Emits `op` where the innermost `guards` guards do not cover it.
    pub(super) fn emit_outside(&mut self, op: Op, guards: usize) -> Result<(), CompileError> {
        self.emit(op)?;
        let at = self.at()? - 1;
        let inside = self.entered.len() - guards;
        for guard in &mut self.entered[inside..] {
            guard.holes.push((at, at + 1));
        }
        Ok(())
    }

    /// Counts register `number` as used, and returns its name in a field of 16 bits.
    pub(super) fn count(&mut self, number: u32) -> Result<u16, CompileError> {
        self.used = self.used.max(number + 1);
        field(number as usize)
    }

    /// Returns the name of register `number`, which the window must have, and counts it as used.
    pub(super) fn register(&mut self, number: u32) -> Result<u8, CompileError> {
        self.count(number)?;
        let index = number.checked_sub(self.window).ok_or(CompileError::InvalidIrFound("a register before the window"))?;
        u8::try_from(index).map_err(|_| CompileError::InvalidIrFound("a register after the window"))
    }

    /// Returns the number of the constant `value`.
    pub(super) fn constant(&mut self, value: Value<'gc>) -> Result<u16, CompileError> {
        if let Some(&number) = self.numbers.get(&value.to_bits()) {
            return Ok(number);
        }
        let number = self.add_constant(Constant::Value(value))?;
        self.numbers.insert(value.to_bits(), number);
        Ok(number)
    }

    pub(super) fn add_constant(&mut self, constant: Constant<'gc>) -> Result<u16, CompileError> {
        let number = field(self.constants.len())?;
        self.constants.push(constant);
        Ok(number)
    }

    pub(super) fn label(&mut self) -> Label {
        self.labels.push(Place { at: None, window: self.window });
        Label(self.labels.len() - 1)
    }

    /// Makes `label` the place of the next operation. Drops a jump to it that comes right before.
    pub(super) fn bind(&mut self, label: Label) -> Result<(), CompileError> {
        let at = self.at()?;
        if at > self.pinned && self.fixups.last() == Some(&(at - 1, label)) && matches!(Op::unpack(self.ops[at as usize - 1]), Some(Op::Jump { .. })) {
            self.ops.pop();
            self.fixups.pop();
        }
        self.shift(self.labels[label.0].window)?;
        let at = self.at()?;
        self.labels[label.0].at = Some(at);
        self.pinned = at;
        Ok(())
    }

    /// Emits a jump to `label`. If the label has its place already, the jump goes back, which is a loop.
    pub(super) fn jump_to(&mut self, label: Label) -> Result<(), CompileError> {
        let offset = I24::new(0).ok_or(CompileError::TooLarge)?;
        self.shift(self.labels[label.0].window)?;
        let op = if self.labels[label.0].at.is_some() {
            Op::Loop { offset }
        } else {
            Op::Jump { offset }
        };
        if let (Op::Loop { .. }, Some(last)) = (op, self.ops.last_mut())
            && let Some(step) = Op::unpack(*last).and_then(Op::as_step)
        {
            // Code that jumps to the loop operation itself still can.
            *last = step.pack();
        }
        self.fixups.push((self.at()?, label));
        self.emit(op)
    }

    /// Fails if the window at `label` is not the present one. A conditional jump cannot move it.
    fn check_window(&self, label: Label) -> Result<(), CompileError> {
        if self.labels[label.0].window != self.window {
            return Err(CompileError::InvalidIrFound("a conditional jump to another window"));
        }
        Ok(())
    }

    /// Emits a jump to `label` that is taken if register `test` is true, or with `wanted` false, if it is false.
    pub(super) fn jump_if(&mut self, test: u32, wanted: bool, label: Label) -> Result<(), CompileError> {
        self.check_window(label)?;
        let test = self.register(test)?;
        if self.far {
            // The opposite test skips the far jump.
            let op = if wanted {
                Op::JumpIfFalse { test, offset: 1 }
            } else {
                Op::JumpIfTrue { test, offset: 1 }
            };
            self.emit(op)?;
            self.jump_to(label)?;
            self.pinned = self.at()?;
            return Ok(());
        }
        let op = if wanted {
            Op::JumpIfTrue { test, offset: 0 }
        } else {
            Op::JumpIfFalse { test, offset: 0 }
        };
        self.emit(op)?;
        self.fixups.push((self.at()? - 1, label));
        Ok(())
    }

    /// Emits the test `op` and the jump to `label` that it takes if it fails.
    pub(super) fn test(&mut self, op: Op, label: Label) -> Result<(), CompileError> {
        self.check_window(label)?;
        self.emit(op)?;
        self.jump_to(label)?;
        self.pinned = self.at()?;
        Ok(())
    }

    /// Writes the offsets of the jumps. Returns `false` if a conditional one does not reach its target.
    pub(super) fn patch(&mut self) -> Result<bool, CompileError> {
        for &(at, label) in &self.fixups {
            let target = self.labels[label.0].at.ok_or(CompileError::InvalidIrFound("a jump to a label without a place"))?;
            let distance = i32::try_from(i64::from(target) - i64::from(at) - 1).map_err(|_| CompileError::TooLarge)?;
            let op = match Op::unpack(self.ops[at as usize]) {
                Some(Op::Jump { .. }) => Op::Jump { offset: I24::new(distance).ok_or(CompileError::TooLarge)? },
                Some(Op::Loop { .. }) => {
                    // The step and the test count registers from the same window, that of the label.
                    if let Some(before) = (at as usize).checked_sub(1)
                        && let (Some(step), Some(test)) = (Op::unpack(self.ops[before]), Op::unpack(self.ops[target as usize]))
                    {
                        self.ops[before] = step.before(test).pack();
                    }
                    Op::Loop { offset: I24::new(distance).ok_or(CompileError::TooLarge)? }
                }
                Some(Op::JumpIfFalse { test, .. }) => {
                    let Ok(offset) = i16::try_from(distance) else { return Ok(false) };
                    Op::JumpIfFalse { test, offset }
                }
                Some(Op::JumpIfTrue { test, .. }) => {
                    let Ok(offset) = i16::try_from(distance) else { return Ok(false) };
                    Op::JumpIfTrue { test, offset }
                }
                _ => return Err(CompileError::InvalidIrFound("a jump that is no jump")),
            };
            self.ops[at as usize] = op.pack();
        }
        Ok(true)
    }

    /// Returns the register for the value of an operation that goes to `dest`, given the first free one. [`Code::finish`] then moves
    /// the value if `dest` is another register.
    pub(super) fn target(&mut self, dest: Dest, free: u32) -> Result<(u8, u32), CompileError> {
        let number = match dest {
            Dest::Fresh(register) | Dest::Variable(register) if self.is_near(register) => register,
            _ => free,
        };
        Ok((self.register(number)?, number))
    }

    /// Returns the first of a row of free registers whose first one gets the value for `dest`, if it can.
    pub(super) fn row(dest: Dest, free: u32) -> u32 {
        match dest {
            Dest::Fresh(register) if register + 1 == free => register,
            _ => free,
        }
    }

    pub(super) fn finish(&mut self, from: u32, dest: Dest) -> Result<(), CompileError> {
        self.count(from)?;
        let window = self.window;
        match dest {
            Dest::Fresh(to) | Dest::Variable(to) if to != from => self.copy(to, from)?,
            Dest::Fresh(_) | Dest::Variable(_) | Dest::Drop => {}
            Dest::Tail | Dest::Returned => {
                if !self.is_near(from) {
                    self.look_at(from);
                }
                let from = self.register(from)?;
                self.emit(Op::Return { from })?;
            }
        }
        // The tasks that the caller has pushed belong to its window.
        self.window = window;
        Ok(())
    }

    /// Copies register `from` to register `to`. This may change the window.
    fn copy(&mut self, to: u32, from: u32) -> Result<(), CompileError> {
        if self.is_near(to) {
            let near = self.register(to)?;
            if self.is_near(from) {
                let from = self.register(from)?;
                return self.emit(Op::Move { to: near, from });
            }
            let from = self.count(from)?;
            return self.emit(Op::LoadFar { to: near, from });
        }
        if !self.is_near(from) {
            self.look_at(from);
        }
        let from = self.register(from)?;
        let to = self.count(to)?;
        self.emit(Op::StoreFar { from, to })
    }

    /// Puts the constant `value` where `dest` says.
    pub(super) fn quote(&mut self, value: Value<'gc>, dest: Dest, free: u32) -> Result<(), CompileError> {
        if dest == Dest::Drop {
            return Ok(());
        }
        let (to, number) = self.target(dest, free)?;
        let small = value.as_fixnum().and_then(|number| i16::try_from(number).ok());
        let op = match small {
            Some(value) => Op::Small { to, value },
            None => Op::Constant { to, index: self.constant(value)? },
        };
        self.emit(op)?;
        self.finish(number, dest)
    }

    /// Pushes the tasks that evaluate `args` into the registers from `base` up.
    pub(super) fn push_row(&mut self, args: &[Id<'id>], base: u32) {
        for (register, &id) in (base..).zip(args) {
            self.todo.push(Task::Expr { id, dest: Dest::Fresh(register), free: register + 1 });
        }
    }

    /// Returns the register of `id` if it is a variable in the window that keeps its value while `later` are evaluated.
    pub(super) fn in_place(&self, id: Id<'id>, later: &[Id<'id>]) -> Result<Option<u32>, CompileError> {
        let l4 = self.form.l4;
        let Node::Ref(VarRef::Local(var)) = l4[id] else { return Ok(None) };
        if self.form.assigned.contains(&var) && !later.iter().all(|&later| matches!(l4[later], Node::Quote(_) | Node::Ref(_))) {
            return Ok(None);
        }
        let register = self.variable(var)?;
        if !self.is_near(register) {
            return Ok(None);
        }
        Ok(Some(register))
    }

    pub(super) fn variable(&self, var: Var) -> Result<u32, CompileError> {
        self.form.registers.get(&var).copied().ok_or(CompileError::Unbound(var))
    }

    /// Returns the registers that hold the values of `args`, and pushes the tasks that put them there. Variables in the window stay where
    /// they are.
    pub(super) fn operands(&mut self, args: &[Id<'id>], dest: Dest, free: u32) -> Result<Vec<u8>, CompileError> {
        let mut next = Self::row(dest, free);
        let mut registers = Vec::with_capacity(args.len());
        for (index, &id) in args.iter().enumerate() {
            let number = match self.in_place(id, &args[index + 1..])? {
                Some(register) => register,
                None => {
                    let register = next;
                    next += 1;
                    self.todo.push(Task::Expr { id, dest: Dest::Fresh(register), free: next.max(free) });
                    register
                }
            };
            registers.push(self.register(number)?);
        }
        Ok(registers)
    }

    /// Pushes the operations that put the constant `value` where `dest` says.
    pub(super) fn push_quote(&mut self, value: Value<'gc>, dest: Dest, free: u32) -> Result<(), CompileError> {
        if dest == Dest::Drop {
            return Ok(());
        }
        let (to, from) = self.target(dest, free)?;
        let index = self.constant(value)?;
        self.todo.push(Task::Op(Op::Constant { to, index }));
        self.todo.push(Task::Finish { from, dest });
        Ok(())
    }
}
