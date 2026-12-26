//! Operations, registers, constants and labels: what the rest of the emitter writes a function with.

use super::*;

impl<'id, 'gc> Code<'_, '_, 'id, 'gc> {
    /// Returns the number of the next operation.
    pub(super) fn at(&self) -> Result<u32, CompileError> {
        field(self.ops.len())
    }

    pub(super) fn emit(&mut self, op: Op) -> Result<(), CompileError> {
        if op.needs_site() && self.sites.last().map_or(0, |&(_, site)| site) != self.site {
            self.sites.push((self.at()?, self.site));
        }
        self.ops.push(op.pack());
        Ok(())
    }

    /// Emits `op` where the innermost `guards` guards do not cover it.
    pub(super) fn emit_outside(&mut self, op: Op, guards: usize) -> Result<(), CompileError> {
        let at = self.at()?;
        self.emit(op)?;
        let inside = self.entered.len() - guards;
        for guard in &mut self.entered[inside..] {
            guard.holes.push((at, at + 1));
        }
        Ok(())
    }

    /// Returns the name of register `number`, and counts it as used.
    pub(super) fn register(&mut self, number: u32) -> Result<u8, CompileError> {
        self.used = self.used.max(number + 1);
        if number >= REGISTERS {
            return Err(CompileError::TooLarge);
        }
        Ok(number as u8)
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
        self.labels.push(None);
        Label(self.labels.len() - 1)
    }

    /// Makes `label` the place of the next operation. Drops a jump to it that comes right before.
    pub(super) fn bind(&mut self, label: Label) -> Result<(), CompileError> {
        let at = self.at()?;
        if at > self.pinned && self.fixups.last() == Some(&(at - 1, label)) && matches!(Op::unpack(self.ops[at as usize - 1]), Some(Op::Jump { .. })) {
            self.ops.pop();
            self.fixups.pop();
        }
        let at = self.at()?;
        self.labels[label.0] = Some(at);
        self.pinned = at;
        Ok(())
    }

    /// Emits a jump to `label`. If the label has its place already, the jump goes back, which is a loop.
    pub(super) fn jump_to(&mut self, label: Label) -> Result<(), CompileError> {
        let offset = I24::new(0).ok_or(CompileError::TooLarge)?;
        let op = if self.labels[label.0].is_some() {
            Op::Loop { offset }
        } else {
            Op::Jump { offset }
        };
        self.fixups.push((self.at()?, label));
        self.emit(op)
    }

    /// Emits a jump to `label` that is taken if register `test` is true, or with `wanted` false, if it is false.
    pub(super) fn jump_if(&mut self, test: u32, wanted: bool, label: Label) -> Result<(), CompileError> {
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
        self.fixups.push((self.at()?, label));
        let op = if wanted {
            Op::JumpIfTrue { test, offset: 0 }
        } else {
            Op::JumpIfFalse { test, offset: 0 }
        };
        self.emit(op)
    }

    /// Emits the test `op` and the jump to `label` that it takes if it fails.
    pub(super) fn test(&mut self, op: Op, label: Label) -> Result<(), CompileError> {
        self.emit(op)?;
        self.jump_to(label)?;
        self.pinned = self.at()?;
        Ok(())
    }

    /// Writes the offsets of the jumps. Returns `false` if a conditional one does not reach its target.
    pub(super) fn patch(&mut self) -> Result<bool, CompileError> {
        for &(at, label) in &self.fixups {
            let target = self.labels[label.0].ok_or(CompileError::InvalidIrFound("a jump to a label without a place"))?;
            let distance = i32::try_from(i64::from(target) - i64::from(at) - 1).map_err(|_| CompileError::TooLarge)?;
            let op = match Op::unpack(self.ops[at as usize]) {
                Some(Op::Jump { .. }) => Op::Jump { offset: I24::new(distance).ok_or(CompileError::TooLarge)? },
                Some(Op::Loop { .. }) => Op::Loop { offset: I24::new(distance).ok_or(CompileError::TooLarge)? },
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

    /// Returns the register for the value of an operation that goes to `dest`, given the first free one.
    pub(super) fn target(&mut self, dest: Dest, free: u32) -> Result<(u8, u32), CompileError> {
        let number = match dest {
            Dest::Fresh(register) | Dest::Variable(register) => register,
            Dest::Drop | Dest::Tail | Dest::Returned => free,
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
        let source = self.register(from)?;
        match dest {
            Dest::Fresh(to) | Dest::Variable(to) if to != from => {
                let to = self.register(to)?;
                self.emit(Op::Move { to, from: source })
            }
            Dest::Fresh(_) | Dest::Variable(_) | Dest::Drop => Ok(()),
            Dest::Tail | Dest::Returned => self.emit(Op::Return { from: source }),
        }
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

    /// Returns the register of `id` if it is a variable that keeps its value while `later` are evaluated.
    pub(super) fn in_place(&self, id: Id<'id>, later: &[Id<'id>]) -> Result<Option<u32>, CompileError> {
        let l4 = self.form.l4;
        let Node::Ref(VarRef::Local(var)) = l4[id] else { return Ok(None) };
        if self.form.assigned.contains(&var) && !later.iter().all(|&later| matches!(l4[later], Node::Quote(_) | Node::Ref(_))) {
            return Ok(None);
        }
        self.variable(var).map(Some)
    }

    pub(super) fn variable(&self, var: Var) -> Result<u32, CompileError> {
        self.form.registers.get(&var).copied().ok_or(CompileError::Unbound(var))
    }

    /// Returns the registers that hold the values of `args`, and pushes the tasks that put them there. Variables stay where they are.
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
