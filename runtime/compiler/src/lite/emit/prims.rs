//! Intrinsics, module variables and the other primitives.

use super::*;

impl<'id, 'gc> Code<'_, '_, 'id, 'gc> {
    /// Emits a call of the primitive `prim`.
    pub(super) fn primitive(&mut self, prim: Prim, args: Span<'id, Id<'id>>, dest: Dest, free: u32) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        let args = &l4[args];
        if !prim.takes(args.len()) {
            let expected = prim.expected_arity().unwrap_or(ragwort_common_core::ExpectedArity::AtLeast(0));
            return Err(CompileError::Arity { prim, expected, got: args.len() });
        }
        match prim {
            Prim::Intrinsic(intrinsic) => self.intrinsic(intrinsic, args, dest, free),
            Prim::Values => self.values(args, dest, free),
            Prim::Taken => {
                let (Node::Ref(VarRef::Local(take)), Node::Quote(index)) = (l4[args[0]], l4[args[1]]) else {
                    return Err(CompileError::InvalidIrFound("a taken value of no take"));
                };
                let index = index.as_fixnum().and_then(|index| u32::try_from(index).ok()).ok_or(CompileError::InvalidIrFound("a taken value of no take"))?;
                let from = self.variable(take)? + index;
                self.finish(from, dest)
            }
            Prim::Slot(op, slot) => self.slot(op, slot, args, dest, free),
            Prim::Machine(op) if args.len() <= 2 => {
                if op == MachineOp::CaughtTrace {
                    // A handler takes the calls before it does anything else.
                    for guard in &mut self.guards[self.handled..] {
                        guard.takes_trace = true;
                    }
                }
                let first = Self::row(dest, free);
                let at = self.register(first)?;
                self.push_row(args, first);
                self.todo.push(Task::Op(Op::Machine { at, number: op as u16 }));
                self.todo.push(Task::Finish { from: first, dest });
                Ok(())
            }
            Prim::Request(request) => self.request(request, args, dest, free),
            Prim::Host { index, .. } => {
                let (first, base, want) = self.switch_row(dest, free)?;
                self.push_row(args, first + super::calls::HEAD);
                let want = Self::host_want(dest, want);
                let op = match self.counted(args.len(), first + super::calls::HEAD) {
                    Some(count) => Op::HostCall { base, count, want },
                    None => Op::HostCallTop { base, want },
                };
                self.todo.push(Task::Op(op));
                self.todo.push(Task::Op(Op::Number { number: index }));
                self.push_switch_result(first, dest)
            }
            Prim::Machine(_) => Err(CompileError::InvalidIrFound("an operation that the lite tier does not have")),
        }
    }

    fn slot(&mut self, op: SlotOp, slot: u32, args: &[Id<'id>], dest: Dest, free: u32) -> Result<(), CompileError> {
        self.form.slots = self.form.slots.max(slot as usize + 1);
        let slot = field(slot as usize)?;
        match op {
            SlotOp::Load | SlotOp::LoadChecked => {
                let (to, number) = self.target(dest, free)?;
                let op = if op == SlotOp::Load {
                    Op::Load { to, slot }
                } else {
                    Op::LoadChecked { to, slot }
                };
                self.emit(op)?;
                self.finish(number, dest)
            }
            SlotOp::Store | SlotOp::StoreChecked => {
                let from = self.operands(args, Dest::Drop, free)?[0];
                let op = if op == SlotOp::Store {
                    Op::Store { from, slot }
                } else {
                    Op::StoreChecked { from, slot }
                };
                self.todo.push(Task::Op(op));
                self.push_quote(Value::VOID, dest, free)
            }
        }
    }

    /// Returns the operation that the loop has for `intrinsic` with operands in `registers`, if it has one.
    fn inline(intrinsic: Intrinsic, to: u8, registers: &[u8]) -> Option<Op> {
        Some(match (intrinsic, registers) {
            (Intrinsic::Car, &[from]) => Op::Car { to, from },
            (Intrinsic::Cdr, &[from]) => Op::Cdr { to, from },
            (Intrinsic::IsNull, &[from]) => Op::IsNull { to, from },
            (Intrinsic::IsPair, &[from]) => Op::IsPair { to, from },
            (Intrinsic::IsFixnum, &[from]) => Op::IsFixnum { to, from },
            (Intrinsic::Not, &[from]) => Op::Not { to, from },
            (Intrinsic::Unbox, &[from]) => Op::Unbox { to, from },
            (Intrinsic::Defined, &[from]) => Op::Defined { to, from },
            (Intrinsic::KindIndex, &[from]) => Op::KindIndex { to, from },
            (Intrinsic::VectorLength, &[from]) => Op::VectorLength { to, from },
            (Intrinsic::TableMeta, &[from]) => Op::TableMeta { to, from },
            (Intrinsic::Cons, &[head, tail]) => Op::Cons { to, head, tail },
            (Intrinsic::Eq, &[left, right]) => Op::Eq { to, left, right },
            (Intrinsic::Add, &[left, right]) => Op::Add { to, left, right },
            (Intrinsic::Sub, &[left, right]) => Op::Sub { to, left, right },
            (Intrinsic::Mul, &[left, right]) => Op::Mul { to, left, right },
            (Intrinsic::BitwiseAnd, &[left, right]) => Op::BitAnd { to, left, right },
            (Intrinsic::NumEq, &[left, right]) => Op::NumEq { to, left, right },
            (Intrinsic::Lt, &[left, right]) => Op::Less { to, left, right },
            (Intrinsic::Le, &[left, right]) => Op::LessEq { to, left, right },
            (Intrinsic::Gt, &[left, right]) => Op::Greater { to, left, right },
            (Intrinsic::Ge, &[left, right]) => Op::GreaterEq { to, left, right },
            (Intrinsic::VectorRef, &[vector, index]) => Op::VectorRef { to, vector, index },
            (Intrinsic::IsTableOfType, &[from, kind]) => Op::IsOfType { to, from, kind },
            (Intrinsic::VariantIndex, &[from, kind]) => Op::VariantIndex { to, from, kind },
            (_, &[from]) => Op::IsKind { to, from, kind: intrinsic.tested_by()?.single()?.number() },
            _ => return None,
        })
    }

    /// Returns whether `inline` has an operation for `intrinsic` with `count` operands.
    fn has_inline(intrinsic: Intrinsic, count: usize) -> bool {
        match count {
            1 => Self::inline(intrinsic, 0, &[0]).is_some(),
            2 => Self::inline(intrinsic, 0, &[0, 0]).is_some(),
            _ => false,
        }
    }

    /// Returns the variable part and the number of a sum with a small constant, or of a difference from which one is taken.
    pub(super) fn small_sum(&self, intrinsic: Intrinsic, args: &[Id<'id>]) -> Option<(Id<'id>, i8)> {
        let [left, right] = *args else { return None };
        let l4 = self.form.l4;
        let number = |value: Value<'gc>| value.as_fixnum();
        match (intrinsic, l4[left], l4[right]) {
            (Intrinsic::Add, _, Node::Quote(value)) => Some((left, i8::try_from(number(value)?).ok()?)),
            (Intrinsic::Add, Node::Quote(value), _) => Some((right, i8::try_from(number(value)?).ok()?)),
            (Intrinsic::Sub, _, Node::Quote(value)) => Some((left, i8::try_from(number(value)?).ok()?)),
            _ => None,
        }
    }

    fn intrinsic(&mut self, intrinsic: Intrinsic, args: &[Id<'id>], dest: Dest, free: u32) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        if let Some((arg, right)) = self.small_sum(intrinsic, args) {
            let registers = self.operands(&[arg], dest, free)?;
            let (to, number) = self.target(dest, free)?;
            let op = if intrinsic == Intrinsic::Sub {
                Op::SubSmall { to, left: registers[0], right }
            } else {
                Op::AddSmall { to, left: registers[0], right }
            };
            self.todo.push(Task::Op(op));
            self.todo.push(Task::Finish { from: number, dest });
            return Ok(());
        }
        if let (Intrinsic::ModuleRef, &[module, slot]) = (intrinsic, args)
            && let (Node::Quote(module), Node::Quote(slot)) = (l4[module], l4[slot])
        {
            let (to, number) = self.target(dest, free)?;
            let index = self.import(module, slot)?;
            self.emit(Op::Import { to, index })?;
            return self.finish(number, dest);
        }
        if let (Intrinsic::VectorSet, &[_, _, _]) | (Intrinsic::SetBox, &[_, _]) = (intrinsic, args) {
            let registers = self.operands(args, Dest::Drop, free)?;
            let op = match registers[..] {
                [vector, index, from] => Op::VectorSet { vector, index, from },
                [target, from] => Op::SetBox { target, from },
                _ => return Err(CompileError::InvalidIrFound("a write with other operands")),
            };
            self.todo.push(Task::Op(op));
            return self.push_quote(Value::VOID, dest, free);
        }
        if Self::has_inline(intrinsic, args.len()) {
            let registers = self.operands(args, dest, free)?;
            let (to, number) = self.target(dest, free)?;
            let op = Self::inline(intrinsic, to, &registers).ok_or(CompileError::InvalidIrFound("an operation without a form"))?;
            self.todo.push(Task::Op(op));
            self.todo.push(Task::Finish { from: number, dest });
            return Ok(());
        }
        if let (Intrinsic::TableRef | Intrinsic::TableSet, &[table, key, other]) = (intrinsic, args)
            && let Some(cell) = self.cell(key)?
        {
            if intrinsic == Intrinsic::TableSet {
                let registers = self.operands(&[table, other], Dest::Drop, free)?;
                self.todo.push(Task::Op(Op::TableSet { table: registers[0], from: registers[1] }));
                self.todo.push(Task::Op(Op::Site { cell }));
                return self.push_quote(Value::VOID, dest, free);
            }
            let registers = self.operands(&[table, other], dest, free)?;
            let (to, number) = self.target(dest, free)?;
            self.todo.push(Task::Op(Op::TableRef { to, table: registers[0], default: registers[1] }));
            self.todo.push(Task::Op(Op::Site { cell }));
            self.todo.push(Task::Finish { from: number, dest });
            return Ok(());
        }
        if let (Intrinsic::TableRef, &[table, key]) = (intrinsic, args)
            && let Some(cell) = self.cell(key)?
        {
            let registers = self.operands(&[table], dest, free)?;
            let (to, number) = self.target(dest, free)?;
            self.todo.push(Task::Op(Op::TableGet { to, table: registers[0] }));
            self.todo.push(Task::Op(Op::Site { cell }));
            self.todo.push(Task::Finish { from: number, dest });
            return Ok(());
        }
        if let (Intrinsic::TableRef, &[_, _]) = (intrinsic, args) {
            let registers = self.operands(args, dest, free)?;
            let (to, number) = self.target(dest, free)?;
            self.todo.push(Task::Op(Op::KeyedGet { to, table: registers[0], key: registers[1] }));
            self.todo.push(Task::Finish { from: number, dest });
            return Ok(());
        }
        if let (Intrinsic::TableSet, &[_, _, _]) = (intrinsic, args) {
            let registers = self.operands(args, Dest::Drop, free)?;
            self.todo.push(Task::Op(Op::KeyedSet { table: registers[0], key: registers[1], from: registers[2] }));
            return self.push_quote(Value::VOID, dest, free);
        }
        let first = Self::row(dest, free);
        let base = self.register(first)?;
        let number = intrinsic.to_u16();
        self.push_row(args, first);
        match args.len() {
            0 => self.todo.push(Task::Op(Op::Intrinsic0 { base, number })),
            1 => self.todo.push(Task::Op(Op::Intrinsic1 { base, number })),
            2 => self.todo.push(Task::Op(Op::Intrinsic2 { base, number })),
            3 => self.todo.push(Task::Op(Op::Intrinsic3 { base, number })),
            count => match self.counted(count, first) {
                Some(count) => {
                    self.todo.push(Task::Op(Op::IntrinsicMany { base, count }));
                    self.todo.push(Task::Op(Op::Number { number }));
                }
                None => self.todo.push(Task::Op(Op::IntrinsicTop { base, number })),
            },
        }
        self.todo.push(Task::Finish { from: first, dest });
        Ok(())
    }

    /// Returns the number of a new cell for a table operation with the key `key`, or `None` if the key is no constant or there are too many.
    fn cell(&mut self, key: Id<'id>) -> Result<Option<u16>, CompileError> {
        let Node::Quote(key) = self.form.l4[key] else { return Ok(None) };
        let Ok(number) = u16::try_from(self.cells.len()) else { return Ok(None) };
        let key = self.constant(key)?;
        self.cells.push(LiteCell::new(key));
        Ok(Some(number))
    }

    /// Returns the first of two constants that name variable `slot` of `module`.
    fn import(&mut self, module: Value<'gc>, slot: Value<'gc>) -> Result<u16, CompileError> {
        if let Some(&index) = self.imports.get(&(module.to_bits(), slot.to_bits())) {
            return Ok(index);
        }
        let index = self.add_constant(Constant::Value(module))?;
        self.add_constant(Constant::Value(slot))?;
        self.imports.insert((module.to_bits(), slot.to_bits()), index);
        Ok(index)
    }
}
