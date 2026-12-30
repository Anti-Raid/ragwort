//! Branches, switches, guards and local jumps.

use super::*;

impl<'id, 'gc> Code<'_, '_, 'id, 'gc> {
    pub(super) fn branch(&mut self, mut test: Id<'id>, mut then: Id<'id>, mut other: Id<'id>, dest: Dest, free: u32) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        while let Node::Intrinsic(Prim::Intrinsic(Intrinsic::Not), args) = l4[test] {
            let [arg] = l4[args] else { break };
            test = arg;
            std::mem::swap(&mut then, &mut other);
        }
        let otherwise = self.label();
        if let Some(op) = self.tested(test, free)? {
            self.todo.push(Task::Test { op, to: otherwise });
        } else if let Some(register) = self.in_place(test, &[])? {
            self.todo.push(Task::JumpIf { test: register, wanted: false, to: otherwise });
        } else {
            self.todo.push(Task::Expr { id: test, dest: Dest::Fresh(free), free: free + 1 });
            self.todo.push(Task::JumpIf { test: free, wanted: false, to: otherwise });
        }
        self.todo.push(Task::Expr { id: then, dest, free });
        if dest.returns() {
            self.todo.push(Task::Bind(otherwise));
            self.todo.push(Task::Expr { id: other, dest, free });
        } else {
            let end = self.label();
            self.todo.push(Task::Jump(end));
            self.todo.push(Task::Bind(otherwise));
            self.todo.push(Task::Expr { id: other, dest, free });
            self.todo.push(Task::Bind(end));
        }
        Ok(())
    }

    /// Returns the test operation for the condition `test`, if there is one, and pushes the tasks that put its operands into registers.
    fn tested(&mut self, test: Id<'id>, free: u32) -> Result<Option<Op>, CompileError> {
        let l4 = self.form.l4;
        let Node::Intrinsic(Prim::Intrinsic(intrinsic), args) = l4[test] else { return Ok(None) };
        let args = &l4[args];
        if let &[left, right] = args
            && let Node::Quote(value) = l4[right]
            && let Some(right) = value.as_fixnum().and_then(|number| i16::try_from(number).ok())
            && Self::small_test(intrinsic, 0, right).is_some()
        {
            let registers = self.operands(&[left], Dest::Drop, free)?;
            return Ok(Self::small_test(intrinsic, registers[0], right));
        }
        if !Self::has_register_test(intrinsic, args.len()) {
            return Ok(None);
        }
        let registers = self.operands(args, Dest::Drop, free)?;
        Ok(Self::register_test(intrinsic, &registers))
    }

    fn register_test(intrinsic: Intrinsic, registers: &[u8]) -> Option<Op> {
        Some(match (intrinsic, registers) {
            (Intrinsic::IsNull, &[from]) => Op::TestNull { from },
            (Intrinsic::IsPair, &[from]) => Op::TestPair { from },
            (Intrinsic::IsFixnum, &[from]) => Op::TestFixnum { from },
            (Intrinsic::Eq, &[left, right]) => Op::TestEq { left, right },
            (Intrinsic::NumEq, &[left, right]) => Op::TestNumEq { left, right },
            (Intrinsic::Lt, &[left, right]) => Op::TestLess { left, right },
            (Intrinsic::Le, &[left, right]) => Op::TestLessEq { left, right },
            (Intrinsic::Gt, &[left, right]) => Op::TestGreater { left, right },
            (Intrinsic::Ge, &[left, right]) => Op::TestGreaterEq { left, right },
            (_, &[from]) => Op::TestKind { from, kind: intrinsic.tested_by()?.single()?.number() },
            _ => return None,
        })
    }

    /// Returns whether `register_test` has an operation for `intrinsic` with `count` operands.
    fn has_register_test(intrinsic: Intrinsic, count: usize) -> bool {
        match count {
            1 => Self::register_test(intrinsic, &[0]).is_some(),
            2 => Self::register_test(intrinsic, &[0, 0]).is_some(),
            _ => false,
        }
    }

    fn small_test(intrinsic: Intrinsic, left: u8, right: i16) -> Option<Op> {
        Some(match intrinsic {
            Intrinsic::Eq => Op::TestEqSmall { left, right },
            Intrinsic::NumEq => Op::TestNumEqSmall { left, right },
            Intrinsic::Lt => Op::TestLessSmall { left, right },
            Intrinsic::Le => Op::TestLessEqSmall { left, right },
            Intrinsic::Gt => Op::TestGreaterSmall { left, right },
            Intrinsic::Ge => Op::TestGreaterEqSmall { left, right },
            _ => return None,
        })
    }

    /// Returns a new label for each of `arms`.
    pub(super) fn labels_of(&mut self, arms: Span<'id, Id<'id>>) -> Vec<Label> {
        let mut labels = Vec::new();
        for _ in &self.form.l4[arms] {
            labels.push(self.label());
        }
        labels
    }

    /// Pushes what comes after a [`Op::Switch`]: a jump to each of `targets`, `other` at `otherwise`, and `arms` at their `labels`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn push_arms(&mut self, targets: &[Label], otherwise: Label, labels: &[Label], arms: Span<'id, Id<'id>>, other: Id<'id>, dest: Dest, free: u32) {
        let end = self.label();
        for &target in targets {
            self.todo.push(Task::Jump(target));
        }
        // The place of this label is right after the jumps, which must all stay.
        self.todo.push(Task::Bind(otherwise));
        self.todo.push(Task::Expr { id: other, dest, free });
        self.todo.push(Task::Jump(end));
        for (&label, &arm) in labels.iter().zip(&self.form.l4[arms]) {
            self.todo.push(Task::Bind(label));
            self.todo.push(Task::Expr { id: arm, dest, free });
            self.todo.push(Task::Jump(end));
        }
        self.todo.push(Task::Bind(end));
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn cases(&mut self, value: Id<'id>, cases: Span<'id, Case<'gc>>, test: Match, arms: Span<'id, Id<'id>>, other: Id<'id>, dest: Dest, free: u32) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        let at = self.register(free)?;
        let otherwise = self.label();
        let labels = self.labels_of(arms);
        // One jump for each position that the search can give. Several keys may have the same arm.
        let mut targets = Vec::new();
        let find = if test == Match::Kind {
            for case in &l4[cases] {
                let kind = case.key.as_fixnum().and_then(|kind| usize::try_from(kind).ok()).ok_or(CompileError::InvalidIrFound("a kind that is no number"))?;
                if kind >= targets.len() {
                    targets.resize(kind + 1, otherwise);
                }
                // The first case with a key counts.
                if targets[kind] == otherwise {
                    targets[kind] = labels[case.arm as usize];
                }
            }
            Op::KindIndex { to: at, from: at }
        } else {
            let mut keys = Vec::with_capacity(l4[cases].len());
            for case in &l4[cases] {
                keys.push(case.key);
                targets.push(labels[case.arm as usize]);
            }
            let keys = self.add_constant(Constant::Keys(keys))?;
            if test == Match::Equal {
                Op::FindEqual { at, keys }
            } else {
                Op::FindEqv { at, keys }
            }
        };
        self.todo.push(Task::Expr { id: value, dest: Dest::Fresh(free), free: free + 1 });
        self.todo.push(Task::Op(find));
        self.todo.push(Task::Op(Op::Switch { index: at, count: field(targets.len())? }));
        self.push_arms(&targets, otherwise, &labels, arms, other, dest, free);
        Ok(())
    }

    /// Emits a guard. `body` runs with the guard, and `handler` without it.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn guard(&mut self, var: Var, traced: bool, body: Id<'id>, handler: Id<'id>, dest: Dest, free: u32) -> Result<(), CompileError> {
        let first = self.register(free)?;
        let (mut caught, mut winders) = (free, None);
        if self.form.l4.makes_calls(body) {
            // Only a call can change the winders.
            self.emit(Op::Machine { at: first, number: MachineOp::Winders as u16 })?;
            winders = Some(free);
            caught = free + 1;
        }
        self.count(caught)?;
        self.form.registers.insert(var, caught);
        let start = self.at()?;
        self.pinned = start;
        self.entered.push(Guard { start, holes: Vec::new(), traced, dest });
        let inside = if dest == Dest::Tail {
            Dest::Returned
        } else {
            dest
        };
        let end = self.label();
        self.todo.push(Task::Expr { id: body, dest: inside, free: caught });
        self.todo.push(Task::EndGuard { label: end, caught, winders });
        self.todo.push(Task::Expr { id: handler, dest, free: caught + 1 });
        self.todo.push(Task::Bind(end));
        Ok(())
    }

    /// Ends the body of the innermost guard and starts its handler.
    pub(super) fn end_guard(&mut self, label: Label, caught: u32, winders: Option<u32>) -> Result<(), CompileError> {
        let guard = self.entered.pop().ok_or(CompileError::InvalidIrFound("the end of no guard"))?;
        let end = self.at()?;
        if !guard.dest.returns() {
            self.jump_to(label)?;
        }
        let handler = self.at()?;
        self.pinned = handler;
        self.shown = 0;
        let caught = self.count(caught)?;
        let winders = winders.map(|register| self.count(register)).transpose()?;
        self.handled = self.guards.len();
        let mut start = guard.start;
        for (from, to) in guard.holes.into_iter().chain([(end, end)]) {
            if start < from {
                self.guards.push(LiteGuard { start, end: from, handler, caught, winders, traced: guard.traced, takes_trace: false });
            }
            start = to;
        }
        Ok(())
    }

    pub(super) fn join(&mut self, scope: Id<'id>, codes: Span<'id, JoinCode<'id>>, dest: Dest, free: u32) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        let mut next = free;
        let mut labels = Vec::with_capacity(l4[codes].len());
        for code in &l4[codes] {
            for &param in &l4[code.params] {
                self.count(next)?;
                self.form.registers.insert(param, next);
                next += 1;
            }
            let label = self.label();
            labels.push(label);
            self.joins.insert(code.id, Join { label, params: code.params, body: code.body });
        }
        let end = self.label();
        self.todo.push(Task::Expr { id: scope, dest, free: next });
        if !dest.returns() {
            self.todo.push(Task::Jump(end));
        }
        for (code, &label) in l4[codes].iter().zip(&labels) {
            self.todo.push(Task::Bind(label));
            self.todo.push(Task::Expr { id: code.body, dest, free: next });
            if !dest.returns() {
                self.todo.push(Task::Jump(end));
            }
        }
        self.todo.push(Task::Bind(end));
        Ok(())
    }

    /// Returns whether `arg` is a parameter's value plus or minus a small number, in a join that begins by comparing that parameter. The parameter holds a number
    /// then, so `arg` cannot fail, and may run after all the other arguments.
    fn is_safe_step(&self, join: &Join<'id>, param: Var, arg: Id<'id>) -> bool {
        let l4 = self.form.l4;
        let Node::Intrinsic(Prim::Intrinsic(intrinsic), args) = l4[arg] else { return false };
        let Some((stepped, _)) = self.small_sum(intrinsic, &l4[args]) else { return false };
        let Node::If(mut test, ..) = l4[join.body] else { return false };
        while let Node::Intrinsic(Prim::Intrinsic(Intrinsic::Not), args) = l4[test] {
            let [negated] = l4[args] else { return false };
            test = negated;
        }
        let Node::Intrinsic(Prim::Intrinsic(Intrinsic::NumEq | Intrinsic::Lt | Intrinsic::Le | Intrinsic::Gt | Intrinsic::Ge), compared) = l4[test] else { return false };
        let [left, right] = l4[compared] else { return false };
        !self.form.assigned.contains(&param) && self.is_variable(stepped, param) && (self.is_variable(left, param) || self.is_variable(right, param))
    }

    fn is_variable(&self, id: Id<'id>, var: Var) -> bool {
        matches!(self.form.l4[id], Node::Ref(VarRef::Local(local)) if local == var)
    }

    /// Emits a jump to `join`, which gives `args` to its parameters.
    pub(super) fn jump(&mut self, join: Var, args: Span<'id, Id<'id>>, free: u32) -> Result<(), CompileError> {
        let l4 = self.form.l4;
        let target = self.joins.get(&join).ok_or(CompileError::Unbound(join))?;
        let label = target.label;
        let params = &l4[target.params];
        let mut pending = Vec::with_capacity(params.len());
        for (&arg, &param) in l4[args].iter().zip(params) {
            // A parameter that keeps its value needs nothing.
            if matches!(l4[arg], Node::Ref(VarRef::Local(var)) if var == param) {
                continue;
            }
            pending.push((arg, param));
        }
        let mut order: Vec<usize> = (0..pending.len()).collect();
        let (ids, vars): (Vec<_>, Vec<_>) = pending.iter().copied().unzip();
        let arena = Arena::new();
        if let Some(found) = l4.jump_order(&arena, &ids, &vars) {
            order = found.to_vec();
        }
        // A step right before the jump becomes one operation with it.
        order.sort_by_key(|&index| self.is_safe_step(target, pending[index].1, pending[index].0));
        let mut moves = Vec::new();
        let mut next = free;
        for (position, &index) in order.iter().enumerate() {
            let (arg, param) = pending[index];
            let register = self.variable(param)?;
            // An argument can go right into its parameter if no later one reads the old value. A jump that an argument makes ends
            // inside that argument, so it is no problem.
            let read = order[position + 1..].iter().any(|&later| l4.reads_local(pending[later].0, param));
            if read {
                self.todo.push(Task::Expr { id: arg, dest: Dest::Fresh(next), free: next + 1 });
                moves.push(Task::Finish { from: next, dest: Dest::Variable(register) });
                next += 1;
            } else {
                self.todo.push(Task::Expr { id: arg, dest: Dest::Variable(register), free: next });
            }
        }
        self.todo.append(&mut moves);
        self.todo.push(Task::Jump(label));
        Ok(())
    }
}
