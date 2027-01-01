//! The small loop, which runs the usual cases of the common operations. [`Machine::operations`] does the rest.

use super::prims::{compared, fixnums};
use super::*;

impl<'gc> Machine<'_, 'gc> {
    /// Returns whether [`Machine::quick_operations`] has a case for `op`. The two must agree, since [`Machine::operations`] has no case for the
    /// usual operands of these operations.
    #[inline(always)]
    pub(super) fn is_quick(op: Op) -> bool {
        matches!(
            op,
            Op::Move { .. }
                | Op::Constant { .. }
                | Op::Small { .. }
                | Op::Upvalue { .. }
                | Op::SelfClosure { .. }
                | Op::Load { .. }
                | Op::IsNull { .. }
                | Op::IsPair { .. }
                | Op::IsFixnum { .. }
                | Op::Not { .. }
                | Op::Eq { .. }
                | Op::LoadChecked { .. }
                | Op::Jump { .. }
                | Op::Loop { .. }
                | Op::JumpIfFalse { .. }
                | Op::JumpIfTrue { .. }
                | Op::TestNull { .. }
                | Op::TestPair { .. }
                | Op::TestFixnum { .. }
                | Op::TestEq { .. }
                | Op::TestEqSmall { .. }
                | Op::TestNumEq { .. }
                | Op::TestNumEqSmall { .. }
                | Op::TestLess { .. }
                | Op::TestLessSmall { .. }
                | Op::TestLessEq { .. }
                | Op::TestLessEqSmall { .. }
                | Op::TestGreater { .. }
                | Op::TestGreaterSmall { .. }
                | Op::TestGreaterEq { .. }
                | Op::TestGreaterEqSmall { .. }
                | Op::NumEq { .. }
                | Op::Less { .. }
                | Op::LessEq { .. }
                | Op::Greater { .. }
                | Op::GreaterEq { .. }
                | Op::Add { .. }
                | Op::AddSmall { .. }
                | Op::Step { .. }
                | Op::StepNumEq { .. }
                | Op::StepLess { .. }
                | Op::StepLessEq { .. }
                | Op::StepGreater { .. }
                | Op::StepGreaterEq { .. }
                | Op::StepNumEqSmall { .. }
                | Op::StepLessSmall { .. }
                | Op::StepLessEqSmall { .. }
                | Op::StepGreaterSmall { .. }
                | Op::StepGreaterEqSmall { .. }
                | Op::Mul { .. }
                | Op::BitAnd { .. }
                | Op::Sub { .. }
                | Op::SubSmall { .. }
                | Op::Call { .. }
                | Op::Return { .. }
                | Op::Car { .. }
                | Op::Cdr { .. }
                | Op::Unbox { .. }
                | Op::Defined { .. }
                | Op::TableRef { .. }
                | Op::TableGet { .. }
                | Op::TableSet { .. }
                | Op::KeyedGet { .. }
                | Op::KeyedSet { .. }
        )
    }

    #[inline(always)]
    fn quick_compare(intrinsic: Intrinsic, left: Value<'gc>, right: Value<'gc>) -> Option<bool> {
        let (left, right) = fixnums(left, right)?;
        Some(compared(intrinsic, left, right))
    }

    /// Runs a step whose jump is operation `next`, that jump, and `test`: the comparison that the loop begins with, and its right operand. Returns the operation
    /// to go on with, or `None` if it did nothing.
    #[inline(always)]
    fn quick_step(&mut self, frame: &Frame<'gc>, next: usize, at: u8, by: i8, test: Option<(Intrinsic, Value<'gc>)>) -> Option<usize> {
        let counter = frame.get(at).fixnum_add(small(by.into()))?;
        let Some(Op::Loop { offset }) = frame.op(next) else { return None };
        frame.set(at, counter);
        if self.ticks == 1 {
            return Some(next);
        }
        self.ticks -= 1;
        let head = (next + 1).wrapping_add_signed(offset.get() as isize);
        let Some((comparison, limit)) = test else { return Some(head) };
        match Self::quick_compare(comparison, counter, limit) {
            Some(holds) => Some(frame.after_test(head + 1, holds)),
            None => Some(head),
        }
    }

    /// Reads the key of the cell that operation `pc` names from `table`, or returns `default` if the cell remembers that the key is absent.
    /// Returns `None` if the cell does not know the shape of the table, or the table has no value there.
    #[inline(always)]
    fn quick_read(&self, frame: &Frame<'gc>, pc: usize, table: Value<'gc>, default: Value<'gc>) -> Option<Value<'gc>> {
        let Ok(cell) = frame.cell(pc) else { return None };
        if cell.changes.get() != self.mc.hint_changes().wrapping_add(1) {
            return None;
        }
        let position = cell.position.get();
        let found = Table::of(table)?.get_shaped(self.mc, position as usize, Value::from_bits(cell.shape.get()))?;
        if position == LiteCell::ABSENT {
            return Some(default);
        }
        found
    }

    /// Writes `value` to the key of the cell that operation `pc` names in `table`, and returns whether it did. It does not if the cell does not know the shape
    /// of the table, or the table has no value there.
    #[inline(always)]
    fn quick_write(&self, frame: &Frame<'gc>, pc: usize, table: Value<'gc>, value: Value<'gc>) -> bool {
        let Ok(cell) = frame.cell(pc) else { return false };
        if cell.changes.get() != self.mc.hint_changes().wrapping_add(1) {
            return false;
        }
        // No table has a value at `LiteCell::ABSENT`.
        Table::of(table).is_some_and(|table| table.set_shaped(self.mc, cell.position.get() as usize, Value::from_bits(cell.shape.get()), value))
    }

    /// Runs operation `pc` of `frame` if it is arithmetic or a comparison with a flonum whose result needs no memory. Returns the position after it.
    ///
    /// The operations of the loop share this step, since the code for each of them would make the loop too large for its variables to stay in registers.
    #[inline(always)]
    fn quick_float(&self, frame: &Frame<'gc>, pc: usize) -> Option<usize> {
        let op = frame.op(pc)?;
        let next = pc + 1;
        let (left, right) = match op {
            Op::Add { left, right, .. }
            | Op::Sub { left, right, .. }
            | Op::Mul { left, right, .. }
            | Op::NumEq { left, right, .. }
            | Op::Less { left, right, .. }
            | Op::LessEq { left, right, .. }
            | Op::Greater { left, right, .. }
            | Op::GreaterEq { left, right, .. }
            | Op::TestNumEq { left, right }
            | Op::TestLess { left, right }
            | Op::TestLessEq { left, right }
            | Op::TestGreater { left, right }
            | Op::TestGreaterEq { left, right } => (frame.get(left), frame.get(right)),
            _ => return None,
        };
        let exact_zero = left.to_bits() == ZERO || right.to_bits() == ZERO;
        let (left, right) = self.floats(left, right)?;
        let (to, result) = match op {
            Op::Add { to, .. } => (to, Value::inline_flonum(left + right)?),
            Op::Sub { to, .. } => (to, Value::inline_flonum(left - right)?),
            // An exact 0 times a flonum is an exact 0.
            Op::Mul { .. } if exact_zero => return None,
            Op::Mul { to, .. } => (to, Value::inline_flonum(left * right)?),
            Op::NumEq { to, .. } => (to, Value::boolean(left == right)),
            Op::Less { to, .. } => (to, Value::boolean(left < right)),
            Op::LessEq { to, .. } => (to, Value::boolean(left <= right)),
            Op::Greater { to, .. } => (to, Value::boolean(left > right)),
            Op::GreaterEq { to, .. } => (to, Value::boolean(left >= right)),
            Op::TestNumEq { .. } => return Some(frame.after_test(next, left == right)),
            Op::TestLess { .. } => return Some(frame.after_test(next, left < right)),
            Op::TestLessEq { .. } => return Some(frame.after_test(next, left <= right)),
            Op::TestGreater { .. } => return Some(frame.after_test(next, left > right)),
            _ => return Some(frame.after_test(next, left >= right)),
        };
        frame.set(to, result);
        Some(next)
    }

    /// Runs operations from `pc` of `running` on, up to the first one that has no case here or whose operands are not the usual ones. Returns the
    /// position of that one, which has changed nothing yet, and leaves its frame in `running`.
    ///
    /// Nothing in here may call a function that returns. Cranelift keeps no value in a machine register across such a call, so `pc` would be in
    /// memory, and each operation would wait for the one before it to write `pc`.
    #[inline(never)]
    pub(super) fn quick_operations(&mut self, running: &mut Frame<'gc>, mut pc: usize) -> usize {
        let mc = self.mc;
        let mut frame = *running;
        'quick: loop {
            while let Some(op) = frame.op(pc) {
                let next = pc + 1;
                pc = match op {
                    // They share their code to keep the loop small. `Machine::operations` moves a value that is `UNDEFINED`, and fails for `Defined`.
                    Op::Move { to, from } | Op::Defined { to, from } => {
                        let value = frame.get(from);
                        if value == Value::UNDEFINED {
                            break 'quick;
                        }
                        frame.set(to, value);
                        next
                    }
                    Op::Constant { to, index } => {
                        frame.set(to, self.constant(frame.code, index));
                        next
                    }
                    Op::Small { to, value } => {
                        frame.set(to, small(value));
                        next
                    }
                    Op::Upvalue { to, index } => {
                        frame.set(to, self.upvalue(&frame, index));
                        next
                    }
                    Op::SelfClosure { to } => {
                        frame.set(to, self.closure(frame.base));
                        next
                    }
                    Op::Load { to, slot } => {
                        frame.set(to, self.load(frame.code, slot));
                        next
                    }
                    Op::IsNull { to, from } => {
                        frame.set(to, Value::boolean(frame.get(from) == Value::NULL));
                        next
                    }
                    Op::IsPair { to, from } => {
                        frame.set(to, Value::boolean(Pair::of(frame.get(from)).is_some()));
                        next
                    }
                    Op::IsFixnum { to, from } => {
                        frame.set(to, Value::boolean(frame.get(from).is_fixnum()));
                        next
                    }
                    Op::Not { to, from } => {
                        frame.set(to, Value::boolean(!frame.get(from).is_true()));
                        next
                    }
                    Op::Eq { to, left, right } => {
                        frame.set(to, Value::boolean(frame.get(left) == frame.get(right)));
                        next
                    }
                    Op::LoadChecked { to, slot } => {
                        let value = self.load(frame.code, slot);
                        if value == Value::UNDEFINED {
                            break 'quick;
                        }
                        frame.set(to, value);
                        next
                    }
                    Op::Jump { offset } => next.wrapping_add_signed(offset.get() as isize),
                    Op::Loop { offset } => {
                        if self.ticks == 1 {
                            break 'quick;
                        }
                        self.ticks -= 1;
                        next.wrapping_add_signed(offset.get() as isize)
                    }
                    Op::JumpIfFalse { test, offset } => {
                        if frame.get(test).is_true() {
                            next
                        } else {
                            next.wrapping_add_signed(offset as isize)
                        }
                    }
                    Op::JumpIfTrue { test, offset } => {
                        if frame.get(test).is_true() {
                            next.wrapping_add_signed(offset as isize)
                        } else {
                            next
                        }
                    }
                    Op::TestNull { from } => frame.after_test(next, frame.get(from) == Value::NULL),
                    Op::TestPair { from } => frame.after_test(next, Pair::of(frame.get(from)).is_some()),
                    Op::TestFixnum { from } => frame.after_test(next, frame.get(from).is_fixnum()),
                    Op::TestEq { left, right } => frame.after_test(next, frame.get(left) == frame.get(right)),
                    Op::TestEqSmall { left, right } => frame.after_test(next, frame.get(left) == small(right)),
                    Op::TestNumEq { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::NumEq, frame.get(left), frame.get(right)) else { break };
                        frame.after_test(next, holds)
                    }
                    Op::TestNumEqSmall { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::NumEq, frame.get(left), small(right)) else { break 'quick };
                        frame.after_test(next, holds)
                    }
                    Op::TestLess { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Lt, frame.get(left), frame.get(right)) else { break };
                        frame.after_test(next, holds)
                    }
                    Op::TestLessSmall { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Lt, frame.get(left), small(right)) else { break 'quick };
                        frame.after_test(next, holds)
                    }
                    Op::TestLessEq { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Le, frame.get(left), frame.get(right)) else { break };
                        frame.after_test(next, holds)
                    }
                    Op::TestLessEqSmall { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Le, frame.get(left), small(right)) else { break 'quick };
                        frame.after_test(next, holds)
                    }
                    Op::TestGreater { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Gt, frame.get(left), frame.get(right)) else { break };
                        frame.after_test(next, holds)
                    }
                    Op::TestGreaterSmall { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Gt, frame.get(left), small(right)) else { break 'quick };
                        frame.after_test(next, holds)
                    }
                    Op::TestGreaterEq { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Ge, frame.get(left), frame.get(right)) else { break };
                        frame.after_test(next, holds)
                    }
                    Op::TestGreaterEqSmall { left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Ge, frame.get(left), small(right)) else { break 'quick };
                        frame.after_test(next, holds)
                    }
                    Op::NumEq { to, left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::NumEq, frame.get(left), frame.get(right)) else { break };
                        frame.set(to, Value::boolean(holds));
                        next
                    }
                    Op::Less { to, left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Lt, frame.get(left), frame.get(right)) else { break };
                        frame.set(to, Value::boolean(holds));
                        next
                    }
                    Op::LessEq { to, left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Le, frame.get(left), frame.get(right)) else { break };
                        frame.set(to, Value::boolean(holds));
                        next
                    }
                    Op::Greater { to, left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Gt, frame.get(left), frame.get(right)) else { break };
                        frame.set(to, Value::boolean(holds));
                        next
                    }
                    Op::GreaterEq { to, left, right } => {
                        let Some(holds) = Self::quick_compare(Intrinsic::Ge, frame.get(left), frame.get(right)) else { break };
                        frame.set(to, Value::boolean(holds));
                        next
                    }
                    Op::Add { to, left, right } => {
                        let Some(result) = frame.get(left).fixnum_add(frame.get(right)) else { break };
                        frame.set(to, result);
                        next
                    }
                    Op::AddSmall { to, left, right } => {
                        let Some(result) = frame.get(left).fixnum_add(small(right.into())) else { break 'quick };
                        frame.set(to, result);
                        next
                    }
                    Op::Sub { to, left, right } => {
                        let Some(result) = frame.get(left).fixnum_sub(frame.get(right)) else { break };
                        frame.set(to, result);
                        next
                    }
                    Op::SubSmall { to, left, right } => {
                        let Some(result) = frame.get(left).fixnum_sub(small(right.into())) else { break 'quick };
                        frame.set(to, result);
                        next
                    }
                    Op::Call { base, count, want } => {
                        let at = frame.slot(base);
                        let Some((called, entry)) = self.quick(at, count as usize) else { break 'quick };
                        if self.ticks == 1 {
                            break 'quick;
                        }
                        self.ticks -= 1;
                        self.connect(frame.base, next, at, want == 1);
                        frame = called;
                        entry
                    }
                    Op::Return { from } => {
                        let Some((caller, after)) = self.return_one(&frame, from) else { break 'quick };
                        frame = caller;
                        after
                    }
                    Op::Step { at, by } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, None) else { break 'quick };
                        after
                    }
                    Op::StepNumEq { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::NumEq, frame.get(limit)))) else { break 'quick };
                        after
                    }
                    Op::StepLess { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::Lt, frame.get(limit)))) else { break 'quick };
                        after
                    }
                    Op::StepLessEq { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::Le, frame.get(limit)))) else { break 'quick };
                        after
                    }
                    Op::StepGreater { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::Gt, frame.get(limit)))) else { break 'quick };
                        after
                    }
                    Op::StepGreaterEq { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::Ge, frame.get(limit)))) else { break 'quick };
                        after
                    }
                    Op::StepNumEqSmall { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::NumEq, small(limit.into())))) else { break 'quick };
                        after
                    }
                    Op::StepLessSmall { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::Lt, small(limit.into())))) else { break 'quick };
                        after
                    }
                    Op::StepLessEqSmall { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::Le, small(limit.into())))) else { break 'quick };
                        after
                    }
                    Op::StepGreaterSmall { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::Gt, small(limit.into())))) else { break 'quick };
                        after
                    }
                    Op::StepGreaterEqSmall { at, by, limit } => {
                        let Some(after) = self.quick_step(&frame, next, at, by, Some((Intrinsic::Ge, small(limit.into())))) else { break 'quick };
                        after
                    }
                    Op::Mul { to, left, right } => {
                        let (Some(left), Some(right)) = (frame.get(left).as_fixnum(), frame.get(right).as_fixnum()) else { break };
                        // The check of a product of 64 bits is a call.
                        if left != i64::from(left as i32) || right != i64::from(right as i32) {
                            break;
                        }
                        let Some(result) = Value::fixnum(left * right) else { break };
                        frame.set(to, result);
                        next
                    }
                    Op::BitAnd { to, left, right } => {
                        let (left, right) = (frame.get(left), frame.get(right));
                        if !left.is_fixnum() || !right.is_fixnum() {
                            break 'quick;
                        }
                        frame.set(to, Value::from_bits(left.to_bits() & right.to_bits()));
                        next
                    }
                    Op::Car { to, from } => {
                        let Some(pair) = Pair::of(frame.get(from)) else { break 'quick };
                        frame.set(to, pair.head(mc));
                        next
                    }
                    Op::Cdr { to, from } => {
                        let Some(pair) = Pair::of(frame.get(from)) else { break 'quick };
                        frame.set(to, pair.tail(mc));
                        next
                    }
                    Op::Unbox { to, from } => {
                        let Some(found) = frame.get(from).downcast_tag(self.boxes) else { break 'quick };
                        frame.set(to, BoxFields::value(found, mc));
                        next
                    }
                    Op::TableRef { to, table, default } => {
                        let Some(value) = self.quick_read(&frame, next, frame.get(table), frame.get(default)) else { break 'quick };
                        frame.set(to, value);
                        next + 1
                    }
                    Op::TableGet { to, table } => {
                        let Some(value) = self.quick_read(&frame, next, frame.get(table), Value::NIL) else { break 'quick };
                        frame.set(to, value);
                        next + 1
                    }
                    Op::TableSet { table, from } => {
                        if !self.quick_write(&frame, next, frame.get(table), frame.get(from)) {
                            break 'quick;
                        }
                        next + 1
                    }
                    Op::KeyedGet { to, table, key } => {
                        let Some(value) = Table::of(frame.get(table)).and_then(|table| table.get_numbered(mc, frame.get(key))) else { break 'quick };
                        frame.set(to, value);
                        next
                    }
                    Op::KeyedSet { table, key, from } => {
                        let written = Table::of(frame.get(table)).is_some_and(|table| table.set_numbered(mc, frame.get(key), frame.get(from)));
                        if !written {
                            break 'quick;
                        }
                        next
                    }
                    _ => break 'quick,
                };
                if cfg!(feature = "stress") {
                    assert!(Self::is_quick(op), "`is_quick` does not list {op:?}");
                }
            }
            let Some(after) = self.quick_float(&frame, pc) else { break };
            pc = after;
        }
        // Another function may run at the same base by now.
        *running = frame;
        pc
    }
}
