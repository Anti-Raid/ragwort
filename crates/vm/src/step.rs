//! Runs instructions. See [`Step`].

#[cfg(test)]
#[path = "tests/op.rs"]
mod tests;

use ragwort_types::gc::{Frame, Mutation, Slots, Value, WINDOW};
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::string::Strings;
use ragwort_types::table::Table;
use ragwort_types::vector::AnyVector;

use crate::objects::{self, BytecodeFields, ClosureFields, HINT_KEY, HINT_SLOTS, HintsFields, SpillFields, StructFields, TaskFields};
use ragwort_intrinsics::{Apply, Run};
use crate::core_intrinsic::Registers;
use crate::{Capture, Context, Control, Fault, Fuel, CoreIntrinsic, Op, intrinsics, structs};

/// The parts of the loop that read and write a [`Context`].
pub(crate) trait Helpers<'gc> {
    fn hint(&self, hint: u16) -> Option<(Slots<'gc>, usize)>;
    fn read_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>>;
    fn has_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>>;
    fn read_dot(&self, object: u8, hint: u16) -> Option<Value<'gc>>;
    fn write_dot(&self, object: u8, value: u8, hint: u16) -> bool;
    fn write_hinted(&self, table: u8, value: u8, hint: u16) -> bool;
    fn load_values(&mut self, dst: u8) -> Result<(), Fault>;
    fn set_values(&mut self, first: u8, count: u8, rest: Value<'gc>) -> Result<(), Fault>;
}

impl<'gc> Helpers<'gc> for Context<'_, 'gc> {
    /// Returns the hint slots of the running code and the index of the first slot of hint `hint`. Returns `None` if the code has no such hint.
    #[inline(always)]
    fn hint(&self, hint: u16) -> Option<(Slots<'gc>, usize)> {
        let hints = self.code.hints(self.mc)?.items(self.mc);
        let slot = HINT_SLOTS * usize::from(hint);
        if slot + HINT_SLOTS <= hints.len() {
            Some((hints, slot))
        } else {
            None
        }
    }

    /// Reads the key of hint `hint` in the table in register `table`, at the first place that the hint remembers. That place has the key whenever the instruction reads tables of one shape, or one table, again and again.
    ///
    /// Returns `None` if the place does not have the key. It also returns `None` if the register holds no table, or if the code has no such hint. The instruction then leaves the loop, and `Run::table_ref` searches the table or reports the fault.
    #[inline(always)]
    fn read_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let table = Table::of(self.frame.get(table))?;
        table.get_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(hints.get(slot + 1)), hints.get(slot))
    }

    /// Tells whether the table in register `table` has the key of hint `hint`, from the first place that the hint remembers. Returns `#t` if
    /// the table has the key at that place. Returns `#f` if the place says that tables of its shape lack the key, and the table has that
    /// shape. See [`absent`]. Returns `None` if the place does not tell. The instruction then leaves the loop.
    #[inline(always)]
    fn has_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let table = Table::of(self.frame.get(table))?;
        let (shape, position) = (hints.get(slot), hints.get(slot + 1));
        if position == absent() {
            return if table.is_shaped(self.mc, shape) {
                Some(Value::FALSE)
            } else {
                None
            };
        }
        table.get_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(position), shape).map(|_| Value::TRUE)
    }

    /// Reads the field of hint `hint` of the table or struct in register `object`, at the first place that the hint remembers. A struct's
    /// place is its type and the index of the field. Returns `None` if the place does not have the field, as [`Context::read_hinted`] does.
    #[inline(always)]
    fn read_dot(&self, object: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let value = self.frame.get(object);
        if let Some(table) = Table::of(value) {
            return table.get_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(hints.get(slot + 1)), hints.get(slot));
        }
        let instance = value.downcast::<objects::Struct>(self.mc)?;
        let fields = instance.items(self.mc);
        let position = remembered(hints.get(slot + 1));
        if Value::object(self.mc, instance.kind(self.mc)?) != hints.get(slot) || position >= fields.len() {
            return None;
        }
        Some(fields.get(position))
    }

    /// Sets the field of hint `hint` of the table or struct in register `object` to the value in register `value`, at the first place that the
    /// hint remembers. Returns whether the field was set, as [`Context::write_hinted`] does.
    #[inline(always)]
    fn write_dot(&self, object: u8, value: u8, hint: u16) -> bool {
        let Some((hints, slot)) = self.hint(hint) else { return false };
        let target = self.frame.get(object);
        if let Some(table) = Table::of(target) {
            return table.set_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(hints.get(slot + 1)), hints.get(slot), self.frame.get(value));
        }
        let Some(instance) = target.downcast::<objects::Struct>(self.mc) else { return false };
        let Some(kind) = instance.kind(self.mc) else { return false };
        let fields = instance.items(self.mc);
        let position = remembered(hints.get(slot + 1));
        if Value::object(self.mc, kind) != hints.get(slot) || position >= fields.len() {
            return false;
        }
        fields.set(self.mc, position, self.frame.get(value));
        true
    }

    /// Sets the value of the key of hint `hint` in the table in register `table`, at the first place that the hint remembers. Returns whether the value was set. If it was not, the instruction leaves the loop, as for [`Context::read_hinted`].
    #[inline(always)]
    fn write_hinted(&self, table: u8, value: u8, hint: u16) -> bool {
        let Some((hints, slot)) = self.hint(hint) else { return false };
        let Some(table) = Table::of(self.frame.get(table)) else { return false };
        table.set_hinted(self.mc, hints.get(slot + HINT_KEY), remembered(hints.get(slot + 1)), hints.get(slot), self.frame.get(value))
    }

    /// Loads the values in the accumulator into register `dst` as a list. Kept out of line, like [`Context::set_values`], so that the instruction loop stays small.
    #[inline(never)]
    fn load_values(&mut self, dst: u8) -> Result<(), Fault> {
        let mc = self.mc;
        let list = if self.acc == Value::VALUES {
            std::mem::replace(&mut self.values, Value::NULL)
        } else {
            Pairs::new(mc).cons(self.acc, Value::NULL)?.value(mc)
        };
        self.frame.set(dst, list);
        if mc.step_due() {
            self.fuel.pause();
        }
        Ok(())
    }

    /// Stores the values of `count` registers starting at `first`, followed by the elements of the proper list `rest`, in the accumulator. Exactly one value is stored as that value. Any other number of values is stored as the marker and a list.
    #[inline(never)]
    fn set_values(&mut self, first: u8, count: u8, rest: Value<'gc>) -> Result<(), Fault> {
        let (mc, frame) = (self.mc, self.frame);
        if count == 1 && rest == Value::NULL {
            self.acc = frame.get(first);
            return Ok(());
        }
        let pairs = Pairs::new(mc);
        let mut list = rest;
        for i in (0..count).rev() {
            list = pairs.cons(frame.get(first + i), list)?.value(mc);
        }
        match Pair::of(list) {
            Some(cell) if cell.tail(mc) == Value::NULL => self.acc = cell.head(mc),
            _ => (self.acc, self.values) = (Value::VALUES, list),
        }
        if mc.step_due() {
            self.fuel.pause();
        }
        Ok(())
    }
}

/// Runs one instruction.
pub(crate) trait Step {
    fn step<'gc>(self, cx: &mut Context<'_, 'gc>, pc: &mut usize) -> Result<Control, Fault>;
}

impl Step for Op {
    /// Executes the instruction against context `cx`, returning a [`Control`] directive indicating the next action for the dispatch loop.
    #[inline(always)]
    fn step<'gc>(self, cx: &mut Context<'_, 'gc>, pc: &mut usize) -> Result<Control, Fault> {
        let (mc, frame) = (cx.mc, cx.frame);
        match self {
            Op::Move { dst, src } => frame.set(dst, frame.get(src)),
            Op::Move2 { dst1, src1, dst2, src2 } => {
                let (v1, v2) = (frame.get(src1), frame.get(src2));
                frame.set(dst1, v1);
                frame.set(dst2, v2);
            }
            Op::LoadConst { dst, index } => frame.set(dst, cx.constants.get(mc, index).ok_or(Fault::Malformed)?),
            Op::Jump { offset } => {
                if jump(pc, offset, &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::JumpIfFalse { test, offset } => {
                if frame.get(test).is_false() && jump(pc, offset, &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::Switch { index, low, count } => {
                let count = usize::try_from(count).map_err(|_| Fault::Malformed)?;
                let picked = frame.get(index).as_fixnum().and_then(|picked| picked.checked_sub(i64::from(low))).and_then(|picked| usize::try_from(picked).ok());
                if switch(cx, pc, picked.filter(|&picked| picked < count).unwrap_or(count))? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchVariant { value, count, kind } => {
                let kind = cx.constants.get(mc, kind).ok_or(Fault::Malformed)?;
                let picked = structs::variant_index(mc, frame.get(value), kind)?.as_fixnum().and_then(|picked| usize::try_from(picked).ok());
                let count = usize::from(count);
                if switch(cx, pc, picked.filter(|&picked| picked < count).unwrap_or(count))? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchKeys { value, count, equal, keys } => {
                let mut value = frame.get(value);
                if equal {
                    value = interned(mc, value)?;
                }
                let mut picked = usize::from(count);
                for position in 0..count {
                    let key = cx.constants.get(mc, keys.saturating_add(u32::from(position))).ok_or(Fault::Malformed)?;
                    if key == value {
                        picked = usize::from(position);
                        break;
                    }
                }
                if switch(cx, pc, picked)? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchTable { value, equal, table } => {
                let table = Table::of(cx.constants.get(mc, table).ok_or(Fault::Malformed)?).ok_or(Fault::Malformed)?;
                let value = frame.get(value);
                let mut entry = 0;
                if (equal || !is_loose_string(mc, value))
                    && let Some(found) = table.get(mc, value)?
                {
                    entry = found.as_fixnum().and_then(|found| usize::try_from(found).ok()).ok_or(Fault::Malformed)?;
                }
                if switch(cx, pc, entry)? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchCore1 { a: operand, intrinsic, branch_if, offset } => {
                let val = match intrinsic.small1(mc, frame.get(operand)) {
                    Some(val) => val,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != 1) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec1(cx, operand)?
                    }
                };
                if val.is_true() == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchCore2 { a: left, b: right, intrinsic, branch_if, offset } => {
                // A test of two simple operands is done here. Everything else goes to the intrinsic.
                let holds = match intrinsic.small_test(frame.get(left), frame.get(right)) {
                    Some(holds) => holds,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != 2) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec2(cx, left, right)?.is_true()
                    }
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchCmp { a: left, b: right, compare, branch_if, offset } => {
                let holds = if let (Some(first), Some(second)) = (frame.get(left).as_fixnum(), frame.get(right).as_fixnum()) {
                    compare.holds(first, second)
                } else {
                    compare.intrinsic().exec2(cx, left, right)?.is_true()
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::LoopNext { a: counter, b: limit, step, compare, branch_if, offset } => {
                let next = counted(cx, counter, step)?;
                let holds = if let (Some(first), Some(second)) = (next.as_fixnum(), frame.get(limit).as_fixnum()) {
                    compare.holds(first, second)
                } else {
                    compare.intrinsic().exec2(cx, counter, limit)?.is_true()
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::LoopNextImm { a: counter, step, limit, compare, branch_if, offset } => {
                let next = counted(cx, counter, step)?;
                let holds = match next.as_fixnum() {
                    Some(number) => compare.holds(number, i64::from(limit)),
                    None => {
                        let limit = Value::fixnum(i64::from(limit)).ok_or(Fault::Malformed)?;
                        compare.intrinsic().run(mc, &[next, limit], &mut cx.fuel)?.is_true()
                    }
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchCmpImm { a: operand, imm, compare, branch_if, offset } => {
                let value = frame.get(operand);
                let holds = match value.as_fixnum() {
                    Some(number) => compare.holds(number, i64::from(imm)),
                    None => {
                        let constant = Value::fixnum(i64::from(imm)).ok_or(Fault::Malformed)?;
                        compare.intrinsic().run(mc, &[value, constant], &mut cx.fuel)?.is_true()
                    }
                };
                if holds == branch_if && jump(pc, i32::from(offset), &mut cx.fuel)? {
                    return Ok(Control::Pause);
                }
            }
            Op::Call { base, args } => return Ok(Control::Call { base, args }),
            Op::TailCall { base, args } => return Ok(Control::TailCall { base, args }),
            Op::CallReceived { base } => return Ok(Control::CallReceived { base, tail: false }),
            Op::TailCallReceived { base } => return Ok(Control::CallReceived { base, tail: true }),
            Op::Return { src } => {
                cx.acc = frame.get(src);
                return Ok(Control::Return);
            }
            Op::LoadAcc { dst } => {
                if cx.acc == Value::VALUES {
                    return Err(Fault::ValueCount);
                }
                frame.set(dst, cx.acc);
            }
            Op::LoadValues { dst } => cx.load_values(dst)?,
            Op::LoadWinders { dst } => frame.set(dst, cx.task.winders(mc)),
            Op::ReturnReceived => return Ok(Control::Return),
            Op::ReturnValues { src, count } => {
                if usize::from(src) + usize::from(count) > WINDOW {
                    return Err(Fault::Malformed);
                }
                cx.set_values(src, count, Value::NULL)?;
                return Ok(Control::Return);
            }
            Op::ReturnSpread { base, args } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                let rest = frame.get(base + args - 1);
                if !Pairs::new(mc).is_list(rest) {
                    return Err(Fault::WrongType);
                }
                cx.set_values(base, args - 1, rest)?;
                return Ok(Control::Return);
            }
            Op::LoadUpvalue { dst, index } => {
                let index = index as usize;
                if index >= cx.upvalues.len() {
                    return Err(Fault::Malformed);
                }
                frame.set(dst, cx.upvalues.get(index));
            }
            Op::NewClosure { dst, count, code } => {
                if usize::from(dst) + usize::from(count) > WINDOW {
                    return Err(Fault::Malformed);
                }
                for i in 0..count {
                    let index = code.checked_add(u32::from(i)).ok_or(Fault::Malformed)?;
                    let code = cx.constants.get(mc, index).and_then(|constant| constant.downcast::<objects::Bytecode>(mc)).ok_or(Fault::Malformed)?;
                    let captures = code.captures(mc).map_or(0, |slice| slice.len());
                    frame.set(dst + i, Value::object(mc, objects::Closure::new(mc, Some(code), captures, Value::VOID)?));
                }
                if mc.step_due() {
                    cx.fuel.pause();
                }
                for i in 0..count {
                    let closure = frame.get(dst + i).downcast::<objects::Closure>(mc).ok_or(Fault::Malformed)?;
                    let (code, upvalues) = (closure.code(mc).ok_or(Fault::Malformed)?, closure.items(mc));
                    for (j, capture) in code.captures(mc).map_or(&[][..], |slice| slice).iter().enumerate() {
                        let value = match *capture {
                            Capture::Register(register) => frame.get(register),
                            Capture::Upvalue(upvalue) => {
                                let upvalue = upvalue as usize;
                                if upvalue >= cx.upvalues.len() {
                                    return Err(Fault::Malformed);
                                }
                                cx.upvalues.get(upvalue)
                            }
                            Capture::Spill { spill, slot } => spilled(mc, frame, spill, slot)?.get(slot as usize),
                        };
                        upvalues.set(mc, j, value);
                    }
                }
            }
            Op::CallCore { base, args, intrinsic } | Op::TailCallCore { base, args, intrinsic } => {
                if usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                // Arithmetic and comparison of two small integers is done here, as in `Op::CallCore2`. A procedure whose body is `(+ a b)` ends with this instruction.
                let small = if args == 2 {
                    intrinsic.small(frame.get(base), frame.get(base + 1))
                } else {
                    None
                };
                cx.acc = match small {
                    Some(value) => value,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != args) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec(cx, base, args)?
                    }
                };
                if matches!(self, Op::TailCallCore { .. }) {
                    return Ok(Control::Return);
                }
            }
            Op::CallCore1 { dst, a: operand, intrinsic } => {
                // `car`, `cdr` and a few tests are done here. Everything else goes to the intrinsic.
                let val = match intrinsic.small1(mc, frame.get(operand)) {
                    Some(val) => val,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != 1) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec1(cx, operand)?
                    }
                };
                frame.set(dst, val);
            }
            Op::CallCore2 { dst, a: left, b: right, intrinsic } => {
                // Arithmetic of two small integers and tests of two simple operands are done here. Everything else goes to the intrinsic.
                let val = match intrinsic.small(frame.get(left), frame.get(right)) {
                    Some(val) => val,
                    None => {
                        if intrinsic.arity().is_some_and(|arity| arity != 2) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec2(cx, left, right)?
                    }
                };
                frame.set(dst, val);
            }
            Op::Add { dst, a: left, b: right } => {
                let sum = match frame.get(left).fixnum_add(frame.get(right)) {
                    Some(sum) => sum,
                    None => CoreIntrinsic::Add.exec2(cx, left, right)?,
                };
                frame.set(dst, sum);
            }
            Op::Sub { dst, a: left, b: right } => {
                let difference = match frame.get(left).fixnum_sub(frame.get(right)) {
                    Some(difference) => difference,
                    None => CoreIntrinsic::Sub.exec2(cx, left, right)?,
                };
                frame.set(dst, difference);
            }
            Op::Mul { dst, a: left, b: right } => {
                let product = match frame.get(left).fixnum_mul(frame.get(right)) {
                    Some(product) => product,
                    None => CoreIntrinsic::Mul.exec2(cx, left, right)?,
                };
                frame.set(dst, product);
            }
            Op::Car { dst, a: operand } => {
                let head = match Pair::of(frame.get(operand)) {
                    Some(pair) => pair.head(mc),
                    None => CoreIntrinsic::Car.exec1(cx, operand)?,
                };
                frame.set(dst, head);
            }
            Op::Cdr { dst, a: operand } => {
                let tail = match Pair::of(frame.get(operand)) {
                    Some(pair) => pair.tail(mc),
                    None => CoreIntrinsic::Cdr.exec1(cx, operand)?,
                };
                frame.set(dst, tail);
            }
            Op::VectorRef { dst, a: vector, b: position } => {
                let found = match (AnyVector::of(frame.get(vector)), frame.get(position).as_fixnum()) {
                    (Some(items), Some(at)) => usize::try_from(at).ok().and_then(|at| items.get(mc, at)),
                    _ => None,
                };
                let element = match found {
                    Some(element) => element,
                    None => CoreIntrinsic::VectorRef.exec2(cx, vector, position)?,
                };
                frame.set(dst, element);
            }
            Op::AddImm { dst, a: operand, imm } => {
                let (left, right) = (frame.get(operand), Value::fixnum(i64::from(imm)).ok_or(Fault::Malformed)?);
                let sum = match left.fixnum_add(right) {
                    Some(sum) => sum,
                    None => CoreIntrinsic::Add.run(mc, &[left, right], &mut cx.fuel)?,
                };
                frame.set(dst, sum);
            }
            Op::StructField { dst, a: instance, k: index } => frame.set(dst, structs::field(mc, frame.get(instance), usize::from(index))?),
            Op::StructRef { dst, a: instance, k: index, kind } => {
                let kind = cx.constants.get(mc, kind).ok_or(Fault::Malformed)?;
                frame.set(dst, structs::field_of(mc, frame.get(instance), kind, usize::from(index))?);
            }
            Op::CallCore3 { dst, a: first, b: second, c: third, intrinsic } => {
                if intrinsic.arity().is_some_and(|arity| arity != 3) {
                    return Err(Fault::Malformed);
                }
                let val = intrinsic.exec3(cx, first, second, third)?;
                frame.set(dst, val);
            }
            // A hinted table instruction is finished here if the first place of its hint has the key. Otherwise it leaves the loop.
            Op::TableRefHinted { dst, table, hint } => match cx.read_hinted(table, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::TableRef { dst, table, default: None, hint }),
            },
            Op::TableRefOrHinted { dst, table, default, hint } => match cx.read_hinted(table, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::TableRef { dst, table, default: Some(default), hint }),
            },
            Op::TableHasHinted { dst, table, hint } => match cx.has_hinted(table, hint) {
                Some(has) => frame.set(dst, has),
                None => return Ok(Control::TableHas { dst, table, hint }),
            },
            Op::TableSetHinted { dst, table, value, hint } => {
                if !cx.write_hinted(table, value, hint) {
                    return Ok(Control::TableSet { dst, table, value, hint });
                }
                frame.set(dst, Value::VOID);
            }
            Op::DotRefHinted { dst, object, hint, owner } => match cx.read_dot(object, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::DotRef { dst, object, hint, owner }),
            },
            Op::DotSetHinted { dst, object, value, hint, owner } => {
                if !cx.write_dot(object, value, hint) {
                    return Ok(Control::DotSet { dst, object, value, hint, owner });
                }
                frame.set(dst, Value::VOID);
            }
            Op::CallRequest { base, args, request } | Op::TailCallRequest { base, args, request } => {
                if usize::from(base) + usize::from(args) > WINDOW || !request.takes(usize::from(args)) {
                    return Err(Fault::Malformed);
                }
                return Ok(match self {
                    Op::CallRequest { .. } => Control::CallRequest { base, args, request, spread: false },
                    _ => Control::TailCallRequest { base, args, request, spread: false },
                });
            }
            Op::Intrinsic { base, args, group, operation } | Op::TailIntrinsic { base, args, group, operation } => {
                if usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                cx.acc = intrinsics::value_in_registers(cx, group, operation, Registers { frame, base, count: args })?;
                if matches!(self, Op::TailIntrinsic { .. }) {
                    return Ok(Control::Return);
                }
            }
            Op::Intrinsic1 { dst, a, group, operation } => {
                let value = intrinsics::value(cx, group, operation, &[frame.get(a)])?;
                frame.set(dst, value);
            }
            Op::Intrinsic2 { dst, a, b, group, operation } => {
                let value = intrinsics::value(cx, group, operation, &[frame.get(a), frame.get(b)])?;
                frame.set(dst, value);
            }
            Op::CallIntrinsic { base, args, group, operation } | Op::TailCallIntrinsic { base, args, group, operation } => {
                if usize::from(base) + usize::from(args.max(1)) > WINDOW {
                    return Err(Fault::Malformed);
                }
                return Ok(Control::Intrinsic { base, args, group, operation, tail: matches!(self, Op::TailCallIntrinsic { .. }) });
            }
            Op::ApplyIntrinsic { base, args, group, operation } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                let mut values: Vec<_> = (0..args - 1).map(|i| frame.get(base + i)).collect();
                values.extend(list(mc, frame.get(base + args - 1))?);
                cx.acc = intrinsics::value(cx, group, operation, &values)?;
            }
            Op::ApplyCore { base, args, intrinsic } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                let mut values: Vec<_> = (0..args - 1).map(|i| frame.get(base + i)).collect();
                values.extend(list(mc, frame.get(base + args - 1))?);
                cx.acc = intrinsic.run_in(mc, Some(cx.task), &values, &mut cx.fuel)?;
            }
            Op::ApplyRequest { base, args, request } | Op::TailApplyRequest { base, args, request } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                return Ok(match self {
                    Op::ApplyRequest { .. } => Control::CallRequest { base, args, request, spread: true },
                    _ => Control::TailCallRequest { base, args, request, spread: true },
                });
            }
            Op::NewSpill { dst, count } => {
                frame.set(dst, Value::object(mc, objects::Spill::new(mc, count as usize, Value::VOID)?));
                if mc.step_due() {
                    cx.fuel.pause();
                }
            }
            Op::LoadSpill { dst, spill, slot } => frame.set(dst, spilled(mc, frame, spill, slot)?.get(slot as usize)),
            Op::StoreSpill { src, spill, slot } => spilled(mc, frame, spill, slot)?.set(mc, slot as usize, frame.get(src)),
            Op::LoadSlot { dst, slot } => frame.set(dst, variables(cx.variables, slot)?.get(slot as usize)),
            Op::LoadSlotChecked { dst, slot } => {
                let value = variables(cx.variables, slot)?.get(slot as usize);
                if value == Value::UNDEFINED {
                    return Err(Fault::Unbound);
                }
                frame.set(dst, value);
            }
            Op::StoreSlot { src, slot } => variables(cx.variables, slot)?.set(mc, slot as usize, frame.get(src)),
            Op::StoreSlotChecked { src, slot } => {
                let variables = variables(cx.variables, slot)?;
                if variables.get(slot as usize) == Value::UNDEFINED {
                    return Err(Fault::Unbound);
                }
                variables.set(mc, slot as usize, frame.get(src));
            }
        }
        Ok(Control::Next)
    }
}

/// Moves the program counter `pc` by `offset` and deducts a unit of fuel. Returns `true` if no run fuel is left, so the run must pause.
///
/// The counter moves before the pause. So a branch condition, which can step the collector, is not evaluated again when the run resumes.
#[inline(always)]
fn jump(pc: &mut usize, offset: i32, fuel: &mut Fuel) -> Result<bool, Fault> {
    *pc = pc.checked_add_signed(offset as isize).ok_or(Fault::Malformed)?;
    if fuel.run == 0 {
        fuel.rest = fuel.rest.saturating_sub(1);
        return Ok(true);
    }
    fuel.run -= 1;
    Ok(false)
}

/// Adds `step` to register `counter`, and returns the sum, which is also left in the register.
#[inline(always)]
fn counted<'gc>(cx: &mut Context<'_, 'gc>, counter: u8, step: i8) -> Result<Value<'gc>, Fault> {
    let (value, step) = (cx.frame.get(counter), Value::fixnum(i64::from(step)).ok_or(Fault::Malformed)?);
    let sum = match value.fixnum_add(step) {
        Some(sum) => sum,
        None => CoreIntrinsic::Add.run(cx.mc, &[value, step], &mut cx.fuel)?,
    };
    cx.frame.set(counter, sum);
    Ok(sum)
}

/// Goes where entry `picked` of the table after a switch jumps to. `pc` is the position of the first entry. Returns `true` if the run
/// must pause, as [`jump`] does.
#[inline(always)]
fn switch(cx: &mut Context<'_, '_>, pc: &mut usize, picked: usize) -> Result<bool, Fault> {
    let entry = pc.checked_add(picked).ok_or(Fault::Malformed)?;
    let Some(&Op::Jump { offset }) = cx.code.ops(cx.mc).and_then(|ops| ops.get(entry)) else { return Err(Fault::Malformed) };
    *pc = entry + 1;
    jump(pc, offset, &mut cx.fuel)
}

/// Returns whether `value` is a string that is not interned. See [`Op::SwitchTable`].
fn is_loose_string<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
    let strings = Strings::new(mc);
    strings.string(value).is_some_and(|string| !strings.is_interned(string))
}

/// Returns the interned string with the characters of `value`, if `value` is a string that is not interned. Returns `value` otherwise,
/// and also when no string with those characters is interned. See [`Op::SwitchKeys`].
fn interned<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let strings = Strings::new(mc);
    let Some(string) = strings.string(value) else { return Ok(value) };
    if strings.is_interned(string) {
        return Ok(value);
    }
    match strings.interned(string)? {
        Some(found) => Ok(found.value()),
        None => Ok(value),
    }
}

/// Retrieves the spill buffer slots from register `spill`, verifying that `slot` is within bounds.
#[inline]
fn spilled<'gc>(mc: &Mutation<'gc>, frame: Frame<'_, 'gc>, spill: u8, slot: u32) -> Result<Slots<'gc>, Fault> {
    let slots = frame.get(spill).downcast::<objects::Spill>(mc).ok_or(Fault::Malformed)?.items(mc);
    if slot as usize >= slots.len() {
        return Err(Fault::Malformed);
    }
    Ok(slots)
}

/// Returns the module variables `variables` of the running code, verifying that `slot` is within bounds.
#[inline(always)]
fn variables(variables: Option<Slots<'_>>, slot: u32) -> Result<Slots<'_>, Fault> {
    variables.filter(|slots| (slot as usize) < slots.len()).ok_or(Fault::Malformed)
}

/// Unpacks the elements of a proper Scheme list into a `Vec<Value>`, returning [`Fault::WrongType`] if the list is improper or non-nil terminated.
fn list<'gc>(mc: &Mutation<'gc>, mut list: Value<'gc>) -> Result<Vec<Value<'gc>>, Fault> {
    let mut items = Vec::new();
    while let Some(pair) = Pair::of(list) {
        items.push(pair.head(mc));
        list = pair.tail(mc);
    }
    if list != Value::NULL {
        return Err(Fault::WrongType);
    }
    Ok(items)
}

/// Returns what the position slot of a place holds when the place remembers that its shape does not have the key. Only a `table-has?`
/// remembers that. Read as a position, it is one that no table has. See [`remembered`].
#[inline(always)]
pub(crate) fn absent<'gc>() -> Value<'gc> {
    Value::TRUE
}

/// Returns the position that a hint slot holds. A slot that is not used yet holds no fixnum. It reads as a position that no table has, so an unused place never has the key.
#[inline(always)]
pub(crate) fn remembered(slot: Value<'_>) -> usize {
    slot.as_fixnum().map_or(usize::MAX, |position| position as usize)
}
