//! Runs instructions. See [`Step`].

#[cfg(test)]
#[path = "tests/op.rs"]
mod tests;

use ragwort_common_types::gc::{Slots, Value, WINDOW};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::Strings;
use ragwort_common_types::table::Table;
use ragwort_common_types::vector::AnyVector;

use crate::objects::{self, BytecodeFields, ClosureFields, HINT_KEY, HINT_SLOTS, Hints, HintsFields, SpillFields, StructFields, TaskFields};
use ragwort_bytecode_intrinsics::{Apply, BytecodeOps, Intrinsic, Run, RunMachine};
use ragwort_common_core::operands::Registers;
use crate::kind::kind_of;
use crate::{Capture, Context, Control, Fault, Op};
use crate::structs::Structs;

/// The parts of the loop that read and write a [`Context`].
pub(crate) trait Helpers<'gc> {
    fn hint(&self, hint: u16) -> Option<(Slots<'gc>, usize)>;
    fn upvalue(&self, index: u32) -> Option<Value<'gc>>;
    fn element(&self, vector: u8, position: u8) -> Option<Value<'gc>>;
    fn add_small(&self, register: u8, number: i64) -> Option<Value<'gc>>;
    fn read_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>>;
    fn has_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>>;
    fn read_dot(&self, object: u8, hint: u16) -> Option<Value<'gc>>;
    fn read_meta(&self, object: u8, hint: u16) -> Option<Value<'gc>>;
    fn write_dot(&self, object: u8, value: u8, hint: u16) -> bool;
    fn write_hinted(&self, table: u8, value: u8, hint: u16) -> bool;
    fn load_values(&mut self, dst: u8) -> Result<(), Fault>;
    fn take_values(&mut self, base: u8, count: u8) -> Result<(), Fault>;
    fn set_values(&mut self, first: u8, count: u8, rest: Value<'gc>) -> Result<(), Fault>;
    #[cfg(feature = "become")]
    fn quick_jump(&mut self, pc: &mut usize, offset: i32) -> bool;
    #[cfg(feature = "become")]
    fn quick_target(&mut self, pc: usize, jumps: bool, offset: i32) -> Option<usize>;
    fn jump(&mut self, pc: &mut usize, offset: i32) -> Result<bool, Fault>;
    fn counted(&mut self, counter: u8, step: i8) -> Result<Value<'gc>, Fault>;
    fn switch(&mut self, pc: &mut usize, picked: usize) -> Result<bool, Fault>;
    fn is_loose_string(&self, value: Value<'gc>) -> bool;
    fn interned(&self, value: Value<'gc>) -> Result<Value<'gc>, Fault>;
    fn spilled(&self, spill: u8, slot: u32) -> Result<Slots<'gc>, Fault>;
    fn variables(&self, slot: u32) -> Result<Slots<'gc>, Fault>;
    fn list_items(&self, list: Value<'gc>) -> Result<Vec<Value<'gc>>, Fault>;
}

impl<'gc> Helpers<'gc> for Context<'_, 'gc> {
    /// Returns `(hints, slot_offset)` for `hint`, or `None` if out of bounds.
    #[inline(always)]
    fn hint(&self, hint: u16) -> Option<(Slots<'gc>, usize)> {
        let hints = self.loaded.code().hints(self.mc)?.items(self.mc);
        let slot = HINT_SLOTS * usize::from(hint);
        if slot + HINT_SLOTS <= hints.len() {
            Some((hints, slot))
        } else {
            None
        }
    }

    /// Returns upvalue `index` of the running closure, or `None` if it has no such upvalue.
    #[inline(always)]
    fn upvalue(&self, index: u32) -> Option<Value<'gc>> {
        let upvalues = self.loaded.upvalues();
        let index = index as usize;
        if index >= upvalues.len() {
            return None;
        }
        Some(upvalues.get(index))
    }

    /// Returns the element of the vector in register `vector` at the fixnum in register `position`. Returns `None` for other
    /// operands and for an index out of range, so the caller takes the slow path.
    #[inline(always)]
    fn element(&self, vector: u8, position: u8) -> Option<Value<'gc>> {
        let items = AnyVector::of(self.frame.get(vector))?;
        let at = usize::try_from(self.frame.get(position).as_fixnum()?).ok()?;
        items.get(self.mc, at)
    }

    /// Returns the sum of the fixnum in register `register` and `number`. Returns `None` if the register holds no fixnum or the
    /// sum is not a fixnum.
    #[inline(always)]
    fn add_small(&self, register: u8, number: i64) -> Option<Value<'gc>> {
        Value::fixnum(number).and_then(|right| self.frame.get(register).fixnum_add(right))
    }

    /// Way-0 inline-cache fast path for table reads; returns `None` on miss or type mismatch so
    /// `Run::table_ref` handles the slow path.
    #[inline(always)]
    fn read_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let table = Table::of(self.frame.get(table))?;
        table.get_hinted(self.mc, hints.get(slot + HINT_KEY), Hints::position(hints.get(slot + 1)), hints.get(slot))
    }

    /// Way-0 inline-cache fast path for `table-has?`, returning `#t` on hit, `#f` on a cached
    /// negative [`absent`] shape, or `None` to fall back to the slow path.
    #[inline(always)]
    fn has_hinted(&self, table: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let table = Table::of(self.frame.get(table))?;
        let (shape, position) = (hints.get(slot), hints.get(slot + 1));
        if position == Hints::absent() {
            return if table.is_shaped(self.mc, shape) {
                Some(Value::FALSE)
            } else {
                None
            };
        }
        table.get_hinted(self.mc, hints.get(slot + HINT_KEY), Hints::position(position), shape).map(|_| Value::TRUE)
    }

    /// Way-0 inline-cache fast path for dot reads on tables or structs (caching `(struct_type, field_index)`).
    /// Returns `None` on miss (see [`Context::read_hinted`]).
    #[inline(always)]
    fn read_dot(&self, object: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let value = self.frame.get(object);
        if let Some(table) = Table::of(value) {
            return table.get_hinted(self.mc, hints.get(slot + HINT_KEY), Hints::position(hints.get(slot + 1)), hints.get(slot));
        }
        let instance = value.downcast::<objects::Struct>(self.mc)?;
        let fields = instance.items(self.mc);
        let position = Hints::position(hints.get(slot + 1));
        if Value::object(self.mc, instance.kind(self.mc)?) != hints.get(slot) || position >= fields.len() {
            return None;
        }
        Some(fields.get(position))
    }

    /// Way-0 inline-cache fast path for [`Op::StructMetaRefHinted`] on an instance whose type is the first way's. Returns `None` on miss.
    #[inline(always)]
    fn read_meta(&self, object: u8, hint: u16) -> Option<Value<'gc>> {
        let (hints, slot) = self.hint(hint)?;
        let instance = self.frame.get(object).downcast::<objects::Struct>(self.mc)?;
        if Value::object(self.mc, instance.kind(self.mc)?) != hints.get(slot) {
            return None;
        }
        Some(hints.get(slot + 1))
    }

    /// Way-0 inline-cache fast path for dot writes on tables or structs; returns `false` on miss
    /// (see [`Context::write_hinted`]).
    #[inline(always)]
    fn write_dot(&self, object: u8, value: u8, hint: u16) -> bool {
        let Some((hints, slot)) = self.hint(hint) else { return false };
        let target = self.frame.get(object);
        if let Some(table) = Table::of(target) {
            return table.set_hinted(self.mc, hints.get(slot + HINT_KEY), Hints::position(hints.get(slot + 1)), hints.get(slot), self.frame.get(value));
        }
        let Some(instance) = target.downcast::<objects::Struct>(self.mc) else { return false };
        let Some(kind) = instance.kind(self.mc) else { return false };
        let fields = instance.items(self.mc);
        let position = Hints::position(hints.get(slot + 1));
        if Value::object(self.mc, kind) != hints.get(slot) || position >= fields.len() {
            return false;
        }
        fields.set(self.mc, position, self.frame.get(value));
        true
    }

    /// Way-0 inline-cache fast path for table writes; returns `false` on miss to fall back to the
    /// slow path (see [`Context::read_hinted`]).
    #[inline(always)]
    fn write_hinted(&self, table: u8, value: u8, hint: u16) -> bool {
        let Some((hints, slot)) = self.hint(hint) else { return false };
        let Some(table) = Table::of(self.frame.get(table)) else { return false };
        table.set_hinted(self.mc, hints.get(slot + HINT_KEY), Hints::position(hints.get(slot + 1)), hints.get(slot), self.frame.get(value))
    }

    /// Takes the values in the accumulator, which must be exactly `count`, into the registers from `base`. See [`Op::TakeValues`].
    /// This is the rare case: one value, a list of values, a wrong number of them, or values in other registers.
    #[inline(never)]
    fn take_values(&mut self, base: u8, count: u8) -> Result<(), Fault> {
        let (mc, frame) = (self.mc, self.frame);
        if self.acc != Value::VALUES {
            if count != 1 {
                return Err(Fault::Arity);
            }
            frame.set(base, self.acc);
            return Ok(());
        }
        match Context::placed(self.values) {
            Some((first, found)) => {
                if found != count {
                    return Err(Fault::Arity);
                }
                // The registers can overlap, so the values are moved in the order that reads each before it is written.
                if first > base {
                    for index in 0..count {
                        frame.set(base + index, frame.get(first + index));
                    }
                } else if first < base {
                    for index in (0..count).rev() {
                        frame.set(base + index, frame.get(first + index));
                    }
                }
            }
            None => {
                let mut rest = self.values;
                for index in 0..count {
                    let cell = Pair::of(rest).ok_or(Fault::Arity)?;
                    frame.set(base + index, cell.head(mc));
                    rest = cell.tail(mc);
                }
                if rest != Value::NULL {
                    return Err(Fault::Arity);
                }
            }
        }
        (self.acc, self.values) = (Value::VOID, Value::NULL);
        Ok(())
    }

    /// Loads the values in the accumulator into register `dst` as a list. Kept out of line, like [`Context::set_values`], so that the instruction loop stays small.
    #[inline(never)]
    fn load_values(&mut self, dst: u8) -> Result<(), Fault> {
        let mc = self.mc;
        let list = if self.acc == Value::VALUES {
            match Context::placed(self.values) {
                // The last call left its values in registers.
                Some((first, count)) => {
                    self.values = Value::NULL;
                    let pairs = Pairs::new(mc);
                    let mut list = Value::NULL;
                    for register in (first..first + count).rev() {
                        list = pairs.cons(self.frame.get(register), list)?.value(mc);
                    }
                    list
                }
                None => std::mem::replace(&mut self.values, Value::NULL),
            }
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

    /// Moves the program counter `pc` by `offset` and deducts a unit of fuel, as [`Self::jump`] does. Returns `false` and changes nothing if
    /// no run fuel is left or the target is out of range, so [`Step::step`] handles the jump.
    #[cfg(feature = "become")]
    #[inline(always)]
    fn quick_jump(&mut self, pc: &mut usize, offset: i32) -> bool {
        let Some(target) = self.quick_target(*pc, true, offset) else { return false };
        *pc = target;
        true
    }

    /// Returns the program counter after a branch at `pc` that `jumps` or not, and deducts a unit of fuel for a jump. Returns `None`
    /// and deducts nothing if a jump has no run fuel left or its target is out of range.
    ///
    /// An instruction that writes a register calls this first, so it changes nothing before it lets [`Step::step`] take over.
    #[cfg(feature = "become")]
    #[inline(always)]
    fn quick_target(&mut self, pc: usize, jumps: bool, offset: i32) -> Option<usize> {
        if !jumps {
            return Some(pc);
        }
        if self.fuel.run == 0 {
            return None;
        }
        let target = pc.checked_add_signed(offset as isize)?;
        self.fuel.run -= 1;
        Some(target)
    }

    /// Moves the program counter `pc` by `offset` and deducts a unit of fuel. Returns `true` if no run fuel is left, so the run must pause.
    ///
    /// The counter moves before the pause. So a branch condition, which can step the collector, is not evaluated again when the run resumes.
    #[inline(always)]
    fn jump(&mut self, pc: &mut usize, offset: i32) -> Result<bool, Fault> {
        *pc = pc.checked_add_signed(offset as isize).ok_or(Fault::Malformed)?;
        if self.fuel.run == 0 {
            self.fuel.rest = self.fuel.rest.saturating_sub(1);
            return Ok(true);
        }
        self.fuel.run -= 1;
        Ok(false)
    }

    /// Adds `step` to register `counter`, and returns the sum, which is also left in the register.
    #[inline(always)]
    fn counted(&mut self, counter: u8, step: i8) -> Result<Value<'gc>, Fault> {
        let sum = match self.add_small(counter, i64::from(step)) {
            Some(sum) => sum,
            None => {
                let step = Value::fixnum(i64::from(step)).ok_or(Fault::Malformed)?;
                Intrinsic::Add.run(self.mc, &[self.frame.get(counter), step], &mut self.fuel)?
            }
        };
        self.frame.set(counter, sum);
        Ok(sum)
    }

    /// Jumps through entry `picked` of the jump table starting at `pc`; returns `true` if out of run fuel (see [`Self::jump`]).
    #[inline(always)]
    fn switch(&mut self, pc: &mut usize, picked: usize) -> Result<bool, Fault> {
        let entry = pc.checked_add(picked).ok_or(Fault::Malformed)?;
        let Some(&Op::Jump { offset }) = self.ops.get(entry) else { return Err(Fault::Malformed) };
        *pc = entry + 1;
        self.jump(pc, offset)
    }

    /// Returns `true` if `value` is a non-interned string (see [`Op::SwitchTable`]).
    fn is_loose_string(&self, value: Value<'gc>) -> bool {
        let strings = Strings::new(self.mc);
        strings.string(value).is_some_and(|string| !strings.is_interned(string))
    }

    /// Looks up the interned counterpart of a non-interned string `value`, returning `value` unchanged
    /// if it is not a loose string or no interned equivalent exists (see [`Op::SwitchKeys`]).
    fn interned(&self, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let strings = Strings::new(self.mc);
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
    fn spilled(&self, spill: u8, slot: u32) -> Result<Slots<'gc>, Fault> {
        let slots = self.frame.get(spill).downcast::<objects::Spill>(self.mc).ok_or(Fault::Malformed)?.items(self.mc);
        if slot as usize >= slots.len() {
            return Err(Fault::Malformed);
        }
        Ok(slots)
    }

    /// Returns the module variables of the running code, verifying that `slot` is within bounds.
    #[inline(always)]
    fn variables(&self, slot: u32) -> Result<Slots<'gc>, Fault> {
        self.loaded.variables().filter(|slots| (slot as usize) < slots.len()).ok_or(Fault::Malformed)
    }

    /// Unpacks the elements of a proper Scheme list into a `Vec<Value>`, returning [`Fault::ImproperList`] if the list is improper or non-nil terminated.
    fn list_items(&self, mut list: Value<'gc>) -> Result<Vec<Value<'gc>>, Fault> {
        let mut items = Vec::new();
        while let Some(pair) = Pair::of(list) {
            items.push(pair.head(self.mc));
            list = pair.tail(self.mc);
        }
        if list != Value::NULL {
            return Err(Fault::ImproperList);
        }
        Ok(items)
    }
}

/// Runs one instruction.
pub(crate) trait Step {
    fn step<'gc>(self, cx: &mut Context<'_, 'gc>, pc: &mut usize) -> Result<Control, Fault>;

    /// Runs the instruction if it is a frequent one in its common case, which needs no call. Otherwise returns `false` and
    /// changes nothing, and [`Step::step`] must run it.
    #[cfg(feature = "become")]
    fn quick<'gc>(&self, cx: &mut Context<'_, 'gc>, pc: &mut usize) -> bool;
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
            Op::LoadConst { dst, index } => frame.set(dst, cx.loaded.constants().get(mc, index).ok_or(Fault::Malformed)?),
            Op::Jump { offset } => {
                if cx.jump(pc, offset)? {
                    return Ok(Control::Pause);
                }
            }
            Op::JumpIfFalse { test, offset } => {
                if frame.get(test).is_false() && cx.jump(pc, offset)? {
                    return Ok(Control::Pause);
                }
            }
            Op::Switch { index, low, count } => {
                let count = usize::try_from(count).map_err(|_| Fault::Malformed)?;
                let picked = frame.get(index).as_fixnum().and_then(|picked| picked.checked_sub(i64::from(low))).and_then(|picked| usize::try_from(picked).ok());
                if cx.switch(pc, picked.filter(|&picked| picked < count).unwrap_or(count))? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchVariant { value, count, kind } => {
                let kind = cx.loaded.constants().get(mc, kind).ok_or(Fault::Malformed)?;
                let picked = Structs(mc).variant_index(frame.get(value), kind)?.as_fixnum().and_then(|picked| usize::try_from(picked).ok());
                let count = usize::from(count);
                if cx.switch(pc, picked.filter(|&picked| picked < count).unwrap_or(count))? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchKind { value, count } => {
                let picked = usize::from(kind_of(frame.get(value)).number());
                if cx.switch(pc, picked.min(usize::from(count)))? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchKeys { value, count, equal, keys } => {
                let mut value = frame.get(value);
                if equal {
                    value = cx.interned(value)?;
                }
                let mut picked = usize::from(count);
                for position in 0..count {
                    let key = cx.loaded.constants().get(mc, keys.saturating_add(u32::from(position))).ok_or(Fault::Malformed)?;
                    if key == value {
                        picked = usize::from(position);
                        break;
                    }
                }
                if cx.switch(pc, picked)? {
                    return Ok(Control::Pause);
                }
            }
            Op::SwitchTable { value, equal, table } => {
                let table = Table::of(cx.loaded.constants().get(mc, table).ok_or(Fault::Malformed)?).ok_or(Fault::Malformed)?;
                let value = frame.get(value);
                let mut entry = 0;
                if (equal || !cx.is_loose_string(value))
                    && let Some(found) = table.get(mc, value)?
                {
                    entry = found.as_fixnum().and_then(|found| usize::try_from(found).ok()).ok_or(Fault::Malformed)?;
                }
                if cx.switch(pc, entry)? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchIntrinsic1 { a: operand, intrinsic, branch_if, offset } => {
                let intrinsic = Intrinsic::from_u16(intrinsic).ok_or(Fault::Malformed)?;
                let val = match intrinsic.small1(mc, frame.get(operand)) {
                    Some(val) => val,
                    None => {
                        if !intrinsic.def().takes(1) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec1(cx, operand)?
                    }
                };
                if val.is_true() == branch_if && cx.jump(pc, i32::from(offset))? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchIntrinsic2 { a: left, b: right, intrinsic, branch_if, offset } => {
                let intrinsic = Intrinsic::from_u16(intrinsic).ok_or(Fault::Malformed)?;
                // A test of two simple operands is done here. Everything else goes to the intrinsic.
                let holds = match intrinsic.small_test(frame.get(left), frame.get(right)) {
                    Some(holds) => holds,
                    None => {
                        if !intrinsic.def().takes(2) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec2(cx, left, right)?.is_true()
                    }
                };
                if holds == branch_if && cx.jump(pc, i32::from(offset))? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchCmp { a: left, b: right, compare, branch_if, offset } => {
                let holds = match compare.holds_fixnums(frame.get(left), frame.get(right)) {
                    Some(holds) => holds,
                    None => Intrinsic::of_compare(compare).exec2(cx, left, right)?.is_true(),
                };
                if holds == branch_if && cx.jump(pc, i32::from(offset))? {
                    return Ok(Control::Pause);
                }
            }
            Op::LoopNext { a: counter, b: limit, step, compare, branch_if, offset } => {
                let next = cx.counted(counter, step)?;
                let holds = match compare.holds_fixnums(next, frame.get(limit)) {
                    Some(holds) => holds,
                    None => Intrinsic::of_compare(compare).exec2(cx, counter, limit)?.is_true(),
                };
                if holds == branch_if && cx.jump(pc, i32::from(offset))? {
                    return Ok(Control::Pause);
                }
            }
            Op::LoopNextImm { a: counter, step, limit, compare, branch_if, offset } => {
                let next = cx.counted(counter, step)?;
                let holds = match next.as_fixnum() {
                    Some(number) => compare.holds(number, i64::from(limit)),
                    None => {
                        let limit = Value::fixnum(i64::from(limit)).ok_or(Fault::Malformed)?;
                        Intrinsic::of_compare(compare).run(mc, &[next, limit], &mut cx.fuel)?.is_true()
                    }
                };
                if holds == branch_if && cx.jump(pc, i32::from(offset))? {
                    return Ok(Control::Pause);
                }
            }
            Op::BranchCmpImm { a: operand, imm, compare, branch_if, offset } => {
                let value = frame.get(operand);
                let holds = match value.as_fixnum() {
                    Some(number) => compare.holds(number, i64::from(imm)),
                    None => {
                        let constant = Value::fixnum(i64::from(imm)).ok_or(Fault::Malformed)?;
                        Intrinsic::of_compare(compare).run(mc, &[value, constant], &mut cx.fuel)?.is_true()
                    }
                };
                if holds == branch_if && cx.jump(pc, i32::from(offset))? {
                    return Ok(Control::Pause);
                }
            }
            Op::Call { .. } | Op::TailCall { .. } | Op::CallReceived { .. } | Op::TailCallReceived { .. } => return Ok(Control::Out(self)),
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
            Op::TakeValues { base, count } => {
                if usize::from(base) + usize::from(count) > WINDOW {
                    return Err(Fault::Malformed);
                }
                // Mostly the call left exactly these values in exactly these registers.
                if cx.acc == Value::VALUES && cx.values == Context::place(base, count) {
                    cx.acc = Value::VOID;
                } else {
                    cx.take_values(base, count)?;
                }
            }
            Op::LoadWinders { dst } => frame.set(dst, cx.task.winders(mc)),
            // Values that the last call left in registers are moved to where this frame's caller finds them. See `Run::return_values`.
            Op::ReturnReceived if cx.acc == Value::VALUES && cx.values.as_fixnum().is_some() => return Ok(Control::Out(self)),
            Op::ReturnReceived => return Ok(Control::Return),
            Op::ReturnValues { src, count } => {
                if usize::from(src) + usize::from(count) > WINDOW {
                    return Err(Fault::Malformed);
                }
                if count == 1 {
                    cx.acc = frame.get(src);
                    return Ok(Control::Return);
                }
                // Several values are returned in registers, if the caller's frame has room. See `Run::return_values`.
                return Ok(Control::Out(self));
            }
            Op::ReturnSpread { base, args } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                let rest = frame.get(base + args - 1);
                if !Pairs::new(mc).is_list(rest) {
                    return Err(Fault::ImproperList);
                }
                cx.set_values(base, args - 1, rest)?;
                return Ok(Control::Return);
            }
            Op::LoadUpvalue { dst, index } => {
                frame.set(dst, cx.upvalue(index).ok_or(Fault::Malformed)?);
            }
            Op::NewClosure { dst, count, code } => {
                if usize::from(dst) + usize::from(count) > WINDOW {
                    return Err(Fault::Malformed);
                }
                for i in 0..count {
                    let index = code.checked_add(u32::from(i)).ok_or(Fault::Malformed)?;
                    let code = cx.loaded.constants().get(mc, index).and_then(|constant| constant.downcast::<objects::Bytecode>(mc)).ok_or(Fault::Malformed)?;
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
                                let upvalues = cx.loaded.upvalues();
                                if upvalue >= upvalues.len() {
                                    return Err(Fault::Malformed);
                                }
                                upvalues.get(upvalue)
                            }
                            Capture::Spill { spill, slot } => cx.spilled(spill, slot)?.get(slot as usize),
                        };
                        upvalues.set(mc, j, value);
                    }
                }
            }
            Op::Intrinsic { base, args, intrinsic } | Op::TailIntrinsic { base, args, intrinsic } => {
                if usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                let intrinsic = Intrinsic::from_u16(intrinsic).ok_or(Fault::Malformed)?;
                // Arithmetic and comparison of two small integers is done here, as in `Op::Intrinsic2`. A procedure whose body is `(+ a b)` ends with this instruction.
                let small = if args == 2 {
                    intrinsic.small(frame.get(base), frame.get(base + 1))
                } else {
                    None
                };
                cx.acc = match small {
                    Some(value) => value,
                    None => {
                        if !intrinsic.def().takes(usize::from(args)) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec(cx, base, args)?
                    }
                };
                if matches!(self, Op::TailIntrinsic { .. }) {
                    return Ok(Control::Return);
                }
            }
            Op::Intrinsic1 { dst, a: operand, intrinsic } => {
                let intrinsic = Intrinsic::from_u16(intrinsic).ok_or(Fault::Malformed)?;
                // `car`, `cdr` and a few tests are done here. Everything else goes to the intrinsic.
                let val = match intrinsic.small1(mc, frame.get(operand)) {
                    Some(val) => val,
                    None => {
                        if !intrinsic.def().takes(1) {
                            return Err(Fault::Malformed);
                        }
                        intrinsic.exec1(cx, operand)?
                    }
                };
                frame.set(dst, val);
            }
            Op::Intrinsic2 { dst, a: left, b: right, intrinsic } => {
                let intrinsic = Intrinsic::from_u16(intrinsic).ok_or(Fault::Malformed)?;
                // Arithmetic of two small integers and tests of two simple operands are done here. Everything else goes to the intrinsic.
                let val = match intrinsic.small(frame.get(left), frame.get(right)) {
                    Some(val) => val,
                    None => {
                        if !intrinsic.def().takes(2) {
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
                    None => Intrinsic::Add.exec2(cx, left, right)?,
                };
                frame.set(dst, sum);
            }
            Op::Sub { dst, a: left, b: right } => {
                let difference = match frame.get(left).fixnum_sub(frame.get(right)) {
                    Some(difference) => difference,
                    None => Intrinsic::Sub.exec2(cx, left, right)?,
                };
                frame.set(dst, difference);
            }
            Op::Mul { dst, a: left, b: right } => {
                let product = match frame.get(left).fixnum_mul(frame.get(right)) {
                    Some(product) => product,
                    None => Intrinsic::Mul.exec2(cx, left, right)?,
                };
                frame.set(dst, product);
            }
            Op::Car { dst, a: operand } => {
                let head = match Pair::of(frame.get(operand)) {
                    Some(pair) => pair.head(mc),
                    None => Intrinsic::Car.exec1(cx, operand)?,
                };
                frame.set(dst, head);
            }
            Op::Cdr { dst, a: operand } => {
                let tail = match Pair::of(frame.get(operand)) {
                    Some(pair) => pair.tail(mc),
                    None => Intrinsic::Cdr.exec1(cx, operand)?,
                };
                frame.set(dst, tail);
            }
            Op::VectorRef { dst, a: vector, b: position } => {
                let element = match cx.element(vector, position) {
                    Some(element) => element,
                    None => Intrinsic::VectorRef.exec2(cx, vector, position)?,
                };
                frame.set(dst, element);
            }
            Op::AddImm { dst, a: operand, imm } => {
                let sum = match cx.add_small(operand, i64::from(imm)) {
                    Some(sum) => sum,
                    None => {
                        let right = Value::fixnum(i64::from(imm)).ok_or(Fault::Malformed)?;
                        Intrinsic::Add.run(mc, &[frame.get(operand), right], &mut cx.fuel)?
                    }
                };
                frame.set(dst, sum);
            }
            Op::StructField { dst, a: instance, k: index } => frame.set(dst, Structs(mc).field(frame.get(instance), usize::from(index))?),
            Op::StructRef { dst, a: instance, k: index, kind } => {
                let kind = cx.loaded.constants().get(mc, kind).ok_or(Fault::Malformed)?;
                frame.set(dst, Structs(mc).field_of(frame.get(instance), kind, usize::from(index))?);
            }
            Op::Intrinsic3 { dst, a: first, b: second, c: third, intrinsic } => {
                let intrinsic = Intrinsic::from_u16(intrinsic).ok_or(Fault::Malformed)?;
                if !intrinsic.def().takes(3) {
                    return Err(Fault::Malformed);
                }
                let val = intrinsic.exec3(cx, first, second, third)?;
                frame.set(dst, val);
            }
            // A hinted table instruction is finished here if the first place of its hint has the key. Otherwise it leaves the loop.
            Op::TableRefHinted { dst, table, hint } => match cx.read_hinted(table, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::Out(self)),
            },
            Op::TableRefOrHinted { dst, table, hint, .. } => match cx.read_hinted(table, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::Out(self)),
            },
            Op::TableHasHinted { dst, table, hint } => match cx.has_hinted(table, hint) {
                Some(has) => frame.set(dst, has),
                None => return Ok(Control::Out(self)),
            },
            Op::TableSetHinted { dst, table, value, hint } => {
                if !cx.write_hinted(table, value, hint) {
                    return Ok(Control::Out(self));
                }
                frame.set(dst, Value::VOID);
            }
            Op::DotRefHinted { dst, object, hint, .. } => match cx.read_dot(object, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::Out(self)),
            },
            Op::StructMetaRefHinted { dst, object, hint } => match cx.read_meta(object, hint) {
                Some(value) => frame.set(dst, value),
                None => return Ok(Control::Out(self)),
            },
            Op::DotSetHinted { dst, object, value, hint, .. } => {
                if !cx.write_dot(object, value, hint) {
                    return Ok(Control::Out(self));
                }
                frame.set(dst, Value::VOID);
            }
            Op::CallRequest { base, args, request } | Op::TailCallRequest { base, args, request } => {
                if usize::from(base) + usize::from(args) > WINDOW || !request.takes(usize::from(args)) {
                    return Err(Fault::Malformed);
                }
                return Ok(Control::Out(self));
            }
            Op::ApplyIntrinsic { base, args, intrinsic } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                let intrinsic = Intrinsic::from_u16(intrinsic).ok_or(Fault::Malformed)?;
                let mut values: Vec<_> = (0..args - 1).map(|i| frame.get(base + i)).collect();
                values.extend(cx.list_items(frame.get(base + args - 1))?);
                if !intrinsic.def().takes(values.len()) {
                    return Err(Fault::Arity);
                }
                cx.acc = intrinsic.apply(mc, values.as_slice(), &mut cx.fuel)?;
            }
            // The compiler checked the number of operands of a machine operation. Only an apply needs a check here.
            Op::Machine0 { dst, op } => {
                if op.arity() != 0 {
                    return Err(Fault::Malformed);
                }
                let value = op.run_machine(cx, [])?;
                frame.set(dst, value);
            }
            Op::Machine1 { dst, a, op } => {
                if op.arity() != 1 {
                    return Err(Fault::Malformed);
                }
                let value = op.run_machine(cx, [frame.get(a)])?;
                frame.set(dst, value);
            }
            Op::Machine2 { dst, a, b, op } => {
                if op.arity() != 2 {
                    return Err(Fault::Malformed);
                }
                let value = op.run_machine(cx, [frame.get(a), frame.get(b)])?;
                frame.set(dst, value);
            }
            Op::CallMachine { base, args, op } | Op::TailCallMachine { base, args, op } => {
                if usize::from(base) + usize::from(args) > WINDOW || op.arity() != args {
                    return Err(Fault::Malformed);
                }
                cx.acc = op.run_machine(cx, Registers { frame, base, count: args })?;
                if matches!(self, Op::TailCallMachine { .. }) {
                    return Ok(Control::Return);
                }
            }
            Op::ApplyMachine { base, args, op } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                let mut values: Vec<_> = (0..args - 1).map(|i| frame.get(base + i)).collect();
                values.extend(cx.list_items(frame.get(base + args - 1))?);
                if values.len() != usize::from(op.arity()) {
                    return Err(Fault::Arity);
                }
                cx.acc = op.run_machine(cx, values.as_slice())?;
            }
            Op::ApplyRequest { base, args, .. } | Op::TailApplyRequest { base, args, .. } => {
                if args == 0 || usize::from(base) + usize::from(args) > WINDOW {
                    return Err(Fault::Malformed);
                }
                return Ok(Control::Out(self));
            }
            // `Run::host` checks the operands.
            Op::CallHost { .. } | Op::TailCallHost { .. } | Op::ApplyHost { .. } | Op::TailApplyHost { .. } => return Ok(Control::Out(self)),
            Op::NewSpill { dst, count } => {
                frame.set(dst, Value::object(mc, objects::Spill::new(mc, count as usize, Value::VOID)?));
                if mc.step_due() {
                    cx.fuel.pause();
                }
            }
            Op::LoadSpill { dst, spill, slot } => frame.set(dst, cx.spilled(spill, slot)?.get(slot as usize)),
            Op::StoreSpill { src, spill, slot } => cx.spilled(spill, slot)?.set(mc, slot as usize, frame.get(src)),
            Op::LoadSlot { dst, slot } => frame.set(dst, cx.variables(slot)?.get(slot as usize)),
            Op::LoadSlotChecked { dst, slot } => {
                let value = cx.variables(slot)?.get(slot as usize);
                if value == Value::UNDEFINED {
                    return Err(Fault::Unbound);
                }
                frame.set(dst, value);
            }
            Op::StoreSlot { src, slot } => cx.variables(slot)?.set(mc, slot as usize, frame.get(src)),
            Op::StoreSlotChecked { src, slot } => {
                let variables = cx.variables(slot)?;
                if variables.get(slot as usize) == Value::UNDEFINED {
                    return Err(Fault::Unbound);
                }
                variables.set(mc, slot as usize, frame.get(src));
            }
        }
        Ok(Control::Next)
    }

    #[cfg(feature = "become")]
    #[inline(always)]
    fn quick<'gc>(&self, cx: &mut Context<'_, 'gc>, pc: &mut usize) -> bool {
        let (mc, frame) = (cx.mc, cx.frame);
        // Through the reference, only the fields that an instruction uses are read.
        match *self {
            Op::Move { dst, src } => frame.set(dst, frame.get(src)),
            Op::Move2 { dst1, src1, dst2, src2 } => {
                let (v1, v2) = (frame.get(src1), frame.get(src2));
                frame.set(dst1, v1);
                frame.set(dst2, v2);
            }
            Op::LoadConst { dst, index } => {
                let Some(constant) = cx.loaded.constants().get(mc, index) else { return false };
                frame.set(dst, constant);
            }
            Op::Jump { offset } => return cx.quick_jump(pc, offset),
            Op::JumpIfFalse { test, offset } => {
                if frame.get(test).is_false() {
                    return cx.quick_jump(pc, offset);
                }
            }
            Op::BranchCmp { a: left, b: right, compare, branch_if, offset } => {
                let Some(holds) = compare.holds_fixnums(frame.get(left), frame.get(right)) else { return false };
                if holds == branch_if {
                    return cx.quick_jump(pc, i32::from(offset));
                }
            }
            Op::BranchCmpImm { a: operand, imm, compare, branch_if, offset } => {
                let Some(number) = frame.get(operand).as_fixnum() else { return false };
                if compare.holds(number, i64::from(imm)) == branch_if {
                    return cx.quick_jump(pc, i32::from(offset));
                }
            }
            Op::LoopNext { a: counter, b: limit, step, compare, branch_if, offset } => {
                let Some(next) = cx.add_small(counter, i64::from(step)) else { return false };
                let Some(holds) = compare.holds_fixnums(next, frame.get(limit)) else { return false };
                let Some(target) = cx.quick_target(*pc, holds == branch_if, i32::from(offset)) else { return false };
                frame.set(counter, next);
                *pc = target;
            }
            Op::LoopNextImm { a: counter, step, limit, compare, branch_if, offset } => {
                let Some(next) = cx.add_small(counter, i64::from(step)) else { return false };
                let Some(number) = next.as_fixnum() else { return false };
                let Some(target) = cx.quick_target(*pc, compare.holds(number, i64::from(limit)) == branch_if, i32::from(offset)) else { return false };
                frame.set(counter, next);
                *pc = target;
            }
            Op::BranchIntrinsic1 { a: operand, intrinsic, branch_if, offset } => {
                let Some(intrinsic) = Intrinsic::from_u16(intrinsic) else { return false };
                let Some(value) = intrinsic.small1(mc, frame.get(operand)) else { return false };
                if value.is_true() == branch_if {
                    return cx.quick_jump(pc, i32::from(offset));
                }
            }
            Op::BranchIntrinsic2 { a: left, b: right, intrinsic, branch_if, offset } => {
                let Some(intrinsic) = Intrinsic::from_u16(intrinsic) else { return false };
                let Some(holds) = intrinsic.small_test(frame.get(left), frame.get(right)) else { return false };
                if holds == branch_if {
                    return cx.quick_jump(pc, i32::from(offset));
                }
            }
            Op::Intrinsic1 { dst, a: operand, intrinsic } => {
                let Some(intrinsic) = Intrinsic::from_u16(intrinsic) else { return false };
                let Some(value) = intrinsic.small1(mc, frame.get(operand)) else { return false };
                frame.set(dst, value);
            }
            Op::Intrinsic2 { dst, a: left, b: right, intrinsic } => {
                let Some(intrinsic) = Intrinsic::from_u16(intrinsic) else { return false };
                let Some(value) = intrinsic.small(frame.get(left), frame.get(right)) else { return false };
                frame.set(dst, value);
            }
            Op::LoadAcc { dst } => {
                if cx.acc == Value::VALUES {
                    return false;
                }
                frame.set(dst, cx.acc);
            }
            Op::LoadUpvalue { dst, index } => {
                let Some(value) = cx.upvalue(index) else { return false };
                frame.set(dst, value);
            }
            Op::Add { dst, a: left, b: right } => {
                let Some(sum) = frame.get(left).fixnum_add(frame.get(right)) else { return false };
                frame.set(dst, sum);
            }
            Op::Sub { dst, a: left, b: right } => {
                let Some(difference) = frame.get(left).fixnum_sub(frame.get(right)) else { return false };
                frame.set(dst, difference);
            }
            Op::AddImm { dst, a: operand, imm } => {
                let Some(sum) = cx.add_small(operand, i64::from(imm)) else { return false };
                frame.set(dst, sum);
            }
            Op::Mul { dst, a: left, b: right } => {
                let Some(product) = frame.get(left).fixnum_mul(frame.get(right)) else { return false };
                frame.set(dst, product);
            }
            Op::VectorRef { dst, a: vector, b: position } => {
                let Some(element) = cx.element(vector, position) else { return false };
                frame.set(dst, element);
            }
            Op::StructField { dst, a: instance, k: index } => {
                let Ok(field) = Structs(mc).field(frame.get(instance), usize::from(index)) else { return false };
                frame.set(dst, field);
            }
            Op::TableRefHinted { dst, table, hint } | Op::TableRefOrHinted { dst, table, hint, .. } => {
                let Some(value) = cx.read_hinted(table, hint) else { return false };
                frame.set(dst, value);
            }
            Op::TableHasHinted { dst, table, hint } => {
                let Some(has) = cx.has_hinted(table, hint) else { return false };
                frame.set(dst, has);
            }
            Op::DotRefHinted { dst, object, hint, .. } => {
                let Some(value) = cx.read_dot(object, hint) else { return false };
                frame.set(dst, value);
            }
            Op::StructMetaRefHinted { dst, object, hint } => {
                let Some(value) = cx.read_meta(object, hint) else { return false };
                frame.set(dst, value);
            }
            Op::Car { dst, a: operand } => {
                let Some(pair) = Pair::of(frame.get(operand)) else { return false };
                frame.set(dst, pair.head(mc));
            }
            Op::Cdr { dst, a: operand } => {
                let Some(pair) = Pair::of(frame.get(operand)) else { return false };
                frame.set(dst, pair.tail(mc));
            }
            Op::LoadSlot { dst, slot } => {
                let Ok(variables) = cx.variables(slot) else { return false };
                frame.set(dst, variables.get(slot as usize));
            }
            _ => return false,
        }
        true
    }
}
