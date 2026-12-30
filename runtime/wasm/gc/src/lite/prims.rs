//! Intrinsics, numbers and the other work of an operation that is not control flow.

use super::*;

/// Returns whether `left` and `right` compare as the comparison `intrinsic` asks.
#[inline(always)]
pub(super) fn compared<T: PartialOrd>(intrinsic: Intrinsic, left: T, right: T) -> bool {
    match intrinsic {
        Intrinsic::Lt => left < right,
        Intrinsic::Le => left <= right,
        Intrinsic::Gt => left > right,
        Intrinsic::Ge => left >= right,
        _ => left == right,
    }
}

/// Returns the values of two fixnums, or `None` if one of the values is none.
#[inline(always)]
pub(super) fn fixnums(left: Value<'_>, right: Value<'_>) -> Option<(i64, i64)> {
    if left.is_fixnum() && right.is_fixnum() {
        // The order of the words is that of the numbers.
        return Some((left.to_bits() as i64, right.to_bits() as i64));
    }
    None
}

impl<'gc> Machine<'_, 'gc> {
    /// Returns whether `left` and `right` compare as the comparison `intrinsic` asks.
    #[inline(always)]
    pub(super) fn compare(&mut self, intrinsic: Intrinsic, left: Value<'gc>, right: Value<'gc>) -> Run<'gc, bool> {
        if let Some((left, right)) = fixnums(left, right) {
            return Ok(compared(intrinsic, left, right));
        }
        if let Some((left, right)) = self.floats(left, right) {
            return Ok(compared(intrinsic, left, right));
        }
        Ok(self.intrinsic(intrinsic, &[left, right])?.is_true())
    }

    /// Reads the variable of another module that the constants of `code` from `index` up name.
    pub(super) fn import(&mut self, code: Gc<'gc, LiteCode>, index: usize) -> Run<'gc, Value<'gc>> {
        let items = code.items(self.mc);
        let (module, slot) = (items.get(index), items.get(index + 1));
        if let (Some(module), Some(slot)) = (module.downcast::<objects::Module>(self.mc), slot.as_fixnum().and_then(|slot| usize::try_from(slot).ok())) {
            let variables = objects::ModuleFields::items(module, self.mc);
            if slot < variables.len() && variables.get(slot) != Value::UNDEFINED {
                return Ok(variables.get(slot));
            }
        }
        self.intrinsic(Intrinsic::ModuleRef, &[module, slot])
    }

    /// Returns the result of `intrinsic`, a sum, a difference or a product, for operands whose result is no fixnum of two fixnums.
    #[inline(never)]
    pub(super) fn arithmetic(&mut self, intrinsic: Intrinsic, left: Value<'gc>, right: Value<'gc>) -> Run<'gc, Value<'gc>> {
        // An exact 0 times a flonum is an exact 0.
        let absorbs = intrinsic == Intrinsic::Mul && (left.to_bits() == ZERO || right.to_bits() == ZERO);
        if !absorbs && let Some((left, right)) = self.floats(left, right) {
            let result = match intrinsic {
                Intrinsic::Add => left + right,
                Intrinsic::Sub => left - right,
                _ => left * right,
            };
            return Ok(Value::flonum(self.mc, result)?);
        }
        self.intrinsic(intrinsic, &[left, right])
    }

    /// Returns the values of two numbers of which at least one is a flonum and the other a flonum or a fixnum that a flonum holds
    /// exactly, or `None` for other values.
    #[inline(always)]
    pub(super) fn floats(&self, left: Value<'gc>, right: Value<'gc>) -> Option<(f64, f64)> {
        if left.is_fixnum() && right.is_fixnum() {
            return None;
        }
        Some((self.float(left)?, self.float(right)?))
    }

    /// Returns the value of a flonum, or of a fixnum that a flonum holds exactly.
    #[inline(always)]
    pub(super) fn float(&self, value: Value<'gc>) -> Option<f64> {
        if let Some(double) = value.as_flonum(self.mc) {
            return Some(double);
        }
        let number = value.as_fixnum()?;
        if number.unsigned_abs() > 1 << f64::MANTISSA_DIGITS {
            return None;
        }
        Some(number as f64)
    }

    /// Runs `intrinsic` on `args`, paying for it from the allowance of work.
    #[inline(never)]
    pub(super) fn intrinsic(&mut self, intrinsic: Intrinsic, args: &[Value<'gc>]) -> Run<'gc, Value<'gc>> {
        let mc = self.mc;
        let units = mc.work_left() / PER_FUEL;
        let mut fuel = Fuel { run: units, rest: 0 };
        let mut fault = Fault::WrongType;
        let before = mc.made();
        let value = intrinsic.entry::<WasmBackend>()(mc, &mut fuel, &mut fault, args);
        crate::note_allocated(mc.made().saturating_sub(before));
        mc.spend_work((units - fuel.left()).saturating_mul(PER_FUEL))?;
        if mc.should_collect() {
            self.look_soon();
        }
        if value == Value::VALUES {
            return Err(self.failed(intrinsic, fault, args));
        }
        Ok(value)
    }

    /// Runs intrinsic `number` on the values of the `count` slots from `at` up, and puts the result into slot `at`.
    pub(super) fn intrinsic_at(&mut self, number: u16, at: usize, count: usize) -> Run<'gc, ()> {
        let intrinsic = Intrinsic::from_u16(number).ok_or(Stop::malformed())?;
        let slots = &self.slots[at..];
        let value = if count <= ON_STACK {
            let args = crate::Runtime::few(&slots[..count]);
            match self.direct(intrinsic, &args[..count]) {
                Some(value) => value,
                None => self.intrinsic(intrinsic, &args[..count])?,
            }
        } else {
            self.intrinsic_of_many(intrinsic, &slots[..count])?
        };
        slots[0].set(value.to_bits());
        Ok(())
    }

    /// Runs `intrinsic` on the values of `slots`, which are too many for the Rust stack.
    #[inline(never)]
    fn intrinsic_of_many(&mut self, intrinsic: Intrinsic, slots: &[Cell<u64>]) -> Run<'gc, Value<'gc>> {
        let mut args = ScratchVec::new(self.mc);
        args.reserve(slots.len())?;
        for slot in slots {
            args.push(Value::from_bits(slot.get()))?;
        }
        self.intrinsic(intrinsic, &args)
    }

    /// Returns the position of `value` in the vector `keys`, or the number of keys if it is not there.
    pub(super) fn find(&self, value: Value<'gc>, keys: Value<'gc>, deep: bool) -> Run<'gc, Value<'gc>> {
        let mc = self.mc;
        let keys = AnyVector::of(keys).ok_or(Stop::malformed())?;
        let count = keys.len(mc);
        mc.spend_work(count as u64)?;
        let mut found = count;
        for index in 0..count {
            let key = keys.get(mc, index).unwrap_or(Value::VOID);
            let same = if let Some(same) = Self::same(value, key) {
                same
            } else if deep {
                let (same, compared) = Equality(mc).equal(value, key, mc.work_left()).map_err(|fault| Stop::status(code(fault)))?;
                mc.spend_work(compared)?;
                same
            } else {
                Equality(mc).eqv_charged(value, key).map_err(|fault| Stop::status(code(fault)))?
            };
            if same {
                found = index;
                break;
            }
        }
        Ok(Value::fixnum(found as i64).unwrap_or(Value::VOID))
    }

    /// Runs machine operation `number` on the values from slot `at` up, as many as it takes.
    pub(super) fn machine(&mut self, number: u16, at: usize) -> Run<'gc, Value<'gc>> {
        let Some(&op) = MachineOp::ALL.get(number as usize) else { return Err(Stop::malformed()) };
        let value = Value::from_bits(self.slots[at].get());
        match op {
            MachineOp::Running => return self.running(),
            MachineOp::MakeCoroutine => return self.make_coroutine(value, Value::NULL),
            MachineOp::MakeTaggedCoroutine => return self.make_coroutine(value, Value::from_bits(self.slots[at + 1].get())),
            MachineOp::CopyResumption | MachineOp::OwnResumption => {
                let running = Value::from_bits(self.stacks.current);
                let made = if op == MachineOp::CopyResumption {
                    Stacks::copy_resumption(self.mc, running, value)
                } else {
                    Stacks::own_resumption(self.mc, running, value)
                };
                return match made.map_err(Stop::status)? {
                    Ok(resumption) => {
                        self.stacks.show_chain(self.mc, resumption);
                        Ok(resumption)
                    }
                    Err(fault) => Err(self.fault(fault)),
                };
            }
            MachineOp::CoroutineState => return self.coroutine_state(value),
            MachineOp::MarkValue => return self.mark_value(value, Value::from_bits(self.slots[at + 1].get())),
            MachineOp::Winders => return Ok(Value::from_bits(self.stacks.window.winders.get())),
            MachineOp::SetWinders => {
                return match self.stacks.set_winders(self.mc, value) {
                    Ok(_) => Ok(Value::VOID),
                    Err(ERR_TYPE) => Err(self.fault(Fault::WrongType)),
                    Err(status) => Err(Stop::status(status)),
                };
            }
            MachineOp::CaughtTrace => {
                let trace = std::mem::replace(&mut self.stacks.raise_trace, Value::FALSE.to_bits());
                return Ok(Value::from_bits(trace));
            }
            MachineOp::MakeWinder => {
                let after = Value::from_bits(self.slots[at + 1].get());
                return Ok(Value::object(self.mc, WasmWinder::new(self.mc, value, after, Value::NULL)?));
            }
            _ => {}
        }
        let Some(condition) = value.downcast::<Condition>(self.mc) else { return Err(self.fault(Fault::WrongType)) };
        let reports = Reports(self.mc, WasmCode);
        let made = match op {
            MachineOp::ErrorObjectWho => reports.who(condition),
            MachineOp::ErrorObjectIrritants => Ok(reports.irritants(condition)),
            MachineOp::ErrorObjectTraceback => reports.traceback(condition.trace(self.mc)),
            _ => return Err(Stop::malformed()),
        };
        made.map_err(|fault| Stop::status(code(fault)))
    }

    /// Runs intrinsic `number` on the `count` open values from slot `at` up, after a check that it takes that many.
    pub(super) fn intrinsic_top(&mut self, number: u16, at: usize, count: usize) -> Run<'gc, ()> {
        let intrinsic = Intrinsic::from_u16(number).ok_or(Stop::malformed())?;
        if !intrinsic.def().takes(count) {
            let mut args = ScratchVec::new(self.mc);
            args.reserve(count)?;
            for slot in &self.slots[at..at + count] {
                args.push(Value::from_bits(slot.get()))?;
            }
            return Err(self.failed(intrinsic, Fault::Arity, &args));
        }
        self.mc.spend_work(count as u64)?;
        self.intrinsic_at(number, at, count)
    }
}
