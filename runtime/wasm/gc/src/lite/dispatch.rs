//! The loop over the operations.

use super::*;

impl<'gc> Machine<'_, 'gc> {
    /// Reads the value of variable `slot` of the module of `code`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(super) fn load(&self, code: Gc<'gc, LiteCode>, slot: u16) -> Value<'gc> {
        // SAFETY: only operations of `code` pass a slot.
        unsafe { self.words.variable(code, slot as usize) }
    }

    /// Returns constant `index` of `code`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(super) fn constant(&self, code: Gc<'gc, LiteCode>, index: u16) -> Value<'gc> {
        // SAFETY: only operations of `code` pass an index.
        unsafe { self.words.constant(code, index as usize) }
    }

    /// Returns captured variable `index` of the function of `frame`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(super) fn upvalue(&self, frame: &Frame<'gc>, index: u16) -> Value<'gc> {
        // SAFETY: the function runs, so it has a closure, and the emitter counts the variables that its operations name.
        unsafe { self.words.captured(self.closure(frame.base), index as usize) }
    }

    /// Reads the value of variable `slot` of the module of `code`, or raises if it has none.
    fn checked(&self, code: Gc<'gc, LiteCode>, slot: u16) -> Run<'gc, Value<'gc>> {
        let value = self.load(code, slot);
        if value == Value::UNDEFINED {
            return Err(self.fault(Fault::Unbound));
        }
        Ok(value)
    }

    /// Writes `value` to variable `slot` of the module of `code`.
    fn store(&self, code: Gc<'gc, LiteCode>, slot: u16, value: Value<'gc>) -> Run<'gc, ()> {
        let module = code.module(self.mc).ok_or(Stop::malformed())?;
        ragwort_common_core::objects::ModuleFields::items(module, self.mc).set(self.mc, slot as usize, value);
        Ok(())
    }

    /// Returns whether `value` is of the kind with number `kind`. This is not inlined, so that the loop stays small.
    #[inline(never)]
    fn is_kind(value: Value<'gc>, kind: u8) -> bool {
        Kind::of_in(value, &KINDS).number() == kind
    }

    /// Runs operations from `pc` of `first` on, until one stops. `stopped` then says where.
    ///
    /// No helper takes a reference to `frame`, `pc` or `stopped` unless it is always inlined, so that the compiler can keep them in
    /// registers.
    pub(super) fn operations(&mut self, first: Frame<'gc>, mut pc: usize, stopped: &mut Stopped) -> Run<'gc, Infallible> {
        let mc = self.mc;
        // A parameter of this size is in memory, so the loop has a copy.
        let mut frame = first;
        loop {
            // An operation of `is_quick` arrives below only if its operands are not the usual ones. The test is here because entering the
            // small loop costs about as much as two operations.
            if frame.op(pc).is_some_and(Self::is_quick) {
                pc = self.quick_operations(&mut frame, pc);
            }
            let Some(op) = frame.op(pc) else { return Err(Stop::malformed()) };
            pc += 1;
            *stopped = Stopped { base: frame.base, shift: frame.window - frame.base, pc };
            match op {
                // `quick_operations` passes none of these on.
                Op::Move { .. }
                | Op::Constant { .. }
                | Op::Small { .. }
                | Op::Upvalue { .. }
                | Op::SelfClosure { .. }
                | Op::Load { .. }
                | Op::Jump { .. }
                | Op::JumpIfFalse { .. }
                | Op::JumpIfTrue { .. }
                | Op::TestNull { .. }
                | Op::TestPair { .. }
                | Op::TestFixnum { .. }
                | Op::TestEq { .. }
                | Op::TestEqSmall { .. }
                | Op::IsNull { .. }
                | Op::IsPair { .. }
                | Op::IsFixnum { .. }
                | Op::Not { .. }
                | Op::Eq { .. } => return Err(Stop::malformed()),
                Op::Shift { first } => {
                    stopped.shift = first as usize;
                    frame = self.shifted(frame, stopped.shift);
                }
                Op::LoadFar { to, from } => frame.set(to, Value::from_bits(self.slots[frame.base + from as usize].get())),
                Op::StoreFar { from, to } => self.slots[frame.base + to as usize].set(frame.get(from).to_bits()),
                Op::LoadChecked { to, slot } => frame.set(to, self.checked(frame.code, slot)?),
                Op::Store { from, slot } => self.store(frame.code, slot, frame.get(from))?,
                Op::StoreChecked { from, slot } => {
                    self.checked(frame.code, slot)?;
                    self.store(frame.code, slot, frame.get(from))?;
                }
                Op::Import { to, index } => {
                    let value = self.import(frame.code, index as usize)?;
                    frame.set(to, value);
                }

                Op::Loop { offset } => {
                    self.tick_in(frame.code)?;
                    pc = pc.wrapping_add_signed(offset.get() as isize);
                }
                Op::TestKind { from, kind } => pc = frame.after_test(pc, Self::is_kind(frame.get(from), kind)),
                Op::TestNumEq { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::NumEq, frame.get(left), frame.get(right))?),
                Op::TestLess { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::Lt, frame.get(left), frame.get(right))?),
                Op::TestLessEq { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::Le, frame.get(left), frame.get(right))?),
                Op::TestGreater { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::Gt, frame.get(left), frame.get(right))?),
                Op::TestGreaterEq { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::Ge, frame.get(left), frame.get(right))?),
                Op::TestNumEqSmall { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::NumEq, frame.get(left), small(right))?),
                Op::TestLessSmall { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::Lt, frame.get(left), small(right))?),
                Op::TestLessEqSmall { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::Le, frame.get(left), small(right))?),
                Op::TestGreaterSmall { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::Gt, frame.get(left), small(right))?),
                Op::TestGreaterEqSmall { left, right } => pc = frame.after_test(pc, self.compare(Intrinsic::Ge, frame.get(left), small(right))?),
                Op::Switch { index, count } => {
                    let index = frame.get(index).as_fixnum().and_then(|index| usize::try_from(index).ok()).unwrap_or(usize::MAX);
                    pc += index.min(count as usize);
                }
                Op::FindEqv { at, keys } => frame.set(at, self.find(frame.get(at), frame.code.items(mc).get(keys as usize), false)?),
                Op::FindEqual { at, keys } => frame.set(at, self.find(frame.get(at), frame.code.items(mc).get(keys as usize), true)?),
                Op::KindIndex { to, from } => {
                    let kind = Kind::of_in(frame.get(from), &KINDS);
                    frame.set(to, small(kind.number().into()));
                }

                Op::Closure { to, index } => {
                    let code = frame.code.items(mc).get(index as usize).downcast::<LiteCode>(mc).ok_or(Stop::malformed())?;
                    frame.set(to, LiteCompiler::closure(mc, code)?);
                }
                Op::Fill { closure, count } => {
                    self.fill(frame, pc, closure, count as usize)?;
                    pc += count as usize;
                }
                Op::CaptureLocal { .. } | Op::CaptureUpvalue { .. } | Op::CaptureSelf | Op::Number { .. } | Op::Site { .. } => {
                    return Err(Stop::malformed());
                }

                Op::Call { base, count, want } => {
                    self.tick_in(frame.code)?;
                    (frame, pc) = self.call(frame.base, pc, frame.slot(base), count as usize, want == 1)?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::TailCall { base, count } => {
                    self.tick_in(frame.code)?;
                    (frame, pc) = self.tail_call(frame.base, frame.slot(base), count as usize)?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::CallTop { base, want } => {
                    self.tick_in(frame.code)?;
                    let at = frame.slot(base);
                    (frame, pc) = self.call(frame.base, pc, at, self.open_end - at - HEAD, want == 1)?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::TailCallTop { base } => {
                    self.tick_in(frame.code)?;
                    let at = frame.slot(base);
                    (frame, pc) = self.tail_call(frame.base, at, self.open_end - at - HEAD)?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::SetMark { base, tail } => self.mark(frame.base, pc, frame.slot(base), tail != 0)?,
                Op::Capture { base, escape, want } => {
                    self.tick_in(frame.code)?;
                    (frame, pc) = self.capture(frame.base, pc, frame.slot(base), escape != 0, want)?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::Return { from } => {
                    (frame, pc) = self.returned(frame.base, frame.slot(from), 1)?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::ReturnValues { base, count } => {
                    (frame, pc) = self.returned(frame.base, frame.slot(base), count as usize)?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::ReturnTop { base } => {
                    let from = frame.slot(base);
                    (frame, pc) = self.returned(frame.base, from, self.open_end - from)?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::Spread { at } => {
                    self.spread(frame.slot(at))?;
                    // The segment may be a new one.
                    frame = self.frame(frame.base).map_err(Stop::status)?;
                    stopped.shift = 0;
                }
                Op::Open { end } => self.open_end = frame.base + end as usize,
                Op::List { base } => {
                    let open = &self.slots[frame.slot(base)..self.open_end];
                    mc.spend_work(open.len() as u64)?;
                    let list = Pairs::new(mc).list_with_tail(open.iter().map(|slot| Value::from_bits(slot.get())), Value::NULL)?;
                    self.open_end = 0;
                    frame.set(base, list);
                }
                Op::Expect { base } => {
                    let count = self.open_end - frame.slot(base);
                    self.open_end = 0;
                    if count != 1 {
                        return Err(self.fault(Fault::ValueCount));
                    }
                }

                Op::Resume { base, want, .. }
                | Op::ResumeTop { base, want }
                | Op::Yield { base, want, .. }
                | Op::YieldTop { base, want }
                | Op::ResumeError { base, want }
                | Op::YieldTo { base, want }
                | Op::Close { base, want } => {
                    self.tick_in(frame.code)?;
                    (frame, pc) = self.switch(op, want == 1, frame.base, pc, frame.slot(base))?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::DebugInfo { base, .. } | Op::DebugTraceback { base, .. } => {
                    self.tick_in(frame.code)?;
                    (frame, pc) = self.inspect(op, frame, pc, frame.slot(base))?;
                    stopped.base = frame.base;
                    stopped.shift = 0;
                }
                Op::Finally { co, finalizer } => {
                    if let Some(fault) = self.stacks.attach_finalizer(mc, frame.get(co), frame.get(finalizer)).map_err(Stop::status)? {
                        return Err(self.fault(fault));
                    }
                }
                Op::HostCall { base, count, .. } => {
                    self.tick_in(frame.code)?;
                    let Some(Op::Number { number }) = frame.op(pc) else { return Err(Stop::malformed()) };
                    return Err(self.call_host(number, frame.base, pc + 1, frame.slot(base), count as usize));
                }
                Op::HostCallTop { base, .. } => {
                    self.tick_in(frame.code)?;
                    let Some(Op::Number { number }) = frame.op(pc) else { return Err(Stop::malformed()) };
                    let at = frame.slot(base);
                    let count = self.open_end - at - HEAD;
                    self.check_host_arity(number, at + HEAD, count)?;
                    return Err(self.call_host(number, frame.base, pc + 1, at, count));
                }

                Op::Raise { from } => return Err(Stop::Raise(frame.get(from))),
                Op::RaiseAgain { from } => {
                    self.stacks.raise_trace = frame.get(from + 1).to_bits();
                    return Err(Stop::RaiseAgain(frame.get(from)));
                },
                Op::Fault { kind } => return Err(self.fault(Fault::of_kind(kind as usize).unwrap_or(Fault::Malformed))),

                Op::Intrinsic0 { base, number } => self.intrinsic_at(number, frame.slot(base), 0)?,
                Op::Intrinsic1 { base, number } => self.intrinsic_at(number, frame.slot(base), 1)?,
                Op::Intrinsic2 { base, number } => self.intrinsic_at(number, frame.slot(base), 2)?,
                Op::Intrinsic3 { base, number } => self.intrinsic_at(number, frame.slot(base), 3)?,
                Op::IntrinsicMany { base, count } => {
                    let Some(Op::Number { number }) = frame.op(pc) else { return Err(Stop::malformed()) };
                    self.intrinsic_at(number, frame.slot(base), count as usize)?;
                    pc += 1;
                }
                Op::IntrinsicTop { base, number } => {
                    let at = frame.slot(base);
                    self.intrinsic_top(number, at, self.open_end - at)?;
                    self.open_end = 0;
                }
                Op::Machine { at, number } => frame.set(at, self.machine(number, frame.slot(at))?),

                Op::Cons { to, head, tail } => frame.set(to, Pairs::new(mc).cons(frame.get(head), frame.get(tail))?.value(mc)),
                Op::Car { from, .. } => return Err(self.failed(Intrinsic::Car, Fault::WrongType, &[frame.get(from)])),
                Op::Cdr { from, .. } => return Err(self.failed(Intrinsic::Cdr, Fault::WrongType, &[frame.get(from)])),
                Op::IsKind { to, from, kind } => frame.set(to, Value::boolean(Self::is_kind(frame.get(from), kind))),
                Op::Add { to, left, right } => frame.set(to, self.arithmetic(Intrinsic::Add, frame.get(left), frame.get(right))?),
                // The jump and the test are operations of their own here.
                Op::Step { at, by }
                | Op::StepNumEq { at, by, .. }
                | Op::StepLess { at, by, .. }
                | Op::StepLessEq { at, by, .. }
                | Op::StepGreater { at, by, .. }
                | Op::StepGreaterEq { at, by, .. }
                | Op::StepNumEqSmall { at, by, .. }
                | Op::StepLessSmall { at, by, .. }
                | Op::StepLessEqSmall { at, by, .. }
                | Op::StepGreaterSmall { at, by, .. }
                | Op::StepGreaterEqSmall { at, by, .. } => {
                    let intrinsic = if by < 0 {
                        Intrinsic::Sub
                    } else {
                        Intrinsic::Add
                    };
                    frame.set(at, self.arithmetic(intrinsic, frame.get(at), small(i16::from(by).abs()))?);
                }
                Op::AddSmall { to, left, right } => frame.set(to, self.arithmetic(Intrinsic::Add, frame.get(left), small(right.into()))?),
                Op::Sub { to, left, right } => frame.set(to, self.arithmetic(Intrinsic::Sub, frame.get(left), frame.get(right))?),
                Op::SubSmall { to, left, right } => frame.set(to, self.arithmetic(Intrinsic::Sub, frame.get(left), small(right.into()))?),
                Op::Mul { to, left, right } => {
                    let (left, right) = (frame.get(left), frame.get(right));
                    let product = match left.fixnum_mul(right) {
                        Some(product) => product,
                        None => self.arithmetic(Intrinsic::Mul, left, right)?,
                    };
                    frame.set(to, product);
                }
                Op::BitAnd { to, left, right } => {
                    let (left, right) = (frame.get(left), frame.get(right));
                    let both = match (left.as_fixnum(), right.as_fixnum()) {
                        (Some(left), Some(right)) => Value::fixnum(left & right),
                        _ => None,
                    };
                    let both = match both {
                        Some(both) => both,
                        None => self.intrinsic(Intrinsic::BitwiseAnd, &[left, right])?,
                    };
                    frame.set(to, both);
                }
                Op::NumEq { to, left, right } => frame.set(to, Value::boolean(self.compare(Intrinsic::NumEq, frame.get(left), frame.get(right))?)),
                Op::Less { to, left, right } => frame.set(to, Value::boolean(self.compare(Intrinsic::Lt, frame.get(left), frame.get(right))?)),
                Op::LessEq { to, left, right } => frame.set(to, Value::boolean(self.compare(Intrinsic::Le, frame.get(left), frame.get(right))?)),
                Op::Greater { to, left, right } => frame.set(to, Value::boolean(self.compare(Intrinsic::Gt, frame.get(left), frame.get(right))?)),
                Op::GreaterEq { to, left, right } => frame.set(to, Value::boolean(self.compare(Intrinsic::Ge, frame.get(left), frame.get(right))?)),
                Op::VectorRef { to, vector, index } => {
                    let (vector, index) = (frame.get(vector), frame.get(index));
                    let place = index.as_fixnum().and_then(|index| usize::try_from(index).ok());
                    let item = match (AnyVector::of(vector), place) {
                        (Some(found), Some(place)) => found.get(mc, place),
                        _ => None,
                    };
                    let item = match item {
                        Some(item) => item,
                        None => self.intrinsic(Intrinsic::VectorRef, &[vector, index])?,
                    };
                    frame.set(to, item);
                }
                Op::VectorSet { vector, index, from } => {
                    let (vector, index, value) = (frame.get(vector), frame.get(index), frame.get(from));
                    let place = index.as_fixnum().and_then(|index| usize::try_from(index).ok());
                    let written = match (AnyVector::of(vector), place) {
                        (Some(found), Some(place)) => found.set(mc, place, value).is_ok(),
                        _ => false,
                    };
                    if !written {
                        self.intrinsic(Intrinsic::VectorSet, &[vector, index, value])?;
                    }
                }
                Op::VectorLength { to, from } => {
                    let vector = frame.get(from);
                    let length = match AnyVector::of(vector).and_then(|found| Value::fixnum(found.len(mc) as i64)) {
                        Some(length) => length,
                        None => self.intrinsic(Intrinsic::VectorLength, &[vector])?,
                    };
                    frame.set(to, length);
                }
                Op::TableMeta { to, from } => {
                    let table = frame.get(from);
                    let meta = match Table::of(table) {
                        Some(found) => found.meta(mc),
                        None => self.intrinsic(Intrinsic::TableMeta, &[table])?,
                    };
                    frame.set(to, meta);
                }
                Op::TableRef { to, table, default } => {
                    let (table, default) = (frame.get(table), frame.get(default));
                    let cell = frame.cell(pc)?;
                    let value = match self.remembered(frame.code, cell, table, default) {
                        Some(value) => value,
                        None => self.table_ref(frame.code, cell, Intrinsic::TableRef, &[table, self.key(frame.code, cell), default])?,
                    };
                    frame.set(to, value);
                    pc += 1;
                }
                Op::TableGet { to, table } => {
                    let table = frame.get(table);
                    let cell = frame.cell(pc)?;
                    let value = match self.remembered(frame.code, cell, table, Value::NIL) {
                        Some(value) => value,
                        None => self.table_ref(frame.code, cell, Intrinsic::TableRef, &[table, self.key(frame.code, cell)])?,
                    };
                    frame.set(to, value);
                    pc += 1;
                }
                Op::TableSet { table, from } => {
                    self.table_set(frame.code, frame.cell(pc)?, frame.get(table), frame.get(from))?;
                    pc += 1;
                }
                Op::KeyedGet { to, table, key } => {
                    let value = self.keyed_get(frame.get(table), frame.get(key))?;
                    frame.set(to, value);
                }
                Op::KeyedSet { table, key, from } => {
                    self.keyed_set(frame.get(table), frame.get(key), frame.get(from))?;
                }
                Op::VariantIndex { to, from, kind } => {
                    let (value, kind) = (frame.get(from), frame.get(kind));
                    let answer = match Shape::of_enum(mc, kind) {
                        Some(kind) => kind.variant_index(mc, value),
                        None => self.intrinsic(Intrinsic::VariantIndex, &[value, kind])?,
                    };
                    frame.set(to, answer);
                }
                Op::IsOfType { to, from, kind } => {
                    let (value, kind) = (frame.get(from), frame.get(kind));
                    let answer = match Shape::of_type(mc, kind) {
                        Some(kind) => Value::boolean(Table::of(value).is_some_and(|table| table.is_of(mc, kind))),
                        None => self.intrinsic(Intrinsic::IsTableOfType, &[value, kind])?,
                    };
                    frame.set(to, answer);
                }
                Op::Defined { to, from } => {
                    let value = frame.get(from);
                    if value == Value::UNDEFINED {
                        return Err(self.fault(Fault::Unbound));
                    }
                    frame.set(to, value);
                }
                Op::Unbox { to, from } => {
                    let value = frame.get(from);
                    let content = match value.downcast_tag(self.boxes) {
                        Some(found) => BoxFields::value(found, mc),
                        None => self.intrinsic(Intrinsic::Unbox, &[value])?,
                    };
                    frame.set(to, content);
                }
                Op::SetBox { target, from } => {
                    let (target, value) = (frame.get(target), frame.get(from));
                    match target.downcast_tag(self.boxes) {
                        Some(found) => BoxFields::set_value(found, mc, value),
                        None => {
                            self.intrinsic(Intrinsic::SetBox, &[target, value])?;
                        }
                    }
                }
            }
        }
    }

    /// Fills the upvalues of the closure in register `closure` from the `count` captures at `pc`.
    fn fill(&self, frame: Frame<'gc>, pc: usize, closure: u8, count: usize) -> Run<'gc, ()> {
        let mc = self.mc;
        let malformed = Stop::malformed();
        let (Some(items), Some(upvalues)) = (self.upvalues(frame.get(closure)), self.upvalues(self.closure(frame.base))) else { return Err(malformed) };
        for (index, &word) in frame.ops[pc..pc + count].iter().enumerate() {
            let value = match Op::unpack(word) {
                Some(Op::CaptureLocal { from }) => Value::from_bits(self.slots[frame.base + from as usize].get()),
                Some(Op::CaptureUpvalue { index }) => upvalues.get(index as usize),
                Some(Op::CaptureSelf) => self.closure(frame.base),
                _ => return Err(malformed),
            };
            items.set(mc, index, value);
        }
        Ok(())
    }

    /// Puts the items of the list in slot `at` there as open values.
    fn spread(&mut self, at: usize) -> Run<'gc, ()> {
        let pairs = Pairs::new(self.mc);
        let list = Value::from_bits(self.slots[at].get());
        let Some(count) = pairs.list_len(list).and_then(|count| usize::try_from(count).ok()) else {
            return Err(self.fault(Fault::ImproperList));
        };
        self.mc.spend_work(count as u64)?;
        self.reserve(at + 1, count)?;
        for (slot, item) in self.slots[at..at + count].iter().zip(pairs.elements(list)) {
            slot.set(item.to_bits());
        }
        self.open_end = at + count;
        Ok(())
    }
}
