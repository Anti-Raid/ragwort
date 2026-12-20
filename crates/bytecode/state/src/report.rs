//! Describes runtime errors: identifies the operation that raised a fault and the values it was given.
//!
//! What does not depend on bytecode is in [`ragwort_common_core::report`]. This module adds the VM's [`VmCode`] and the
//! reports that read its frames.

use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::{Frame, Gc, Mutation, Slots, Value};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::vector::{AnyVector, Vectors};

use crate::frame::{Link, Linkage};
use ragwort_common_core::ExpectedArity;
pub use crate::failure::{Failure, Operation};
pub use crate::positions::{Line, Scope, Table};
pub use ragwort_common_core::report::{CodeInfo, Context, Entry, GAP, Name, Origin, Raised, Report, Reports, TRACE, Trace};
use crate::objects::{Bytecode, BytecodeFields, HINT_KEY, HINT_SLOTS, HintsFields, Sites, SitesFields, Closure, ClosureFields, FramesFields, Prompt, PromptFields, Task, TaskFields};
use ragwort_common_core::objects::ModuleFields;
use ragwort_bytecode_core::Procedures;
use crate::segments::Chains;
use ragwort_common_core::equal::STEP_WORK;
use crate::{Fault, Op};
use crate::BytecodeOps;
use ragwort_common_intrinsics::Intrinsic;
use crate::coroutine::Coroutine;

/// The VM's code: bytecode closures, and the line tables of their bytecode.
#[derive(Clone, Copy, Debug, Default)]
pub struct VmCode;

impl<'gc> CodeInfo<'gc> for VmCode {
    fn procedure_name(self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Symbol<'gc>> {
        Symbol::of(procedure.downcast::<Closure>(mc)?.code(mc)?.name(mc))
    }

    fn procedure_arity(self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<ExpectedArity> {
        let code = procedure.downcast::<Closure>(mc)?.code(mc)?;
        Linkage(mc).expected_of_code(code).ok()
    }

    fn is_procedure(self, mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
        Procedures(mc).is_procedure(value)
    }

    fn object_name(self, mc: &Mutation<'gc>, value: Value<'gc>) -> Option<&'static str> {
        if value.downcast::<Closure>(mc).is_some() {
            Some("procedure")
        } else if value.downcast::<crate::objects::Continuation>(mc).is_some() {
            Some("continuation")
        } else if value.downcast::<Task>(mc).is_some() {
            Some("coroutine")
        } else {
            None
        }
    }

    fn locate(self, mc: &Mutation<'gc>, code: Value<'gc>, at: usize, entries: &mut Vec<Entry<'gc>>) {
        if let Some(code) = code.downcast::<Bytecode>(mc) {
            VmReports(mc).located(code, at, entries);
        }
    }

    fn intrinsic_name(self, number: u16) -> Option<&'static str> {
        Some(Intrinsic::from_u16(number)?.name())
    }

    fn intrinsic_arity(self, number: u16) -> Option<ExpectedArity> {
        Some(Intrinsic::from_u16(number)?.def().expected_arity())
    }
}

/// Builds the parts of error reports that read the VM's frames and bytecode: `VmReports(mc).origin(..)`.
#[derive(Clone, Copy)]
pub struct VmReports<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'m, 'gc> VmReports<'m, 'gc> {
    /// Returns the operation of `intrinsic`.
    fn operation(intrinsic: Intrinsic) -> Operation {
        Operation::Intrinsic(intrinsic.to_u16())
    }

    /// Returns the reports that do not depend on the VM, for its code.
    pub fn shared(self) -> Reports<'m, 'gc, VmCode> {
        Reports(self.0, VmCode)
    }

    /// Identifies the origin of `fault` from the instruction that raised it: the instruction before `pc` in `code`, executing in `frame`.
    ///
    /// Returns an origin with no name and no irritants when the instruction does not explain the fault.
    pub fn origin(self, frame: Frame<'_, 'gc>, code: Gc<'gc, Bytecode>, pc: usize, received: Value<'gc>, fault: Fault) -> Result<Origin<'gc>, Fault> {
        let mc = self.0;
        let unknown = Origin { operation: None, irritants: Value::NULL };
        let Some(&op) = pc.checked_sub(1).and_then(|at| code.ops(mc)?.get(at)) else { return Ok(unknown) };
        let (operation, irritants) = match op {
            Op::Intrinsic1 { a: operand, intrinsic, .. } | Op::BranchIntrinsic1 { a: operand, intrinsic, .. } => (Some(Operation::Intrinsic(intrinsic)), self.shared().list([frame.get(operand)].into_iter())?),
            Op::Intrinsic2 { a: left, b: right, intrinsic, .. } | Op::BranchIntrinsic2 { a: left, b: right, intrinsic, .. } => (Some(Operation::Intrinsic(intrinsic)), self.shared().list([frame.get(left), frame.get(right)].into_iter())?),
            Op::Intrinsic3 { a: first, b: second, c: third, intrinsic, .. } => (Some(Operation::Intrinsic(intrinsic)), self.shared().list([frame.get(first), frame.get(second), frame.get(third)].into_iter())?),
            Op::Intrinsic { base, args, intrinsic } | Op::TailIntrinsic { base, args, intrinsic } | Op::ApplyIntrinsic { base, args, intrinsic } => {
                (Some(Operation::Intrinsic(intrinsic)), self.shared().list((0..args).map(|i| frame.get(base.wrapping_add(i))))?)
            }
            Op::TableRefHinted { table, hint, .. } => (Some(Operation::Intrinsic(Intrinsic::TableRef.to_u16())), self.shared().list([frame.get(table), self.hint_key(code, hint), Value::FALSE].into_iter())?),
            Op::TableRefOrHinted { table, default, hint, .. } => (Some(Operation::Intrinsic(Intrinsic::TableRef.to_u16())), self.shared().list([frame.get(table), self.hint_key(code, hint), frame.get(default)].into_iter())?),
            Op::TableHasHinted { table, hint, .. } => (Some(Operation::Intrinsic(Intrinsic::TableHas.to_u16())), self.shared().list([frame.get(table), self.hint_key(code, hint)].into_iter())?),
            Op::TableSetHinted { table, value, hint, .. } => (Some(Operation::Intrinsic(Intrinsic::TableSet.to_u16())), self.shared().list([frame.get(table), self.hint_key(code, hint), frame.get(value)].into_iter())?),
            // A hinted dot instruction keeps the owner token in its hints, so it is not among the irritants.
            Op::DotRefHinted { object, hint, .. } => (Some(Operation::Intrinsic(Intrinsic::DotRef.to_u16())), self.shared().list([frame.get(object), self.hint_key(code, hint)].into_iter())?),
            Op::StructMetaRefHinted { object, hint, .. } => (Some(Operation::Intrinsic(Intrinsic::StructMetaRef.to_u16())), self.shared().list([frame.get(object), self.hint_key(code, hint)].into_iter())?),
            Op::DotSetHinted { object, value, hint, .. } => {
                (Some(Operation::Intrinsic(Intrinsic::DotSet.to_u16())), self.shared().list([frame.get(object), self.hint_key(code, hint), frame.get(value)].into_iter())?)
            }
            Op::Car { a: operand, .. } | Op::Cdr { a: operand, .. } => (Intrinsic::of_own_op(op).map(VmReports::operation), self.shared().list([frame.get(operand)].into_iter())?),
            Op::Add { a: left, b: right, .. } | Op::Sub { a: left, b: right, .. } | Op::Mul { a: left, b: right, .. } | Op::VectorRef { a: left, b: right, .. } | Op::BranchCmp { a: left, b: right, .. } => {
                (Intrinsic::of_own_op(op).map(VmReports::operation), self.shared().list([frame.get(left), frame.get(right)].into_iter())?)
            }
            // The counter is added to first. If it is not a number, the addition failed. Otherwise the comparison did.
            Op::LoopNext { a: counter, step, compare, .. } | Op::LoopNextImm { a: counter, step, compare, .. } => {
                let value = frame.get(counter);
                let limit = match op {
                    Op::LoopNext { b: limit, .. } => frame.get(limit),
                    Op::LoopNextImm { limit, .. } => Value::fixnum(i64::from(limit)).unwrap_or(Value::VOID),
                    _ => Value::VOID,
                };
                if ragwort_common_types::num::Nums::new(mc).number(value).is_some() {
                    (Some(Operation::Intrinsic(Intrinsic::of_compare(compare).to_u16())), self.shared().list([value, limit].into_iter())?)
                } else {
                    (Some(Operation::Intrinsic(Intrinsic::Add.to_u16())), self.shared().list([value, Value::fixnum(i64::from(step)).unwrap_or(Value::VOID)].into_iter())?)
                }
            }
            Op::BranchCmpImm { a: operand, imm, compare, .. } => {
                (Some(Operation::Intrinsic(Intrinsic::of_compare(compare).to_u16())), self.shared().list([frame.get(operand), Value::fixnum(i64::from(imm)).unwrap_or(Value::VOID)].into_iter())?)
            }
            Op::AddImm { a: operand, imm, .. } => (Some(Operation::Intrinsic(Intrinsic::Add.to_u16())), self.shared().list([frame.get(operand), Value::fixnum(i64::from(imm)).unwrap_or(Value::VOID)].into_iter())?),
            Op::StructField { a: instance, .. } | Op::StructRef { a: instance, .. } => (None, self.shared().list([frame.get(instance)].into_iter())?),
            // `received` is the number of values the accumulator held. A load takes exactly one value, so the irritant is that number.
            Op::LoadAcc { .. } if fault == Fault::ValueCount => (None, self.shared().list([received].into_iter())?),
            Op::LoadSlotChecked { slot, .. } | Op::StoreSlotChecked { slot, .. } if fault == Fault::Unbound => {
                let names = code.module(mc).and_then(|module| AnyVector::of(module.names(mc)));
                let Some(name) = names.and_then(|names| names.get(mc, slot as usize)) else { return Ok(unknown) };
                (None, self.shared().list([name].into_iter())?)
            }
            // The VM puts the name of the host call before the arguments. See `Operation::Host`.
            Op::CallHost { base, args, host } | Op::TailCallHost { base, args, host } | Op::ApplyHost { base, args, host } | Op::TailApplyHost { base, args, host } => {
                (Some(Operation::Host(host)), self.shared().list((0..args).map(|i| frame.get(base.wrapping_add(i))))?)
            }
            Op::Machine1 { a, op: machine, .. } => (Some(Operation::Machine(machine)), self.shared().list([frame.get(a)].into_iter())?),
            Op::Machine2 { a, b, op: machine, .. } => (Some(Operation::Machine(machine)), self.shared().list([frame.get(a), frame.get(b)].into_iter())?),
            Op::CallMachine { base, args, op: machine } | Op::TailCallMachine { base, args, op: machine } | Op::ApplyMachine { base, args, op: machine } => {
                (Some(Operation::Machine(machine)), self.shared().list((0..args).map(|i| frame.get(base.wrapping_add(i))))?)
            }
            _ => return Ok(unknown),
        };
        // An apply passes the elements of its last operand, so they are the irritants, and their number is the number of arguments.
        let irritants = if matches!(op, Op::ApplyIntrinsic { .. } | Op::ApplyMachine { .. } | Op::ApplyHost { .. } | Op::TailApplyHost { .. }) {
            let mut values: Vec<Value<'gc>> = Pairs::new(mc).elements(irritants).collect();
            let spread = values.pop().unwrap_or(Value::NULL);
            values.extend(Pairs::new(mc).elements(spread));
            self.shared().list(values.into_iter())?
        } else {
            irritants
        };
        // Attribute `FOR_FIRST` operations to their first argument when it has a display name.
        if let Some(Operation::Intrinsic(number)) = operation
            && Intrinsic::from_u16(number).is_some_and(|intrinsic| intrinsic.def().runs_for_first())
        {
            if Pair::of(irritants).is_some_and(|cell| self.shared().runs_for(cell.head(mc))) {
                return Ok(Origin { operation: Some(Operation::First), irritants });
            }
            return Ok(Origin { operation, irritants });
        }
        // Strip the synthetic module-owner token (3rd operand) from unhinted `dot-ref`/`dot-set!` calls.
        let hinted = matches!(op, Op::DotRefHinted { .. } | Op::DotSetHinted { .. });
        if !hinted
            && let Some(Operation::Intrinsic(number)) = operation
            && matches!(Intrinsic::from_u16(number), Some(Intrinsic::DotRef | Intrinsic::DotSet))
        {
            let mut written = Vec::new();
            for (position, value) in Pairs::new(mc).elements(irritants).enumerate() {
                if position != 2 {
                    written.push(value);
                }
            }
            return Ok(Origin { operation, irritants: self.shared().list(written.into_iter())? });
        }
        Ok(Origin { operation, irritants })
    }

    /// Appends the calls held by the continuation records of `chain` to `entries`, innermost first. Returns `false` once `entries` is full.
    fn calls(self, chain: Value<'gc>, entries: &mut Entries<'gc>) -> bool {
        let mc = self.0;
        for record in Chains(mc).records(chain) {
            let Some(segment) = record.segment(mc) else { return true };
            let Some(link) = Link::of(record.link(mc)) else { continue };
            // The link of the frame above the record's frames. A tail call replaced that frame's callers if it is set.
            if link.tail && !entries.gap() {
                return false;
            }
            // Each link gives the distance down to the frame it returns into and the instruction that frame resumes at. A frame that cannot be read ends the record's part of the trace.
            for caller in Linkage(mc).callers(segment.slots(mc), record.start(mc) as usize, record.end(mc) as usize, link) {
                let Ok(caller) = caller else { break };
                let Some(code) = segment.slots(mc).get(caller.at).downcast::<Closure>(mc).and_then(|closure| closure.code(mc)) else { break };
                if !entries.push(mc, code, caller.pc) || (caller.link.tail && !entries.gap()) {
                    return false;
                }
            }
        }
        true
    }

    /// Appends calls from `task`'s parked frames to `entries` (innermost first). Returns `false` if full.
    fn parked(self, task: Gc<'gc, Task>, entries: &mut Entries<'gc>) -> bool {
        let mc = self.0;
        let (true, Some(segment)) = (Coroutine(task).is_parked(mc), task.segment(mc)) else { return true };
        let slots = segment.slots(mc);
        let (fp, pc) = (task.park_fp(mc) as usize, task.park_pc(mc) as usize);
        let Some(top) = self.code(slots, fp) else { return true };
        if !entries.push(mc, top, pc) {
            return false;
        }
        let Ok(link) = Linkage(mc).link_at(slots, fp) else { return true };
        if link.tail && !entries.gap() {
            return false;
        }
        for caller in Linkage(mc).callers(slots, task.base(mc) as usize, fp, link) {
            let Ok(caller) = caller else { break };
            let Some(code) = self.code(slots, caller.at) else { break };
            if !entries.push(mc, code, caller.pc) || (caller.link.tail && !entries.gap()) {
                return false;
            }
        }
        true
    }

    /// Returns the code of the closure at `at` in `slots`, if there is one.
    fn code(self, slots: Slots<'gc>, at: usize) -> Option<Gc<'gc, Bytecode>> {
        let mc = self.0;
        if at < slots.len() {
            slots.get(at).downcast::<Closure>(mc).and_then(|closure| closure.code(mc))
        } else {
            None
        }
    }

    /// Captures the active call trace for `task` (innermost first) across its continuation, prompts,
    /// and resumer chain.
    ///
    /// `first` supplies the faulting procedure and next `pc` (whose frame was discarded before raising).
    /// Returns an immutable vector of alternating `(bytecode, pc)` entries, using `(#t, #t)` for
    /// tail-call gaps and a trailing `#f` if truncated at [`TRACE`].
    pub fn capture(self, task: Gc<'gc, Task>, first: Option<(Gc<'gc, Bytecode>, usize)>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let mut entries = Entries { values: [Value::FALSE; 2 * TRACE + 1], len: 0 };
        if let Some((code, pc)) = first {
            entries.push(mc, code, pc);
        }
        let mut complete = true;
        let mut running = Some(task);
        let mut tasks = 0;
        while let Some(task) = running.filter(|_| complete && tasks < TRACE) {
            // A task that is waiting for the coroutine it resumed may be parked. Its frames are then on its segment, above every record on its chain.
            complete = self.parked(task, &mut entries) && self.calls(task.chain(mc), &mut entries);
            let mut prompts = task.prompts(mc);
            while let Some(prompt) = prompts.downcast::<Prompt>(mc).filter(|_| complete) {
                // A prompt with no frames adds no entry, so the limit of the trace does not bound this walk.
                mc.spend_work(STEP_WORK)?;
                complete = self.calls(prompt.chain(mc), &mut entries);
                prompts = prompt.next(mc);
            }
            running = Coroutine::task_of(mc, task.resumer(mc));
            tasks += 1;
        }
        // The slot after the last entry already holds `#f`, which marks a truncated trace when it is included.
        let len = if complete {
            entries.len
        } else {
            entries.len + 1
        };
        Ok(Vectors::new(mc).immutable_from_slice(&entries.values[..len])?.value(mc))
    }

    /// Appends raw trace entries for the instruction before `pc` in `code`: any enclosing inlined
    /// procedures (innermost first), followed by `code` itself. Falls back to `code`'s definition
    /// location when line tables are absent.
    pub fn located(self, code: Gc<'gc, Bytecode>, pc: usize, entries: &mut Vec<Entry<'gc>>) {
        let mc = self.0;
        let (mut source, mut offset) = (code.source(mc), code.start(mc));
        let sites = code.sites(mc).downcast::<Sites>(mc);
        if let Some(sites) = sites
            && let Some(table) = sites.table(mc)
        {
            let items = sites.items(mc);
            let (start, len) = (code.lines_start(mc) as usize, code.lines_len(mc) as usize);
            let rows = table.lines.get(start..start + len).unwrap_or(&[]);
            let target = u32::try_from(pc.saturating_sub(1)).unwrap_or(u32::MAX);
            let row = rows.partition_point(|row| row.pc <= target).checked_sub(1).map(|at| rows[at]);
            if let Some(row) = row.filter(|row| row.source != u32::MAX) {
                (source, offset) = (Self::item(items, row.source), row.offset);
                let mut inlined = row.inlined;
                // An inlined call has a higher number than the call that encloses it, so the numbers decrease along the chain of enclosing calls. A scope that breaks this rule ends the walk.
                while let Some(scope) = (inlined as usize).checked_sub(1).and_then(|at| table.scopes.get(at)) {
                    entries.push(Entry { name: Self::item(items, scope.name), source, offset, inlined: true, gap: false });
                    if scope.source == u32::MAX || scope.inlined >= inlined {
                        (source, offset) = (code.source(mc), code.start(mc));
                        break;
                    }
                    (source, offset, inlined) = (Self::item(items, scope.source), scope.offset, scope.inlined);
                }
            }
        }
        entries.push(Entry { name: code.name(mc), source, offset, inlined: false, gap: false });
    }

    /// Returns item `index` of `items`, or `#f` past the end.
    fn item(items: Slots<'gc>, index: u32) -> Value<'gc> {
        if (index as usize) < items.len() {
            items.get(index as usize)
        } else {
            Value::FALSE
        }
    }

    /// Returns the key of hinted table instruction `hint` of `code`, or `#<void>` if the code has no such hint.
    fn hint_key(self, code: Gc<'gc, Bytecode>, hint: u16) -> Value<'gc> {
        let mc = self.0;
        let Some(hints) = code.hints(mc) else { return Value::VOID };
        let hints = HintsFields::items(hints, mc);
        let slot = HINT_SLOTS * usize::from(hint) + HINT_KEY;
        if slot < hints.len() {
            hints.get(slot)
        } else {
            Value::VOID
        }
    }
}

/// Stack-allocated buffer of alternating `(bytecode, pc)` trace entries, avoiding heap allocation until finalized.
struct Entries<'gc> {
    values: [Value<'gc>; 2 * TRACE + 1],
    len: usize,
}

impl<'gc> Entries<'gc> {
    /// Appends a call into `code` that returns to instruction `pc`. Returns `false` if the trace is full.
    fn push(&mut self, mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>, pc: usize) -> bool {
        if self.len >= 2 * TRACE {
            return false;
        }
        self.values[self.len] = Value::object(mc, code);
        self.values[self.len + 1] = Value::fixnum(pc as i64).unwrap_or(Value::VOID);
        self.len += 2;
        true
    }

    /// Appends a gap: the frames that tail calls replaced. A gap right after another adds nothing. Returns `false` if the trace is full.
    fn gap(&mut self) -> bool {
        if self.len >= 2 && self.values[self.len - 2] == Value::TRUE {
            return true;
        }
        if self.len >= 2 * TRACE {
            return false;
        }
        self.values[self.len] = Value::TRUE;
        self.values[self.len + 1] = Value::TRUE;
        self.len += 2;
        true
    }
}
