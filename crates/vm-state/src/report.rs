//! Describes runtime errors: identifies the operation that raised a fault and the values it was given.

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Frame, Gc, Mutation, Slots, Value};
use ragwort_types::num::NumError;
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::string::{self, StrError, Strings};
use ragwort_types::symbol::Symbol;
use ragwort_types::syntax::SyntaxSource;
use ragwort_types::vector::{AnyVector, Vectors};

use crate::frame::{ExpectedArity, Link, Linkage};
pub use crate::failure::{Failure, Operation};
pub use crate::positions::{Line, Scope, Table};
use crate::objects::{Bytecode, BytecodeFields, HINT_KEY, HINT_SLOTS, HintsFields, Sites, SitesFields, Closure, ClosureFields, Condition, ConditionFields, FramesFields, KeywordProcedure, KeywordProcedureFields, ModuleFields, Prompt, PromptFields, Struct, StructFields, StructType, StructTypeFields, Task, TaskFields};
use crate::segments::Chains;
use ragwort_vm_core::equal::STEP_WORK;
use crate::intrinsics::Groups;
use crate::{Fault, CoreIntrinsic, Op};
use crate::coroutine::Coroutine;
use ragwort_vm_core::Argument;
use ragwort_vm_core::keyword::Keywords;

/// Builds and reads error reports, origins and tracebacks: `Reports(mc).decode(raised)`.
#[derive(Clone, Copy)]
pub struct Reports<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Reports<'_, 'gc> {
    /// Returns the expected positional arity of `procedure`, when it is a closure, keyword procedure, or struct type constructor.
    pub fn procedure_expected_arity(self, procedure: Value<'gc>) -> Option<ExpectedArity> {
        let mc = self.0;
        if let Some(closure) = procedure.downcast::<Closure>(mc) {
            return closure.code(mc).and_then(|code| Linkage(mc).expected_of_code(code).ok());
        }
        if let Some(keyword) = procedure.downcast::<KeywordProcedure>(mc) {
            if let Some(plain) = keyword.plain(mc).downcast::<Closure>(mc) {
                return plain.code(mc).and_then(|code| Linkage(mc).expected_of_code(code).ok());
            }
            // The core closure also takes one argument for each keyword, so the positional parameters are read from the signature.
            return Keywords(mc).signature(procedure).map(|(_, shape)| ExpectedArity::from(shape));
        }
        if let Some(kind) = procedure.downcast::<StructType>(mc) {
            return Some(ExpectedArity::Exactly(StructTypeFields::fields(kind, mc)));
        }
        None
    }

    /// Returns the name bound to `procedure`, or `None` for anonymous procedures and non-procedures.
    pub fn procedure_name(self, procedure: Value<'gc>) -> Option<Symbol<'gc>> {
        let mc = self.0;
        let procedure = match procedure.downcast::<KeywordProcedure>(mc) {
            Some(keyword) => keyword.core(mc),
            None => procedure,
        };
        Symbol::of(procedure.downcast::<Closure>(mc)?.code(mc)?.name(mc))
    }

    /// Returns whether `value` is a valid target for [`Traits::FOR_FIRST`](ragwort_vm_core::Traits::FOR_FIRST):
    /// a procedure, a symbol, or a `(symbol . ...)` pair (allowing hosts to attach dispatch metadata in the cdr).
    pub fn runs_for(self, value: Value<'gc>) -> bool {
        let mc = self.0;
        Symbol::of(value).is_some() || Pair::of(value).is_some_and(|entry| Symbol::of(entry.head(mc)).is_some()) || ragwort_vm_core::Procedures(mc).is_procedure(value)
    }

    /// Extracts the display symbol from a [`Reports::runs_for`] target: the symbol itself, the car of a pair, or the procedure's name.
    pub fn named(self, value: Value<'gc>) -> Option<Symbol<'gc>> {
        let mc = self.0;
        if let Some(symbol) = Symbol::of(value) {
            return Some(symbol);
        }
        if let Some(entry) = Pair::of(value) {
            return Symbol::of(entry.head(mc));
        }
        self.procedure_name(value)
    }

    /// Resolves the display name and user-visible irritants for a condition.
    ///
    /// For [`Operation::First`], the first irritant names the operation (via [`Reports::named`]) and is stripped from the returned list.
    pub fn subject(self, operation: Option<Operation>, irritants: Value<'gc>) -> (Option<Name<'gc>>, Value<'gc>) {
        let mc = self.0;
        match operation {
            Some(Operation::First) => {
                let Some(cell) = Pair::of(irritants) else { return (None, irritants) };
                (self.named(cell.head(mc)).map(Name::Symbol), cell.tail(mc))
            }
            Some(operation) => (operation.name().map(Name::Operation), irritants),
            None => (None, irritants),
        }
    }

    /// Returns the user-visible irritants of `condition` (see [`Reports::subject`]).
    pub fn irritants(self, condition: Gc<'gc, Condition>) -> Value<'gc> {
        let mc = self.0;
        let operation = condition.failure(mc).and_then(|failure| failure.operation);
        self.subject(operation, condition.irritants(mc)).1
    }

    fn list(self, values: impl DoubleEndedIterator<Item = Value<'gc>>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let pairs = Pairs::new(mc);
        let mut list = Value::NULL;
        for value in values.rev() {
            list = pairs.cons(value, list)?.value(mc);
        }
        Ok(list)
    }

    /// Identifies the origin of `fault` from the instruction that raised it: the instruction before `pc` in `code`, executing in `frame`.
    ///
    /// Returns an origin with no name and no irritants when the instruction does not explain the fault.
    pub fn origin(self, frame: Frame<'_, 'gc>, code: Gc<'gc, Bytecode>, pc: usize, received: Value<'gc>, fault: Fault, groups: Groups) -> Result<Origin<'gc>, Fault> {
        let mc = self.0;
        let unknown = Origin { operation: None, irritants: Value::NULL };
        let Some(&op) = pc.checked_sub(1).and_then(|at| code.ops(mc)?.get(at)) else { return Ok(unknown) };
        let (operation, irritants) = match op {
            Op::CallCore1 { a: operand, intrinsic, .. } | Op::BranchCore1 { a: operand, intrinsic, .. } => (Some(Operation::Core(intrinsic)), self.list([frame.get(operand)].into_iter())?),
            Op::CallCore2 { a: left, b: right, intrinsic, .. } | Op::BranchCore2 { a: left, b: right, intrinsic, .. } => (Some(Operation::Core(intrinsic)), self.list([frame.get(left), frame.get(right)].into_iter())?),
            Op::CallCore3 { a: first, b: second, c: third, intrinsic, .. } => (Some(Operation::Core(intrinsic)), self.list([frame.get(first), frame.get(second), frame.get(third)].into_iter())?),
            Op::CallCore { base, args, intrinsic } | Op::TailCallCore { base, args, intrinsic } | Op::ApplyCore { base, args, intrinsic } => {
                (Some(Operation::Core(intrinsic)), self.list((0..args).map(|i| frame.get(base.wrapping_add(i))))?)
            }
            Op::TableRefHinted { table, hint, .. } => (Some(Operation::Core(CoreIntrinsic::TableRef)), self.list([frame.get(table), self.hint_key(code, hint), Value::FALSE].into_iter())?),
            Op::TableRefOrHinted { table, default, hint, .. } => (Some(Operation::Core(CoreIntrinsic::TableRef)), self.list([frame.get(table), self.hint_key(code, hint), frame.get(default)].into_iter())?),
            Op::TableHasHinted { table, hint, .. } => (Some(Operation::Core(CoreIntrinsic::TableHas)), self.list([frame.get(table), self.hint_key(code, hint)].into_iter())?),
            Op::TableSetHinted { table, value, hint, .. } => (Some(Operation::Core(CoreIntrinsic::TableSet)), self.list([frame.get(table), self.hint_key(code, hint), frame.get(value)].into_iter())?),
            // A hinted dot instruction keeps the owner token in its hints, so it is not among the irritants.
            Op::DotRefHinted { object, hint, .. } => (Some(Operation::Core(CoreIntrinsic::DotRef)), self.list([frame.get(object), self.hint_key(code, hint)].into_iter())?),
            Op::StructMetaRefHinted { object, hint, .. } => (Some(Operation::Core(CoreIntrinsic::StructMetaRef)), self.list([frame.get(object), self.hint_key(code, hint)].into_iter())?),
            Op::DotSetHinted { object, value, hint, .. } => {
                (Some(Operation::Core(CoreIntrinsic::DotSet)), self.list([frame.get(object), self.hint_key(code, hint), frame.get(value)].into_iter())?)
            }
            Op::Car { a: operand, .. } | Op::Cdr { a: operand, .. } => (op.own_intrinsic().map(Operation::Core), self.list([frame.get(operand)].into_iter())?),
            Op::Add { a: left, b: right, .. } | Op::Sub { a: left, b: right, .. } | Op::Mul { a: left, b: right, .. } | Op::VectorRef { a: left, b: right, .. } | Op::BranchCmp { a: left, b: right, .. } => {
                (op.own_intrinsic().map(Operation::Core), self.list([frame.get(left), frame.get(right)].into_iter())?)
            }
            // The counter is added to first. If it is not a number, the addition failed. Otherwise the comparison did.
            Op::LoopNext { a: counter, step, compare, .. } | Op::LoopNextImm { a: counter, step, compare, .. } => {
                let value = frame.get(counter);
                let limit = match op {
                    Op::LoopNext { b: limit, .. } => frame.get(limit),
                    Op::LoopNextImm { limit, .. } => Value::fixnum(i64::from(limit)).unwrap_or(Value::VOID),
                    _ => Value::VOID,
                };
                if ragwort_types::num::Nums::new(mc).number(value).is_some() {
                    (Some(Operation::Core(compare.intrinsic())), self.list([value, limit].into_iter())?)
                } else {
                    (Some(Operation::Core(CoreIntrinsic::Add)), self.list([value, Value::fixnum(i64::from(step)).unwrap_or(Value::VOID)].into_iter())?)
                }
            }
            Op::BranchCmpImm { a: operand, imm, compare, .. } => {
                (Some(Operation::Core(compare.intrinsic())), self.list([frame.get(operand), Value::fixnum(i64::from(imm)).unwrap_or(Value::VOID)].into_iter())?)
            }
            Op::AddImm { a: operand, imm, .. } => (Some(Operation::Core(CoreIntrinsic::Add)), self.list([frame.get(operand), Value::fixnum(i64::from(imm)).unwrap_or(Value::VOID)].into_iter())?),
            Op::StructField { a: instance, .. } | Op::StructRef { a: instance, .. } => (None, self.list([frame.get(instance)].into_iter())?),
            // `received` is the number of values the accumulator held. A load takes exactly one value, so the irritant is that number.
            Op::LoadAcc { .. } if fault == Fault::ValueCount => (None, self.list([received].into_iter())?),
            Op::LoadSlotChecked { slot, .. } | Op::StoreSlotChecked { slot, .. } if fault == Fault::Unbound => {
                let names = code.module(mc).and_then(|module| AnyVector::of(module.names(mc)));
                let Some(name) = names.and_then(|names| names.get(mc, slot as usize)) else { return Ok(unknown) };
                (None, self.list([name].into_iter())?)
            }
            Op::Intrinsic { base, args, index } | Op::TailIntrinsic { base, args, index } | Op::CallIntrinsic { base, args, index } | Op::TailCallIntrinsic { base, args, index } | Op::ApplyIntrinsic { base, args, index } => {
                let Some(intrinsic) = groups.at(index) else { return Ok(unknown) };
                (Some(Operation::Intrinsic(intrinsic)), self.list((0..args).map(|i| frame.get(base.wrapping_add(i))))?)
            }
            Op::Intrinsic1 { a, index, .. } => {
                let Some(intrinsic) = groups.at(index) else { return Ok(unknown) };
                (Some(Operation::Intrinsic(intrinsic)), self.list([frame.get(a)].into_iter())?)
            }
            Op::Intrinsic2 { a, b, index, .. } => {
                let Some(intrinsic) = groups.at(index) else { return Ok(unknown) };
                (Some(Operation::Intrinsic(intrinsic)), self.list([frame.get(a), frame.get(b)].into_iter())?)
            }
            Op::Intrinsic3 { a, b, c, index, .. } => {
                let Some(intrinsic) = groups.at(index) else { return Ok(unknown) };
                (Some(Operation::Intrinsic(intrinsic)), self.list([frame.get(a), frame.get(b), frame.get(c)].into_iter())?)
            }
            _ => return Ok(unknown),
        };
        // An apply passes the elements of its last operand, so they are the irritants, and their number is the number of arguments.
        let irritants = if matches!(op, Op::ApplyIntrinsic { .. } | Op::ApplyCore { .. }) {
            let mut values: Vec<Value<'gc>> = Pairs::new(mc).elements(irritants).collect();
            let spread = values.pop().unwrap_or(Value::NULL);
            values.extend(Pairs::new(mc).elements(spread));
            self.list(values.into_iter())?
        } else {
            irritants
        };
        // Attribute `FOR_FIRST` operations to their first argument when it has a display name.
        if let Some(Operation::Intrinsic(intrinsic)) = operation
            && intrinsic.def().runs_for_first()
        {
            if Pair::of(irritants).is_some_and(|cell| self.runs_for(cell.head(mc))) {
                return Ok(Origin { operation: Some(Operation::First), irritants });
            }
            return Ok(Origin { operation, irritants });
        }
        // Strip the synthetic module-owner token (3rd operand) from unhinted `dot-ref`/`dot-set!` calls.
        let hinted = matches!(op, Op::DotRefHinted { .. } | Op::DotSetHinted { .. });
        if !hinted && matches!(operation, Some(Operation::Core(CoreIntrinsic::DotRef | CoreIntrinsic::DotSet))) {
            let mut written = Vec::new();
            for (position, value) in Pairs::new(mc).elements(irritants).enumerate() {
                if position != 2 {
                    written.push(value);
                }
            }
            return Ok(Origin { operation, irritants: self.list(written.into_iter())? });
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

    /// Returns the entries of the trace recorded in `condition`, innermost first, and whether the trace was truncated.
    fn recorded(self, condition: Gc<'gc, Condition>) -> (Vec<Entry<'gc>>, bool) {
        let mc = self.0;
        let mut entries = Vec::new();
        let Some(calls) = AnyVector::of(condition.trace(mc)) else { return (entries, false) };
        let len = calls.len(mc);
        for at in (0..len.saturating_sub(1)).step_by(2) {
            if calls.get(mc, at) == Some(Value::TRUE) {
                entries.push(Entry { name: Value::FALSE, source: Value::FALSE, offset: 0, inlined: false, gap: true });
                continue;
            }
            let code = calls.get(mc, at).and_then(|entry| entry.downcast::<Bytecode>(mc));
            let pc = calls.get(mc, at + 1).and_then(|entry| entry.as_fixnum()).and_then(|pc| usize::try_from(pc).ok());
            if let Some((code, pc)) = code.zip(pc) {
                self.located(code, pc, &mut entries);
            }
        }
        (entries, len % 2 == 1)
    }

    /// Resolves `source` and byte `offset` to `(source_name, one_based_line)`, returning `(None, 0)` if unknown.
    pub fn place(self, source: Value<'gc>, offset: u32) -> (Option<String>, u32) {
        let mc = self.0;
        let strings = Strings::new(mc);
        // If `source` is a string, it is the file name and `offset` is already a line number. Code inlined from another module records its origin this way.
        if let Some(name) = strings.string(source) {
            return (Some(string::to_string(&strings, name)), offset);
        }
        let Some(source) = SyntaxSource::of(source) else { return (None, 0) };
        let file = source.name(mc).map(|name| String::from_utf8_lossy(name.bytes(mc)).into_owned());
        let line = source.location(mc, offset).map_or(0, |location| location.line);
        (file, line)
    }

    /// Returns the call trace recorded in `raised` when it was raised. The trace is empty if `raised` is not a condition or has never been raised.
    pub fn trace(self, raised: Value<'gc>) -> Trace {
        let mc = self.0;
        let Some(condition) = raised.downcast::<Condition>(mc) else { return Trace::default() };
        let strings = Strings::new(mc);
        let (entries, truncated) = self.recorded(condition);
        let mut contexts = Vec::with_capacity(entries.len());
        for entry in entries {
            let procedure = Symbol::of(entry.name).map(|symbol| string::to_string(&strings, symbol.name(mc)));
            let (file, line) = self.place(entry.source, entry.offset);
            contexts.push(Context { procedure, top_level: entry.name == Value::VOID, file, line, inlined: entry.inlined, tail_calls: entry.gap });
        }
        Trace { contexts, truncated }
    }

    /// Builds the Scheme list for `(error-object-traceback condition)` with `(name file line)` entries
    /// (innermost first, `#f` when unknown, `(#f "(...tail calls...)" #f)` for tail-call gaps).
    pub fn traceback(self, condition: Gc<'gc, Condition>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let (pairs, strings) = (Pairs::new(mc), Strings::new(mc));
        let (recorded, _) = self.recorded(condition);
        let mut entries = Vec::with_capacity(recorded.len());
        for entry in recorded {
            if entry.gap {
                let gap = string::from_str(&strings, GAP)?.value();
                entries.push(self.list([Value::FALSE, gap, Value::FALSE].into_iter())?);
                continue;
            }
            let name = Symbol::of(entry.name).map_or(Value::FALSE, |symbol| symbol.value(mc));
            let (file, line) = self.place(entry.source, entry.offset);
            let file = match file {
                Some(file) => string::from_str(&strings, &file)?.value(),
                None => Value::FALSE,
            };
            let line = if line == 0 {
                Value::FALSE
            } else {
                Value::fixnum(i64::from(line)).unwrap_or(Value::FALSE)
            };
            entries.push(self.list([name, file, line].into_iter())?);
        }
        let mut all = Value::NULL;
        for entry in entries.into_iter().rev() {
            all = pairs.cons(entry, all)?.value(mc);
        }
        Ok(all)
    }

    /// Decodes a raised value into a structured [`Raised`] variant without building a call trace.
    pub fn decode(self, raised: Value<'gc>) -> Raised<'gc> {
        let mc = self.0;
        let Some(condition) = raised.downcast::<Condition>(mc) else { return Raised::Value(raised) };
        let Some(&Failure { fault, operation }) = condition.failure(mc) else { return Raised::Value(raised) };
        let (message, operands) = (condition.message(mc), condition.irritants(mc));
        let first = Pair::of(operands).map(|cell| cell.head(mc));
        match fault {
            Fault::WrongType => Raised::WrongType { operation, operands, argument: None },
            Fault::WrongArgument(argument) => Raised::WrongType { operation, operands, argument: Some(argument) },
            Fault::OutOfRange => Raised::OutOfRange { operation, operands, argument: None },
            Fault::ArgumentOutOfRange(argument) => Raised::OutOfRange { operation, operands, argument: Some(argument) },
            Fault::Immutable => Raised::Immutable { operation, operands },
            Fault::Num(error) => Raised::Number { error, operation, operands },
            Fault::Str(error) => Raised::String { error, operation, operands },
            // The operation ran for the first value. The fault is reported as for a call of it: what it takes, and the number of the other values.
            Fault::Arity if operation == Some(Operation::First) => {
                let given = Pair::of(operands).and_then(|cell| Pairs::new(mc).list_len(cell.tail(mc)));
                Raised::Arity {
                    operation: None,
                    procedure: first,
                    expected: first.and_then(|proc| self.procedure_expected_arity(proc)),
                    given: given.and_then(|given| usize::try_from(given).ok()).unwrap_or(0),
                }
            }
            Fault::Arity if operation.is_some() => Raised::Arity {
                operation,
                procedure: None,
                expected: operation.and_then(Operation::expected_arity),
                given: Pair::of(operands).and_then(|cell| cell.list_len(mc)).unwrap_or(0) as usize,
            },
            Fault::Arity => {
                // A call's arity fault lists the procedure and the number of arguments it was given.
                let given = Pair::of(operands).and_then(|cell| Pair::of(cell.tail(mc))).and_then(|cell| cell.head(mc).as_fixnum());
                Raised::Arity {
                    operation,
                    procedure: first,
                    expected: first.and_then(|proc| self.procedure_expected_arity(proc)),
                    given: given.and_then(|given| usize::try_from(given).ok()).unwrap_or(0),
                }
            }
            // For the `values` operation, the irritants are the values it was given. For a load, the only irritant is the number of values.
            Fault::ValueCount if operation.is_some() => Raised::ValueCount { received: Pairs::new(mc).list_len(operands).and_then(|received| usize::try_from(received).ok()) },
            Fault::ValueCount => Raised::ValueCount { received: first.and_then(Value::as_fixnum).and_then(|received| usize::try_from(received).ok()) },
            Fault::NotProcedure => Raised::NotProcedure { value: first },
            Fault::Unbound => Raised::Unbound { name: first.and_then(Symbol::of) },
            Fault::Keyword => Raised::Keyword { message, irritants: operands },
            Fault::Syntax => Raised::Syntax { message, irritants: operands },
            Fault::Error => Raised::Error { message, irritants: operands },
            fault => Raised::Other { fault, operation, operands },
        }
    }

    /// Returns the message and the irritants of the condition for [`Fault::NotBuilt`]. The message names the struct of the value
    /// that the operation returned and the struct that the operation builds. A value that is not a struct is the irritant.
    /// `irritants` are kept, with no message, if the operation or the value is unknown.
    pub fn not_built(self, operation: Option<Operation>, irritants: Value<'gc>) -> Result<(Value<'gc>, Value<'gc>), Fault> {
        let mc = self.0;
        let held = mc.not_built();
        mc.set_not_built(Value::NULL);
        let declared = match operation {
            Some(Operation::Intrinsic(intrinsic)) => intrinsic.def().builds,
            _ => None,
        };
        let (Some(declared), Some(cell)) = (declared, Pair::of(held)) else { return Ok((Value::VOID, irritants)) };
        let returned = cell.head(mc);
        let strings = Strings::new(mc);
        let wanted = declared.name;
        let kind = returned.downcast::<Struct>(mc).and_then(|made| made.kind(mc));
        let Some(kind) = kind else {
            let text = format!("returned a value that is not a struct but declared it would return an instance of struct {wanted}");
            let irritants = Pairs::new(mc).cons(returned, Value::NULL)?.value(mc);
            return Ok((string::from_str(&strings, &text)?.value(), irritants));
        };
        let mut name = String::new();
        if let Some(symbol) = Symbol::of(kind.name(mc)) {
            name = string::to_string(&strings, symbol.name(mc));
        }
        // A subtype keeps the id of the builtin struct. It can also have the struct's name.
        let text = if kind.builtin(mc) == declared.id() {
            format!("returned an instance of struct {name}, a subtype of {wanted}, but declared it would return an instance of struct {wanted}")
        } else {
            format!("returned an instance of struct {name} but declared it would return an instance of struct {wanted}")
        };
        Ok((string::from_str(&strings, &text)?.value(), Value::NULL))
    }

    /// Returns the symbol naming the operation blamed for `condition` (or the called procedure on an
    /// arity mismatch), or `#f` if unknown.
    pub fn who(self, condition: Gc<'gc, Condition>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let Some(failure) = condition.failure(mc) else { return Ok(Value::FALSE) };
        let operation = failure.operation;
        // Direct call arity faults have no operation; their first irritant is the callee.
        if operation.is_none() && failure.fault == Fault::Arity {
            let name = Pair::of(condition.irritants(mc)).and_then(|cell| self.procedure_name(cell.head(mc)));
            return Ok(name.map_or(Value::FALSE, |name| name.value(mc)));
        }
        match self.subject(operation, condition.irritants(mc)).0 {
            Some(Name::Operation(name)) => Ok(ragwort_types::symbol::Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), name)?.value(mc)),
            Some(Name::Symbol(symbol)) => Ok(symbol.value(mc)),
            None => Ok(Value::FALSE),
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

/// Display name of the operation blamed for an error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name<'gc> {
    /// Static name of a built-in operation.
    Operation(&'static str),
    /// Procedure name or symbol targeted by a [`Traits::FOR_FIRST`](ragwort_vm_core::Traits::FOR_FIRST) operation.
    Symbol(Symbol<'gc>),
}

/// The operation blamed for a fault, when it has a name, and the values it was given.
pub struct Origin<'gc> {
    pub operation: Option<Operation>,
    pub irritants: Value<'gc>,
}

/// The maximum number of calls a trace records. A deeper call stack is recorded from its innermost call outward and marked as truncated.
pub const TRACE: usize = 64;

/// Placeholder string shown in tracebacks for elided tail-call frames.
pub const GAP: &str = "(...tail calls...)";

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

/// Single frame in a call trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Context {
    /// Procedure name, or `None` for anonymous procedures and top-level code.
    pub procedure: Option<String>,
    /// `true` for a top-level form rather than a procedure.
    pub top_level: bool,
    /// Source name (typically a file path), or `None` if unknown.
    pub file: Option<String>,
    /// One-based source line of the active call or definition, or 0 if unknown.
    pub line: u32,
    /// `true` if inlined into its caller with no stack frame.
    pub inlined: bool,
    /// `true` if this entry represents elided tail-call frames (other fields are empty).
    pub tail_calls: bool,
}

/// Call trace of a raised condition, innermost frame first.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Trace {
    pub contexts: Vec<Context>,
    /// `true` if the stack exceeded [`TRACE`] and outermost frames were omitted.
    pub truncated: bool,
}

/// Raw trace entry before resolving source names and line numbers.
pub struct Entry<'gc> {
    pub name: Value<'gc>,
    pub source: Value<'gc>,
    pub offset: u32,
    pub inlined: bool,
    pub gap: bool,
}

/// Structured representation of a raised value for host matching, valid within the producing mutation.
/// `operation` is the failing built-in or host operation (if known) and `operands` are its arguments.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Raised<'gc> {
    /// An operation was given a value of the wrong type. `argument` names it, when the operation said which one.
    WrongType { operation: Option<Operation>, operands: Value<'gc>, argument: Option<Argument> },
    /// An operation was given an index or another value outside the range it accepts. `argument` names it, when the operation said
    /// which one.
    OutOfRange { operation: Option<Operation>, operands: Value<'gc>, argument: Option<Argument> },
    /// An operation tried to change an immutable object.
    Immutable { operation: Option<Operation>, operands: Value<'gc> },
    /// A numeric operation failed. `error` gives the reason.
    Number { error: NumError, operation: Option<Operation>, operands: Value<'gc> },
    /// A string operation failed. `error` gives the reason.
    String { error: StrError, operation: Option<Operation>, operands: Value<'gc> },
    /// A procedure or operation was called with a number of arguments it does not accept. `procedure` is the procedure that was called, when the call was to a procedure and not to a built-in operation.
    Arity { operation: Option<Operation>, procedure: Option<Value<'gc>>, expected: Option<ExpectedArity>, given: usize },
    /// A place that takes exactly one value received `received` values.
    ValueCount { received: Option<usize> },
    /// A call's target was not a procedure.
    NotProcedure { value: Option<Value<'gc>> },
    /// A variable was read or assigned before its definition ran.
    Unbound { name: Option<Symbol<'gc>> },
    /// A call passed a keyword argument the procedure does not accept, or omitted one it requires.
    Keyword { message: Value<'gc>, irritants: Value<'gc> },
    /// A macro reported a syntax error.
    Syntax { message: Value<'gc>, irritants: Value<'gc> },
    /// The program called `(error message irritant ...)`.
    Error { message: Value<'gc>, irritants: Value<'gc> },
    /// A fault of any other kind.
    Other { fault: Fault, operation: Option<Operation>, operands: Value<'gc> },
    /// The program raised a value that is not an error object.
    Value(Value<'gc>),
}

/// A description of a raised value for a host: the raised value, the decoded error, and the calls that were in progress.
#[derive(Clone, Debug, PartialEq)]
pub struct Report<'gc> {
    /// The value that was raised.
    pub value: Value<'gc>,
    pub error: Raised<'gc>,
    pub trace: Trace,
}

impl<'gc> Report<'gc> {
    /// Describes `raised`, a value that a program raised, such as the value in `ragwort_vm::Outcome::Raised`.
    pub fn of(mc: &Mutation<'gc>, raised: Value<'gc>) -> Self {
        Report { value: raised, error: Reports(mc).decode(raised), trace: Reports(mc).trace(raised) }
    }
}

