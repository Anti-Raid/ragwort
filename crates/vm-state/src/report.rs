//! Describes runtime errors: identifies the operation that raised a fault and the values it was given.

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Frame, Gc, Mutation, Slots, Value};
use ragwort_types::num::NumError;
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::string::{self, StrError, Strings};
use ragwort_types::symbol::Symbol;
use ragwort_types::syntax::SyntaxSource;
use ragwort_types::vector::{AnyVector, Vectors};

use crate::frame::{self, ExpectedArity, Link};
pub use crate::failure::{Failure, Operation};
pub use crate::positions::{Line, Scope, Table};
use crate::objects::{Bytecode, BytecodeFields, HINT_KEY, HINT_SLOTS, HintsFields, Sites, SitesFields, Closure, ClosureFields, Condition, ConditionFields, FramesFields, KeywordProcedure, KeywordProcedureFields, ModuleFields, Prompt, PromptFields, StructType, StructTypeFields, Task, TaskFields};
use crate::segments::records;
use crate::intrinsics::Groups;
use crate::{Fault, CoreIntrinsic, Op, coroutine};

/// Returns the expected positional arity of `procedure`, when it is a closure, keyword procedure, or struct type constructor.
pub fn procedure_expected_arity<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<ExpectedArity> {
    if let Some(closure) = procedure.downcast::<Closure>(mc) {
        return closure.code(mc).and_then(|code| frame::expected_of_code(mc, code).ok());
    }
    if let Some(keyword) = procedure.downcast::<KeywordProcedure>(mc) {
        if let Some(plain) = keyword.plain(mc).downcast::<Closure>(mc) {
            return plain.code(mc).and_then(|code| frame::expected_of_code(mc, code).ok());
        }
        // The core closure also takes one argument for each keyword, so the positional parameters are read from the signature.
        return crate::keyword::signature(mc, procedure).map(|(_, shape)| ExpectedArity::from(shape));
    }
    if let Some(kind) = procedure.downcast::<StructType>(mc) {
        return Some(ExpectedArity::Exactly(StructTypeFields::fields(kind, mc)));
    }
    None
}

/// Returns the name of `procedure`: the symbol its definition or binding form bound it to. Returns `None` for an anonymous procedure and for a value that is not a procedure written in the language.
pub fn procedure_name<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Symbol<'gc>> {
    let procedure = match procedure.downcast::<KeywordProcedure>(mc) {
        Some(keyword) => keyword.core(mc),
        None => procedure,
    };
    Symbol::of(procedure.downcast::<Closure>(mc)?.code(mc)?.name(mc))
}

/// What an error calls the operation that failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name<'gc> {
    /// The name of a built-in operation.
    Operation(&'static str),
    /// The name of a procedure, or a symbol that an operation ran for.
    Symbol(Symbol<'gc>),
}

/// Returns whether `value` is something that an operation can run for, as [`Traits::FOR_FIRST`](ragwort_vm_core::Traits::FOR_FIRST) has
/// it: a procedure, a symbol, or a pair whose first element is a symbol. A host keeps what it needs in the rest of such a pair,
/// for example the number of a function in a table of its own.
pub fn runs_for<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
    Symbol::of(value).is_some() || Pair::of(value).is_some_and(|entry| Symbol::of(entry.head(mc)).is_some()) || ragwort_vm_core::is_procedure(mc, value)
}

/// Returns the name that `value` gives to an operation that runs for it. See [`runs_for`]. A symbol is the name. A pair gives its
/// first element. A procedure gives its own name, if it has one.
pub fn named<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<Symbol<'gc>> {
    if let Some(symbol) = Symbol::of(value) {
        return Some(symbol);
    }
    if let Some(entry) = Pair::of(value) {
        return Symbol::of(entry.head(mc));
    }
    procedure_name(mc, value)
}

/// Returns what an error calls the operation `operation` of a condition, and the values that the error lists. `irritants` are the
/// values of the condition.
///
/// For [`Operation::First`], the first value names the operation and is not listed. See [`named`].
pub fn subject<'gc>(mc: &Mutation<'gc>, operation: Option<Operation>, irritants: Value<'gc>) -> (Option<Name<'gc>>, Value<'gc>) {
    match operation {
        Some(Operation::First) => {
            let Some(cell) = Pair::of(irritants) else { return (None, irritants) };
            (named(mc, cell.head(mc)).map(Name::Symbol), cell.tail(mc))
        }
        Some(operation) => (operation.name().map(Name::Operation), irritants),
        None => (None, irritants),
    }
}

/// Returns the values that an error of `condition` lists. See [`subject`].
pub fn irritants<'gc>(mc: &Mutation<'gc>, condition: Gc<'gc, Condition>) -> Value<'gc> {
    let operation = condition.failure(mc).and_then(|failure| failure.operation);
    subject(mc, operation, condition.irritants(mc)).1
}

/// The operation blamed for a fault, when it has a name, and the values it was given.
pub struct Origin<'gc> {
    pub operation: Option<Operation>,
    pub irritants: Value<'gc>,
}

fn list<'gc>(mc: &Mutation<'gc>, values: impl DoubleEndedIterator<Item = Value<'gc>>) -> Result<Value<'gc>, Fault> {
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
pub fn origin<'gc>(mc: &Mutation<'gc>, frame: Frame<'_, 'gc>, code: Gc<'gc, Bytecode>, pc: usize, received: Value<'gc>, fault: Fault, groups: Groups) -> Result<Origin<'gc>, Fault> {
    let unknown = Origin { operation: None, irritants: Value::NULL };
    let Some(&op) = pc.checked_sub(1).and_then(|at| code.ops(mc)?.get(at)) else { return Ok(unknown) };
    let (operation, irritants) = match op {
        Op::CallCore1 { a: operand, intrinsic, .. } | Op::BranchCore1 { a: operand, intrinsic, .. } => (Some(Operation::Core(intrinsic)), list(mc, [frame.get(operand)].into_iter())?),
        Op::CallCore2 { a: left, b: right, intrinsic, .. } | Op::BranchCore2 { a: left, b: right, intrinsic, .. } => (Some(Operation::Core(intrinsic)), list(mc, [frame.get(left), frame.get(right)].into_iter())?),
        Op::CallCore3 { a: first, b: second, c: third, intrinsic, .. } => (Some(Operation::Core(intrinsic)), list(mc, [frame.get(first), frame.get(second), frame.get(third)].into_iter())?),
        Op::CallCore { base, args, intrinsic } | Op::TailCallCore { base, args, intrinsic } | Op::ApplyCore { base, args, intrinsic } => {
            (Some(Operation::Core(intrinsic)), list(mc, (0..args).map(|i| frame.get(base.wrapping_add(i))))?)
        }
        Op::TableRefHinted { table, hint, .. } => (Some(Operation::Core(CoreIntrinsic::TableRef)), list(mc, [frame.get(table), hint_key(mc, code, hint), Value::FALSE].into_iter())?),
        Op::TableRefOrHinted { table, default, hint, .. } => (Some(Operation::Core(CoreIntrinsic::TableRef)), list(mc, [frame.get(table), hint_key(mc, code, hint), frame.get(default)].into_iter())?),
        Op::TableHasHinted { table, hint, .. } => (Some(Operation::Core(CoreIntrinsic::TableHas)), list(mc, [frame.get(table), hint_key(mc, code, hint)].into_iter())?),
        Op::TableSetHinted { table, value, hint, .. } => (Some(Operation::Core(CoreIntrinsic::TableSet)), list(mc, [frame.get(table), hint_key(mc, code, hint), frame.get(value)].into_iter())?),
        // A hinted dot instruction keeps the owner token in its hints, so it is not among the irritants.
        Op::DotRefHinted { object, hint, .. } => (Some(Operation::Core(CoreIntrinsic::DotRef)), list(mc, [frame.get(object), hint_key(mc, code, hint)].into_iter())?),
        Op::DotSetHinted { object, value, hint, .. } => {
            (Some(Operation::Core(CoreIntrinsic::DotSet)), list(mc, [frame.get(object), hint_key(mc, code, hint), frame.get(value)].into_iter())?)
        }
        Op::Car { a: operand, .. } | Op::Cdr { a: operand, .. } => (op.own_intrinsic().map(Operation::Core), list(mc, [frame.get(operand)].into_iter())?),
        Op::Add { a: left, b: right, .. } | Op::Sub { a: left, b: right, .. } | Op::Mul { a: left, b: right, .. } | Op::VectorRef { a: left, b: right, .. } | Op::BranchCmp { a: left, b: right, .. } => {
            (op.own_intrinsic().map(Operation::Core), list(mc, [frame.get(left), frame.get(right)].into_iter())?)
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
                (Some(Operation::Core(compare.intrinsic())), list(mc, [value, limit].into_iter())?)
            } else {
                (Some(Operation::Core(CoreIntrinsic::Add)), list(mc, [value, Value::fixnum(i64::from(step)).unwrap_or(Value::VOID)].into_iter())?)
            }
        }
        Op::BranchCmpImm { a: operand, imm, compare, .. } => {
            (Some(Operation::Core(compare.intrinsic())), list(mc, [frame.get(operand), Value::fixnum(i64::from(imm)).unwrap_or(Value::VOID)].into_iter())?)
        }
        Op::AddImm { a: operand, imm, .. } => (Some(Operation::Core(CoreIntrinsic::Add)), list(mc, [frame.get(operand), Value::fixnum(i64::from(imm)).unwrap_or(Value::VOID)].into_iter())?),
        Op::StructField { a: instance, .. } | Op::StructRef { a: instance, .. } => (None, list(mc, [frame.get(instance)].into_iter())?),
        // `received` is the number of values the accumulator held. A load takes exactly one value, so the irritant is that number.
        Op::LoadAcc { .. } if fault == Fault::ValueCount => (None, list(mc, [received].into_iter())?),
        Op::LoadSlotChecked { slot, .. } | Op::StoreSlotChecked { slot, .. } if fault == Fault::Unbound => {
            let names = code.module(mc).and_then(|module| AnyVector::of(module.names(mc)));
            let Some(name) = names.and_then(|names| names.get(mc, slot as usize)) else { return Ok(unknown) };
            (None, list(mc, [name].into_iter())?)
        }
        Op::Intrinsic { base, args, index } | Op::TailIntrinsic { base, args, index } | Op::CallIntrinsic { base, args, index } | Op::TailCallIntrinsic { base, args, index } | Op::ApplyIntrinsic { base, args, index } => {
            let Some(intrinsic) = groups.at(index) else { return Ok(unknown) };
            (Some(Operation::Intrinsic(intrinsic)), list(mc, (0..args).map(|i| frame.get(base.wrapping_add(i))))?)
        }
        Op::Intrinsic1 { a, index, .. } => {
            let Some(intrinsic) = groups.at(index) else { return Ok(unknown) };
            (Some(Operation::Intrinsic(intrinsic)), list(mc, [frame.get(a)].into_iter())?)
        }
        Op::Intrinsic2 { a, b, index, .. } => {
            let Some(intrinsic) = groups.at(index) else { return Ok(unknown) };
            (Some(Operation::Intrinsic(intrinsic)), list(mc, [frame.get(a), frame.get(b)].into_iter())?)
        }
        Op::Intrinsic3 { a, b, c, index, .. } => {
            let Some(intrinsic) = groups.at(index) else { return Ok(unknown) };
            (Some(Operation::Intrinsic(intrinsic)), list(mc, [frame.get(a), frame.get(b), frame.get(c)].into_iter())?)
        }
        _ => return Ok(unknown),
    };
    // An operation that runs for its first argument is reported as that argument, if the argument has a name to give.
    if let Some(Operation::Intrinsic(intrinsic)) = operation
        && intrinsic.def().runs_for_first()
    {
        // The last operand of a spread call is the list of the arguments that follow. They are listed one by one.
        let irritants = if matches!(op, Op::ApplyIntrinsic { .. }) {
            let mut values: Vec<Value<'gc>> = Pairs::new(mc).elements(irritants).collect();
            let spread = values.pop().unwrap_or(Value::NULL);
            values.extend(Pairs::new(mc).elements(spread));
            list(mc, values.into_iter())?
        } else {
            irritants
        };
        if Pair::of(irritants).is_some_and(|cell| runs_for(mc, cell.head(mc))) {
            return Ok(Origin { operation: Some(Operation::First), irritants });
        }
        return Ok(Origin { operation, irritants });
    }
    // The third operand of a call of `dot-ref` or `dot-set!` is the token of the module of the code. A program never wrote it, so it is
    // left out.
    let hinted = matches!(op, Op::DotRefHinted { .. } | Op::DotSetHinted { .. });
    if !hinted && matches!(operation, Some(Operation::Core(CoreIntrinsic::DotRef | CoreIntrinsic::DotSet))) {
        let mut written = Vec::new();
        for (position, value) in Pairs::new(mc).elements(irritants).enumerate() {
            if position != 2 {
                written.push(value);
            }
        }
        return Ok(Origin { operation, irritants: list(mc, written.into_iter())? });
    }
    Ok(Origin { operation, irritants })
}

/// The maximum number of calls a trace records. A deeper call stack is recorded from its innermost call outward and marked as truncated.
pub const TRACE: usize = 64;

/// What a traceback shows in place of frames that tail calls replaced.
pub const GAP: &str = "(...tail calls...)";

/// The entries of a trace being recorded: alternating bytecode objects and instruction indexes, held on the stack so that recording allocates nothing until the trace is complete.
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

/// Appends the calls held by the continuation records of `chain` to `entries`, innermost first. Returns `false` once `entries` is full.
fn calls<'gc>(mc: &Mutation<'gc>, chain: Value<'gc>, entries: &mut Entries<'gc>) -> bool {
    for record in records(mc, chain) {
        let Some(segment) = record.segment(mc) else { return true };
        let Some(link) = Link::of(record.link(mc)) else { continue };
        // The link of the frame above the record's frames. A tail call replaced that frame's callers if it is set.
        if link.tail && !entries.gap() {
            return false;
        }
        // Each link gives the distance down to the frame it returns into and the instruction that frame resumes at. A frame that cannot be read ends the record's part of the trace.
        for caller in frame::callers(mc, segment.slots(mc), record.start(mc) as usize, record.end(mc) as usize, link) {
            let Ok(caller) = caller else { break };
            let Some(code) = segment.slots(mc).get(caller.at).downcast::<Closure>(mc).and_then(|closure| closure.code(mc)) else { break };
            if !entries.push(mc, code, caller.pc) || (caller.link.tail && !entries.gap()) {
                return false;
            }
        }
    }
    true
}

/// Appends the calls in the parked frames of `task` to `entries`, innermost first: the frame that switched away, then its callers down to the bottom frame of the task's stack. Returns `false` once `entries` is full.
fn parked<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, entries: &mut Entries<'gc>) -> bool {
    fn code<'gc>(mc: &Mutation<'gc>, slots: Slots<'gc>, at: usize) -> Option<Gc<'gc, Bytecode>> {
        if at < slots.len() {
            slots.get(at).downcast::<Closure>(mc).and_then(|closure| closure.code(mc))
        } else {
            None
        }
    }
    let (true, Some(segment)) = (coroutine::is_parked(mc, task), task.segment(mc)) else { return true };
    let slots = segment.slots(mc);
    let (fp, pc) = (task.park_fp(mc) as usize, task.park_pc(mc) as usize);
    let Some(top) = code(mc, slots, fp) else { return true };
    if !entries.push(mc, top, pc) {
        return false;
    }
    let Ok(link) = frame::link_at(mc, slots, fp) else { return true };
    if link.tail && !entries.gap() {
        return false;
    }
    for caller in frame::callers(mc, slots, task.base(mc) as usize, fp, link) {
        let Ok(caller) = caller else { break };
        let Some(code) = code(mc, slots, caller.at) else { break };
        if !entries.push(mc, code, caller.pc) || (caller.link.tail && !entries.gap()) {
            return false;
        }
    }
    true
}

/// Records the calls in progress when a condition is raised by `task`, innermost first.
///
/// `first` is the function that raised a fault and the index of the instruction after the failed one. The VM discards that function's frame before raising, so it is not among the continuation records. The walk covers the task's continuation, its enclosing prompts, and the tasks that resumed it.
///
/// Returns a vector of alternating bytecode objects and instruction indexes. Two `#t`s in place of a call stand for the frames that tail
/// calls replaced. A trailing `#f` marks a trace that stopped at [`TRACE`] calls.
pub fn capture<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, first: Option<(Gc<'gc, Bytecode>, usize)>) -> Result<Value<'gc>, Fault> {
    let mut entries = Entries { values: [Value::FALSE; 2 * TRACE + 1], len: 0 };
    if let Some((code, pc)) = first {
        entries.push(mc, code, pc);
    }
    let mut complete = true;
    let mut running = Some(task);
    let mut tasks = 0;
    while let Some(task) = running.filter(|_| complete && tasks < TRACE) {
        // A task that is waiting for the coroutine it resumed may be parked. Its frames are then on its segment, above every record on its chain.
        complete = parked(mc, task, &mut entries) && calls(mc, task.chain(mc), &mut entries);
        let mut prompts = task.prompts(mc);
        while let Some(prompt) = prompts.downcast::<Prompt>(mc).filter(|_| complete) {
            complete = calls(mc, prompt.chain(mc), &mut entries);
            prompts = prompt.next(mc);
        }
        running = coroutine::of(mc, task.resumer(mc));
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

/// One entry of a call trace: a procedure that was running when an error was raised.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Context {
    /// The procedure's name, or `None` for an anonymous procedure and for top-level code.
    pub procedure: Option<String>,
    /// Whether the entry is the code of a top-level form and not a procedure.
    pub top_level: bool,
    /// The name of the source the entry's position is in, which is a file path for code loaded from a file. `None` when the source is unknown.
    pub file: Option<String>,
    /// The one-based line of the call or operation that was in progress in the procedure, or the line where the procedure is defined when its code records no positions. 0 when unknown.
    pub line: u32,
    /// Whether the compiler inlined the procedure into its caller, so that it had no frame of its own.
    pub inlined: bool,
    /// Whether the entry stands for the procedures whose frames tail calls replaced, under the entry before. Its other fields are then
    /// empty.
    pub tail_calls: bool,
}

/// The call trace of a raised condition, innermost call first.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Trace {
    pub contexts: Vec<Context>,
    /// Whether the call stack was deeper than the trace records, so that the outermost calls are missing.
    pub truncated: bool,
}

/// One entry of a trace before its name and position are converted for a reader: the procedure's name value, the source and byte offset the entry reports, and whether the procedure was inlined. A gap stands for the frames that tail calls replaced.
pub struct Entry<'gc> {
    pub name: Value<'gc>,
    pub source: Value<'gc>,
    pub offset: u32,
    pub inlined: bool,
    pub gap: bool,
}

/// Appends the entries for one recorded call to `entries`: the procedures inlined around the instruction before `pc` in `code`, innermost first, and then the procedure `code` itself.
///
/// Each entry reports the position of the call or operation that was in progress in it. A function compiled without positions reports where it is defined.
pub fn located<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>, pc: usize, entries: &mut Vec<Entry<'gc>>) {
    fn item<'gc>(items: Slots<'gc>, index: u32) -> Value<'gc> {
        if (index as usize) < items.len() {
            items.get(index as usize)
        } else {
            Value::FALSE
        }
    }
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
            (source, offset) = (item(items, row.source), row.offset);
            let mut inlined = row.inlined;
            // An inlined call has a higher number than the call that encloses it, so the numbers decrease along the chain of enclosing calls. A scope that breaks this rule ends the walk.
            while let Some(scope) = (inlined as usize).checked_sub(1).and_then(|at| table.scopes.get(at)) {
                entries.push(Entry { name: item(items, scope.name), source, offset, inlined: true, gap: false });
                if scope.source == u32::MAX || scope.inlined >= inlined {
                    (source, offset) = (code.source(mc), code.start(mc));
                    break;
                }
                (source, offset, inlined) = (item(items, scope.source), scope.offset, scope.inlined);
            }
        }
    }
    entries.push(Entry { name: code.name(mc), source, offset, inlined: false, gap: false });
}

/// Returns the entries of the trace recorded in `condition`, innermost first, and whether the trace was truncated.
fn recorded<'gc>(mc: &Mutation<'gc>, condition: Gc<'gc, Condition>) -> (Vec<Entry<'gc>>, bool) {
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
            located(mc, code, pc, &mut entries);
        }
    }
    (entries, len % 2 == 1)
}

/// Returns the name of `source` and the one-based line of byte `offset` in it. The name is `None` if the source has no name. The line is 0 if `source` is neither a source object nor a string.
pub fn place<'gc>(mc: &Mutation<'gc>, source: Value<'gc>, offset: u32) -> (Option<String>, u32) {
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
pub fn trace<'gc>(mc: &Mutation<'gc>, raised: Value<'gc>) -> Trace {
    let Some(condition) = raised.downcast::<Condition>(mc) else { return Trace::default() };
    let strings = Strings::new(mc);
    let (entries, truncated) = recorded(mc, condition);
    let mut contexts = Vec::with_capacity(entries.len());
    for entry in entries {
        let procedure = Symbol::of(entry.name).map(|symbol| string::to_string(&strings, symbol.name(mc)));
        let (file, line) = place(mc, entry.source, entry.offset);
        contexts.push(Context { procedure, top_level: entry.name == Value::VOID, file, line, inlined: entry.inlined, tail_calls: entry.gap });
    }
    Trace { contexts, truncated }
}

/// Builds the value of `(error-object-traceback condition)`: a list with one `(name file line)` entry per call, innermost first. `name` is the procedure's symbol or `#f`. `file` is the name of the source and `line` the line of the call or operation that was in progress in the procedure; they are `#f` when unknown. The frames that tail calls replaced are one entry `(#f "(...tail calls...)" #f)`.
pub fn traceback<'gc>(mc: &Mutation<'gc>, condition: Gc<'gc, Condition>) -> Result<Value<'gc>, Fault> {
    let (pairs, strings) = (Pairs::new(mc), Strings::new(mc));
    let (recorded, _) = recorded(mc, condition);
    let mut entries = Vec::with_capacity(recorded.len());
    for entry in recorded {
        if entry.gap {
            let gap = string::from_str(&strings, GAP)?.value();
            entries.push(list(mc, [Value::FALSE, gap, Value::FALSE].into_iter())?);
            continue;
        }
        let name = Symbol::of(entry.name).map_or(Value::FALSE, |symbol| symbol.value(mc));
        let (file, line) = place(mc, entry.source, entry.offset);
        let file = match file {
            Some(file) => string::from_str(&strings, &file)?.value(),
            None => Value::FALSE,
        };
        let line = if line == 0 {
            Value::FALSE
        } else {
            Value::fixnum(i64::from(line)).unwrap_or(Value::FALSE)
        };
        entries.push(list(mc, [name, file, line].into_iter())?);
    }
    let mut all = Value::NULL;
    for entry in entries.into_iter().rev() {
        all = pairs.cons(entry, all)?.value(mc);
    }
    Ok(all)
}

/// A raised value, decoded so that a host can match on it.
///
/// Every variant holds live values of the arena, so a `Raised` is usable only within the mutation that produced it. `operation` is the built-in operation or host function that failed, when the VM could identify one, and `operands` is the list of values it was given.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Raised<'gc> {
    /// An operation was given a value of the wrong type.
    WrongType { operation: Option<Operation>, operands: Value<'gc> },
    /// An operation was given an index or another value outside the range it accepts.
    OutOfRange { operation: Option<Operation>, operands: Value<'gc> },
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
        Report { value: raised, error: decode(mc, raised), trace: trace(mc, raised) }
    }
}

/// Decodes a raised value into a structured [`Raised`] variant without building a call trace.
pub fn decode<'gc>(mc: &Mutation<'gc>, raised: Value<'gc>) -> Raised<'gc> {
    let Some(condition) = raised.downcast::<Condition>(mc) else { return Raised::Value(raised) };
    let Some(&Failure { fault, operation }) = condition.failure(mc) else { return Raised::Value(raised) };
    let (message, operands) = (condition.message(mc), condition.irritants(mc));
    let first = Pair::of(operands).map(|cell| cell.head(mc));
    match fault {
        Fault::WrongType => Raised::WrongType { operation, operands },
        Fault::OutOfRange => Raised::OutOfRange { operation, operands },
        Fault::Immutable => Raised::Immutable { operation, operands },
        Fault::Num(error) => Raised::Number { error, operation, operands },
        Fault::Str(error) => Raised::String { error, operation, operands },
        // The operation ran for the first value. The fault is reported as for a call of it: what it takes, and the number of the other values.
        Fault::Arity if operation == Some(Operation::First) => {
            let given = Pair::of(operands).and_then(|cell| Pairs::new(mc).list_len(cell.tail(mc)));
            Raised::Arity {
                operation: None,
                procedure: first,
                expected: first.and_then(|proc| procedure_expected_arity(mc, proc)),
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
                expected: first.and_then(|proc| procedure_expected_arity(mc, proc)),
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

/// Returns the name of the operation that raised `condition` as a symbol, or `#f` when the VM identified none. For a call with a
/// wrong number of arguments, it is the name of the procedure that was called.
pub fn who<'gc>(mc: &Mutation<'gc>, condition: Gc<'gc, Condition>) -> Result<Value<'gc>, Fault> {
    let Some(failure) = condition.failure(mc) else { return Ok(Value::FALSE) };
    let operation = failure.operation;
    // A call with a wrong number of arguments names no operation. Its first value is the procedure that was called.
    if operation.is_none() && failure.fault == Fault::Arity {
        let name = Pair::of(condition.irritants(mc)).and_then(|cell| procedure_name(mc, cell.head(mc)));
        return Ok(name.map_or(Value::FALSE, |name| name.value(mc)));
    }
    match subject(mc, operation, condition.irritants(mc)).0 {
        Some(Name::Operation(name)) => Ok(ragwort_types::symbol::Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), name)?.value(mc)),
        Some(Name::Symbol(symbol)) => Ok(symbol.value(mc)),
        None => Ok(Value::FALSE),
    }
}

/// Returns the key of hinted table instruction `hint` of `code`, or `#<void>` if the code has no such hint.
fn hint_key<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>, hint: u16) -> Value<'gc> {
    let Some(hints) = code.hints(mc) else { return Value::VOID };
    let hints = HintsFields::items(hints, mc);
    let slot = HINT_SLOTS * usize::from(hint) + HINT_KEY;
    if slot < hints.len() {
        hints.get(slot)
    } else {
        Value::VOID
    }
}
