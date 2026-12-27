//! Where compiled code is in its source: the site tables that forms register, the call traces that raises record, and the
//! `debug-info` and `debug-traceback` requests. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.21.
//!
//! A **site entry** is an immutable vector of four items for each level of one place in compiled code, innermost first:
//! the procedure's name (a symbol, `#f` if anonymous, `#<void>` for a top-level form), the source (a syntax source, a
//! file name string, or `#f`), the byte offset in it (a line number for a file name string), and the arity: `-1` for a
//! procedure that the compiler inlined there, else `count << 1 | rest`. Its last level is the function that holds the
//! place itself.
//!
//! A form's **sites vector** has one item for each funcref-table slot that the form fills: the site entry of a function's
//! definition for an entry slot, the site entry of the call for the resume slot of a call's continuation, and `#f` for the
//! others.

use std::cell::{Cell, RefCell};

use ragwort_common_core::ExpectedArity;
use ragwort_common_core::arity::Shape;
use ragwort_common_core::Fault;
use ragwort_common_core::equal::STEP_WORK;
use ragwort_common_core::objects::{Condition, ConditionFields};
use ragwort_common_core::report::{CodeInfo, Entry, GAP, Reports, TRACE};
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::code::Form;
use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::{Gc, Mutation, Value, slot};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::vector::{AnyVector, Vectors};
use ragwort_wasm_layout::lite::LiteSites;
use ragwort_wasm_layout::{ARITY_OPTIONAL_MASK, ARITY_OPTIONAL_SHIFT, ARITY_REQUIRED_MASK, ARITY_REST, RecordKind};

use super::{Frames, Landing, Stacks, Traces, status_fault};
use crate::coroutines::lite::trace::{Calls, Step};
use crate::{
    ERROR_SENTINEL, ErrorCode, LiteClosure, LiteClosureFields, LiteCode, LiteCodeFields, OK, Runtime, WasmCaseClosure, WasmCaseClosureFields, WasmClausesFields, WasmClosure, WasmClosureFields,
    WasmContinuation, WasmCoroutine, WasmCoroutineFields, WasmJump, WasmJumpFields, clear_error, code, set_last_error, with_arena_mut, with_mutation_i32,
};

/// The items of one level of a site entry.
const LEVEL_ITEMS: usize = 4;

/// The arity item of a level that the compiler inlined.
const INLINED: i64 = -1;

/// The bit of [`debug`]'s `kind` that selects `debug-traceback` over `debug-info`.
const TRACEBACK: u32 = 1;
/// The bit of [`debug`]'s `kind` that says the request is in tail position.
const TAIL: u32 = 2;

thread_local! {
    /// The site entries that compiled code gave for the raise it makes next, innermost first. See [`raise_site`].
    static RAISE_SITES: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
}

/// Records that the funcref-table slots from `start` up to `start + len` belong to one form, whose sites vector is item
/// `item` of the program vector in root slot `root`, and whose table reads use the cells at `cells`, or 0 if it has none. A form's `init`
/// calls this. From then on the root slot is weak: once nothing can run the form, a full collection sets it to 0, and the runtime frees the cells
/// and forgets the form's guards.
///
/// Frees the cells and fails with [`crate::ERR_OUT_OF_MEMORY`] if there is no memory for the form.
pub fn add_sites(start: u32, len: u32, root: u32, item: u32, cells: u32) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        // A form that a collection dropped may have had the same functions, and its guards go first.
        rt.forget_dead_forms();
        let form = Form { start, len, root, sites: item, cells };
        match rt.arena.mutate(|mc| mc.add_form(form)) {
            Ok(replaced) => {
                for old in replaced {
                    if old.cells != cells {
                        rt.free_cells(old.cells);
                    }
                }
                clear_error();
                OK
            }
            Err(error) => {
                rt.free_cells(cells);
                let status = code(error);
                set_last_error(status);
                -status
            }
        }
    })
}

/// Records item `item` of the program vector `program`, a site entry, as a place of the raise that compiled code makes next, outside those it gave before. A
/// frame that has no record gives its place: the raising function, then each caller that called it natively. The raise
/// takes them.
pub fn raise_site(program: u64, item: u32) -> i32 {
    with_mutation_i32(|mc| {
        let Some(site) = AnyVector::of(Value::from_bits(program)).and_then(|vector| vector.get(mc, item as usize)) else {
            return Err(crate::ERR_TYPE);
        };
        RAISE_SITES.with(|sites| {
            let mut sites = sites.borrow_mut();
            if sites.len() < TRACE {
                sites.push(site.to_bits());
            }
        });
        Ok(OK)
    })
}

/// Forgets sites that no raise took. The start of a run calls this, as the entries may move between runs.
pub(crate) fn forget_raise_site() {
    RAISE_SITES.with(|sites| sites.borrow_mut().clear());
}

/// Returns the site entry of funcref-table slot `index`, if a form registered one.
fn entry_of<'gc>(mc: &Mutation<'gc>, index: u32) -> Option<Value<'gc>> {
    let form = mc.form_of(index)?;
    let program = AnyVector::of(mc.host_root(form.root as usize)?)?;
    let sites = AnyVector::of(program.get(mc, form.sites as usize)?)?;
    let entry = sites.get(mc, (index - form.start) as usize)?;
    AnyVector::of(entry).map(|_| entry)
}

/// Returns the program vector of the form whose code `procedure` runs, if it is a closure of compiled code that a form
/// registered (`gcc_add_sites`). The in-runtime compile finds the constants of an imported procedure's inline template there.
pub(crate) fn program_of<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Value<'gc>> {
    let index = if let Some(closure) = procedure.downcast::<WasmClosure>(mc) {
        closure.func_idx(mc)
    } else {
        let closure = procedure.downcast::<WasmCaseClosure>(mc)?;
        let items = closure.clauses(mc)?.items(mc);
        if items.is_empty() {
            return None;
        }
        closure.table_base(mc).checked_add(items.get(0) as u32)?
    };
    let form = mc.form_of(index)?;
    mc.host_root(form.root as usize)
}

/// Returns the site entry of the function that `procedure` runs, if it is a closure of compiled code.
fn function_entry<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Value<'gc>> {
    if let Some(closure) = procedure.downcast::<WasmClosure>(mc) {
        return entry_of(mc, closure.func_idx(mc));
    }
    let closure = procedure.downcast::<WasmCaseClosure>(mc)?;
    let items = closure.clauses(mc)?.items(mc);
    if items.is_empty() {
        return None;
    }
    entry_of(mc, closure.table_base(mc).checked_add(items.get(0) as u32)?)
}

/// One level of a site entry.
#[derive(Clone, Copy)]
struct Level<'gc> {
    name: Value<'gc>,
    source: Value<'gc>,
    offset: u32,
    /// `-1` if inlined, else `count << 1 | rest`.
    arity: i64,
}

/// Returns the levels of site entry `entry`, innermost first.
fn levels_of<'gc>(mc: &Mutation<'gc>, entry: Value<'gc>, levels: &mut Vec<Level<'gc>>) {
    let Some(items) = AnyVector::of(entry) else { return };
    let len = items.len(mc) / LEVEL_ITEMS;
    for level in 0..len {
        let at = level * LEVEL_ITEMS;
        let item = |index: usize| items.get(mc, at + index).unwrap_or(Value::FALSE);
        let offset = item(2).as_fixnum().and_then(|offset| u32::try_from(offset).ok()).unwrap_or(0);
        let arity = item(3).as_fixnum().unwrap_or(INLINED);
        levels.push(Level { name: item(0), source: item(1), offset, arity });
    }
}

/// Appends the levels of operation `at` of `code`, innermost first. Adds none if no source describes the code.
fn levels_of_lite<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, LiteCode>, at: usize, levels: &mut Vec<Level<'gc>>) {
    let Some(body) = code.body(mc) else { return };
    let Some(sites) = &body.sites else { return };
    let items = code.items(mc);
    let value = |number: u16| items.get(sites.values as usize + number as usize);
    let row = sites.row(u32::try_from(at).unwrap_or(u32::MAX));
    let (mut source, mut offset, mut inlined) = (row.source, row.offset, row.inlined);
    while let Some(call) = (inlined as usize).checked_sub(1).and_then(|index| sites.inlined.get(index)) {
        levels.push(Level { name: value(call.name), source: value(source), offset, arity: INLINED });
        (source, offset, inlined) = (call.source, call.offset, call.outer);
    }
    // The clauses are in the order of their operations.
    let clause = body.clauses.iter().rfind(|clause| clause.entry as usize <= at);
    let arity = clause.map_or(0, |clause| (i64::from(clause.required) + i64::from(clause.optional)) << 1 | i64::from(clause.rest));
    levels.push(Level { name: value(LiteSites::NAME), source: value(source), offset, arity });
}

/// Returns the level of the definition of `procedure`, if a source describes its code.
fn definition<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Level<'gc>> {
    let mut levels = Vec::new();
    if let Some(closure) = procedure.downcast::<LiteClosure>(mc) {
        let code = closure.code(mc)?;
        levels_of_lite(mc, code, 0, &mut levels);
        let sites = code.body(mc)?.sites.as_ref()?;
        let source = code.items(mc).get(sites.values as usize + LiteSites::SOURCE as usize);
        return Some(Level { source, offset: sites.offset, ..levels.pop()? });
    }
    levels_of(mc, function_entry(mc, procedure)?, &mut levels);
    levels.pop()
}

/// What the runtime knows about compiled code, for [`Reports`].
#[derive(Clone, Copy, Debug, Default)]
pub struct WasmCode;

impl<'gc> CodeInfo<'gc> for WasmCode {
    fn procedure_name(self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Symbol<'gc>> {
        Symbol::of(definition(mc, procedure)?.name)
    }

    fn procedure_arity(self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<ExpectedArity> {
        if let Some(closure) = procedure.downcast::<WasmClosure>(mc) {
            return Some(expected_of(closure.arity(mc)));
        }
        // A `case-lambda` takes what any of its clauses takes
        let mut shapes = Vec::new();
        if let Some(closure) = procedure.downcast::<LiteClosure>(mc) {
            for clause in &closure.code(mc)?.body(mc)?.clauses {
                shapes.push(Shape { required: clause.required.into(), optional: clause.optional.into(), rest: clause.rest });
            }
        } else {
            let closure = procedure.downcast::<WasmCaseClosure>(mc)?;
            let items = closure.clauses(mc)?.items(mc);
            for index in 0..items.len() {
                shapes.push(shape_of((items.get(index) >> 32) as u32));
            }
        }
        if let [only] = shapes[..] {
            return Some(ExpectedArity::from(only));
        }
        Some(Shape::union(&shapes))
    }

    fn is_procedure(self, mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
        value.downcast::<WasmClosure>(mc).is_some()
            || value.downcast::<WasmCaseClosure>(mc).is_some()
            || value.downcast::<WasmContinuation>(mc).is_some()
            || value.downcast::<LiteClosure>(mc).is_some()
    }

    fn object_name(self, mc: &Mutation<'gc>, value: Value<'gc>) -> Option<&'static str> {
        if value.downcast::<WasmClosure>(mc).is_some() || value.downcast::<WasmCaseClosure>(mc).is_some() || value.downcast::<LiteClosure>(mc).is_some() {
            Some("procedure")
        } else if value.downcast::<WasmContinuation>(mc).is_some() {
            Some("continuation")
        } else if value.downcast::<WasmCoroutine>(mc).is_some() {
            Some("coroutine")
        } else {
            None
        }
    }

    fn locate(self, mc: &Mutation<'gc>, code: Value<'gc>, at: usize, entries: &mut Vec<Entry<'gc>>) {
        let mut levels = Vec::new();
        match code.downcast::<LiteCode>(mc) {
            Some(code) => levels_of_lite(mc, code, at, &mut levels),
            None => levels_of(mc, code, &mut levels),
        }
        for level in levels {
            entries.push(Entry { name: level.name, source: level.source, offset: level.offset, inlined: level.arity == INLINED, gap: false });
        }
    }

    fn intrinsic_name(self, number: u16) -> Option<&'static str> {
        Some(Intrinsic::from_u16(number)?.name())
    }

    fn intrinsic_arity(self, number: u16) -> Option<ExpectedArity> {
        Some(Intrinsic::from_u16(number)?.def().expected_arity())
    }

    fn host_arity(self, number: u16) -> Option<ExpectedArity> {
        Some(crate::compile::hosts().def(number)?.arity)
    }
}

/// Returns the shape of arity word `arity`.
fn shape_of(arity: u32) -> Shape {
    Shape {
        required: u64::from(arity & ARITY_REQUIRED_MASK),
        optional: u64::from((arity >> ARITY_OPTIONAL_SHIFT) & ARITY_OPTIONAL_MASK),
        rest: arity & ARITY_REST != 0,
    }
}

/// Returns the arguments that a closure with arity word `arity` takes.
fn expected_of(arity: u32) -> ExpectedArity {
    let required = arity & ARITY_REQUIRED_MASK;
    let optional = (arity >> ARITY_OPTIONAL_SHIFT) & ARITY_OPTIONAL_MASK;
    if arity & ARITY_REST != 0 {
        ExpectedArity::AtLeast(required)
    } else if optional > 0 {
        ExpectedArity::Range { min: required, max: required + optional }
    } else {
        ExpectedArity::Exactly(required)
    }
}

/// The call trace that a raise records, as `(code, at)` pairs of [`Reports`]: a site entry and `0` for each call, or the code and the
/// operation in the lite tier, `#t #t` for a gap, and a trailing `#f` when the trace was cut at [`TRACE`] calls.
pub(in crate::coroutines) struct Trace<'gc> {
    values: Vec<Value<'gc>>,
    calls: usize,
}

impl<'gc> Trace<'gc> {
    pub(in crate::coroutines) fn new() -> Self {
        Trace { values: Vec::new(), calls: 0 }
    }

    /// Returns whether `held`, what an error object or a raise has as its trace, is a recorded one. Calls that wait for the first raise
    /// are a list, and `#f` stands for none.
    pub(in crate::coroutines) fn is_recorded(held: Value<'gc>) -> bool {
        held != Value::FALSE && Pair::of(held).is_none()
    }

    /// Returns the trace as a vector. With `complete` false, it says that calls are missing at its end.
    pub(in crate::coroutines) fn finish(mut self, mc: &Mutation<'gc>, complete: bool) -> Result<Value<'gc>, i32> {
        if !complete {
            self.values.push(Value::FALSE);
        }
        Ok(Vectors::new(mc).immutable_from_slice(&self.values).map_err(code)?.value(mc))
    }

    /// Adds a call at `entry`, a site entry, or operation `at` of `entry`, code of the lite tier. Returns `false` when the trace is
    /// full.
    pub(in crate::coroutines) fn call(&mut self, entry: Value<'gc>, at: usize) -> bool {
        if self.calls >= TRACE {
            return false;
        }
        self.values.extend([entry, Value::fixnum(at as i64).unwrap_or(Value::FALSE)]);
        self.calls += 1;
        true
    }

    /// Adds `calls`, the list that an error object was made with. Returns `false` if it has more calls than a trace holds.
    pub(in crate::coroutines) fn given(&mut self, mc: &Mutation<'gc>, calls: Value<'gc>) -> Result<bool, i32> {
        let not_inlined = Value::fixnum(0).unwrap_or(Value::FALSE);
        for call in Entry::of_calls(mc, calls).map_err(|fault| fault.code())? {
            if call.gap {
                self.gap();
                continue;
            }
            let line = Value::fixnum(i64::from(call.offset)).unwrap_or(Value::FALSE);
            let entry = Vectors::new(mc).immutable_from_slice(&[call.name, call.source, line, not_inlined]).map_err(code)?;
            self.call(entry.value(mc), 0);
        }
        Ok(Pairs::new(mc).list_len(calls).is_some_and(|length| length <= TRACE as u64))
    }

    /// Adds a gap, unless one is last. Returns `false` when the trace is full.
    pub(in crate::coroutines) fn gap(&mut self) -> bool {
        if self.values.len() >= 2 && self.values[self.values.len() - 2] == Value::TRUE {
            return true;
        }
        if self.calls >= TRACE {
            return false;
        }
        self.values.extend([Value::TRUE, Value::TRUE]);
        self.calls += 1;
        true
    }
}

/// A program's records: the segment words, the slots in use, and the byte offset of the top record.
struct Program<'gc> {
    words: &'gc [Cell<u64>],
    top: usize,
    frame: usize,
    /// The coroutine that runs the program, `#f` for the main program.
    owner: Value<'gc>,
}

impl Stacks {
    /// Returns the records of the running program.
    fn running_program<'gc>(&self, mc: &Mutation<'gc>) -> Result<Program<'gc>, i32> {
        let (words, top) = self.running(mc)?;
        Ok(Program { words, top, frame: self.window.frame.get(), owner: Value::from_bits(self.current) })
    }

    /// Returns the records of `owner`, a coroutine or `#f` for the main program, while it is away.
    fn away_program<'gc>(&self, mc: &Mutation<'gc>, owner: Value<'gc>) -> Result<Program<'gc>, i32> {
        let (segment, top) = self.place(mc, owner).ok_or(crate::ERR_INVALID_ARG)?;
        let words = segment.item_slots::<slot::u64>(mc).words();
        let frame = match owner.downcast::<WasmCoroutine>(mc) {
            Some(co) => co.frame(mc) as usize,
            None => self.main_frame,
        };
        Ok(Program { words, top, frame, owner })
    }

    /// Records the call trace of the raise `jump`, which goes to `landing`. An error object gets it when it is raised for the first
    /// time, unless `landing` is a guard that opts out. Calls that the error object was made with come first. For any other value,
    /// `jump` gets it, unless `landing` is a guard whose handler has no use for it, so that such a catch costs nothing. Takes the site
    /// that compiled code gave for the raise.
    pub(super) fn trace_raise<'gc>(&self, mc: &Mutation<'gc>, jump: Gc<'gc, WasmJump>, landing: &Landing<'gc>) -> Result<(), i32> {
        let sites = RAISE_SITES.with(|sites| std::mem::take(&mut *sites.borrow_mut()));
        let condition = jump.target(mc).downcast::<Condition>(mc);
        let given = match condition {
            Some(condition) => condition.trace(mc),
            None => jump.trace(mc),
        };
        if Trace::is_recorded(given) {
            return Ok(());
        }
        if let Landing::Guard { traces, .. } = landing {
            let recorded = match traces {
                Traces::None => false,
                Traces::Errors => condition.is_some(),
                Traces::All => true,
            };
            if !recorded {
                return Ok(());
            }
        }
        let mut trace = Trace::new();
        let mut complete = true;
        if given != Value::FALSE {
            complete = trace.given(mc, given)?;
        }
        for site in sites {
            let site = Value::from_bits(site);
            if complete && AnyVector::of(site).is_some() {
                complete = trace.call(site, 0);
            }
        }
        if complete {
            complete = self.trace_programs(mc, &mut trace)?;
        }
        let made = trace.finish(mc, complete)?;
        match condition {
            Some(condition) => condition.set_trace(mc, made),
            None => jump.set_trace(mc, made),
        }
        Ok(())
    }

    /// Adds the calls of the running program to `trace`, then those of the programs that resumed it. Returns `false` if the
    /// trace filled up first.
    fn trace_programs<'gc>(&self, mc: &Mutation<'gc>, trace: &mut Trace<'gc>) -> Result<bool, i32> {
        let mut program = self.running_program(mc)?;
        loop {
            let mut frames = Frames::new(program.words, program.top, program.frame);
            let header = loop {
                // A trace is a report: a stack it cannot read ends it, and the raise goes on.
                let Ok(found) = frames.read(mc) else { return Ok(true) };
                let header = found.header;
                frames.down(mc, &found);
                mc.spend_work(1).map_err(code)?;
                if header.kind.is_bottom() {
                    break header;
                }
                // The record of a form stands for no call.
                if header.kind == RecordKind::Form {
                    continue;
                }
                if header.tail && !trace.gap() {
                    return Ok(false);
                }
                if let Some(entry) = entry_of(mc, header.resume)
                    && !trace.call(entry, 0)
                {
                    return Ok(false);
                }
            };
            if header.kind != RecordKind::Start {
                return Ok(true);
            }
            let Some(co) = program.owner.downcast::<WasmCoroutine>(mc) else { return Ok(true) };
            let Ok(resumer) = self.away_program(mc, co.resumer(mc)) else { return Ok(true) };
            program = resumer;
        }
    }

    /// Returns the levels of the program that `owner` runs, `#f` for the main program, innermost first, skipping `skip` and
    /// keeping at most `keep`. For the running program, the request itself is level 0. `request` describes it.
    fn levels<'gc>(&self, mc: &Mutation<'gc>, owner: Value<'gc>, request: &Request<'gc>, skip: usize, keep: usize) -> Result<Vec<Found<'gc>>, i32> {
        let running = owner.to_bits() == self.current;
        let mut walk = Walk { found: Vec::new(), skip, keep, seen: 0, gap: false };
        // A coroutine that has ended has no stack.
        if owner.downcast::<WasmCoroutine>(mc).is_some_and(|co| co.segment(mc) == Value::FALSE) {
            return Ok(walk.found);
        }
        let program = if running {
            if !walk.add(Found::Request(request.name)) {
                return Ok(walk.found);
            }
            if request.tail {
                if !walk.add(Found::Gap) {
                    return Ok(walk.found);
                }
            } else {
                let mut levels = Vec::new();
                levels_of(mc, request.site, &mut levels);
                for level in levels {
                    if !walk.add(Found::Code(level)) {
                        return Ok(walk.found);
                    }
                }
            }
            if let Some(calls) = request.calls {
                return walk.lite(mc, calls);
            }
            self.running_program(mc)?
        } else {
            let away = self.away_program(mc, owner)?;
            if request.calls.is_some() {
                // A new coroutine has made no call.
                if owner.downcast::<WasmCoroutine>(mc).is_some_and(|co| co.state(mc) == crate::CORO_NEW) {
                    return Ok(walk.found);
                }
                return walk.lite(mc, Calls::waiting(away.words, away.top));
            }
            away
        };
        let mut frames = Frames::new(program.words, program.top, program.frame);
        loop {
            let found = frames.read(mc)?;
            let header = found.header;
            frames.down(mc, &found);
            mc.spend_work(STEP_WORK).map_err(code)?;
            if header.kind.is_bottom() {
                return Ok(walk.found);
            }
            // The record of a form stands for no call.
            if header.kind == RecordKind::Form {
                continue;
            }
            if header.tail && !walk.add(Found::Gap) {
                return Ok(walk.found);
            }
            if let Some(entry) = entry_of(mc, header.resume) {
                let mut levels = Vec::new();
                levels_of(mc, entry, &mut levels);
                for level in levels {
                    if !walk.add(Found::Code(level)) {
                        return Ok(walk.found);
                    }
                }
            }
        }
    }
}

/// A request that inspects the stack: its name for level 0, where compiled code made it, and how.
pub(in crate::coroutines) struct Request<'gc> {
    pub(in crate::coroutines) name: &'static str,
    /// The site entry of the request, for a request of compiled code that is not in tail position.
    pub(in crate::coroutines) site: Value<'gc>,
    pub(in crate::coroutines) tail: bool,
    /// The calls of the running program, for a request of the lite tier. The first one is that of the request, unless it is in tail
    /// position.
    pub(in crate::coroutines) calls: Option<Calls<'gc>>,
}

/// One level of a stack, as `debug-info` and `debug-traceback` see it.
#[derive(Clone, Copy)]
enum Found<'gc> {
    /// The request itself.
    Request(&'static str),
    /// A procedure, compiled or inlined.
    Code(Level<'gc>),
    /// Frames that tail calls replaced.
    Gap,
}

/// Collects levels: skips the first `skip`, keeps at most `keep`, and makes one gap of gaps in a row.
struct Walk<'gc> {
    found: Vec<Found<'gc>>,
    skip: usize,
    keep: usize,
    seen: usize,
    gap: bool,
}

impl<'gc> Walk<'gc> {
    /// Adds `level`. Returns `true` if more are needed.
    fn add(&mut self, level: Found<'gc>) -> bool {
        let gap = matches!(level, Found::Gap);
        if gap && self.gap {
            return true;
        }
        self.gap = gap;
        if self.seen >= self.skip {
            self.found.push(level);
        }
        self.seen += 1;
        self.found.len() < self.keep
    }

    /// Adds the levels of `calls`, and returns what was found.
    fn lite(mut self, mc: &Mutation<'gc>, mut calls: Calls<'gc>) -> Result<Vec<Found<'gc>>, i32> {
        while let Some(step) = calls.next(mc) {
            mc.spend_work(STEP_WORK).map_err(code)?;
            let mut levels = Vec::new();
            match step {
                Step::Gap => {
                    if !self.add(Found::Gap) {
                        return Ok(self.found);
                    }
                }
                Step::Call(code, at) => levels_of_lite(mc, code, at, &mut levels),
            }
            for level in levels {
                if !self.add(Found::Code(level)) {
                    return Ok(self.found);
                }
            }
        }
        Ok(self.found)
    }
}

/// Runs `debug-info` (`kind` without `TRACEBACK`) or `debug-traceback` on the top `count` slots below `sp`, deepest
/// first, and pops them. With `TAIL`, the request replaced the frame that made it; otherwise `site` is the site entry where
/// that frame made it. Returns the value, or `VALUES` with several on the stack in their place, or [`ERROR_SENTINEL`] with the
/// fault in the last-error word.
pub fn debug(kind: u32, count: u32, site: u64) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let count = count as usize;
        let mut popped = false;
        let result = arena.mutate(|mc| {
            let (segment, first) = stacks.arguments(mc, count).map_err(|_| Fault::Malformed)?;
            let words = segment.item_slots::<slot::u64>(mc).words();
            let slots = words.get(first..first + count).ok_or(Fault::Malformed)?;
            let mut args = Vec::with_capacity(count);
            for word in slots {
                args.push(Value::from_bits(word.get()));
            }
            let name = if kind & TRACEBACK != 0 {
                "traceback"
            } else {
                "info"
            };
            let request = Request { name, site: Value::from_bits(site), tail: kind & TAIL != 0, calls: None };
            let inspect = Inspect { mc, stacks, request };
            let values = if kind & TRACEBACK != 0 {
                vec![inspect.traceback(&args)?]
            } else {
                inspect.info(&args)?
            };
            if let [value] = values[..] {
                return Ok(value.to_bits());
            }
            stacks.pop(count);
            popped = true;
            stacks.put(mc, values.len(), values.iter().copied()).map_err(status_fault)?;
            Ok(Value::VALUES.to_bits())
        });
        if !popped {
            stacks.pop(count);
        }
        match result {
            Ok(bits) => {
                set_last_error(OK);
                bits
            }
            Err(fault) => {
                crate::intrinsics::report_fault(fault);
                ERROR_SENTINEL
            }
        }
    })
}

/// A `debug-info` or `debug-traceback` request of the running program.
pub(in crate::coroutines) struct Inspect<'m, 'gc> {
    pub(in crate::coroutines) mc: &'m Mutation<'gc>,
    pub(in crate::coroutines) stacks: &'m Stacks,
    pub(in crate::coroutines) request: Request<'gc>,
}

impl<'gc> Inspect<'_, 'gc> {
    /// Runs `(debug-info [co] level options)` or `(debug-info procedure options)`.
    pub(in crate::coroutines) fn info(&self, args: &[Value<'gc>]) -> Result<Vec<Value<'gc>>, Fault> {
        let mc = self.mc;
        let (Some(&first), Some(&last)) = (args.first(), args.last()) else { return Err(Fault::Arity) };
        if args.len() < 2 || args.len() > 3 {
            return Err(Fault::Arity);
        }
        let options = letters(mc, last)?;
        let mut values = Vec::with_capacity(options.len() + 1);
        if args.len() == 3 {
            let owner = coroutine_owner(mc, self.stacks, first).ok_or(Fault::WrongType)?;
            let level = level_of(args[1])?;
            let found = self.stacks.levels(mc, owner, &self.request, level, 1).map_err(fault_of_status)?;
            describe(mc, found.first(), &options, &mut values)?;
        } else if let Some(at) = first.as_fixnum() {
            let level = usize::try_from(at).map_err(|_| Fault::OutOfRange)?;
            let found = self.stacks.levels(mc, Value::from_bits(self.stacks.current), &self.request, level, 1).map_err(fault_of_status)?;
            describe(mc, found.first(), &options, &mut values)?;
        } else {
            procedure(mc, first, &options, &mut values)?;
        }
        Ok(values)
    }

    /// Runs `(debug-traceback [co] [message [level]])`.
    pub(in crate::coroutines) fn traceback(&self, args: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
        let mc = self.mc;
        let strings = Strings::new(mc);
        let running = Value::from_bits(self.stacks.current);
        let (owner, mut at) = match args.first().and_then(|&first| coroutine_owner(mc, self.stacks, first)) {
            Some(owner) => (owner, 1),
            None => (running, 0),
        };
        let newline = string::from_str(&strings, "\n")?;
        let mut parts = Vec::new();
        if at < args.len() {
            let message = args[at];
            if let Some(message) = strings.string(message) {
                parts.extend([message, newline]);
            } else if message != Value::NIL {
                return Err(Fault::WrongType);
            }
            at += 1;
        }
        let first = if at < args.len() {
            level_of(args[at])?
        } else if owner == running {
            1
        } else {
            0
        };
        if at + 1 < args.len() {
            return Err(Fault::Arity);
        }
        let found = self.stacks.levels(mc, owner, &self.request, first, TRACE + 1).map_err(fault_of_status)?;
        for level in found.iter().take(TRACE) {
            let level = match level {
                Found::Request(_) => continue,
                Found::Gap => {
                    parts.extend([string::from_str(&strings, GAP)?, newline]);
                    continue;
                }
                Found::Code(level) => level,
            };
            let (file, line) = Reports(mc, WasmCode).place(level.source, level.offset);
            let mut head = file.unwrap_or_else(|| "?".to_string());
            if line > 0 {
                head.push(':');
                head.push_str(&line.to_string());
            }
            if let Some(name) = Symbol::of(level.name) {
                head.push_str(" function ");
                parts.extend([string::from_str(&strings, &head)?, name.name(mc), newline]);
            } else {
                parts.extend([string::from_str(&strings, &head)?, newline]);
            }
        }
        if found.len() > TRACE {
            parts.extend([string::from_str(&strings, "...")?, newline]);
        }
        Ok(string::concat_all(&strings, &parts)?.value())
    }
}

/// Returns `value` as the program it names for a stack walk: a coroutine of the runtime, or `#f` for the main program when
/// `value` is the handle that `co/running` gives for it.
fn coroutine_owner<'gc>(mc: &Mutation<'gc>, stacks: &Stacks, value: Value<'gc>) -> Option<Value<'gc>> {
    if value.downcast::<WasmCoroutine>(mc).is_some() {
        if value.to_bits() == stacks.main_coro {
            return Some(Value::FALSE);
        }
        return Some(value);
    }
    None
}

/// Returns the fault for a status of a stack walk.
fn fault_of_status(status: i32) -> Fault {
    if status == crate::ERR_OUT_OF_WORK {
        Fault::OutOfFuel
    } else if status == crate::ERR_OUT_OF_MEMORY {
        Fault::OutOfMemory
    } else {
        Fault::Malformed
    }
}

/// Parses a non-negative fixnum stack level.
fn level_of(value: Value<'_>) -> Result<usize, Fault> {
    let level = value.as_fixnum().ok_or(Fault::WrongType)?;
    usize::try_from(level).map_err(|_| Fault::OutOfRange)
}

/// Parses `options` into unique option bytes from `s`, `l`, `n` and `a`.
fn letters<'gc>(mc: &Mutation<'gc>, options: Value<'gc>) -> Result<Vec<u8>, Fault> {
    let strings = Strings::new(mc);
    let options = strings.string(options).ok_or(Fault::WrongType)?;
    // A string longer than 4 bytes repeats or holds a letter that is no option, so it is refused before it is copied.
    if string::byte_len(&strings, options) > 4 {
        return Err(Fault::OutOfRange);
    }
    let text = string::to_string(&strings, options);
    let mut letters = Vec::with_capacity(text.len());
    for letter in text.bytes() {
        if !b"slna".contains(&letter) || letters.contains(&letter) {
            return Err(Fault::OutOfRange);
        }
        letters.push(letter);
    }
    Ok(letters)
}

/// Appends the `debug-info` values of `level`, or `#nil` for each past the stack, to `values`.
fn describe<'gc>(mc: &Mutation<'gc>, level: Option<&Found<'gc>>, options: &[u8], values: &mut Vec<Value<'gc>>) -> Result<(), Fault> {
    let strings = Strings::new(mc);
    for &option in options {
        match (level, option) {
            (None | Some(Found::Gap), b'a') => values.extend([Value::NIL, Value::NIL]),
            (None, _) => values.push(Value::NIL),
            (Some(Found::Gap), b's') => values.push(string::from_str(&strings, GAP)?.value()),
            (Some(Found::Gap), b'l') => values.push(number(-1)),
            (Some(Found::Gap), _) => values.push(Value::NIL),
            (Some(Found::Request(_)), b's') => values.push(string::from_str(&strings, "[native]")?.value()),
            (Some(Found::Request(_)), b'l') => values.push(number(-1)),
            (Some(Found::Request(name)), b'n') => values.push(string::from_str(&strings, name)?.value()),
            (Some(Found::Request(_)), b'a') => values.extend([number(0), Value::TRUE]),
            (Some(Found::Request(_)), _) => values.push(Value::NIL),
            (Some(Found::Code(level)), b's') => values.push(file(mc, Reports(mc, WasmCode).place(level.source, level.offset).0)?),
            (Some(Found::Code(level)), b'l') => values.push(line(Reports(mc, WasmCode).place(level.source, level.offset).1)),
            (Some(Found::Code(level)), b'n') => values.push(name(mc, level.name)),
            (Some(Found::Code(level)), b'a') => arity_values(level.arity, values),
            (Some(Found::Code(_)), _) => values.push(Value::NIL),
        }
    }
    Ok(())
}

/// Appends the `debug-info` values of `procedure` to `values`. A procedure that is not compiled code reports source
/// `"[native]"` and line `-1`.
fn procedure<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>, options: &[u8], values: &mut Vec<Value<'gc>>) -> Result<(), Fault> {
    if !WasmCode.is_procedure(mc, procedure) {
        return Err(Fault::WrongType);
    }
    let strings = Strings::new(mc);
    let own = definition(mc, procedure);
    for &option in options {
        match (own, option) {
            (Some(level), b's') => values.push(file(mc, Reports(mc, WasmCode).place(level.source, level.offset).0)?),
            (Some(level), b'l') => values.push(line(Reports(mc, WasmCode).place(level.source, level.offset).1)),
            (Some(level), b'n') => values.push(name(mc, level.name)),
            (None, b's') => values.push(string::from_str(&strings, "[native]")?.value()),
            (None, b'l') => values.push(number(-1)),
            (None, b'n') => {
                let symbol = WasmCode.procedure_name(mc, procedure).map_or(Value::NIL, |symbol| symbol.value(mc));
                values.push(name(mc, symbol));
            }
            (_, b'a') => match procedure.downcast::<WasmClosure>(mc) {
                Some(closure) => {
                    let arity = closure.arity(mc);
                    let count = i64::from((arity & ARITY_REQUIRED_MASK) + ((arity >> ARITY_OPTIONAL_SHIFT) & ARITY_OPTIONAL_MASK));
                    arity_values(count << 1 | i64::from(arity & ARITY_REST != 0), values);
                }
                None => match own {
                    Some(level) => arity_values(level.arity, values),
                    None => values.extend([Value::NIL, Value::NIL]),
                },
            },
            (_, _) => values.push(Value::NIL),
        }
    }
    Ok(())
}

/// Appends the parameter count and the rest flag of arity item `arity`, or two `#nil`s for an inlined level.
fn arity_values<'gc>(arity: i64, values: &mut Vec<Value<'gc>>) {
    if arity == INLINED {
        values.extend([Value::NIL, Value::NIL]);
        return;
    }
    let more = if arity & 1 != 0 {
        Value::TRUE
    } else {
        Value::FALSE
    };
    values.extend([number(arity >> 1), more]);
}

/// Returns `file` as a string, or `"?"` if it is unknown.
fn file<'gc>(mc: &Mutation<'gc>, file: Option<String>) -> Result<Value<'gc>, Fault> {
    Ok(string::from_str(&Strings::new(mc), file.as_deref().unwrap_or("?"))?.value())
}

/// Returns `line` as a fixnum, or -1 if it is unknown (0).
fn line<'gc>(line: u32) -> Value<'gc> {
    if line == 0 {
        number(-1)
    } else {
        number(i64::from(line))
    }
}

/// Returns the symbol's name as a string, or `#nil` if `name` is not a symbol.
fn name<'gc>(mc: &Mutation<'gc>, name: Value<'gc>) -> Value<'gc> {
    Symbol::of(name).map_or(Value::NIL, |symbol| symbol.name(mc).value())
}

/// Returns the fixnum `number`.
fn number<'gc>(number: i64) -> Value<'gc> {
    Value::fixnum(number).unwrap_or(Value::NIL)
}

/// Returns the procedure name, or the name of the operation, that an error object blames: `error-object-who`.
pub fn error_who(err: u64) -> u64 {
    crate::with_mutation_u64(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(crate::ERR_TYPE)?;
        Reports(mc, WasmCode).who(condition).map_err(|fault| fault.code())
    })
}

/// Returns the call trace of an error object as `(name file line)` lists: `error-object-traceback`.
pub fn error_traceback(err: u64) -> u64 {
    crate::with_mutation_u64(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(crate::ERR_TYPE)?;
        Reports(mc, WasmCode).traceback(condition.trace(mc)).map_err(|fault| fault.code())
    })
}

/// Returns the calls that led to a raise that a run ended with, as [`error_traceback`] gives those of an error object. `raised` and
/// `trace` are what the run returned.
pub fn traceback(raised: u64, trace: u64) -> u64 {
    crate::with_mutation_u64(|mc| {
        let trace = Reports(mc, WasmCode).trace_of(Value::from_bits(raised), Value::from_bits(trace));
        Reports(mc, WasmCode).traceback(trace).map_err(|fault| fault.code())
    })
}

/// Returns the irritants of an error object as `error-object-irritants` gives them.
pub fn error_irritants(err: u64) -> u64 {
    crate::with_mutation_u64(|mc| {
        let condition = Value::from_bits(err).downcast::<Condition>(mc).ok_or(crate::ERR_TYPE)?;
        Ok(Reports(mc, WasmCode).irritants(condition))
    })
}
