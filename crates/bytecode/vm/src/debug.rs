//! Stack inspection requests `debug-info` and `debug-traceback` (modeled after Luau's `debug.info`
//! and `debug.traceback`).
//!
//! # Levels
//!
//! - Level 0 of the running task is the request itself (source `"[native]"`, line `-1`).
//! - Level 1 is the caller of the request, and subsequent levels walk up the call chain.
//! - Inlined procedures occupy their own levels (matching error tracebacks) with `#nil` for `a`.
//! - Level 0 of a suspended coroutine is its suspended procedure.
//! - Levels stay within the target task (parked frames, continuation chain, and prompt chains) and
//!   do not cross into its resumer.
//! - Tail-call-entered frames are followed by a gap level (source `"(...tail calls...)"`, line `-1`,
//!   other fields `#nil`). Tail-position requests produce a gap at level 1, except when invoked via
//!   the library wrappers `debug/info` and `debug/traceback`.
//!
//! # `debug-info`
//!
//! `(debug-info [co] level options)` or `(debug-info procedure options)` returns one value per
//! character in `options` (no duplicates allowed; out-of-range levels return `#nil`):
//!
//! - `s`: source filename, `"[native]"` for native/request frames, or `"?"` if unknown.
//! - `l`: active line number (or definition line for a procedure), or `-1` if unknown.
//! - `n`: procedure name string, or `#nil` for anonymous procedures and top-level code.
//! - `a`: two values: fixed+optional parameter count and variadic flag (`#t`/`#f`).
//!
//! Luau's `f` option (returning the closure) is intentionally omitted to prevent callers from
//! extracting unexported procedures off the stack.
//!
//! # `debug-traceback`
//!
//! `(debug-traceback [co] [message [level]])` formats an optional `message` line followed by one
//! `file:line function name` line per level from `level` (default `1` for the running task, `0` for
//! another coroutine), omitting unknown line numbers, anonymous names, and the request itself.
//! Tail-call gaps render as `(...tail calls...)`.

use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbol;

use crate::report::GAP;
use crate::frame::{Caller, Link, Linkage, Shape};
use crate::outer::Then;
use crate::objects::{BytecodeFields, Closure, ClosureFields, FramesFields, KeywordProcedure, KeywordProcedureFields, PromptFields, Task, TaskFields};
use crate::passed::Passed;
use crate::report::{self, Entry, Reports, VmCode, VmReports};
use crate::segments::Chains;
use crate::{ExpectedArity, Fault};
use crate::equal::STEP_WORK;
use crate::coroutine::Coroutine;
use crate::prompts::Delimited;

/// One level of a task's stack.
enum Level<'gc> {
    /// The request itself.
    Request(&'static str),
    /// Compiled or inlined procedure (`closure` is `#nil` when inlined).
    Code { closure: Value<'gc>, entry: Entry<'gc> },
    /// Omitted caller frames replaced by tail calls.
    Gap,
}

/// Stack-level collector that skips the first `skip` levels and retains up to `keep`.
struct Walk<'gc> {
    levels: Vec<Level<'gc>>,
    skip: usize,
    keep: usize,
    seen: usize,
    /// Coalesces consecutive tail-call gaps.
    gap: bool,
    /// Whether the walk starts at the request itself.
    running: bool,
    /// Whether the request replaced the frame that made it.
    replaced: bool,
}

impl<'gc> Walk<'gc> {
    fn new(running: bool, replaced: bool, skip: usize, keep: usize) -> Self {
        Walk { levels: Vec::new(), skip, keep, seen: 0, gap: false, running, replaced }
    }

    /// Records `level` and returns `true` if more levels are needed.
    fn add(&mut self, level: Level<'gc>) -> bool {
        let gap = matches!(level, Level::Gap);
        if gap && self.gap {
            return true;
        }
        self.gap = gap;
        if self.seen >= self.skip {
            self.levels.push(level);
        }
        self.seen += 1;
        self.levels.len() < self.keep
    }

    /// Records inlined and outer levels for `closure` at `pc`, plus a tail-call gap if `tail` is set. Returns `true` if more levels are needed.
    fn frame(&mut self, mc: &Mutation<'gc>, closure: Value<'gc>, pc: usize, tail: bool) -> bool {
        let Some(code) = closure.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)) else { return true };
        let mut entries = Vec::new();
        VmReports(mc).located(code, pc, &mut entries);
        for entry in entries {
            let closure = if entry.inlined {
                Value::NIL
            } else {
                closure
            };
            if !self.add(Level::Code { closure, entry }) {
                return false;
            }
        }
        !tail || self.add(Level::Gap)
    }

    /// Collects up to `self.keep` levels of `task` (innermost first) across parked frames, `task.chain`, and prompt chains.
    fn levels(mut self, mc: &Mutation<'gc>, task: Gc<'gc, Task>, name: &'static str) -> Result<Vec<Level<'gc>>, Fault> {
        if (self.running && !self.add(Level::Request(name))) || (self.replaced && !self.add(Level::Gap)) || !self.parked(mc, task)? || !self.chained(mc, task.chain(mc))? {
            return Ok(self.levels);
        }
        for entry in Delimited(mc).each(task.prompts(mc)) {
            if !self.chained(mc, entry?.0.chain(mc))? {
                break;
            }
        }
        Ok(self.levels)
    }

    /// Walks parked frames of `task`; returns `true` if more levels are needed.
    fn parked(&mut self, mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Result<bool, Fault> {
        let (true, Some(segment)) = (Coroutine(task).is_parked(mc), task.segment(mc)) else { return Ok(true) };
        let slots = segment.slots(mc);
        let (fp, pc) = (task.park_fp(mc) as usize, task.park_pc(mc) as usize);
        if fp >= slots.len() {
            return Ok(true);
        }
        let link = Linkage(mc).link_at(slots, fp)?;
        if !self.frame(mc, slots.get(fp), pc, link.tail) {
            return Ok(false);
        }
        for caller in Linkage(mc).callers(slots, task.base(mc) as usize, fp, link) {
            let Caller { at, pc, link } = caller?;
            mc.spend_work(STEP_WORK)?;
            if !self.frame(mc, slots.get(at), pc, link.tail) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Walks continuation records in `chain`; returns `true` if more levels are needed.
    fn chained(&mut self, mc: &Mutation<'gc>, chain: Value<'gc>) -> Result<bool, Fault> {
        for record in Chains(mc).records(chain) {
            mc.spend_work(STEP_WORK)?;
            // A one-shot record whose segment was reclaimed has no remaining frames.
            let Some(segment) = record.segment(mc) else { return Ok(true) };
            let link = Link::of(record.link(mc)).ok_or(Fault::Malformed)?;
            // Link of the frame above this record; if `tail` is set, that caller frame was replaced by a tail-position request.
            if link.tail && !self.add(Level::Gap) {
                return Ok(false);
            }
            let slots = segment.slots(mc);
            for caller in Linkage(mc).callers(slots, record.start(mc) as usize, record.end(mc) as usize, link) {
                let Caller { at, pc, link } = caller?;
                mc.spend_work(STEP_WORK)?;
                if !self.frame(mc, slots.get(at), pc, link.tail) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

/// A `debug-info` or `debug-traceback` request of the task `running`. `replaced` is `true` if the request was invoked in tail position.
#[derive(Clone, Copy)]
pub(crate) struct Inspect<'m, 'gc> {
    pub(crate) mc: &'m Mutation<'gc>,
    pub(crate) running: Gc<'gc, Task>,
    pub(crate) replaced: bool,
}

impl<'gc> Inspect<'_, 'gc> {
    /// Runs `(debug-info ...)` for the task `running`.
    ///
    /// `replaced` is `true` if the request was invoked in tail position.
    pub(crate) fn info(self, args: Passed<'gc>) -> Result<Then<'gc>, Fault> {
        let (mc, running, replaced) = (self.mc, self.running, self.replaced);
        let count = args.len(mc).ok_or(Fault::Malformed)?;
        let first = args.get(mc, 0)?;
        let options = self.letters(args.get(mc, usize::try_from(count - 1).map_err(|_| Fault::Malformed)?)?)?;
        let mut values = Vec::with_capacity(options.len() + 1);
        if count == 3 {
            let task = Coroutine::task_of(mc, first).ok_or(Fault::WrongType)?;
            let level = Self::level(args.get(mc, 1)?)?;
            let levels = Walk::new(task == running, task == running && replaced, level, 1).levels(mc, task, "info")?;
            self.describe(levels.first(), &options, &mut values)?;
        } else if let Some(at) = first.as_fixnum() {
            let level = usize::try_from(at).map_err(|_| Fault::OutOfRange)?;
            let levels = Walk::new(true, replaced, level, 1).levels(mc, running, "info")?;
            self.describe(levels.first(), &options, &mut values)?;
        } else {
            self.procedure(first, &options, &mut values)?;
        }
        if let [value] = values[..] {
            return Ok(Then::Return(value));
        }
        Ok(Then::ReturnValues(Pairs::new(mc).list(&values)?))
    }

    /// Runs `(debug-traceback ...)` for the task `running`.
    ///
    /// `replaced` is `true` if the request was invoked in tail position. Concatenates arena strings without copying and caps output at [`report::TRACE`] levels (appending `...` if truncated).
    pub(crate) fn traceback(self, args: Passed<'gc>) -> Result<Then<'gc>, Fault> {
        let (mc, running, replaced) = (self.mc, self.running, self.replaced);
        let strings = Strings::new(mc);
        let count = usize::try_from(args.len(mc).ok_or(Fault::Malformed)?).map_err(|_| Fault::Malformed)?;
        let (task, mut at) = match count {
            0 => (running, 0),
            _ => match Coroutine::task_of(mc, args.get(mc, 0)?) {
                Some(task) => (task, 1),
                None => (running, 0),
            },
        };
        let newline = string::from_str(&strings, "\n")?;
        let mut parts = Vec::new();
        if at < count {
            let message = args.get(mc, at)?;
            if let Some(message) = strings.string(message) {
                parts.extend([message, newline]);
            } else if message != Value::NIL {
                return Err(Fault::WrongType);
            }
            at += 1;
        }
        let first = if at < count {
            Self::level(args.get(mc, at)?)?
        } else if task == running {
            1
        } else {
            0
        };
        if at + 1 < count {
            return Err(Fault::Arity);
        }
        let levels = Walk::new(task == running, task == running && replaced, first, report::TRACE + 1).levels(mc, task, "traceback")?;
        for level in levels.iter().take(report::TRACE) {
            let entry = match level {
                Level::Request(_) => continue,
                Level::Gap => {
                    parts.extend([string::from_str(&strings, GAP)?, newline]);
                    continue;
                }
                Level::Code { entry, .. } => entry,
            };
            let (file, line) = Reports(mc, VmCode).place(entry.source, entry.offset);
            let mut head = file.unwrap_or_else(|| "?".to_string());
            if line > 0 {
                head.push(':');
                head.push_str(&line.to_string());
            }
            if let Some(name) = Symbol::of(entry.name) {
                head.push_str(" function ");
                parts.extend([string::from_str(&strings, &head)?, name.name(mc), newline]);
            } else {
                parts.extend([string::from_str(&strings, &head)?, newline]);
            }
        }
        if levels.len() > report::TRACE {
            parts.extend([string::from_str(&strings, "...")?, newline]);
        }
        Ok(Then::Return(string::concat_all(&strings, &parts)?.value()))
    }

    /// Parses a non-negative fixnum stack level.
    fn level(value: Value<'_>) -> Result<usize, Fault> {
        let level = value.as_fixnum().ok_or(Fault::WrongType)?;
        usize::try_from(level).map_err(|_| Fault::OutOfRange)
    }

    /// Parses `options` into unique option bytes from `s`, `l`, `n`, `a`.
    fn letters(self, options: Value<'gc>) -> Result<Vec<u8>, Fault> {
        let mc = self.mc;
        let strings = Strings::new(mc);
        let options = strings.string(options).ok_or(Fault::WrongType)?;
        // Any string longer than 4 bytes must repeat or contain an invalid option; reject before copying.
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

    /// Appends `debug-info` option values for `level` (or `#nil` if past the stack) to `values`.
    fn describe(self, level: Option<&Level<'gc>>, options: &[u8], values: &mut Vec<Value<'gc>>) -> Result<(), Fault> {
        let mc = self.mc;
        let strings = Strings::new(mc);
        for &option in options {
            match (level, option) {
                (None | Some(Level::Gap), b'a') => values.extend([Value::NIL, Value::NIL]),
                (None, _) => values.push(Value::NIL),
                (Some(Level::Gap), b's') => values.push(string::from_str(&strings, GAP)?.value()),
                (Some(Level::Gap), b'l') => values.push(Self::number(-1)),
                (Some(Level::Gap), _) => values.push(Value::NIL),
                (Some(Level::Request(_)), b's') => values.push(string::from_str(&strings, "[native]")?.value()),
                (Some(Level::Request(_)), b'l') => values.push(Self::number(-1)),
                (Some(Level::Request(name)), b'n') => values.push(string::from_str(&strings, name)?.value()),
                (Some(Level::Request(_)), b'a') => values.extend([Self::number(0), Value::TRUE]),
                (Some(Level::Request(_)), _) => values.push(Value::NIL),
                (Some(Level::Code { entry, .. }), b's') => values.push(self.file(Reports(mc, VmCode).place(entry.source, entry.offset).0)?),
                (Some(Level::Code { entry, .. }), b'l') => values.push(Self::line(Reports(mc, VmCode).place(entry.source, entry.offset).1)),
                (Some(Level::Code { entry, .. }), b'n') => values.push(self.name(entry.name)),
                (Some(Level::Code { closure, .. }), b'a') => self.arity(*closure, values),
                (Some(Level::Code { .. }), _) => values.push(Value::NIL),
            }
        }
        Ok(())
    }

    /// Appends `debug-info` option values for `procedure` to `values` (native procedures report source `"[native]"` and line `-1`).
    fn procedure(self, procedure: Value<'gc>, options: &[u8], values: &mut Vec<Value<'gc>>) -> Result<(), Fault> {
        let mc = self.mc;
        if !ragwort_bytecode_core::Procedures(mc).is_procedure(procedure) {
            return Err(Fault::WrongType);
        }
        let strings = Strings::new(mc);
        let plain = procedure.downcast::<KeywordProcedure>(mc).map_or(procedure, |keyword| keyword.plain(mc));
        let code = plain.downcast::<Closure>(mc).and_then(|closure| closure.code(mc));
        for &option in options {
            match (code, option) {
                (Some(code), b's') => values.push(self.file(Reports(mc, VmCode).place(code.source(mc), code.start(mc)).0)?),
                (Some(code), b'l') => values.push(Self::line(Reports(mc, VmCode).place(code.source(mc), code.start(mc)).1)),
                (Some(code), b'n') => values.push(self.name(code.name(mc))),
                (None, b's') => values.push(string::from_str(&strings, "[native]")?.value()),
                (None, b'l') => values.push(Self::number(-1)),
                (None, b'n') => {
                    let symbol = Reports(mc, VmCode).procedure_name(procedure).map_or(Value::NIL, |symbol| symbol.value(mc));
                    values.push(self.name(symbol));
                }
                (_, b'a') => self.arity(procedure, values),
                (_, _) => values.push(Value::NIL),
            }
        }
        Ok(())
    }

    /// Appends `(param_count, is_variadic)` for `procedure`, or `(#nil, #nil)` if unavailable.
    fn arity(self, procedure: Value<'gc>, values: &mut Vec<Value<'gc>>) {
        let mc = self.mc;
        // Multi-clause procedures derive arity from their combined `ExpectedArity`.
        let simple = procedure.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)).filter(|code| code.clauses(mc).is_none() && code.arity(mc) != Shape::NONE);
        let (count, more) = match simple {
            Some(code) => {
                let shape = Shape::of(code.arity(mc));
                (shape.required + shape.optional, shape.rest)
            }
            None => match Reports(mc, VmCode).procedure_expected_arity(procedure) {
                Some(ExpectedArity::Exactly(count)) => (u64::from(count), false),
                Some(ExpectedArity::Range { max, .. }) => (u64::from(max), false),
                Some(ExpectedArity::AtLeast(count)) => (u64::from(count), true),
                Some(ExpectedArity::Even) => (0, true),
                Some(ExpectedArity::OneOf { counts, at_least }) => (u64::from(u32::BITS - counts.leading_zeros()).saturating_sub(1), at_least.is_some()),
                None => {
                    values.extend([Value::NIL, Value::NIL]);
                    return;
                }
            },
        };
        let count = i64::try_from(count).map_or(Value::NIL, Self::number);
        let more = if more {
            Value::TRUE
        } else {
            Value::FALSE
        };
        values.extend([count, more]);
    }

    /// Returns `file` as a string, or `"?"` if it is unknown.
    fn file(self, file: Option<String>) -> Result<Value<'gc>, Fault> {
        let mc = self.mc;
        Ok(string::from_str(&Strings::new(mc), file.as_deref().unwrap_or("?"))?.value())
    }

    /// Returns `line` as a fixnum, or -1 if it is unknown (0).
    fn line(line: u32) -> Value<'gc> {
        if line == 0 {
            Self::number(-1)
        } else {
            Self::number(i64::from(line))
        }
    }

    /// Returns the symbol's string name, or `#nil` if `name` is not a symbol.
    fn name(self, name: Value<'gc>) -> Value<'gc> {
        let mc = self.mc;
        Symbol::of(name).map_or(Value::NIL, |symbol| symbol.name(mc).value())
    }

    /// Returns the fixnum `number`.
    fn number(number: i64) -> Value<'gc> {
        Value::fixnum(number).unwrap_or(Value::NIL)
    }
}
