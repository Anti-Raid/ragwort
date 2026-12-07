//! The requests `debug-info` and `debug-traceback`. They tell what a task runs, level by level, as Luau's `debug.info` and
//! `debug.traceback` do.
//!
//! # Levels
//!
//! - Level 0 of the running task is the request itself, as Luau's level 0 is `debug.info`. Its source is `"[native]"` and its line is -1.
//! - Level 1 is the procedure that made the request. Each level after it is the procedure that called the one before.
//! - A procedure that the compiler inlined is a level of its own, as in error tracebacks. It has no closure, so `a` gives `#nil`
//!   for it.
//! - Level 0 of a coroutine that is not running is the procedure it is suspended in.
//! - The levels stay in the task: its parked frames, its chain and the chains of its prompts. They do not go on into the task that
//!   resumed it.
//! - A tail call leaves no frame for the procedure that made it. A level that a tail call entered is followed by a level for the gap:
//!   its source is `"(...tail calls...)"`, its line is -1, and its other values are `#nil`.
//! - A request in tail position is such a tail call too. Level 1 is then the gap. The library procedures `debug/info` and
//!   `debug/traceback` apply their request in tail position, and their own frame makes no gap.
//!
//! # `debug-info`
//!
//! `(debug-info [co] level options)` or `(debug-info procedure options)` returns one value for each letter of the string `options`,
//! in order:
//!
//! - `s`: the name of the source file, `"[native]"` for the request itself, or `"?"` if it is unknown.
//! - `l`: the line in progress at the level, or the line where the procedure is defined. It is -1 if it is unknown.
//! - `n`: the procedure's name as a string, or `#nil` for an anonymous procedure and for top-level code.
//! - `a`: two values, the number of parameters and whether the procedure takes any number of arguments after them.
//!
//! Luau's `f`, the procedure itself, is left out on purpose. With it, code could take the procedures of its callers off the stack
//! and call them, also the ones that a library does not export.
//!
//! A letter can appear once. Past the last level, each value is `#nil`. For example, `(debug-info 1 "sln")` returns the file, the
//! line and the name of the procedure that called it.
//!
//! # `debug-traceback`
//!
//! `(debug-traceback [co] [message [level]])` returns a string. It is the message and a newline, if there is a message, and then one
//! line for each level from `level` on. A line is `file:line function name`, and it ends with a newline. The line number is left out
//! if it is unknown, and the name for an anonymous procedure. The request itself has no line. A gap is the line `(...tail calls...)`.
//! `level` is 1 by default, or 0 for another coroutine.

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbol;

use crate::report::GAP;
use crate::frame::{self, Caller, Link, Shape};
use crate::machine::Then;
use crate::objects::{BytecodeFields, Closure, ClosureFields, FramesFields, KeywordProcedure, KeywordProcedureFields, PromptFields, Task, TaskFields};
use crate::passed::Passed;
use crate::report::{self, Entry};
use crate::segments::records;
use crate::{ExpectedArity, Fault, coroutine, prompts};

/// One level of a task's stack.
enum Level<'gc> {
    /// The request itself.
    Request(&'static str),
    /// A procedure. `closure` is `#nil` for a procedure that the compiler inlined.
    Code { closure: Value<'gc>, entry: Entry<'gc> },
    /// The procedures whose frames tail calls replaced, under the level before.
    Gap,
}


/// Runs `(debug-info ...)` for the task `running`.
///
/// `replaced` is set if the request replaced the frame of the procedure that made it.
pub(crate) fn info<'gc>(mc: &Mutation<'gc>, running: Gc<'gc, Task>, args: Passed<'gc>, replaced: bool) -> Result<Then<'gc>, Fault> {
    let count = args.len(mc).ok_or(Fault::Malformed)?;
    let first = args.get(mc, 0)?;
    let options = letters(mc, args.get(mc, usize::try_from(count - 1).map_err(|_| Fault::Malformed)?)?)?;
    let mut values = Vec::with_capacity(options.len() + 1);
    if count == 3 {
        let task = coroutine::of(mc, first).ok_or(Fault::WrongType)?;
        let level = level(args.get(mc, 1)?)?;
        let levels = levels(mc, task, Walk::new(task == running, task == running && replaced, level, 1), "info")?;
        describe(mc, levels.first(), &options, &mut values)?;
    } else if let Some(at) = first.as_fixnum() {
        let level = usize::try_from(at).map_err(|_| Fault::OutOfRange)?;
        let levels = levels(mc, running, Walk::new(true, replaced, level, 1), "info")?;
        describe(mc, levels.first(), &options, &mut values)?;
    } else {
        procedure(mc, first, &options, &mut values)?;
    }
    if let [value] = values[..] {
        return Ok(Then::Return(value));
    }
    Ok(Then::ReturnValues(Pairs::new(mc).list(&values)?))
}

/// Runs `(debug-traceback ...)` for the task `running`.
///
/// `replaced` is set if the request replaced the frame of the procedure that made it. The text is joined in the arena, so the message
/// and the names are not copied. It lists at most [`report::TRACE`] levels and then a line `...`.
pub(crate) fn traceback<'gc>(mc: &Mutation<'gc>, running: Gc<'gc, Task>, args: Passed<'gc>, replaced: bool) -> Result<Then<'gc>, Fault> {
    let strings = Strings::new(mc);
    let count = usize::try_from(args.len(mc).ok_or(Fault::Malformed)?).map_err(|_| Fault::Malformed)?;
    let (task, mut at) = match count {
        0 => (running, 0),
        _ => match coroutine::of(mc, args.get(mc, 0)?) {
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
        level(args.get(mc, at)?)?
    } else if task == running {
        1
    } else {
        0
    };
    if at + 1 < count {
        return Err(Fault::Arity);
    }
    let levels = levels(mc, task, Walk::new(task == running, task == running && replaced, first, report::TRACE + 1), "traceback")?;
    for level in levels.iter().take(report::TRACE) {
        let entry = match level {
            Level::Request(_) => continue,
            Level::Gap => {
                parts.extend([string::from_str(&strings, GAP)?, newline]);
                continue;
            }
            Level::Code { entry, .. } => entry,
        };
        let (file, line) = report::place(mc, entry.source, entry.offset);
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

/// Returns the level `value` names: a fixnum that is not negative.
fn level(value: Value<'_>) -> Result<usize, Fault> {
    let level = value.as_fixnum().ok_or(Fault::WrongType)?;
    usize::try_from(level).map_err(|_| Fault::OutOfRange)
}

/// Returns the letters of the string `options`. Each must be one of `s`, `l`, `n` and `a`, and appear once.
fn letters<'gc>(mc: &Mutation<'gc>, options: Value<'gc>) -> Result<Vec<u8>, Fault> {
    let strings = Strings::new(mc);
    let options = strings.string(options).ok_or(Fault::WrongType)?;
    // A longer string repeats a letter. It is refused before it is copied.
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

/// A walk down the levels of a task. It counts the levels before `skip` and keeps the next `keep`.
struct Walk<'gc> {
    levels: Vec<Level<'gc>>,
    skip: usize,
    keep: usize,
    seen: usize,
    /// Whether the last level was a gap. A gap right after another adds nothing.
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

    /// Adds `level`. Returns whether the walk goes on.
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

    /// Adds the levels of a frame of `closure` that resumes at `pc`: the procedures inlined there, and the closure's own. A gap
    /// follows if a tail call entered the frame. Returns whether the walk goes on.
    fn frame(&mut self, mc: &Mutation<'gc>, closure: Value<'gc>, pc: usize, tail: bool) -> bool {
        let Some(code) = closure.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)) else { return true };
        let mut entries = Vec::new();
        report::located(mc, code, pc, &mut entries);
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
}

/// Returns the levels of `task` that `walk` keeps, innermost first. The first level is the request `name` itself if the walk is
/// `running`, then a gap if the request `replaced` the frame that made it. Then come the parked frames, the frames of the task's
/// chain, and those of the chains of its prompts.
fn levels<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, mut walk: Walk<'gc>, name: &'static str) -> Result<Vec<Level<'gc>>, Fault> {
    if (walk.running && !walk.add(Level::Request(name))) || (walk.replaced && !walk.add(Level::Gap)) || !parked(mc, task, &mut walk)? || !chained(mc, task.chain(mc), &mut walk)? {
        return Ok(walk.levels);
    }
    for entry in prompts::each(mc, task.prompts(mc)) {
        if !chained(mc, entry?.0.chain(mc), &mut walk)? {
            break;
        }
    }
    Ok(walk.levels)
}

/// Adds the levels of the parked frames of `task` to `walk`. Returns whether the walk goes on.
fn parked<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, walk: &mut Walk<'gc>) -> Result<bool, Fault> {
    let (true, Some(segment)) = (coroutine::is_parked(mc, task), task.segment(mc)) else { return Ok(true) };
    let slots = segment.slots(mc);
    let (fp, pc) = (task.park_fp(mc) as usize, task.park_pc(mc) as usize);
    if fp >= slots.len() {
        return Ok(true);
    }
    let link = frame::link_at(mc, slots, fp)?;
    if !walk.frame(mc, slots.get(fp), pc, link.tail) {
        return Ok(false);
    }
    for caller in frame::callers(mc, slots, task.base(mc) as usize, fp, link) {
        let Caller { at, pc, link } = caller?;
        if !walk.frame(mc, slots.get(at), pc, link.tail) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Adds the levels of the frames of the records of `chain` to `walk`. Returns whether the walk goes on.
fn chained<'gc>(mc: &Mutation<'gc>, chain: Value<'gc>, walk: &mut Walk<'gc>) -> Result<bool, Fault> {
    for record in records(mc, chain) {
        // A one-shot continuation used the frames of a record without a segment.
        let Some(segment) = record.segment(mc) else { return Ok(true) };
        let link = Link::of(record.link(mc)).ok_or(Fault::Malformed)?;
        // The link of the frame above the record's frames. That frame is gone if a request in tail position replaced it.
        if link.tail && !walk.add(Level::Gap) {
            return Ok(false);
        }
        let slots = segment.slots(mc);
        for caller in frame::callers(mc, slots, record.start(mc) as usize, record.end(mc) as usize, link) {
            let Caller { at, pc, link } = caller?;
            if !walk.frame(mc, slots.get(at), pc, link.tail) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Appends the values that `options` asks for about `level` to `values`. A missing level gives `#nil` for each value.
fn describe<'gc>(mc: &Mutation<'gc>, level: Option<&Level<'gc>>, options: &[u8], values: &mut Vec<Value<'gc>>) -> Result<(), Fault> {
    let strings = Strings::new(mc);
    for &option in options {
        match (level, option) {
            (None | Some(Level::Gap), b'a') => values.extend([Value::NIL, Value::NIL]),
            (None, _) => values.push(Value::NIL),
            (Some(Level::Gap), b's') => values.push(string::from_str(&strings, GAP)?.value()),
            (Some(Level::Gap), b'l') => values.push(number(-1)),
            (Some(Level::Gap), _) => values.push(Value::NIL),
            (Some(Level::Request(_)), b's') => values.push(string::from_str(&strings, "[native]")?.value()),
            (Some(Level::Request(_)), b'l') => values.push(number(-1)),
            (Some(Level::Request(name)), b'n') => values.push(string::from_str(&strings, name)?.value()),
            (Some(Level::Request(_)), b'a') => values.extend([number(0), Value::TRUE]),
            (Some(Level::Request(_)), _) => values.push(Value::NIL),
            (Some(Level::Code { entry, .. }), b's') => values.push(file(mc, report::place(mc, entry.source, entry.offset).0)?),
            (Some(Level::Code { entry, .. }), b'l') => values.push(line(report::place(mc, entry.source, entry.offset).1)),
            (Some(Level::Code { entry, .. }), b'n') => values.push(name(mc, entry.name)),
            (Some(Level::Code { closure, .. }), b'a') => arity(mc, *closure, values),
            (Some(Level::Code { .. }), _) => values.push(Value::NIL),
        }
    }
    Ok(())
}

/// Appends the values that `options` asks for about `procedure` to `values`. A procedure that is not compiled code has the source
/// `"[native]"` and the line -1.
fn procedure<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>, options: &[u8], values: &mut Vec<Value<'gc>>) -> Result<(), Fault> {
    if !ragwort_vm_core::is_procedure(mc, procedure) {
        return Err(Fault::WrongType);
    }
    let strings = Strings::new(mc);
    let plain = procedure.downcast::<KeywordProcedure>(mc).map_or(procedure, |keyword| keyword.plain(mc));
    let code = plain.downcast::<Closure>(mc).and_then(|closure| closure.code(mc));
    for &option in options {
        match (code, option) {
            (Some(code), b's') => values.push(file(mc, report::place(mc, code.source(mc), code.start(mc)).0)?),
            (Some(code), b'l') => values.push(line(report::place(mc, code.source(mc), code.start(mc)).1)),
            (Some(code), b'n') => values.push(name(mc, code.name(mc))),
            (None, b's') => values.push(string::from_str(&strings, "[native]")?.value()),
            (None, b'l') => values.push(number(-1)),
            (None, b'n') => {
                let symbol = report::procedure_name(mc, procedure).map_or(Value::NIL, |symbol| symbol.value(mc));
                values.push(name(mc, symbol));
            }
            (_, b'a') => arity(mc, procedure, values),
            (_, _) => values.push(Value::NIL),
        }
    }
    Ok(())
}

/// Appends the number of parameters of `procedure` and whether it takes more arguments after them, or two `#nil`s if it is no
/// procedure.
fn arity<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>, values: &mut Vec<Value<'gc>>) {
    // Code with clauses takes the numbers of all of them, which the expected arity lists.
    let simple = procedure.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)).filter(|code| code.clauses(mc).is_none() && code.arity(mc) != Shape::NONE);
    let (count, more) = match simple {
        Some(code) => {
            let shape = Shape::of(code.arity(mc));
            (shape.required + shape.optional, shape.rest)
        }
        None => match report::procedure_expected_arity(mc, procedure) {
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
    let count = i64::try_from(count).map_or(Value::NIL, number);
    let more = if more {
        Value::TRUE
    } else {
        Value::FALSE
    };
    values.extend([count, more]);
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

/// Returns the name of the symbol `name` as a string, or `#nil` if `name` is no symbol.
fn name<'gc>(mc: &Mutation<'gc>, name: Value<'gc>) -> Value<'gc> {
    Symbol::of(name).map_or(Value::NIL, |symbol| symbol.name(mc).value())
}

/// Returns the fixnum `number`.
fn number<'gc>(number: i64) -> Value<'gc> {
    Value::fixnum(number).unwrap_or(Value::NIL)
}
