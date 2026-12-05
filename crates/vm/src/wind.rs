//! Inter-instruction VM operations: exception handling and non-local jump trampolines for
//! `dynamic-wind`. Similar to continuation handling in Lua, operations push a [`Native`] frame onto
//! the continuation chain before calling a procedure; upon return, the record's [`Kind`] determines
//! the subsequent action (such as executing additional thunks or completing an unwind).
//!
//! A raise walks the continuation chain to the first frame whose code has a guard around the
//! instruction the frame runs (see [`GuardRange`](crate::GuardRange)), or to the [`Guard`] record of a
//! `co/try-resume`. It runs the `after` thunks in between, cuts the chain there, and goes on at the
//! guard's handler in that frame. `dynamic-wind`
//! establishes [`Winder`](crate::objects::Winder) records around its thunk; non-local jumps out of its
//! dynamic extent run its `after` thunks, and jumps into its extent run its `before` thunks, each
//! executed with the task's active winders restricted to those enclosing the winder.

use ragwort_types::gc::{Gc, Value};
use ragwort_types::pair::{Pair, Pairs};

use crate::{Fault, coroutine};
use crate::passed::Passed;
use crate::machine::{Outer, Then};
use crate::objects::{Bytecode, Continuation, ContinuationFields, FramesFields, Guard, GuardFields, Native, NativeFields, PromptFields, TaskFields, WinderFields};
use crate::prompts::{self, Wind, default_tag};
use crate::segments::{Catcher, Cut, catcher_in};

/// Specifies the action to execute when a [`Native`] continuation frame returns, parameterized by
/// stored values `a` and `b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// The guarded thunk for [`Guard`] `a` returned normally; returns its result, or returns `(#t .
    /// result)` if `b` indicates it was wrapped by `co/try-resume`.
    Guarded,
    /// Executes the first `(thunk . winders)` pair in list `a` with active winders set to `winders`, then
    /// processes the remaining pairs; once exhausted, completes the action specified by record `b`.
    Winds,
    /// Aborts to the nearest prompt matching tag `a`, passing the values in list `b`.
    Abort,
    /// Reinstates escape continuation `a` in place of the current continuation up to the nearest default
    /// prompt, passing values `b`.
    Escape,
    /// Composes continuation `a` on top of the current continuation, passing values `b`.
    ComposeContinuation,
    /// Value `a` was raised without a handler, and all intervening `after` thunks have finished running.
    Uncaught,
    /// Value `b` was raised, and the `after` thunks up to the guard that catches it have run. Cuts the chain at that guard.
    Catch,
    /// The producer of a `receive` request returned. Calls consumer `a` with the values it returned.
    Receive,
    /// The producer of a `collect` request returned. Returns the list of the values it returned.
    Collect,
    /// The `after` winders of the coroutine that `co/close` or `co/reset` is closing have all run. Ends
    /// the coroutine and returns to the task that closed it. The new body for a reset is stored in
    /// the task's `body` field.
    Closed,
}

impl Kind {
    const ALL: [Kind; 10] = [
        Kind::Guarded,
        Kind::Winds,
        Kind::Abort,
        Kind::Escape,
        Kind::ComposeContinuation,
        Kind::Uncaught,
        Kind::Catch,
        Kind::Receive,
        Kind::Collect,
        Kind::Closed,
    ];

    fn of(index: u32) -> Result<Kind, Fault> {
        Kind::ALL.get(index as usize).copied().ok_or(Fault::Malformed)
    }
}

impl<'gc> Outer<'_, 'gc> {
    /// Pushes a [`Native`] record of type `kind` onto the continuation chain as the return destination for
    /// the subsequent call.
    pub(crate) fn push(&self, kind: Kind, first: Value<'gc>, second: Value<'gc>) -> Result<(), Fault> {
        let (mc, task) = (self.mc(), self.task());
        let record = Native::new(mc, kind as u32, first, second, task.attachments(mc), task.chain(mc))?;
        task.set_chain(mc, Value::object(mc, record));
        Ok(())
    }

    /// Executes the action specified by [`Native`] record `native`, which has been popped from the head of
    /// the continuation chain.
    pub(crate) fn native(&mut self, native: Gc<'gc, Native>) -> Result<Then<'gc>, Fault> {
        self.step(Kind::of(native.kind(self.mc()))?, native.a(self.mc()), native.b(self.mc()))
    }

    fn step(&mut self, kind: Kind, first: Value<'gc>, second: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        Ok(match kind {
            Kind::Guarded if second == Value::FALSE => Then::Forward,
            Kind::Guarded => Then::ReturnValues(Pairs::new(mc).cons(Value::TRUE, self.regs.list(mc)?)?.value(mc)),
            Kind::Winds => match Pair::of(first) {
                Some(cell) => {
                    let wind = Pair::of(cell.head(mc)).ok_or(Fault::Malformed)?;
                    self.push(Kind::Winds, cell.tail(mc), second)?;
                    task.set_winders(mc, wind.tail(mc));
                    Then::Call(wind.head(mc), Passed::none())
                }
                None => self.native(second.downcast::<Native>(mc).ok_or(Fault::Malformed)?)?,
            },
            Kind::Abort => self.abort_now(first, Passed::list(second))?,
            Kind::Escape | Kind::ComposeContinuation => self.go_now(first, kind == Kind::Escape, Passed::list(second))?,
            Kind::Uncaught => Then::Uncaught(first, true),
            Kind::Catch => {
                let found = self.catcher()?.ok_or(Fault::Malformed)?;
                self.catch(found, second)?
            }
            Kind::Receive => {
                let received = if self.regs.acc == Value::VALUES {
                    Passed::list(self.regs.values)
                } else {
                    self.pass(&[self.regs.acc])?
                };
                Then::Call(first, received)
            }
            Kind::Collect => Then::Return(self.regs.list(mc)?),
            Kind::Closed => {
                let (to, renew) = (coroutine::of(mc, task.resumer(mc)).ok_or(Fault::Malformed)?, task.body(mc));
                self.end(task, coroutine::DEAD, to)?;
                coroutine::closed(mc, task, renew)
            }
        })
    }

    /// Executes each `(thunk . winders)` entry in `todo`, then proceeds with action `kind` parameterized by
    /// `first` and `second`.
    fn unwind(&mut self, todo: Value<'gc>, kind: Kind, first: Value<'gc>, second: Value<'gc>) -> Result<Then<'gc>, Fault> {
        if todo == Value::NULL {
            return self.step(kind, first, second);
        }
        let mc = self.mc();
        let then = Native::new(mc, kind as u32, first, second, Value::NULL, Value::FALSE)?;
        self.step(Kind::Winds, todo, Value::object(mc, then))
    }

    /// Dispatches exception `obj`: unwinds to the innermost guard, or returns [`Then::Uncaught`] if no guard exists.
    pub(crate) fn raising(&mut self, obj: Value<'gc>, first: Option<(Gc<'gc, Bytecode>, usize)>) -> Result<Then<'gc>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        let found = self.catcher()?;
        // The call trace is recorded before any unwinding, unless the guard that catches the condition opted out of it.
        let traced = match &found {
            Some(Found { catcher: Catcher::Frame { traced, .. }, .. }) => *traced,
            Some(Found { catcher: Catcher::Record(guard), .. }) => guard.traced(mc),
            None => true,
        };
        if traced {
            self.record(obj, first)?;
        }
        let Some(found) = found else { return Ok(Then::Uncaught(obj, false)) };
        let winds = prompts::winds_above(mc, task, found.part, found.winders)?;
        let todo = winds_todo(mc, &winds, &[])?;
        if todo == Value::NULL {
            return self.catch(found, obj);
        }
        // The `after` thunks run on top of the chain. Once they are done, the chain is the same again, and `Kind::Catch` finds the catcher anew.
        self.unwind(todo, Kind::Catch, Value::VOID, obj)
    }

    /// Finds what catches a raise: the first catcher in the task's chain, or else in the chains of its prompts, innermost first.
    fn catcher(&self) -> Result<Option<Found<'gc>>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        let (mut chain, mut under, mut winders) = (task.chain(mc), task.prompts(mc), task.winders(mc));
        let mut prompts = prompts::each(mc, task.prompts(mc));
        let mut part = 0;
        loop {
            if let Some((catcher, cut)) = catcher_in(mc, chain)? {
                // A guard whose body makes no call saved no state: the state of its part of the task is unchanged.
                let winders = match catcher {
                    Catcher::Frame { winders: Some(saved), .. } => saved,
                    Catcher::Frame { winders: None, .. } => winders,
                    Catcher::Record(guard) => guard.winders(mc),
                };
                return Ok(Some(Found { catcher, cut, part, under, winders }));
            }
            let Some(entry) = prompts.next() else { return Ok(None) };
            let (prompt, below) = entry?;
            (chain, under, winders) = (prompt.chain(mc), below, prompt.winders(mc));
            part += 1;
        }
    }

    /// Cuts the chain at the catcher `found`, and passes it `obj`. A frame goes on at its guard's handler, which takes `obj` as a
    /// returned value. The record of a `co/try-resume` calls its handler with `obj`, or returns `#f` and `obj` if it has none.
    fn catch(&mut self, found: Found<'gc>, obj: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        let Found { catcher, cut: Cut { chain, marks, free, split }, part, under, winders } = found;
        if let Some(record) = split {
            record.set_one_shot(mc, false);
        }
        let stack = &mut self.segments.stack;
        // `free` is set when the head record of the remaining chain is one-shot. The frames above the cut are discarded, so the stack takes back their slots from `at` up, if they are on its current segment.
        // This is done only when the catcher was in the task's own chain (`part == 0`). In one chain, every record above a one-shot record is also one-shot, so no continuation holds those slots. A record in an enclosing prompt's chain can be one-shot while a captured continuation still holds frames above it.
        if let Some((segment, at)) = free
            && part == 0
            && segment == stack.segment(mc)
            && !stack.reclaim(mc, at)
        {
            return Err(Fault::Malformed);
        }
        task.set_prompts(mc, under);
        prompts::install(mc, task, chain, marks, winders);
        Ok(match catcher {
            Catcher::Frame { .. } => Then::Return(obj),
            Catcher::Record(guard) => match guard.handler(mc) {
                Value::FALSE => Then::ReturnValues(Pairs::new(mc).list(&[Value::FALSE, obj])?),
                handler => Then::Call(handler, self.pass(&[obj])?),
            },
        })
    }

    /// Executes all remaining `after` winders for an unhandled exception `obj`, then transitions to
    /// [`Then::Uncaught`].
    pub(crate) fn unwind_all(&mut self, obj: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let todo = winds_todo(mc, &prompts::winds(mc, self.task(), None)?, &[])?;
        self.unwind(todo, Kind::Uncaught, obj, Value::VOID)
    }

    /// Runs all the `after` winders of the running task, which is a coroutine being closed, and then
    /// finishes the close. See [`Kind::Closed`].
    ///
    /// An `after` thunk that raises with no handler is treated as any uncaught error. The remaining
    /// winders run, the coroutine fails, and the value is raised in the task that closed it.
    pub(crate) fn unwind_closing(&mut self) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let todo = winds_todo(mc, &prompts::winds(mc, self.task(), None)?, &[])?;
        self.unwind(todo, Kind::Closed, Value::VOID, Value::VOID)
    }

    /// Pushes the [`Guard`] record of a `co/try-resume` onto the chain, for the coroutine switch that follows. It catches every value
    /// raised into the task that resumed the coroutine, and returns `#f` and the value.
    pub(crate) fn try_guard(&mut self) -> Result<(), Fault> {
        let (mc, task) = (self.mc(), self.task());
        let guard = Value::object(mc, Guard::new(mc, Value::FALSE, task.winders(mc), true)?);
        self.push(Kind::Guarded, guard, Value::TRUE)
    }

    /// Aborts to the nearest prompt matching `tag` with `args`, after unwinding all `after` winders up to
    /// that prompt.
    ///
    /// `base` and `tail` give the position of the abort request, as for [`Outer::keep`]. An abort
    /// discards the frames up to the prompt, so the caller's frames are not saved first. They are
    /// saved in two cases. The first is when a winder has to run, because it runs on top of them.
    /// The second is when the abort fails, so that the error's trace includes the caller.
    pub(crate) fn abort(&mut self, tag: Value<'gc>, args: Passed<'gc>, base: u8, tail: bool) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let winds = prompts::tag_of(mc, tag).and_then(|tag| prompts::winds(mc, self.task(), Some(tag)));
        match winds.and_then(|winds| winds_todo(mc, &winds, &[])) {
            Ok(Value::NULL) => self.abort_now(tag, args),
            Ok(todo) => {
                self.keep(base, tail)?;
                self.unwind(todo, Kind::Abort, tag, args.to_list(mc)?)
            }
            Err(fault) => {
                self.keep(base, tail)?;
                Err(fault)
            }
        }
    }

    fn abort_now(&mut self, tag: Value<'gc>, args: Passed<'gc>) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        Ok(match prompts::abort(mc, self.task(), tag)? {
            // The prompt of `call/ec` has no handler. Its call returns the values.
            Some(Value::FALSE) => args.returned(mc)?,
            Some(handler) => Then::Call(handler, args),
            None => Then::Call(args.get(mc, 0)?, args.skip(mc, 1)?),
        })
    }

    /// Reinstates continuation `continuation` with `args` after executing necessary `before` and `after` winders:
    /// escape continuations unwind winders exited up to the common ancestor and rewind newly entered
    /// winders, while composable continuations rewind all of their own winders.
    ///
    /// An exit continuation, from `call/ec`, aborts to the prompt that its `call/ec` pushed. A continuation that can no longer be used
    /// fails with [`Fault::ContinuationUsed`] before any winder runs.
    pub(crate) fn go_to(&mut self, continuation: Gc<'gc, Continuation>, args: Passed<'gc>) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        if continuation.kind(mc) == prompts::EXIT {
            let tag = prompts::exit_tag(mc, self.task(), continuation)?;
            let todo = winds_todo(mc, &prompts::winds(mc, self.task(), Some(tag))?, &[])?;
            if todo == Value::NULL {
                return self.abort_now(tag, args);
            }
            return self.unwind(todo, Kind::Abort, tag, args.to_list(mc)?);
        }
        prompts::use_once(mc, continuation)?;
        let to = prompts::winds_of(mc, continuation)?;
        let (todo, kind) = if prompts::is_escape(continuation.kind(mc)) {
            let from = prompts::winds(mc, self.task(), Some(default_tag()))?;
            let same = from.iter().rev().zip(to.iter().rev()).take_while(|(left, right)| left.0 == right.0).count();
            (winds_todo(mc, &from[..from.len() - same], &to[..to.len() - same])?, Kind::Escape)
        } else {
            (winds_todo(mc, &[], &to)?, Kind::ComposeContinuation)
        };
        if todo == Value::NULL {
            return self.go_now(Value::object(mc, continuation), kind == Kind::Escape, args);
        }
        self.unwind(todo, kind, Value::object(mc, continuation), args.to_list(mc)?)
    }

    /// Directly resumes continuation `continuation` with `args`, dispatching as either an escape continuation or a
    /// composable continuation.
    fn go_now(&mut self, continuation: Value<'gc>, escape: bool, args: Passed<'gc>) -> Result<Then<'gc>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        if escape {
            prompts::clear_to_default(mc, task)?;
        }
        prompts::compose_continuation(mc, task, continuation.downcast::<Continuation>(mc).ok_or(Fault::Malformed)?)?;
        args.returned(mc)
    }
}

/// What catches a raise, as [`Outer::catcher`] finds it. `part` is the number of the prompt whose chain holds the catcher, counted
/// from 0 for the task's own chain, and `under` holds the prompts below that chain. `winders` is the `dynamic-wind` state to restore.
struct Found<'gc> {
    catcher: Catcher<'gc>,
    cut: Cut<'gc>,
    part: usize,
    under: Value<'gc>,
    winders: Value<'gc>,
}

/// Builds a list of `(thunk . winders)` pairs containing the `after` thunks of `leaving` winders
/// (innermost first), followed by the `before` thunks of `entering` winders (outermost first).
fn winds_todo<'gc>(mc: &ragwort_types::gc::Mutation<'gc>, leaving: &[Wind<'gc>], entering: &[Wind<'gc>]) -> Result<Value<'gc>, Fault> {
    let pairs = Pairs::new(mc);
    let mut todo = Value::NULL;
    for &(winder, outside) in entering {
        todo = pairs.cons(pairs.cons(winder.before(mc), outside)?.value(mc), todo)?.value(mc);
    }
    for &(winder, outside) in leaving.iter().rev() {
        todo = pairs.cons(pairs.cons(winder.after(mc), outside)?.value(mc), todo)?.value(mc);
    }
    Ok(todo)
}
