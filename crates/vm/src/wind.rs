//! Inter-instruction VM operations: exception handling and non-local jump trampolines for
//! `dynamic-wind`. Similar to continuation handling in Lua, operations push a [`Native`] frame onto
//! the continuation chain before calling a procedure; upon return, the record's [`Kind`] determines
//! the subsequent action (such as executing additional thunks or completing an unwind).
//!
//! A raise walks the continuation chain to the first frame guarded around its active instruction
//! (see [`GuardRange`](crate::GuardRange)) or a `co/try-resume` [`Guard`] record, runs intervening
//! `after` thunks, cuts the chain there, and transfers control to the handler. `dynamic-wind`
//! registers [`Winder`](crate::objects::Winder) records around its thunk; non-local jumps run
//! exited `after` thunks and entered `before` thunks with the task's winders restricted to those
//! enclosing each thunk.

use ragwort_types::gc::{Gc, Value};
use ragwort_types::pair::{Pair, Pairs};

use crate::{Fault, Outcome, coroutine};
use crate::passed::Passed;
use crate::machine::{Outer, Step, Then};
use crate::report::Failure;
use crate::objects::{Condition, Bytecode, Continuation, ContinuationFields, FramesFields, Guard, GuardFields, Native, NativeFields, PromptFields, TaskFields, WinderFields};
use crate::prompts::{self, Wind, default_tag};
use crate::segments::{Catcher, Cut, catcher_in};

pub(crate) use ragwort_vm_state::wind::Kind;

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
            Kind::Reply => self.go_on(first, second)?,
            Kind::Abandoned => Then::Abandoned,
            Kind::Closed => {
                let (to, renew) = (coroutine::of(mc, task.resumer(mc)).ok_or(Fault::Malformed)?, task.body(mc));
                self.end(task, coroutine::DEAD, to)?;
                crate::switch::closed(mc, task, renew)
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
        // Record the call trace before unwinding unless the catching guard opts out.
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
        // Run `after` thunks atop the chain; once they return, the chain is unchanged and `Kind::Catch` re-locates the catcher.
        self.unwind(todo, Kind::Catch, Value::VOID, obj)
    }

    /// Finds the innermost exception catcher in the task's chain or its enclosing prompts.
    fn catcher(&self) -> Result<Option<Found<'gc>>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        let (mut chain, mut under, mut winders) = (task.chain(mc), task.prompts(mc), task.winders(mc));
        let mut prompts = prompts::each(mc, task.prompts(mc));
        let mut part = 0;
        loop {
            if let Some((catcher, cut)) = catcher_in(mc, chain)? {
                // A guard whose body makes no calls cannot alter winders, so use the current part's winders.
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

    /// Cuts the continuation chain at `found` and delivers `obj`: frame guards jump to their handler with `obj` in the accumulator; `co/try-resume` guards call their handler or return `(#f obj)` when handlerless.
    fn catch(&mut self, found: Found<'gc>, obj: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        let Found { catcher, cut: Cut { chain, marks, free, split }, part, under, winders } = found;
        if let Some(record) = split {
            record.set_one_shot(mc, false);
        }
        let stack = &mut self.segments.stack;
        // Reclaim discarded stack slots when the remaining chain's head is one-shot and on the current segment.
        // Only valid within the task's own chain (`part == 0`): records above a one-shot record in one chain are also one-shot,
        // whereas an enclosing prompt's chain can be one-shot while a captured continuation still references frames above it.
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

    /// Runs all remaining `after` winders for a closing coroutine, then finishes closing (see [`Kind::Closed`]).
    ///
    /// Uncaught raises from `after` thunks unwind remaining winders, fail the coroutine, and propagate to the closer.
    pub(crate) fn unwind_closing(&mut self) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let todo = winds_todo(mc, &prompts::winds(mc, self.task(), None)?, &[])?;
        self.unwind(todo, Kind::Closed, Value::VOID, Value::VOID)
    }

    /// Abandons the running task for [`Machine::unwind`](crate::Machine::unwind): drops its frames, chain, marks, and prompts
    /// so no code or guards can run, executes its `after` winders innermost-first, and chains to [`Kind::Abandoned`].
    ///
    /// Uncaught raises from `after` thunks abort that thunk and continue with remaining winders.
    pub(crate) fn abandon(&mut self) -> Step<'gc> {
        let (mc, task) = (self.mc(), self.task());
        let todo = winds_todo(mc, &prompts::winds(mc, task, None)?, &[])?;
        task.set_park_base(mc, 0);
        prompts::empty(mc, task);
        task.set_prompts(mc, Value::NULL);
        self.segments.stack.set_top(self.segments.stack.base());
        coroutine::abandon(mc, task);
        self.tailed = false;
        let then = self.unwind(todo, Kind::Abandoned, Value::VOID, Value::VOID)?;
        self.then(then)
    }

    /// Completes abandonment after a task's `after` winders finish: marks the task failed and abandons its resumer,
    /// or terminates the machine with a condition for the triggering fault at the root task.
    pub(crate) fn abandoned(&mut self) -> Step<'gc> {
        let (mc, task) = (self.mc(), self.task());
        let Some(to) = coroutine::of(mc, task.resumer(mc)) else {
            // No fault stopped the run: the host closed a chain of tasks that waited for it. See `Outer::enter_waiting`.
            let Some(fault) = self.abandoning else {
                self.regs.acc = Value::VOID;
                return Ok(Some(Outcome::Done(Value::VOID)));
            };
            let failure = Failure { fault, operation: None };
            let raised = Condition::new(mc, mc.frozen(failure)?, Value::VOID, Value::NULL, Value::FALSE)?;
            return Ok(Some(Outcome::Raised(Value::object(mc, raised))));
        };
        let state = if self.abandoning.is_some() {
            coroutine::FAILED
        } else {
            coroutine::DEAD
        };
        self.end(task, state, to)?;
        self.abandon()
    }

    /// Pushes a handlerless `co/try-resume` [`Guard`] record onto the chain to catch raises and return `(#f value)`.
    pub(crate) fn try_guard(&mut self) -> Result<(), Fault> {
        let (mc, task) = (self.mc(), self.task());
        let guard = Value::object(mc, Guard::new(mc, Value::FALSE, task.winders(mc), true)?);
        self.push(Kind::Guarded, guard, Value::TRUE)
    }

    /// Aborts to the nearest prompt matching `tag` with `args`, after unwinding all `after` winders up to
    /// that prompt.
    ///
    /// `base` and `tail` identify the abort request frame (see [`Outer::keep`]). Caller frames are
    /// saved only if winders must run on top of them, or if the abort fails and needs a traceback.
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
            // `call/ec` prompts have no handler and return the aborted values directly.
            Some(Value::FALSE) => args.returned(mc)?,
            Some(handler) => Then::Call(handler, args),
            None => Then::Call(args.get(mc, 0)?, args.skip(mc, 1)?),
        })
    }

    /// Reinstates continuation `continuation` with `args` after executing necessary `before` and `after` winders:
    /// escape continuations unwind winders exited up to the common ancestor and rewind newly entered
    /// winders, while composable continuations rewind all of their own winders.
    ///
    /// Exit continuations (`call/ec`) abort to their prompt. Expired continuations fail with
    /// [`Fault::ContinuationUsed`] before running any winders.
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

/// Exception catcher located by [`Outer::catcher`]. `part` is the prompt depth (0 for the task's
/// own chain), `under` holds prompts below that chain, and `winders` is the `dynamic-wind` state to restore.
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
