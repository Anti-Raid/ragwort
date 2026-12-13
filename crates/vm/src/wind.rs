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
use crate::machine::{Next, Outer, Step, Then};
use crate::report::Failure;
use crate::objects::{Condition, Bytecode, Continuation, ContinuationFields, FramesFields, Native, NativeFields, PromptFields, TaskFields, WinderFields};
use crate::prompts::{self, Delimited, Part, Wind};
use crate::segments::{Catcher, Chains, Cut};
use crate::coroutine::Coroutine;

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
            Kind::Winds => {
                let mut todo = first;
                loop {
                    let Some(cell) = Pair::of(todo) else { break self.native(second.downcast::<Native>(mc).ok_or(Fault::Malformed)?)? };
                    todo = cell.tail(mc);
                    // An entry that is not a pair is a prompt list: the thunks inside its first prompt have run. See `winds_todo`.
                    let Some(wind) = Pair::of(cell.head(mc)) else {
                        Delimited(mc).leave(task, cell.head(mc))?;
                        continue;
                    };
                    self.push(Kind::Winds, todo, second)?;
                    task.set_winders(mc, wind.tail(mc));
                    break Then::Call(wind.head(mc), Passed::none());
                }
            }
            Kind::Abort => self.abort_now(first, Passed::list(second))?,
            Kind::Escape | Kind::ComposeContinuation => self.go_now(first, kind == Kind::Escape, Passed::list(second))?,
            Kind::Uncaught => Then::Uncaught(first, true),
            // The guard is found again, because the `after` thunks ran on the chain. A continuation that was captured in a thunk
            // can be entered later, under another guard or none. The value is then raised where the continuation runs.
            Kind::Catch => match self.catcher()? {
                Some(found) => self.deliver(found, second)?,
                None => Then::Uncaught(second, false),
            },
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
            Kind::TryReply => self.go_on_try(first, second)?,
            Kind::Abandoned => Then::Abandoned,
            Kind::Closed => {
                let (to, renew) = (Coroutine::task_of(mc, task.resumer(mc)).ok_or(Fault::Malformed)?, task.body(mc));
                self.finish_task(task, coroutine::DEAD, to)?;
                Self::closed(mc, task, renew)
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
        let found = self.catcher()?;
        // Record the call trace before unwinding unless the catching guard opts out.
        let traced = match &found {
            Some(Found { catcher: Catcher::Frame { traced, .. }, .. }) => *traced,
            // The operation that catches gets the condition with its trace, for the host.
            Some(Found { catcher: Catcher::Reply { .. }, .. }) => true,
            None => true,
        };
        if traced {
            self.record(obj, first)?;
        }
        let Some(found) = found else { return Ok(Then::Uncaught(obj, false)) };
        self.deliver(found, obj)
    }

    /// Delivers `obj` to the guard `found`, after the `after` thunks of the winders between the task and the guard.
    fn deliver(&mut self, found: Found<'gc>, obj: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        // Most raises leave no prompt and no winder.
        if found.part == 0 && task.winders(mc) == found.winders {
            return self.catch(found, obj);
        }
        let todo = if found.part == 0 {
            // No prompt is left, so the winders are one part.
            let all = [Part { winds: Delimited(mc).winds_to(task, found.winders)?, prompt: Value::NULL }];
            self.fuel.spend(Self::walked(&all))?;
            Self::winds_todo(mc, &all, &[])?
        } else {
            let parts = Delimited(mc).winds_above(task, found.part, found.winders)?;
            self.fuel.spend(Self::walked(&parts))?;
            Self::winds_todo(mc, &parts, &[])?
        };
        if todo == Value::NULL {
            return self.catch(found, obj);
        }
        // The `after` thunks run on top of the chain, and `Kind::Catch` finds the guard again when they have returned.
        self.unwind(todo, Kind::Catch, Value::VOID, obj)
    }

    /// Finds the innermost exception catcher in the task's chain or its enclosing prompts, and charges fuel for the search.
    ///
    /// A raise in an `after` thunk searches the same frames again, so the search is not paid for by the calls that made them.
    fn catcher(&mut self) -> Result<Option<Found<'gc>>, Fault> {
        let mut work = 0;
        let found = self.search(&mut work)?;
        self.fuel.spend(work)?;
        Ok(found)
    }

    fn search(&self, work: &mut u64) -> Result<Option<Found<'gc>>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        let (mut chain, mut under, mut winders) = (task.chain(mc), task.prompts(mc), task.winders(mc));
        let mut prompts = Delimited(mc).each(task.prompts(mc));
        let mut part = 0;
        loop {
            if let Some((catcher, cut)) = Chains(mc).catcher_in(chain, winders, work)? {
                // A guard whose body makes no calls cannot alter winders, so use the current part's winders.
                let winders = match catcher {
                    Catcher::Frame { winders: Some(saved), .. } => saved,
                    Catcher::Frame { winders: None, .. } => winders,
                    Catcher::Reply { winders: saved, .. } => saved,
                };
                return Ok(Some(Found { catcher, cut, part, under, winders }));
            }
            let Some(entry) = prompts.next() else { return Ok(None) };
            let (prompt, below) = entry?;
            (chain, under, winders) = (prompt.chain(mc), below, prompt.winders(mc));
            part += 1;
        }
    }

    /// Cuts the continuation chain at `found` and delivers `obj`: the guard's frame goes on at its handler with `obj` in the accumulator.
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
        Delimited(mc).install(task, chain, marks, winders);
        match catcher {
            Catcher::Frame { .. } => Ok(Then::Return(obj)),
            Catcher::Reply { record, .. } => self.caught(record, obj),
        }
    }

    /// Executes all remaining `after` winders for an unhandled exception `obj`, then transitions to
    /// [`Then::Uncaught`].
    pub(crate) fn unwind_all(&mut self, obj: Value<'gc>) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let parts = Delimited(mc).winds_by_part(self.task(), None)?;
        self.fuel.spend(Self::walked(&parts))?;
        let todo = Self::winds_todo(mc, &parts, &[])?;
        self.unwind(todo, Kind::Uncaught, obj, Value::VOID)
    }

    /// Runs all remaining `after` winders for a closing coroutine, then finishes closing (see [`Kind::Closed`]).
    ///
    /// Uncaught raises from `after` thunks unwind remaining winders, fail the coroutine, and propagate to the closer.
    pub(crate) fn unwind_closing(&mut self) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let parts = Delimited(mc).winds_by_part(self.task(), None)?;
        self.fuel.spend(Self::walked(&parts))?;
        let todo = Self::winds_todo(mc, &parts, &[])?;
        self.unwind(todo, Kind::Closed, Value::VOID, Value::VOID)
    }

    /// Abandons the running task for [`Machine::unwind`](crate::Machine::unwind): drops its frames, chain, marks, and prompts
    /// so no code or guards can run, executes its `after` winders innermost-first, and chains to [`Kind::Abandoned`].
    ///
    /// Uncaught raises from `after` thunks abort that thunk and continue with remaining winders.
    pub(crate) fn abandon(&mut self) -> Step<'gc> {
        let then = self.abandon_then()?;
        self.trampoline(then)
    }

    /// Does the work of [`Outer::abandon`] and returns the action that runs the first `after` winder.
    fn abandon_then(&mut self) -> Result<Then<'gc>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        // The prompts are dropped below, so the winders are one part. The walk is charged only if the host asked for it: a
        // cleanup should not fail for fuel by default, and a task is abandoned once.
        // For the same reason the walk does not count as work.
        let unmetered = mc.begin_work(u64::MAX);
        let winds = Delimited(mc).winds(task, None);
        let _ = mc.end_work(unmetered);
        let all = Part { winds: winds?, prompt: Value::NULL };
        if self.charge_cleanup {
            self.fuel.spend(Self::walked(std::slice::from_ref(&all)))?;
        }
        let todo = Self::winds_todo(mc, &[all], &[])?;
        task.set_park_base(mc, 0);
        Delimited(mc).empty(task);
        task.set_prompts(mc, Value::NULL);
        self.segments.stack.set_top(self.segments.stack.base());
        Coroutine(task).abandon(mc);
        self.tailed = false;
        self.unwind(todo, Kind::Abandoned, Value::VOID, Value::VOID)
    }

    /// Completes abandonment after a task's `after` winders finish: marks the task failed and abandons its resumer,
    /// or terminates the machine with a condition for the triggering fault at the root task.
    pub(crate) fn abandoned(&mut self) -> Result<Next<'gc>, Fault> {
        let (mc, task) = (self.mc(), self.task());
        let Some(to) = Coroutine::task_of(mc, task.resumer(mc)) else {
            // No fault stopped the run: the host closed a chain of tasks that waited for it. See `Outer::enter_waiting`.
            let Some(fault) = self.abandoning else {
                self.regs.acc = Value::VOID;
                return Ok(Next::Step(Some(Outcome::Done(Value::VOID))));
            };
            let failure = Failure { fault, operation: None };
            let raised = Condition::new(mc, mc.frozen(failure)?, Value::VOID, Value::NULL, Value::FALSE)?;
            return Ok(Next::Step(Some(Outcome::Raised(Value::object(mc, raised)))));
        };
        let state = if self.abandoning.is_some() {
            coroutine::FAILED
        } else {
            coroutine::DEAD
        };
        self.finish_task(task, state, to)?;
        self.abandon_then().map(Next::Then)
    }

    /// Aborts to the nearest prompt matching `tag` with `args`, after unwinding all `after` winders up to
    /// that prompt.
    ///
    /// `base` and `tail` identify the abort request frame (see [`Outer::keep`]). Caller frames are
    /// saved only if winders must run on top of them, or if the abort fails and needs a traceback.
    pub(crate) fn abort(&mut self, tag: Value<'gc>, args: Passed<'gc>, base: u8, tail: bool) -> Result<Then<'gc>, Fault> {
        let mc = self.mc();
        let todo = match Delimited(mc).tag_of(tag).and_then(|tag| Delimited(mc).winds_by_part(self.task(), Some(tag))) {
            Ok(parts) => self.fuel.spend(Self::walked(&parts)).and_then(|()| Self::winds_todo(mc, &parts, &[])),
            Err(fault) => Err(fault),
        };
        match todo {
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
        Ok(match Delimited(mc).abort(self.task(), tag)? {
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
            let tag = Delimited(mc).exit_tag(self.task(), continuation)?;
            let parts = Delimited(mc).winds_by_part(self.task(), Some(tag))?;
            self.fuel.spend(Self::walked(&parts))?;
            let todo = Self::winds_todo(mc, &parts, &[])?;
            if todo == Value::NULL {
                return self.abort_now(tag, args);
            }
            return self.unwind(todo, Kind::Abort, tag, args.to_list(mc)?);
        }
        Delimited(mc).use_once(continuation)?;
        let to = Delimited(mc).winds_of(continuation)?;
        self.fuel.spend(to.len() as u64)?;
        let (todo, kind) = if Delimited::is_escape(continuation.kind(mc)) {
            let mut from = Delimited(mc).winds_by_part(self.task(), Some(Delimited::default_tag()))?;
            self.fuel.spend(Self::walked(&from))?;
            let left = from.iter().rev().flat_map(|part| part.winds.iter().rev());
            let same = left.zip(to.iter().rev()).take_while(|(left, right)| left.0 == right.0).count();
            // The outermost `same` winders are in both continuations, so they are not left.
            let mut shared = same;
            for part in from.iter_mut().rev() {
                let cut = shared.min(part.winds.len());
                part.winds.truncate(part.winds.len() - cut);
                shared -= cut;
            }
            (Self::winds_todo(mc, &from, &to[..to.len() - same])?, Kind::Escape)
        } else {
            (Self::winds_todo(mc, &[], &to)?, Kind::ComposeContinuation)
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
            Delimited(mc).clear_to_default(task)?;
        }
        Delimited(mc).compose_continuation(task, continuation.downcast::<Continuation>(mc).ok_or(Fault::Malformed)?)?;
        args.returned(mc)
    }

    /// Returns the fuel for the walk that gathered `parts`: one unit for each part and each winder.
    ///
    /// An `after` thunk that raises makes the next unwind walk the winders that are left again. So the walk is charged, and not
    /// only the thunks that run.
    fn walked(parts: &[Part<'_>]) -> u64 {
        let mut steps = parts.len() as u64;
        for part in parts {
            steps += part.winds.len() as u64;
        }
        steps
    }

    /// Builds a list of `(thunk . winders)` pairs containing the `after` thunks of `leaving` winders
    /// (innermost first), followed by the `before` thunks of `entering` winders (outermost first).
    ///
    /// `leaving` is in parts, one for each prompt segment. The prompt list of a part follows its pairs when a later part has
    /// winders: the unwind leaves that prompt there. So the thunks of a part run outside the prompts that are left already,
    /// and a raise in one of them does not run the thunks inside those prompts again.
    fn winds_todo(mc: &ragwort_types::gc::Mutation<'gc>, leaving: &[Part<'gc>], entering: &[Wind<'gc>]) -> Result<Value<'gc>, Fault> {
        let pairs = Pairs::new(mc);
        let mut todo = Value::NULL;
        for &(winder, outside) in entering {
            todo = pairs.cons(pairs.cons(winder.before(mc), outside)?.value(mc), todo)?.value(mc);
        }
        let mut more = false;
        for part in leaving.iter().rev() {
            if more {
                todo = pairs.cons(part.prompt, todo)?.value(mc);
            }
            for &(winder, outside) in part.winds.iter().rev() {
                todo = pairs.cons(pairs.cons(winder.after(mc), outside)?.value(mc), todo)?.value(mc);
                more = true;
            }
        }
        Ok(todo)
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

