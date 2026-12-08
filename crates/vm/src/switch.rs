//! Switches between coroutines. The state of a coroutine is kept by `ragwort_vm_state::coroutine`.

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Gc, Mutation, Segment, Value};
use ragwort_types::pair::Pairs;

use crate::coroutine::*;
use crate::passed::Passed;
use crate::prompts;
use crate::machine::{Outer, Step, Then};
use crate::objects::{Task, TaskFields};
use crate::{Fault, Outcome};

impl<'gc> Outer<'_, 'gc> {
    /// Resumes coroutine `co` with arguments `args` (implementing `co/resume`), assuming the caller's
    /// frames are parked or its continuation has been saved to its chain.
    pub(crate) fn resume_coroutine(&mut self, co: Value<'gc>, args: Passed<'gc>) -> Step<'gc> {
        let mc = self.mc();
        let co = of(mc, co).ok_or(Fault::WrongType)?;
        if state(mc, co) != PENDING {
            return Err(Fault::NotPending);
        }
        // The values are taken off this task's stack before the stack moves to the coroutine's.
        let args = args.take(mc)?;
        let body = self.switch_to(co, RUNNING)?;
        if body == Value::FALSE {
            return self.returned(args);
        }
        let args = self.repass(args)?;
        self.then(Then::Call(body, args))
    }

    /// Resumes coroutine `co` by raising `raised` inside it (implementing `co/resume-error`). The
    /// `co/yield` it is suspended in raises the value instead of returning.
    ///
    /// A handler or guard in the coroutine can catch the value, and the coroutine then continues as
    /// after any resume. If nothing catches the value, the coroutine fails and the value is raised
    /// again in the resuming task, as when a resumed coroutine fails by itself. A coroutine that has
    /// not started fails without running its body.
    pub(crate) fn resume_error(&mut self, co: Value<'gc>, raised: Value<'gc>) -> Step<'gc> {
        let mc = self.mc();
        let co = of(mc, co).ok_or(Fault::WrongType)?;
        if state(mc, co) != PENDING {
            return Err(Fault::NotPending);
        }
        self.switch_to(co, RUNNING)?;
        // The value is raised on top of the coroutine's frames, so they are saved first.
        self.settle()?;
        self.then(Then::Raise(raised))
    }

    /// Closes coroutine `co` (implementing `co/close`). If `renew` is a procedure, the coroutine is then
    /// made pending again with `renew` as its body (implementing `co/reset`). `renew` is `#f` for a
    /// plain close.
    ///
    /// - A dead or failed coroutine has nothing to close.
    /// - A suspended coroutine with no winders is discarded. Nothing runs.
    /// - A suspended coroutine with winders becomes the running task, in state [`CLOSING`], until its
    ///   `after` thunks have run. They run innermost first, in the coroutine's own context. See
    ///   [`Kind::Closed`](crate::wind::Kind::Closed).
    ///
    /// An `after` thunk that raises with no handler fails the coroutine, and the value is raised in the
    /// task that closed it. A reset still installs the new body, so the coroutine can be used again.
    ///
    /// Fails with [`Fault::NotPending`] for a coroutine that is running or closing.
    pub(crate) fn close_coroutine(&mut self, co: Value<'gc>, renew: Value<'gc>) -> Step<'gc> {
        let mc = self.mc();
        let co = of(mc, co).ok_or(Fault::WrongType)?;
        match state(mc, co) {
            PENDING => {
                if !prompts::winds(mc, co, None)?.is_empty() {
                    self.switch_to(co, CLOSING)?;
                    // The `after` thunks run on top of the coroutine's frames, so they are saved first.
                    self.settle()?;
                    // The new body of a reset is stored in `body` until the close ends. A started coroutine does not use that field. The new body is installed when the close ends, whether the `after` thunks return or one of them fails.
                    co.set_body(mc, renew);
                    let then = self.unwind_closing()?;
                    return self.then(then);
                }
                self.discard(co)?;
                set_state(mc, co, DEAD);
            }
            DEAD | FAILED => {}
            _ => return Err(Fault::NotPending),
        }
        self.then(closed(mc, co, renew))
    }

    /// Makes the suspended coroutine `co` the running task, in `state`, on its own stack. The caller's
    /// frames must already be parked, or its continuation saved to its chain.
    ///
    /// Returns the body of a coroutine that has not started. The caller then calls the body or drops
    /// it. Returns `#f` for a coroutine that has started.
    pub(crate) fn switch_to(&mut self, co: Gc<'gc, Task>, state: u32) -> Result<Value<'gc>, Fault> {
        let mc = self.mc();
        let from = self.task();
        leave(mc, self.segments.stack, from)?;
        resumed(mc, from, co, state);
        // The body starts a new task. No frame of it was replaced.
        self.tailed = false;
        let body = co.body(mc);
        if body == Value::FALSE && co.segment(mc).is_some() {
            self.enter_task(co)?;
            return Ok(body);
        }
        let segment = self.free_segment(from)?;
        self.segments.stack.switch(mc, segment);
        self.segments.task = co;
        co.set_body(mc, Value::FALSE);
        Ok(body)
    }

    /// Drops everything the suspended coroutine `task` holds, without running anything: its body, its
    /// continuation, its marks, its winders and its prompts. Its stack segment becomes the running
    /// task's spare segment if nothing else holds the frames on it. [`compact`] makes the same check.
    fn discard(&mut self, task: Gc<'gc, Task>) -> Result<(), Fault> {
        let mc = self.mc();
        unlist(mc, self.root, task);
        if let Some(segment) = task.segment(mc) {
            let base = task.base(mc) as usize;
            if held(mc, task.chain(mc), segment, base).is_some() {
                // Parked frames lie above `base`. They are dropped with the rest.
                let top = parked_top(mc, task).unwrap_or(base);
                segment.slots(mc).slice(0..top).ok_or(Fault::Malformed)?.fill(mc, Value::VOID);
                give(mc, self.task(), segment);
            }
            task.set_segment(mc, None);
            task.set_base(mc, 0);
        }
        task.set_park_base(mc, 0);
        prompts::empty(mc, task);
        task.set_prompts(mc, Value::NULL);
        task.set_spare(mc, None);
        task.set_body(mc, Value::FALSE);
        Ok(())
    }

    /// Suspends the active coroutine (implementing `co/yield`), returning `yielded` to its resumer,
    /// assuming the coroutine's frames are parked or its continuation is preserved on its chain.
    pub(crate) fn yield_coroutine(&mut self, yielded: Passed<'gc>) -> Step<'gc> {
        let mc = self.mc();
        let from = self.task();
        // A coroutine that is being closed runs only to unwind. The task that closed it is not waiting for a yield.
        if state(mc, from) == CLOSING {
            return Err(Fault::NotPending);
        }
        let Some(to) = of(mc, from.resumer(mc)) else {
            if !Pairs::new(mc).is_list(yielded.rest) {
                return Err(Fault::WrongType);
            }
            let yielded = yielded.to_list(mc)?;
            // If the next `Machine::run` resumes the machine without values, the yield returns no values.
            self.regs.set_values(mc, Value::NULL);
            return Ok(Some(Outcome::Yielded(yielded)));
        };
        // The values are taken off this task's stack before the stack moves back to the resumer's.
        let yielded = yielded.take(mc)?;
        leave(mc, self.segments.stack, from)?;
        suspended(mc, from, to);
        let evicted = idle(mc, self.root, from, self.idle)?;
        self.enter_task(to)?;
        if let Some(task) = evicted
            && let Some(segment) = compact(mc, task)?
        {
            give(mc, to, segment);
        }
        // The host entered the coroutine from a root task with no frames. The values go to the host.
        if self.hosted && to == self.root {
            return Ok(Some(Outcome::Yielded(yielded.list(mc)?)));
        }
        self.returned(yielded)
    }

    /// Hands the values in the proper list `values` to the host, for an operation that replied with a host yield. The running task
    /// waits at the call, with its frames parked or on its chain.
    ///
    /// No resumer sees the yield. The host entered a coroutine, and every task from that one to the running one goes on waiting
    /// for the next: [`waiting`] marks the chain, and [`Outer::rejoin`] enters it again. The machine's first task has frames of
    /// its own, so in a run of that task the machine waits as a whole, as after its `co/yield`.
    ///
    /// A task that is being closed waits too, in the middle of a `dynamic-wind` exit. What closes it is another task of the chain,
    /// or the host, and neither sees the yield. See [`Machine::close_coroutine`](crate::Machine::close_coroutine).
    ///
    /// Fails with [`Fault::NotPending`] while [`Machine::unwind`](crate::Machine::unwind) ends the tasks of a run that was stopped:
    /// that cleanup has a budget of its own, and it does not wait for the host.
    pub(crate) fn wait(&mut self, values: Value<'gc>) -> Step<'gc> {
        let mc = self.mc();
        let from = self.task();
        if !Pairs::new(mc).is_list(values) {
            return Err(Fault::WrongType);
        }
        if self.abandoning.is_some() {
            return Err(Fault::NotPending);
        }
        if !self.hosted {
            // If the next `Machine::run` resumes the machine without values, the call returns no values.
            self.regs.set_values(mc, Value::NULL);
            return Ok(Some(Outcome::Yielded(values)));
        }
        let root = self.root;
        let head = of(mc, root.resumed(mc)).ok_or(Fault::Malformed)?;
        // The walk over the chain costs one unit of fuel for each task. It is paid before anything changes.
        let (_, count) = innermost(mc, head);
        self.fuel.spend(count)?;
        leave(mc, self.segments.stack, from)?;
        waiting(mc, root, head);
        self.enter_task(root)?;
        // Every task of the chain joins the idle list, outermost first. So the tasks that have waited longest are compacted, as
        // suspended coroutines are, and a task that waits below others costs no more than one that waits alone.
        let mut next = Some(head);
        while let Some(task) = next {
            if let Some(evicted) = idle(mc, root, task, self.idle)?
                && let Some(segment) = compact(mc, evicted)?
            {
                give(mc, root, segment);
            }
            next = of(mc, task.resumed(mc));
        }
        Ok(Some(Outcome::Yielded(values)))
    }

    /// Makes the chain of tasks that waits for the host at `head` run again, entered from the running task. The task that made
    /// the call that waits becomes the running task, on its own stack. See [`Outer::wait`].
    ///
    /// The walk to that task costs one unit of fuel for each task of the chain. It is paid before anything changes.
    pub(crate) fn rejoin(&mut self, head: Gc<'gc, Task>) -> Result<(), Fault> {
        let mc = self.mc();
        let from = self.task();
        let (inner, count) = innermost(mc, head);
        self.fuel.spend(count)?;
        leave(mc, self.segments.stack, from)?;
        rejoined(mc, from, head);
        self.tailed = false;
        self.enter_task(inner)
    }

    /// Terminates the active coroutine with final status `state` (completed or failed) and switches back
    /// to its resumer `to`, releasing unheld stack segments.
    pub(crate) fn end(&mut self, task: Gc<'gc, Task>, state: u32, to: Gc<'gc, Task>) -> Result<(), Fault> {
        let mc = self.mc();
        let stack = &self.segments.stack;
        let base = stack.base();
        stack.set_top(base);
        // If base is 0, no continuation records hold frames on this segment, so the entire segment can be
        // reclaimed.
        let freed = if base == 0 {
            Some(stack.segment(mc))
        } else {
            None
        };
        set_state(mc, task, state);
        task.set_resumer(mc, Value::FALSE);
        prompts::empty(mc, task);
        task.set_prompts(mc, Value::NULL);
        task.set_spare(mc, None);
        // A task that has ended has no frames, so it records no segment.
        task.set_segment(mc, None);
        unlist(mc, self.root, task);
        self.back(to)?;
        if let Some(segment) = freed {
            give(mc, to, segment);
        }
        Ok(())
    }

    /// Allocates a segment for coroutine resumption: reuses `from`'s spare segment if available and
    /// sufficiently sized, or allocates a new segment.
    fn free_segment(&self, from: Gc<'gc, Task>) -> Result<Gc<'gc, Segment>, Fault> {
        let mc = self.mc();
        if let Some(spare) = from.spare(mc)
            && from.spare_base(mc) == 0
            && spare.len(mc) >= FIRST_SEGMENT
            && spare != self.segments.stack.segment(mc)
        {
            from.set_spare(mc, None);
            return Ok(spare);
        }
        Ok(Segment::new(mc, FIRST_SEGMENT)?)
    }

    /// Switches execution context back to coroutine `to`, which originally resumed the active task.
    fn back(&mut self, to: Gc<'gc, Task>) -> Result<(), Fault> {
        to.set_resumed(self.mc(), Value::FALSE);
        self.enter_task(to)
    }

    /// Restores the stack segment and base pointer to where `task` suspended and sets it as the active
    /// running task.
    fn enter_task(&mut self, task: Gc<'gc, Task>) -> Result<(), Fault> {
        let mc = self.mc();
        let Some(segment) = task.segment(mc) else {
            // The task was compacted while it waited for the host in a chain. Its frames are on its chain, and it goes on in a
            // free segment, as a compacted coroutine does when it is resumed.
            let segment = self.free_segment(self.task())?;
            self.segments.stack.switch(mc, segment);
            self.segments.task = task;
            return Ok(());
        };
        if !self.segments.stack.resume(mc, segment, task.base(mc) as usize) {
            return Err(Fault::Malformed);
        }
        self.segments.task = task;
        Ok(())
    }
}

/// Returns the action that completes a `co/close` or `co/reset` of `task`. `task` must have ended and
/// hold nothing. For a close, `renew` is `#f` and the action returns void. A reset first makes `task`
/// pending again with the procedure `renew` as its body, and then returns the coroutine.
pub(crate) fn closed<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, renew: Value<'gc>) -> Then<'gc> {
    if renew == Value::FALSE {
        return Then::Return(Value::VOID);
    }
    reset(mc, task, renew);
    Then::Return(Value::object(mc, task))
}
