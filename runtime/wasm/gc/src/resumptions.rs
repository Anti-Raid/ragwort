//! Yields that pass through coroutines: `co/yield-to`, which stops at the coroutine that catches a tag, and `co/yield` inside a
//! coroutine that has tags.
//!
//! The coroutines that such a yield passes wait as a chain, as they do for a host yield: each one is in `CORO_WAITING`, and its
//! `waiting` field holds the next one inward. Resuming the outermost one makes the whole chain run again.
//!
//! - After `co/yield-to`, the outermost coroutine waits too, and its `resumer` field holds a [`WasmResumption`]. Only that object can
//!   wake the chain, so no other code can answer in the handler's place, and an old one cannot answer a later `co/yield-to`.
//! - After `co/yield`, the outermost coroutine is the program's own, without tags. It is suspended, and `co/resume` takes it.

use ragwort_wasm_layout::objects::{WasmResumption, WasmResumptionFields};

use super::*;
use crate::coroutines::Taken;

/// The status of an operation on a resumption that was used before. It never leaves the runtime, whose statuses for the host are positive.
pub(in crate::coroutines) const USED: i32 = -1;

/// The coroutine at which a yield stops, going outward from the running one.
#[derive(Clone, Copy)]
enum Stop<'gc> {
    /// The first one that catches this tag.
    Tag(Value<'gc>),
    /// The first one without tags.
    Untagged,
}

/// Implements `(co/yield-to tag value)`. Without a coroutine that catches `tag`, it raises `unhandled-effect`.
pub fn coroutine_yield_to(tag: u64, value: u64) -> i32 {
    with_arena_mut(-crate::ERR_NOT_INITIALIZED, |rt| {
        let Runtime { arena, stacks, .. } = rt;
        let result = arena.mutate(|mc| stacks.yield_to(mc, Value::from_bits(tag), Value::from_bits(value)));
        report(result)
    })
}

thread_local! {
    /// The number of chains that were copied so far. It orders copies and resumptions by age.
    static COPIES: Cell<u64> = const { Cell::new(0) };
}

/// What an operation on a resumption returns: a resumption, or the fault that it raises.
type Resumption<'gc> = Result<Value<'gc>, Fault>;

/// Implements `(copy-resumption r)`.
pub fn copy_resumption(resumption: u64) -> u64 {
    with_resumption(resumption, Stacks::copy_resumption)
}

/// Implements `(own-resumption r)`.
pub fn own_resumption(resumption: u64) -> u64 {
    with_resumption(resumption, Stacks::own_resumption)
}

/// Calls `operation` with the running coroutine and `resumption`. It may run again after a collection.
fn with_resumption(resumption: u64, operation: for<'gc> fn(&Mutation<'gc>, Value<'gc>, Value<'gc>) -> Result<Resumption<'gc>, i32>) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let running = rt.stacks.current;
        let made = rt.run_collecting(|mc| {
            crate::room(mc, crate::SMALL)?;
            Ok(operation(mc, Value::from_bits(running), Value::from_bits(resumption))?.map(Value::to_bits))
        });
        if let Ok(Ok(bits)) = made {
            let Runtime { arena, stacks, .. } = rt;
            arena.mutate(|mc| stacks.show_chain(mc, Value::from_bits(bits)));
        }
        rt.pause_if_due();
        match made {
            Ok(Ok(bits)) => crate::report_u64(Ok(bits)),
            Ok(Err(fault)) => {
                crate::intrinsics::report_fault(fault);
                ERROR_SENTINEL
            }
            Err(status) => crate::report_u64(Err(status)),
        }
    })
}

impl Stacks {
    /// Tells the next collection to look at the stacks of the coroutines that `resumption` would wake. The collector takes the segment of a
    /// coroutine that never ran for empty, so this must follow each copy before anything can collect.
    pub(in crate::coroutines) fn show_chain<'gc>(&mut self, mc: &Mutation<'gc>, resumption: Value<'gc>) {
        let mut next = resumption.downcast::<WasmResumption>(mc).map_or(Value::FALSE, |resumption| resumption.coroutine(mc));
        while let Some(co) = next.downcast::<WasmCoroutine>(mc) {
            self.enter(mc, next);
            next = co.waiting(mc);
        }
    }

    /// Returns a new resumption for copies of the coroutines that `value` would wake. `value` stays unused. [`Stacks::show_chain`] must
    /// follow.
    pub(in crate::coroutines) fn copy_resumption<'gc>(mc: &Mutation<'gc>, running: Value<'gc>, value: Value<'gc>) -> Result<Resumption<'gc>, i32> {
        match Self::sharing_branch(mc, running, value)? {
            Ok(_) => Self::copy_chain(mc, value),
            Err(fault) => Ok(Err(fault)),
        }
    }

    /// Returns the resumption with which the running code can answer in place of `value`: `value` itself, or a copy if other branches
    /// of a copied body share `value`. The branch can do that once. [`Stacks::show_chain`] must follow.
    ///
    /// A chain that cannot be copied goes to the first branch that asks. The others get `cannot-copy`.
    pub(in crate::coroutines) fn own_resumption<'gc>(mc: &Mutation<'gc>, running: Value<'gc>, value: Value<'gc>) -> Result<Resumption<'gc>, i32> {
        let co = match Self::sharing_branch(mc, running, value)? {
            Ok(Some(co)) => co,
            Ok(None) => return Ok(Ok(value)),
            Err(fault) => return Ok(Err(fault)),
        };
        let copy = match Self::copy_chain(mc, value)? {
            Ok(copy) => copy,
            Err(Fault::CannotCopy) => match Self::take_chain(mc, value)? {
                Some(taken) => taken,
                None => return Ok(Err(Fault::CannotCopy)),
            },
            Err(fault) => return Ok(Err(fault)),
        };
        let branch = Pair::of(co.branch(mc)).ok_or(ERR_INVALID_ARG)?;
        let pairs = Pairs::new(mc);
        let used = pairs.cons(value, branch.tail(mc)).map_err(code)?;
        let branch = pairs.cons(branch.head(mc), used.value(mc)).map_err(code)?;
        co.set_branch(mc, branch.value(mc));
        Ok(Ok(copy))
    }

    /// Returns the outermost coroutine of the innermost branch around `running` that shares the resumption `value`: it was copied after
    /// `value` was made. Fails with `continuation-used` if a branch around `running` has used `value`.
    fn sharing_branch<'gc>(mc: &Mutation<'gc>, running: Value<'gc>, value: Value<'gc>) -> Result<Result<Option<Gc<'gc, WasmCoroutine>>, Fault>, i32> {
        let Some(resumption) = value.downcast::<WasmResumption>(mc) else { return Ok(Err(Fault::WrongType)) };
        let made = resumption.made(mc);
        let mut found = None;
        let mut innermost = 0;
        let mut at = running;
        while let Some(co) = at.downcast::<WasmCoroutine>(mc) {
            mc.spend_work(1).map_err(code)?;
            at = co.resumer(mc);
            let Some(branch) = Pair::of(co.branch(mc)) else { continue };
            for used in Pairs::new(mc).elements(branch.tail(mc)) {
                mc.spend_work(1).map_err(code)?;
                if used == value {
                    return Ok(Err(Fault::ContinuationUsed));
                }
            }
            let copy = branch.head(mc).as_fixnum().and_then(|number| u64::try_from(number).ok()).ok_or(ERR_INVALID_ARG)?;
            if copy > made && (found.is_none() || copy == innermost) {
                found = Some(co);
                innermost = copy;
            }
        }
        Ok(Ok(found))
    }

    /// Returns a new resumption that wakes the chain of `value` in its place, or `None` if a branch has taken the chain before.
    fn take_chain<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Option<Value<'gc>>, i32> {
        let resumption = value.downcast::<WasmResumption>(mc).ok_or(ERR_TYPE)?;
        let Some(outermost) = resumption.coroutine(mc).downcast::<WasmCoroutine>(mc) else { return Ok(None) };
        let taken = Self::new_resumption(mc, outermost)?;
        outermost.set_resumer(mc, taken);
        resumption.set_coroutine(mc, Value::TRUE);
        Ok(Some(taken))
    }

    /// Copies the coroutines that the resumption `value` would wake, and returns a resumption for the copies. The originals and the copies
    /// are two branches from now on. Costs a unit of work for each slot that it copies.
    ///
    /// The copies share all that the slots refer to, such as boxes, tables and winders.
    fn copy_chain<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Resumption<'gc>, i32> {
        let Some(resumption) = value.downcast::<WasmResumption>(mc) else { return Ok(Err(Fault::WrongType)) };
        if resumption.coroutine(mc) == Value::TRUE {
            return Ok(Err(Fault::CannotCopy));
        }
        let Some(outermost) = resumption.coroutine(mc).downcast::<WasmCoroutine>(mc).filter(|co| co.resumer(mc) == value) else {
            return Ok(Err(Fault::ContinuationUsed));
        };
        let mut next = Value::object(mc, outermost);
        while let Some(co) = next.downcast::<WasmCoroutine>(mc) {
            mc.spend_work(1).map_err(code)?;
            if co.tags(mc) == Value::NULL {
                return Ok(Err(Fault::CannotCopy));
            }
            next = co.waiting(mc);
        }
        let number = COPIES.get() + 1;
        COPIES.set(number);
        let first = Self::copy_waiting(mc, outermost, number)?;
        let copy = Self::new_resumption(mc, first)?;
        first.set_resumer(mc, copy);
        let (mut original, mut parent) = (outermost, first);
        while let Some(co) = original.waiting(mc).downcast::<WasmCoroutine>(mc) {
            let made = Self::copy_waiting(mc, co, number)?;
            made.set_resumer(mc, Value::object(mc, parent));
            parent.set_waiting(mc, Value::object(mc, made));
            (original, parent) = (co, made);
        }
        Ok(Ok(copy))
    }

    /// Makes a resumption for the chain whose outermost coroutine is `co`.
    fn new_resumption<'gc>(mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>) -> Result<Value<'gc>, i32> {
        let made = WasmResumption::new(mc, Value::object(mc, co), COPIES.get()).map_err(code)?;
        Ok(Value::object(mc, made))
    }

    /// Returns a copy of the waiting coroutine `co`, with a segment of its own. Its `resumer` and `waiting` are `#f`. Both belong to
    /// branches of copy `number`, which have used what `co` has.
    fn copy_waiting<'gc>(mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>, number: u64) -> Result<Gc<'gc, WasmCoroutine>, i32> {
        let old = co.segment(mc).downcast::<Segment>(mc).ok_or(ERR_INVALID_ARG)?;
        let top = co.top(mc) as usize;
        let len = top + DEFAULT_SLOTS as usize;
        mc.spend_work(len as u64).map_err(code)?;
        let segment = Segment::new(mc, len).map_err(code)?;
        crate::note_allocated(len * SLOT);
        let frames = old.slots(mc).slice(0..top).ok_or(ERR_OUT_OF_BOUNDS)?;
        segment.slots(mc).slice(0..top).ok_or(ERR_OUT_OF_BOUNDS)?.copy_from(mc, frames);
        let used = Pair::of(co.branch(mc)).map_or(Value::NULL, |branch| branch.tail(mc));
        let number = i64::try_from(number).ok().and_then(Value::fixnum).ok_or(ERR_OUT_OF_BOUNDS)?;
        let branch = Pairs::new(mc).cons(number, used).map_err(code)?.value(mc);
        co.set_branch(mc, branch);
        WasmCoroutine::new(
            mc,
            co.proc(mc),
            Value::object(mc, segment),
            Value::FALSE,
            co.winders(mc),
            co.top(mc),
            co.frame(mc),
            CORO_WAITING,
            0,
            co.marks(mc),
            co.delimiter(mc),
            Value::FALSE,
            co.finalizers(mc),
            co.tags(mc),
            branch,
        )
        .map_err(code)
    }

    /// Suspends the running coroutine and those around it, up to the one that catches `tag`. The resume of that one returns a
    /// resumption, `tag` and `value`.
    pub(in crate::coroutines) fn yield_to<'gc>(&mut self, mc: &Mutation<'gc>, tag: Value<'gc>, value: Value<'gc>) -> Result<i32, i32> {
        let outermost = match self.stop_of_yield(mc, Stop::Tag(tag))? {
            Ok(co) => co,
            Err(Fault::UnhandledEffect) => {
                let irritants = Pairs::new(mc).list(&[tag, value]).map_err(code)?;
                let jump = make_raise(mc, blamed_condition(mc, Fault::UnhandledEffect, None, irritants)?)?;
                return self.jump(mc, jump);
            }
            Err(fault) => return self.raise_fault(mc, fault),
        };
        note_allocated(MADE);
        let resumption = Self::new_resumption(mc, outermost)?;
        let owner = self.park_up_to(mc, outermost)?;
        outermost.set_resumer(mc, resumption);
        self.back_to(mc, owner)?;
        let at = i32::try_from(self.window.frame.get()).map_err(|_| ERR_OUT_OF_BOUNDS)?;
        self.put(mc, 3, [resumption, tag, value].into_iter())?;
        self.window.value.set(Value::VALUES.to_bits());
        Ok(at)
    }

    /// Yields `value` from the running coroutine, which has tags, as `co/yield` does: out of the nearest coroutine without tags. `taken`
    /// are the values that go with a `VALUES`.
    #[cold]
    #[inline(never)]
    pub(in crate::coroutines) fn yield_through<'gc>(&mut self, mc: &Mutation<'gc>, value: Value<'gc>, taken: Option<Taken<'gc>>) -> Result<i32, i32> {
        let outermost = match self.stop_of_yield(mc, Stop::Untagged)? {
            Ok(co) => co,
            Err(fault) => return self.raise_fault(mc, fault),
        };
        let owner = self.park_up_to(mc, outermost)?;
        outermost.set_state(mc, CORO_SUSPENDED);
        self.back_to(mc, owner)?;
        let at = i32::try_from(self.window.frame.get()).map_err(|_| ERR_OUT_OF_BOUNDS);
        self.put_taken(mc, taken, at)?;
        self.switched_suspend(mc, at, value, Fault::NoCoroutine)
    }

    /// Returns the coroutine at which a yield stops, or the fault that it raises. Costs a unit of work for each coroutine and each tag
    /// that it looks at.
    fn stop_of_yield<'gc>(&self, mc: &Mutation<'gc>, stop: Stop<'gc>) -> Result<Result<Gc<'gc, WasmCoroutine>, Fault>, i32> {
        // The first reason why the yield cannot pass. It only counts if there is a coroutine to stop at.
        let mut refused = None;
        let mut at = Value::from_bits(self.current);
        while let Some(co) = at.downcast::<WasmCoroutine>(mc) {
            mc.spend_work(1).map_err(code)?;
            refused = refused.or(self.refuses_yield(mc, co));
            let stops = match stop {
                Stop::Untagged => co.tags(mc) == Value::NULL,
                Stop::Tag(tag) => Self::catches(mc, co, tag)?,
            };
            let hosted = self.resumed_by_host(mc, co)?;
            // The host takes an ordinary yield, and no other.
            if hosted && !(stops && matches!(stop, Stop::Untagged)) {
                refused = refused.or(Some(Fault::NoCoroutine));
            }
            if stops {
                return Ok(match refused {
                    Some(fault) => Err(fault),
                    None => Ok(co),
                });
            }
            at = co.resumer(mc);
        }
        Ok(Err(match stop {
            Stop::Tag(_) => Fault::UnhandledEffect,
            Stop::Untagged => Fault::NoCoroutine,
        }))
    }

    /// Returns whether `tag` is one of the tags of `co`.
    fn catches<'gc>(mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>, tag: Value<'gc>) -> Result<bool, i32> {
        let mut tags = co.tags(mc);
        while let Some(pair) = Pair::of(tags) {
            mc.spend_work(1).map_err(code)?;
            if pair.head(mc) == tag {
                return Ok(true);
            }
            tags = pair.tail(mc);
        }
        Ok(false)
    }

    /// Returns whether the host resumed the running coroutine `co`: the top record of its resumer is a [`RecordKind::HostEntry`].
    fn resumed_by_host<'gc>(&self, mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>) -> Result<bool, i32> {
        let Away { segment, top, frame, .. } = self.away(mc, co.resumer(mc)).ok_or(ERR_INVALID_ARG)?;
        Ok(Header::read(segment.item_slots::<slot::u64>(mc).words(), top, frame)?.kind == RecordKind::HostEntry)
    }

    /// [Parks](Stacks::park) the running coroutine and those around it up to `outermost`. Returns the program that resumed `outermost`.
    fn park_up_to<'gc>(&mut self, mc: &Mutation<'gc>, outermost: Gc<'gc, WasmCoroutine>) -> Result<Value<'gc>, i32> {
        let running = Value::from_bits(self.current).downcast::<WasmCoroutine>(mc).ok_or(ERR_INVALID_ARG)?;
        let owner = outermost.resumer(mc);
        self.park(mc, running, outermost)?;
        Ok(owner)
    }

    /// Makes the chain run again that the resumption `value` stands for. Fails with [`USED`] if it was used before, and with
    /// [`ERR_TYPE`] if `value` is no resumption.
    #[cold]
    #[inline(never)]
    pub(in crate::coroutines) fn use_resumption<'gc>(&mut self, mc: &Mutation<'gc>, value: Value<'gc>) -> Result<i32, i32> {
        let outermost = Self::take_resumption(mc, value)?;
        self.rejoin(mc, outermost)
    }

    /// Uses up the resumption `value` and returns the outermost coroutine of its chain. Fails as [`Stacks::use_resumption`] does.
    fn take_resumption<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Gc<'gc, WasmCoroutine>, i32> {
        let resumption = value.downcast::<WasmResumption>(mc).ok_or(ERR_TYPE)?;
        let outermost = resumption.coroutine(mc).downcast::<WasmCoroutine>(mc).ok_or(USED)?;
        resumption.set_coroutine(mc, Value::FALSE);
        // The chain may have been closed through its coroutine, and that one reset to a new body since.
        if outermost.resumer(mc) != value {
            return Err(USED);
        }
        Ok(outermost)
    }

    /// Implements `co/close` of `value`, which is no coroutine. A resumption's chain ends, the innermost coroutine first. `renew` is the
    /// procedure of a `co/reset`, which takes no resumption.
    pub(super) fn close_resumption<'gc>(&mut self, mc: &Mutation<'gc>, value: Value<'gc>, renew: Value<'gc>) -> Result<i32, i32> {
        if renew != Value::FALSE {
            return self.raise_fault(mc, Fault::WrongType);
        }
        match Self::take_resumption(mc, value) {
            Ok(outermost) => self.close_coroutine(mc, Value::object(mc, outermost), Value::FALSE),
            Err(ERR_TYPE) => self.raise_fault(mc, Fault::WrongType),
            Err(USED) => self.raise_fault(mc, Fault::ContinuationUsed),
            Err(status) => Err(status),
        }
    }

    /// Returns the innermost running coroutine without tags, or `#f` for the main program.
    pub(crate) fn untagged<'gc>(&self, mc: &Mutation<'gc>) -> Result<Value<'gc>, i32> {
        let mut at = Value::from_bits(self.current);
        while let Some(co) = at.downcast::<WasmCoroutine>(mc)
            && co.tags(mc) != Value::NULL
        {
            mc.spend_work(1).map_err(code)?;
            at = co.resumer(mc);
        }
        Ok(at)
    }
}
