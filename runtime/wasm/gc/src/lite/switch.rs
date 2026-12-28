//! The switches of the lite tier: between coroutines, to a host function and back, and through the finalizers of a coroutine.
//!
//! # A program that waits
//!
//! An operation that leaves the running program writes its link as a call does. Then the program uses the slots up to that link and no
//! more, so its first free slot tells where it goes on: the link is below it, and the results go where the results of a call go. The
//! link 0 there says that the host started the run with this switch, so the results are those of the run.
//!
//! The first frame of a coroutine has its procedure in the slot of the start record that holds the body.
//!
//! # Running out of memory
//!
//! An operation that runs out of memory runs again after a collection. So each one here allocates before it changes anything, or changes
//! only what a second run changes in the same way.
//!
//! # Finalizers
//!
//! The program that resumed or closed the coroutine calls them. Above the link that it waits at are the [`WasmJump`] that says how the
//! coroutine ended, the list of the finalizers that have not run yet, and the frame of the running one. The link of that frame has a
//! distance but no operation.
//!
//! # Closing
//!
//! A coroutine that is closed while it waits inside `dynamic-wind` runs the `after`s itself, innermost first. Its frames are dropped, and
//! the slot after the link of its first frame holds what the last `after` that raised did raise, or `VALUES`. Then the program that closes
//! it goes on: it has the procedure of a reset in the slot after its link, and gets that outcome in the next one.
//!
//! A coroutine that waits for another one closes that one first, as if it had called `co/close` itself, so the innermost one ends first.

use ragwort_common_types::gc::Segment;
use ragwort_wasm_layout::{HOST_CO_YIELD, HOST_RAISE, HOST_TAIL_CALL, HOST_VALUE, HOST_YIELD, JumpKind, START_BODY};

use super::*;
use crate::coroutines::records::finalizers::Ended;
use crate::coroutines::{DEFAULT_SLOTS, records};
use crate::marks::Marks;
use crate::{
    CORO_CLOSING, CORO_DEAD, CORO_FAILED, CORO_NEW, CORO_RUNNING, CORO_SUSPENDED, CORO_WAITING, WasmCoroutine, WasmCoroutineFields, WasmJump,
    WasmJumpFields,
};

/// The first register of the first frame of a coroutine.
pub(super) const FIRST_BASE: usize = START_BODY as usize + 2;

/// From the slot after a waiting program's link to the first register of a finalizer that it calls.
const FINALIZER_DISTANCE: usize = 4;

/// From the first register of the first frame of a coroutine that is being closed to that of an `after`, or to the slot at which it
/// closes the coroutine that it waited for. It differs from
/// [`FINALIZER_DISTANCE`], which tells the two apart.
const EXIT_DISTANCE: usize = 5;

/// A call of a host function. Its arguments are the `count` slots from `first` up.
#[derive(Clone, Copy)]
pub(super) struct HostCall {
    pub(super) number: u16,
    pub(super) first: usize,
    pub(super) count: usize,
}

impl HostCall {
    /// Calls the function. No mutation may be open, since the function can call every export of the runtime.
    pub(super) fn make(self) -> Pending {
        crate::start_call();
        let status = crate::abi::host_call(i32::from(self.number), self.first as i32, self.count as i32);
        Pending::Reply { status, fault: crate::last_error() as i32 }
    }
}

/// How a run ends if the host waits for the values that a program gets.
#[derive(Clone, Copy)]
pub(super) enum Gives {
    Returned,
    Yielded,
    HostYielded,
}

/// Returns whether the lite tier runs or closes the coroutine `co`: its code, the procedure `renew` that it is reset to, or its finalizers
/// are lite procedures.
pub(crate) fn is_coroutine(co: u64, renew: u64) -> bool {
    with_arena_mut(false, |rt| {
        rt.arena.mutate(|mc| {
            let Some(co) = Value::from_bits(co).downcast::<WasmCoroutine>(mc) else { return false };
            let finalizer = Pair::of(co.finalizers(mc)).map_or(Value::NULL, |finalizers| finalizers.head(mc));
            for procedure in [co.proc(mc), Value::from_bits(renew), finalizer] {
                if procedure.downcast::<LiteClosure>(mc).is_some() {
                    return true;
                }
            }
            Stacks::runs_lite(mc, co)
        })
    })
}

impl Stacks {
    /// Returns whether the coroutine `co` has started and runs lite code.
    fn runs_lite<'gc>(mc: &Mutation<'gc>, co: Gc<'gc, WasmCoroutine>) -> bool {
        let Some(segment) = co.segment(mc).downcast::<Segment>(mc) else { return false };
        let body = segment.item_slots::<slot::u64>(mc).words().get(START_BODY as usize);
        body.is_some_and(|body| co.state(mc) != CORO_NEW && Value::from_bits(body.get()).downcast::<LiteClosure>(mc).is_some())
    }

    /// Makes sure that `owner`, a coroutine or `#f` for the main program that does not run now, has `count` free slots.
    fn make_room<'gc>(&mut self, mc: &Mutation<'gc>, owner: Value<'gc>, count: usize) -> Result<(), i32> {
        let (old, top) = self.place(mc, owner).ok_or(ERR_INVALID_ARG)?;
        if top + count <= old.len(mc) {
            return Ok(());
        }
        let len = (top + count).max(old.len(mc).saturating_mul(2));
        mc.spend_work(len as u64).map_err(code)?;
        let segment = Segment::new(mc, len).map_err(code)?;
        crate::note_allocated(len.saturating_mul(SLOT));
        let frames = old.slots(mc).slice(0..top).ok_or(ERR_INVALID_ARG)?;
        segment.slots(mc).slice(0..top).ok_or(ERR_INVALID_ARG)?.copy_from(mc, frames);
        self.give_segment(mc, owner, segment, top);
        Ok(())
    }

    /// Ends the coroutines that a run entered and did not leave, up to the program `home`. The run failed, so nothing may run any more,
    /// their finalizers included.
    pub(super) fn abandon(&mut self, mc: &Mutation<'_>, home: u64) {
        while self.current != home
            && let Some(co) = Value::from_bits(self.current).downcast::<WasmCoroutine>(mc)
        {
            co.set_finalizers(mc, Value::NULL);
            self.window.winders.set(Value::NULL.to_bits());
            if self.leave(mc, CORO_DEAD).is_err() {
                return;
            }
        }
    }
}

impl<'gc> Machine<'_, 'gc> {
    /// Runs `op`, an operation that leaves the running program. Its registers start at slot `at`, and its link is written.
    pub(super) fn switch(&mut self, op: Op, at: usize) -> Run<'gc, Next<'gc>> {
        match op {
            Op::Resume { count, .. } => self.resume(at, count as usize),
            Op::ResumeTop { .. } => self.resume(at, self.open_end - at - 2),
            Op::Yield { count, .. } => self.yield_values(at + 2, count as usize),
            Op::YieldTop { .. } => self.yield_values(at + 2, self.open_end - at - 2),
            Op::ResumeError { .. } => self.resume_error(at),
            Op::Close { .. } => self.close(at),
            Op::DebugInfo { .. } | Op::DebugTraceback { .. } => self.inspect(op, at),
            _ => Err(Stop::malformed()),
        }
    }

    /// Returns the slots of `owner`, which does not run now, and its first free slot.
    pub(super) fn away(&self, owner: Value<'gc>) -> Run<'gc, (&'gc [Cell<u64>], usize)> {
        let (segment, top) = self.stacks.place(self.mc, owner).ok_or(Stop::malformed())?;
        Ok((segment.item_slots::<slot::u64>(self.mc).words(), top))
    }

    /// Returns the `count` slots from `first` up.
    fn values(&self, first: usize, count: usize) -> Run<'gc, &'gc [Cell<u64>]> {
        let slots: &'gc [Cell<u64>] = self.slots;
        if count > ON_STACK {
            self.mc.spend_work(count as u64)?;
        }
        slots.get(first..first + count).ok_or(Stop::malformed())
    }

    /// Returns the value that a program raises when it goes on at slot `base` of `slots` with `count` values, if it wants another number of
    /// them.
    pub(super) fn misfit(&self, slots: &'gc [Cell<u64>], base: usize, count: usize) -> Run<'gc, Option<Value<'gc>>> {
        let (next, distance) = Self::split(slots[base - 1].get());
        if next == 0 {
            return Ok(None);
        }
        let caller = self.frame_in(slots, base - distance).map_err(Stop::status)?;
        let want = caller.want(next).ok_or(Stop::malformed())?;
        if takes(want, count) {
            return Ok(None);
        }
        match self.wrong_count(want) {
            Stop::Raise(raised) => Ok(Some(raised)),
            stop => Err(stop),
        }
    }

    /// Gives `count` values to the running program, which goes on at slot `base`. [`Machine::misfit`] has checked them, and the slots
    /// from `base` up have room.
    pub(super) fn deliver(&mut self, base: usize, count: usize, values: impl Iterator<Item = u64>, gives: Gives) -> Run<'gc, Next<'gc>> {
        let to = base - 2;
        let (next, distance) = Self::split(self.slots[base - 1].get());
        for (slot, value) in self.slots[to..to + count].iter().zip(values) {
            slot.set(value);
        }
        self.open_end = 0;
        if next == 0 && distance == EXIT_DISTANCE {
            return Ok(Next::Pending(base - distance, Pending::Exits));
        }
        if next == 0 {
            let mut value = self.slots[to].get();
            if count != 1 {
                self.stacks.window.count.set(count as u64);
                value = Value::VALUES.to_bits();
            }
            return Ok(Next::Finished(match gives {
                Gives::Returned => Finished::Returned(value),
                Gives::Yielded => Finished::Yielded(value),
                Gives::HostYielded => Finished::HostYielded(value),
            }));
        }
        let caller = self.frame(base - distance).map_err(Stop::status)?;
        if matches!(caller.want(next), Some(WANT_ALL | WANT_TAIL)) {
            self.open_end = to + count;
        }
        Ok(Next::Run(caller, next))
    }

    /// Goes on in the program that has just become the running one, with `values` or with the raise of `refused`.
    fn arrive(&mut self, refused: Option<Value<'gc>>, values: &'gc [Cell<u64>], gives: Gives) -> Run<'gc, Next<'gc>> {
        self.show()?;
        let base = self.stacks.used().map_err(Stop::status)?;
        if let Some(raised) = refused {
            return Ok(Next::Raise(Raise::new(base, None, raised)));
        }
        self.deliver(base, values.len(), values.iter().map(Cell::get), gives)
    }

    /// Returns the coroutine that goes on when `co` is resumed. Only the host can resume one that waits for it, and then the innermost
    /// one goes on.
    fn resumed(&self, co: Value<'gc>, by_host: bool) -> Run<'gc, Gc<'gc, WasmCoroutine>> {
        let mc = self.mc;
        let Some(mut made) = co.downcast::<WasmCoroutine>(mc) else { return Err(self.fault(Fault::WrongType)) };
        let state = made.state(mc);
        if state == CORO_NEW {
            return Ok(made);
        }
        let waits = by_host && state == CORO_WAITING && !Stacks::waits_inside(mc, made);
        if !Stacks::runs_lite(mc, made) || !(waits || state == CORO_SUSPENDED) {
            return Err(self.fault(Fault::NotPending));
        }
        if waits {
            while let Some(inner) = made.waiting(mc).downcast::<WasmCoroutine>(mc) {
                mc.spend_work(1)?;
                made = inner;
            }
        }
        Ok(made)
    }

    /// Makes the coroutine in slot `at` the running program. The one that runs now waits at the link in slot `at + 1`.
    fn enter_coroutine(&mut self, at: usize) -> Run<'gc, ()> {
        let co = Value::from_bits(self.slots[at].get());
        self.stacks.set_used(at + 2);
        let entered = if self.slots[at + 1].get() == 0 {
            self.stacks.host_enter(self.mc, co)
        } else {
            self.stacks.resume(self.mc, co)
        };
        entered.map(|_| ()).map_err(|status| Stop::Exit(Exit::Fatal(status)))
    }

    /// Resumes the coroutine in slot `at` with the `count` values from slot `at + 2` up.
    pub(super) fn resume(&mut self, at: usize, count: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let target = self.resumed(Value::from_bits(self.slots[at].get()), self.slots[at + 1].get() == 0)?;
        let values = self.values(at + 2, count)?;
        let owner = Value::object(mc, target);
        let starts = target.state(mc) == CORO_NEW;
        let mut refused = None;
        if !starts {
            let (slots, top) = self.away(owner)?;
            refused = self.misfit(slots, top, count)?;
        }
        self.stacks.make_room(mc, owner, count + 1).map_err(Stop::status)?;
        self.enter_coroutine(at)?;
        if !starts {
            return self.arrive(refused, values, Gives::Returned);
        }
        self.show()?;
        self.open_end = 0;
        self.slots[FIRST_BASE - 1].set(0);
        for (slot, value) in self.slots[FIRST_BASE..].iter().zip(values) {
            slot.set(value.get());
        }
        Ok(Next::Pending(FIRST_BASE, Pending::Call(count)))
    }

    /// Resumes the coroutine in slot `at` by raising the value in slot `at + 2` there. A new one runs none of its code.
    pub(super) fn resume_error(&mut self, at: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let target = self.resumed(Value::from_bits(self.slots[at].get()), self.slots[at + 1].get() == 0)?;
        let raised = Value::from_bits(self.slots[at + 2].get());
        let starts = target.state(mc) == CORO_NEW;
        self.stacks.make_room(mc, Value::object(mc, target), 2).map_err(Stop::status)?;
        self.enter_coroutine(at)?;
        self.show()?;
        let mut base = self.stacks.used().map_err(Stop::status)?;
        if starts {
            base = FIRST_BASE;
            self.slots[base - 1].set(0);
        }
        Ok(Next::Raise(Raise::new(base, None, raised)))
    }

    /// Yields the `count` values from slot `first` up to the program that resumed this one, which then waits at the link before them.
    fn yield_values(&mut self, first: usize, count: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let running = Value::from_bits(self.stacks.current).downcast::<WasmCoroutine>(mc);
        // The coroutine that the run started in was not resumed by it.
        let Some(running) = running.filter(|_| self.stacks.current != self.home) else { return Err(self.fault(Fault::NoCoroutine)) };
        if let Some(fault) = self.stacks.refuses_yield(mc, running) {
            return Err(self.fault(fault));
        }
        let values = self.values(first, count)?;
        let owner = running.resumer(mc);
        let (slots, top) = self.away(owner)?;
        let refused = self.misfit(slots, top, count)?;
        self.stacks.make_room(mc, owner, count).map_err(Stop::status)?;
        self.stacks.set_used(first);
        self.stacks.leave(mc, CORO_SUSPENDED).map_err(Stop::status)?;
        self.arrive(refused, values, Gives::Yielded)
    }

    /// Yields the `count` values from slot `first` up to the host. The running coroutine and those that it runs in wait until the host
    /// resumes the outermost one.
    fn host_yield(&mut self, first: usize, count: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let running = Value::from_bits(self.stacks.current).downcast::<WasmCoroutine>(mc);
        let Some(running) = running.filter(|_| self.stacks.current != self.home) else { return Err(self.fault(Fault::NoCoroutine)) };
        let mut outermost = running;
        let owner = loop {
            mc.spend_work(1)?;
            if let Some(fault) = self.stacks.refuses_yield(mc, outermost) {
                return Err(self.fault(fault));
            }
            let owner = outermost.resumer(mc);
            if owner.to_bits() == self.home {
                break owner;
            }
            outermost = owner.downcast::<WasmCoroutine>(mc).ok_or(Stop::malformed())?;
        };
        let (slots, top) = self.away(owner)?;
        if slots[top - 1].get() != 0 {
            // The host called a procedure, and that resumed the outermost coroutine.
            return Err(self.fault(Fault::NoCoroutine));
        }
        let values = self.values(first, count)?;
        self.stacks.make_room(mc, owner, count).map_err(Stop::status)?;
        self.stacks.set_used(first);
        self.stacks.park(mc, running, outermost).map_err(Stop::status)?;
        self.stacks.back_to(mc, owner).map_err(Stop::status)?;
        self.arrive(None, values, Gives::HostYielded)
    }

    /// Goes on after the first frame of a run, of a coroutine, of an `after` or of a finalizer returned the `count` values from slot `from` up. The frame
    /// is at `base`, and `distance` is that of its link.
    pub(super) fn returned_first(&mut self, base: usize, distance: usize, from: usize, count: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        if distance == EXIT_DISTANCE {
            return Ok(Next::Pending(base - distance, Pending::Exits));
        }
        if distance != 0 {
            return Ok(Next::Pending(base - distance, Pending::Finalize));
        }
        let values = self.values(from, count)?;
        if self.stacks.current == self.home {
            return self.deliver(base, count, values.iter().map(Cell::get), Gives::Returned);
        }
        let co = Value::from_bits(self.stacks.current).downcast::<WasmCoroutine>(mc).ok_or(Stop::malformed())?;
        let owner = co.resumer(mc);
        if co.finalizers(mc) == Value::NULL {
            let (slots, top) = self.away(owner)?;
            let refused = self.misfit(slots, top, count)?;
            self.stacks.make_room(mc, owner, count).map_err(Stop::status)?;
            self.stacks.leave(mc, CORO_DEAD).map_err(Stop::status)?;
            return self.arrive(refused, values, Gives::Returned);
        }
        let ended = if let [only] = values {
            Ended::Finished { value: Value::from_bits(only.get()), list: Value::NULL }
        } else {
            let list = Pairs::new(mc).list_with_tail(values.iter().map(|value| Value::from_bits(value.get())), Value::NULL)?;
            Ended::Finished { value: Value::VALUES, list }
        };
        self.end_finalized(co, ended, Value::FALSE, CORO_DEAD)
    }

    /// Ends the running coroutine, which did not catch `raised`, whose recorded calls are `trace`. [`Next::Raise`] says where the program that resumed it raises the value,
    /// unless finalizers run first.
    pub(super) fn failed_coroutine(&mut self, raised: Value<'gc>, trace: Value<'gc>) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let co = Value::from_bits(self.stacks.current).downcast::<WasmCoroutine>(mc).ok_or(Stop::malformed())?;
        if co.state(mc) == CORO_CLOSING {
            // An `after` raised this. The other ones still run.
            self.slots[FIRST_BASE].set(raised.to_bits());
            self.slots[FIRST_BASE + 1].set(trace.to_bits());
            return Ok(Next::Pending(FIRST_BASE, Pending::Exits));
        }
        if co.finalizers(mc) != Value::NULL {
            return self.end_finalized(co, Ended::Error(raised), trace, CORO_FAILED);
        }
        self.stacks.leave(mc, CORO_FAILED).map_err(Stop::status)?;
        self.arrive(Some(raised), &[], Gives::Returned)
    }

    /// Leaves the running coroutine `co`, which has finalizers, in `state`, and has the program that resumed it call them. If it raised,
    /// `trace` has the recorded calls.
    fn end_finalized(&mut self, co: Gc<'gc, WasmCoroutine>, ended: Ended<'gc>, trace: Value<'gc>, state: u32) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        self.stacks.make_room(mc, co.resumer(mc), 2).map_err(Stop::status)?;
        let finalize = Stacks::take_finalizers(mc, co, ended).map_err(Stop::status)?;
        self.stacks.leave(mc, state).map_err(Stop::status)?;
        self.show()?;
        let base = self.stacks.used().map_err(Stop::status)?;
        let finalize = finalize.ok_or(Stop::malformed())?;
        finalize.set_trace(mc, trace);
        Ok(self.start_finalizers(base, finalize))
    }

    /// Has the running program, which waits at slot `base`, call the finalizers of `finalize`. Two slots there have room.
    fn start_finalizers(&mut self, base: usize, finalize: Gc<'gc, WasmJump>) -> Next<'gc> {
        self.open_end = 0;
        self.slots[base].set(Value::object(self.mc, finalize).to_bits());
        self.slots[base + 1].set(finalize.target(self.mc).to_bits());
        Next::Pending(base, Pending::Finalize)
    }

    /// Calls the next finalizer for the program that waits at slot `base`, or goes on there as the coroutine ended if none is left.
    pub(super) fn finalize(&mut self, base: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let pairs = Pairs::new(mc);
        let malformed = Stop::malformed();
        let Some(jump) = Value::from_bits(self.slots[base].get()).downcast::<WasmJump>(mc) else { return Err(malformed) };
        let Some(finalizers) = Pair::of(Value::from_bits(self.slots[base + 1].get())) else {
            return self.finalized(base, jump);
        };
        mc.spend_work(1)?;
        let (finalizer, arguments) = (finalizers.head(mc), jump.list(mc));
        let Some(count) = pairs.list_len(arguments).and_then(|count| usize::try_from(count).ok()) else { return Err(malformed) };
        mc.spend_work(count as u64)?;
        let called = base + FINALIZER_DISTANCE;
        self.reserve(base + 2, 2 + count)?;
        self.slots[called - 2].set(finalizer.to_bits());
        self.slots[called - 1].set(Self::link(base, 0, called));
        for (slot, argument) in self.slots[called..called + count].iter().zip(pairs.elements(arguments)) {
            slot.set(argument.to_bits());
        }
        let (frame, entry) = self.enter(called - 2, count)?;
        self.slots[base + 1].set(finalizers.tail(mc).to_bits());
        Ok(Next::Run(frame, entry))
    }

    /// Goes on at slot `base` as the coroutine of `jump` ended. All its finalizers have run.
    fn finalized(&mut self, base: usize, jump: Gc<'gc, WasmJump>) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let delivered = jump.delivered(mc);
        if jump.kind(mc) == JumpKind::FinalizeRaise as u32 {
            return Ok(Next::Raise(Raise { base, at: None, raised: delivered, trace: jump.trace(mc) }));
        }
        if delivered != Value::VALUES {
            return self.deliver(base, 1, std::iter::once(delivered.to_bits()), Gives::Returned);
        }
        let pairs = Pairs::new(mc);
        let malformed = Stop::malformed();
        // The arguments of the finalizers are `finished` and the values.
        let Some(arguments) = Pair::of(jump.list(mc)) else { return Err(malformed) };
        let values = arguments.tail(mc);
        let Some(count) = pairs.list_len(values).and_then(|count| usize::try_from(count).ok()) else { return Err(malformed) };
        mc.spend_work(count as u64)?;
        if let Some(raised) = self.misfit(self.slots, base, count)? {
            return Ok(Next::Raise(Raise::new(base, None, raised)));
        }
        self.reserve(base + 2, count)?;
        self.deliver(base, count, pairs.elements(values).map(Value::to_bits), Gives::Returned)
    }

    /// Closes the coroutine in slot `at`, or resets it to the procedure in slot `at + 2` unless that is `#f`.
    pub(super) fn close(&mut self, at: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let base = at + 2;
        let (co, renew) = (Value::from_bits(self.slots[at].get()), Value::from_bits(self.slots[base].get()));
        let renews = renew != Value::FALSE;
        if renews && Kind::of_in(renew, &KINDS) != Kind::Procedure {
            return Err(self.fault(Fault::WrongType));
        }
        let Some(made) = co.downcast::<WasmCoroutine>(mc) else { return Err(self.fault(Fault::WrongType)) };
        let state = made.state(mc);
        if !matches!(state, CORO_NEW | CORO_SUSPENDED | CORO_WAITING | CORO_DEAD | CORO_FAILED) || Stacks::waits_inside(mc, made) {
            return Err(self.fault(Fault::NotPending));
        }
        self.reserve(base + 1, 2)?;
        let not_ended = matches!(state, CORO_NEW | CORO_SUSPENDED | CORO_WAITING);
        if not_ended && (made.winders(mc) != Value::NULL || made.waiting(mc) != Value::FALSE) {
            return self.start_exits(base, made);
        }
        self.slots[base + 1].set(Value::VALUES.to_bits());
        self.slots[base + 2].set(Value::FALSE.to_bits());
        self.closed(base)
    }

    /// Makes `co` the running program, for its `after`s only. The program that closes it waits at slot `base`.
    fn start_exits(&mut self, base: usize, co: Gc<'gc, WasmCoroutine>) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        // It does not wait for the host any more.
        co.set_state(mc, CORO_SUSPENDED);
        self.stacks.set_used(base + 1);
        let entered = self.stacks.enter_coroutine(mc, Value::object(mc, co), CORO_CLOSING);
        entered.map_err(|status| Stop::Exit(Exit::Fatal(status)))?;
        self.show()?;
        self.open_end = 0;
        self.slots[FIRST_BASE - 1].set(0);
        self.slots[FIRST_BASE].set(Value::VALUES.to_bits());
        self.slots[FIRST_BASE + 1].set(Value::FALSE.to_bits());
        Ok(Next::Pending(FIRST_BASE, Pending::Exits))
    }

    /// Closes the coroutine that the running one waited for, or calls the innermost `after` that is left in the running one, whose first
    /// frame is at slot `base`. If there is neither, the program that closes the coroutine goes on. The two slots from `base` up hold what an
    /// `after` raised, or `VALUES`, and its trace.
    pub(super) fn exit(&mut self, base: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let running = Value::from_bits(self.stacks.current).downcast::<WasmCoroutine>(mc).ok_or(Stop::malformed())?;
        if let Some(inner) = running.waiting(mc).downcast::<WasmCoroutine>(mc) {
            mc.spend_work(1)?;
            let closes = base + EXIT_DISTANCE;
            self.reserve(base + 2, EXIT_DISTANCE - 1)?;
            // No value of an earlier frame may stay in the slot between.
            self.slots[base + 2].set(Value::FALSE.to_bits());
            self.slots[closes - 2].set(running.waiting(mc).to_bits());
            self.slots[closes - 1].set(Self::link(base, 0, closes));
            self.slots[closes].set(Value::FALSE.to_bits());
            inner.set_resumer(mc, Value::FALSE);
            running.set_waiting(mc, Value::FALSE);
            return Ok(Next::Pending(closes, Pending::Close));
        }
        let Some(winder) = records::winder_node(mc, Value::from_bits(self.stacks.window.winders.get())) else {
            return self.end_exits(self.slots[base].get(), self.slots[base + 1].get());
        };
        mc.spend_work(1)?;
        let called = base + EXIT_DISTANCE;
        self.reserve(base + 2, EXIT_DISTANCE - 2)?;
        self.slots[base + 2].set(Value::FALSE.to_bits());
        self.slots[called - 2].set(winder.after.to_bits());
        self.slots[called - 1].set(Self::link(base, 0, called));
        let entered = self.enter(called - 2, 0);
        if !matches!(entered, Err(Stop::Exit(_))) {
            // It is called only once, also if the call itself raises.
            self.stacks.window.winders.set(winder.parent.to_bits());
        }
        let (frame, entry) = entered?;
        Ok(Next::Run(frame, entry))
    }

    /// Leaves the running coroutine, whose `after`s have all run, and gives `outcome` and its trace to the program that closes it.
    fn end_exits(&mut self, outcome: u64, trace: u64) -> Run<'gc, Next<'gc>> {
        self.stacks.leave(self.mc, CORO_SUSPENDED).map_err(Stop::status)?;
        self.show()?;
        // `close` made room for these slots.
        let used = self.stacks.used().map_err(Stop::status)?;
        self.slots[used].set(outcome);
        self.slots[used + 1].set(trace);
        Ok(Next::Pending(used - 1, Pending::Closed))
    }

    /// Ends the coroutine that the program at slot `base` closes, or resets it. The slots after `base` hold what an `after` raised, or
    /// `VALUES`, and its trace.
    pub(super) fn closed(&mut self, base: usize) -> Run<'gc, Next<'gc>> {
        let mc = self.mc;
        let (co, renew) = (Value::from_bits(self.slots[base - 2].get()), Value::from_bits(self.slots[base].get()));
        let (outcome, trace) = (Value::from_bits(self.slots[base + 1].get()), Value::from_bits(self.slots[base + 2].get()));
        let made = co.downcast::<WasmCoroutine>(mc).ok_or(Stop::malformed())?;
        let renews = renew != Value::FALSE;
        let failed = outcome != Value::VALUES;
        let returned = if renews {
            co
        } else {
            Value::VOID
        };
        let ended = if failed {
            Ended::Error(outcome)
        } else {
            Ended::Cancelled { returned }
        };
        let mut finalize = None;
        let ends = matches!(made.state(mc), CORO_NEW | CORO_SUSPENDED | CORO_WAITING);
        if renews {
            // If the finalizers cannot be taken after this, the second run finds a new coroutine that still has them.
            self.stacks.reset_coroutine_body(mc, made, renew, self.stacks.running_marks()).map_err(Stop::status)?;
        }
        if ends {
            finalize = Stacks::take_finalizers(mc, made, ended).map_err(Stop::status)?;
            if !renews {
                made.set_proc(mc, Value::FALSE);
                self.stacks.kill(mc, made);
                if failed {
                    made.set_state(mc, CORO_FAILED);
                }
            }
        }
        match finalize {
            Some(finalize) => {
                finalize.set_trace(mc, trace);
                Ok(self.start_finalizers(base, finalize))
            }
            None if failed => Ok(Next::Raise(Raise { base, at: None, raised: outcome, trace })),
            None => self.deliver(base, 1, std::iter::once(returned.to_bits()), Gives::Returned),
        }
    }

    /// Goes on after a host function replied with `status`. The program stopped at the operation that `state` has.
    pub(super) fn reply(&mut self, state: &State, status: i32, fault: i32) -> Result<Next<'gc>, Exit> {
        if self.mc.should_collect() {
            self.look_soon();
        }
        let frame = self.frame(state.base).map_err(Exit::Fatal)?;
        let (Some(Op::HostCall { base, want, .. }) | Some(Op::HostCallTop { base, want })) = Op::unpack(frame.ops[state.pc - 2]) else {
            return Err(Exit::Fatal(ERR_INVALID_ARG));
        };
        let first = self.shifted(frame, state.shift).slot(base) + 2;
        if status == HOST_VALUE {
            let to = first - 2;
            self.slots[to].set(self.slots.get(first).ok_or(Exit::Fatal(ERR_INVALID_ARG))?.get());
            self.open_end = 0;
            if matches!(want, WANT_ALL | WANT_TAIL) {
                self.open_end = to + 1;
            }
            return Ok(Next::Run(frame, state.pc));
        }
        match self.replied(&frame, first, want, status, fault) {
            Ok(next) => Ok(next),
            Err(Stop::Raise(raised)) => Ok(Next::Raise(Raise::new(first, None, raised))),
            Err(Stop::Next) => Err(Exit::Fatal(ERR_INVALID_ARG)),
            Err(Stop::Exit(exit)) => Err(exit),
        }
    }

    /// Does the work of [`Machine::reply`] for a call that has its arguments from slot `first` up, and a reply other than one value.
    fn replied(&mut self, frame: &Frame<'gc>, first: usize, want: u8, status: i32, fault: i32) -> Run<'gc, Next<'gc>> {
        let malformed = Stop::malformed();
        let count = usize::try_from(self.stacks.window.count.get()).unwrap_or(usize::MAX);
        let used = self.stacks.used().map_err(Stop::status)?;
        // The values of the last three are below `sp`.
        let counted = used.checked_sub(first).is_some_and(|room| count <= room);
        match status {
            HOST_RAISE => Err(Stop::Raise(Value::from_bits(self.slots.get(first).ok_or(malformed)?.get()))),
            HOST_TAIL_CALL if counted => {
                // In tail position the call takes the place of the frame, whose link it keeps.
                let base = if want == WANT_TAIL {
                    frame.base
                } else {
                    first
                };
                let arguments = self.values(first + 1, count)?;
                self.slots[base - 2].set(self.slots[first].get());
                for (slot, argument) in self.slots[base..].iter().zip(arguments) {
                    slot.set(argument.get());
                }
                Ok(Next::Pending(base, Pending::Call(count)))
            }
            HOST_CO_YIELD if counted => self.yield_values(first, count),
            HOST_YIELD if counted => self.host_yield(first, count),
            _ => {
                let mut code = fault;
                if code == 0 {
                    code = -(Fault::Malformed.kind() as i32 + 2);
                }
                Err(Self::raise(records::code_condition(self.mc, code)))
            }
        }
    }

    /// Raises an arity error if host function `number` does not take the `count` arguments from slot `first` up.
    pub(super) fn check_host_arity(&self, number: u16, first: usize, count: usize) -> Run<'gc, ()> {
        let declared = crate::compile::hosts().def(number).ok_or(Stop::malformed())?;
        if declared.arity.takes(count) {
            return Ok(());
        }
        let arguments = self.values(first, count)?;
        let arguments = Pairs::new(self.mc).list_with_tail(arguments.iter().map(|value| Value::from_bits(value.get())), Value::NULL)?;
        records::refuse_host_call(number, Vec::new(), arguments.to_bits());
        Err(Self::raise(records::code_condition(self.mc, records::REFUSED_FAULT)))
    }

    /// Returns the running coroutine, or the one that stands for the main program.
    pub(super) fn running(&mut self) -> Run<'gc, Value<'gc>> {
        for running in [self.stacks.current, self.stacks.main_coro] {
            if running != Value::FALSE.to_bits() {
                return Ok(Value::from_bits(running));
            }
        }
        self.stacks.make_main_coroutine(self.mc).map_err(Stop::status)
    }

    /// Returns a new coroutine that runs the procedure `body`.
    pub(super) fn make_coroutine(&self, body: Value<'gc>) -> Run<'gc, Value<'gc>> {
        if Kind::of_in(body, &KINDS) != Kind::Procedure {
            return Err(self.fault(Fault::WrongType));
        }
        crate::note_allocated(DEFAULT_SLOTS as usize * SLOT);
        Stacks::coroutine(self.mc, body, DEFAULT_SLOTS, Marks::NONE).map_err(Stop::status)
    }

    /// Returns the number that stands for the state of the coroutine `co`. See [`MachineOp::CoroutineState`].
    pub(super) fn coroutine_state(&self, co: Value<'gc>) -> Run<'gc, Value<'gc>> {
        let Some(co) = co.downcast::<WasmCoroutine>(self.mc) else { return Err(self.fault(Fault::WrongType)) };
        Ok(small(match co.state(self.mc) {
            CORO_NEW | CORO_SUSPENDED => 0,
            CORO_RUNNING => 1,
            CORO_DEAD => 2,
            CORO_FAILED => 3,
            CORO_CLOSING => 4,
            _ => 5,
        }))
    }
}
