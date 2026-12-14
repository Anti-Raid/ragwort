//! Asymmetric coroutines modeled after Lua. Each coroutine is represented as a [`Task`] with its own
//! stack, executed via `co/resume` until it yields, terminates, or encounters an uncaught error.
//! Coroutines maintain independent continuation marks, prompts, and metacontinuations, preserving
//! delimited context across yields.
//!
//! Switching coroutines moves the VM stack to the target task's segment and parks the previous task
//! in place, recording its resume frame and instruction without copying or allocating. Parked frames
//! are only reified into the continuation chain if an error or compaction needs to inspect them
//! (see `ragwort_bytecode_vm::machine::Outer::park`).
//!
//! Suspended coroutines do not need stack headroom beyond their live frames. A suspended coroutine keeps its segment, so
//! coroutines that are resumed in turn switch without copying. Once it has gone two major collections without running, its
//! frames are compacted into a tightly-sized segment and the old segment is recycled (see [`Idle`]).
//!
//! The machine's root task is also a task, but it never yields: a yield there raises an error in the program.

use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Segment, Slots, Stack, Value, WINDOW};
use ragwort_common_types::vector::{Vector, Vectors};

use crate::segments::Chains;
use crate::frame::Link;
use crate::objects::{Frames, FramesFields, Task, TaskFields};
use crate::Fault;

/// The initial capacity allocated for a coroutine's first stack segment: accommodates one frame window
/// plus 64 slots for immediate calls. Deeper calls trigger segment overflow and allocate larger
/// segments.
pub const FIRST_SEGMENT: usize = WINDOW + 64;

pub const PENDING: u32 = 0;
pub const RUNNING: u32 = 1;
pub const DEAD: u32 = 2;
pub const FAILED: u32 = 3;
/// Coroutine running its `after` winders during `co/close` or `co/reset`; treated as running except it cannot yield.
pub const CLOSING: u32 = 4;
/// What [`Coroutine::status`] gives for a coroutine that waits for the host. It is not a state: a coroutine that waits keeps its
/// state, and [`Coroutine::waits`] tells that it waits.
pub const WAITING: u32 = 5;

/// Maximum live frame slots below the parked frame left on a parked task's stack.
/// See `ragwort_bytecode_vm::machine::Outer::park`.
pub const PARKED: usize = WINDOW;

/// Bitmask for a task's state within `state_bits`.
const STATE: u64 = 0x7f;

/// Bit of `state_bits` that is set while a task waits for the host at a call of a host function, and on the first task of a chain
/// that waits this way. The task keeps its state, so a coroutine that is being closed can wait too. See [`Coroutine::mark_waiting`].
const WAITS: u64 = 0x80;

/// Bit shift of the 1-based idle-list position in `state_bits` (0 means unlisted).
const POSITION: u32 = 8;

/// Mask of the position after the shift. 32 bits suffice for 32-bit arena indices.
const POSITION_MASK: u64 = 0xffff_ffff;

/// Bit shift of the stamp in `state_bits`: the low bits of [`Mutation::majors`] when the coroutine last left its stack. See [`Idle`].
const STAMP: u32 = 40;

/// Mask of the stamp after the shift. The count wraps, so a coroutine that sleeps through 2^24 major collections looks recent once.
const STAMP_MASK: u64 = 0xff_ffff;

/// The number of major collections that a listed coroutine goes without leaving its stack again before a sweep compacts it.
/// With two, at least one whole collection cycle has passed since it ran.
const COLD: u64 = 2;

/// A coroutine's [`Task`], with the operations on it. Making one only copies the pointer.
///
/// Tasks given to or returned by the operations are plain `Gc<Task>` values: the machine stores tasks, and wraps one in a
/// `Coroutine` to work on it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Coroutine<'gc>(pub Gc<'gc, Task>);

impl<'gc> Coroutine<'gc> {
    /// Creates a pending coroutine initialized to invoke procedure `body` upon its first resumption.
    #[inline]
    pub fn pending(mc: &Mutation<'gc>, body: Value<'gc>) -> Result<Gc<'gc, Task>, OutOfMemory> {
        Self::with_state(mc, body, PENDING)
    }

    /// Creates the root task for a machine, initialized in the running state.
    #[inline]
    pub fn root(mc: &Mutation<'gc>) -> Result<Gc<'gc, Task>, OutOfMemory> {
        Self::with_state(mc, Value::FALSE, RUNNING)
    }

    fn with_state(mc: &Mutation<'gc>, body: Value<'gc>, state: u32) -> Result<Gc<'gc, Task>, OutOfMemory> {
        let none = Value::FALSE;
        Task::new(mc, Value::VOID, none, Value::NULL, Value::NULL, Value::NULL, None, 0, body, none, none, none, None, 0, u64::from(state), 0, 0, 0)
    }

    /// Returns the task of `value` if it is a coroutine.
    #[inline]
    pub fn task_of(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<Gc<'gc, Task>> {
        value.downcast::<Task>(mc)
    }

    /// Returns the state: [`PENDING`], [`RUNNING`], [`DEAD`], [`FAILED`] or [`CLOSING`].
    #[inline]
    pub fn state(self, mc: &Mutation<'gc>) -> u32 {
        (self.0.state_bits(mc) & STATE) as u32
    }

    /// Sets the state. The position in the idle list stays.
    #[inline]
    pub fn set_state(self, mc: &Mutation<'gc>, state: u32) {
        self.0.set_state_bits(mc, self.0.state_bits(mc) & !STATE | u64::from(state));
    }

    /// Returns the 1-based idle-list position, or 0 if unlisted.
    #[inline]
    fn position(self, mc: &Mutation<'gc>) -> usize {
        usize::try_from((self.0.state_bits(mc) >> POSITION) & POSITION_MASK).unwrap_or(0)
    }

    fn set_position(self, mc: &Mutation<'gc>, position: usize) {
        let position = u64::from(u32::try_from(position).expect("an idle position fits in 32 bits"));
        self.0.set_state_bits(mc, self.0.state_bits(mc) & !(POSITION_MASK << POSITION) | position << POSITION);
    }

    /// Returns whether the task has left its stack: it is suspended, or it waits for the host. See [`Coroutine::compact`].
    #[inline]
    pub fn has_left(self, mc: &Mutation<'gc>) -> bool {
        self.state(mc) == PENDING || self.waits(mc)
    }

    /// Returns whether the task last left its stack [`COLD`] or more major collections before `now`, the stamp of the current count.
    fn is_cold(self, mc: &Mutation<'gc>, now: u64) -> bool {
        let stamp = (self.0.state_bits(mc) >> STAMP) & STAMP_MASK;
        now.wrapping_sub(stamp) & STAMP_MASK >= COLD
    }

    /// Returns the currently active task in a machine whose root task this is, by traversing to the innermost resumed
    /// coroutine.
    #[inline]
    pub fn current(self, mc: &Mutation<'gc>) -> Gc<'gc, Task> {
        let mut task = self.0;
        while let Some(inner) = Self::task_of(mc, task.resumed(mc)) {
            task = inner;
        }
        task
    }

    /// Assigns unreferenced `segment` as the spare segment if the task does not already hold one.
    #[inline]
    pub fn give(self, mc: &Mutation<'gc>, segment: Gc<'gc, Segment>) {
        let task = self.0;
        if task.spare(mc).is_none() {
            task.set_spare(mc, Some(segment));
            task.set_spare_base(mc, 0);
        }
    }

    /// Records the position of the running task on `stack`, before the stack moves to another task. All frames of the task
    /// below the base of the stack are already in its chain.
    pub fn leave(self, mc: &Mutation<'gc>, stack: &Stack) -> Result<(), Fault> {
        let task = self.0;
        let base = stack.base();
        // The frames of a parked task stay live above `base`, up to the register of its request.
        stack.set_top(self.parked_top(mc).unwrap_or(base));
        // The `segment` field is written only when it changes. A task that keeps returning to the same segment skips the write.
        let segment = stack.segment(mc);
        if task.segment(mc) != Some(segment) {
            task.set_segment(mc, Some(segment));
        }
        task.set_base(mc, u32::try_from(base).map_err(|_| Fault::Malformed)?);
        Ok(())
    }

    /// Marks the coroutine as running in `state`, resumed by `from`.
    pub fn mark_resumed(self, mc: &Mutation<'gc>, from: Gc<'gc, Task>, state: u32) {
        from.set_resumed(mc, Value::object(mc, self.0));
        self.0.set_resumer(mc, Value::object(mc, from));
        self.set_state(mc, state);
    }

    /// Marks the coroutine as suspended. `to` is the task that resumed it, and it runs next.
    pub fn mark_suspended(self, mc: &Mutation<'gc>, to: Gc<'gc, Task>) {
        let from = self.0;
        // Clear any cached spare segment so a suspended coroutine retains only segments holding live frames.
        if from.spare(mc).is_some() {
            from.set_spare(mc, None);
        }
        self.set_state(mc, PENDING);
        from.set_resumer(mc, Value::FALSE);
        to.set_resumed(mc, Value::FALSE);
    }

    /// Returns whether the task is in a chain of tasks that waits for the host: one of them made a call of a host function that
    /// waits, and each of the others resumed the next. See [`Coroutine::mark_waiting`].
    #[inline]
    pub fn waits(self, mc: &Mutation<'gc>) -> bool {
        self.0.state_bits(mc) & WAITS != 0
    }

    /// Sets or clears the mark that [`Coroutine::waits`] reads.
    fn set_waits(self, mc: &Mutation<'gc>, waits: bool) {
        let bits = self.0.state_bits(mc) & !WAITS;
        let mark = if waits {
            WAITS
        } else {
            0
        };
        self.0.set_state_bits(mc, bits | mark);
    }

    /// Returns the state as a program sees it: [`WAITING`] for a task that [`waits`](Coroutine::waits), and its state otherwise.
    #[inline]
    pub fn status(self, mc: &Mutation<'gc>) -> u32 {
        if self.waits(mc) {
            WAITING
        } else {
            self.state(mc)
        }
    }

    /// Marks the chain of tasks from this one, its head, to the one that made the call as waiting for the host. `root` entered the
    /// head. Every task keeps its state and its links to the others, so [`Coroutine::mark_rejoined`] finds the chain again.
    ///
    /// No program enters a task of the chain: none of them is pending. Each is running or closing, and a task before the last one
    /// has resumed the next.
    pub fn mark_waiting(self, mc: &Mutation<'gc>, root: Gc<'gc, Task>) {
        let head = self.0;
        let mut task = head;
        loop {
            // As for a suspended coroutine: the task keeps only the segments that hold live frames.
            if task.spare(mc).is_some() {
                task.set_spare(mc, None);
            }
            Coroutine(task).set_waits(mc, true);
            let Some(inner) = Self::task_of(mc, task.resumed(mc)) else { break };
            task = inner;
        }
        head.set_resumer(mc, Value::FALSE);
        root.set_resumed(mc, Value::FALSE);
    }

    /// Returns whether the task is the first task of a chain that waits for the host. The host enters the chain only there.
    #[inline]
    pub fn waits_for_host(self, mc: &Mutation<'gc>) -> bool {
        self.waits(mc) && self.0.resumer(mc) == Value::FALSE
    }

    /// Makes the task, which waits for the host by itself in its own code, an ordinary suspended coroutine.
    pub fn suspend_waiting(self, mc: &Mutation<'gc>) {
        self.set_waits(mc, false);
        self.set_state(mc, PENDING);
    }

    /// Returns the last task of the chain that waits for the host at this head, which made the call that waits, and the number of
    /// tasks in the chain.
    pub fn innermost(self, mc: &Mutation<'gc>) -> (Gc<'gc, Task>, u64) {
        let (mut task, mut count) = (self.0, 1);
        while let Some(inner) = Self::task_of(mc, task.resumed(mc)) {
            (task, count) = (inner, count + 1);
        }
        (task, count)
    }

    /// Marks the chain that waits at this head as running again, entered by `from`. See [`Coroutine::mark_waiting`].
    pub fn mark_rejoined(self, mc: &Mutation<'gc>, from: Gc<'gc, Task>) {
        self.mark_resumed(mc, from, self.state(mc));
        let mut task = self.0;
        loop {
            Coroutine(task).set_waits(mc, false);
            let Some(inner) = Self::task_of(mc, task.resumed(mc)) else { break };
            task = inner;
        }
    }

    /// Computes the frame and resume [`Link`] to park for a request at register `base` of frame `fp`
    /// (with next instruction `pc`).
    ///
    /// For tail requests (`caller` is `Some`), the current frame is dropped and its caller is parked
    /// instead. Returns `None` if the frame must be reified instead—either because it is a bottom frame
    /// (caller is on the chain) or was entered with continuation marks (which must remain active until
    /// the request finishes).
    #[inline]
    pub fn place(fp: usize, pc: usize, base: u8, caller: Option<Link>) -> Option<(usize, Link)> {
        let Some(link) = caller else { return Some((fp, Link::to(pc, base))) };
        if link.is_bottom() || link.marks {
            return None;
        }
        Some((fp.checked_sub(usize::from(link.base))?, Link::to(link.pc, link.base)))
    }

    /// Records the task as parked at frame `fp` and resume link `at`.
    /// Returns `false` without modifying the task if `fp` or `at.pc` overflows 32 bits.
    #[inline]
    pub fn park(self, mc: &Mutation<'gc>, fp: usize, at: Link) -> bool {
        let (Ok(fp), Ok(pc)) = (u32::try_from(fp), u32::try_from(at.pc)) else { return false };
        self.0.set_park_fp(mc, fp);
        self.0.set_park_pc(mc, pc);
        self.0.set_park_base(mc, u32::from(at.base));
        true
    }

    /// Returns whether the task switched away at a request without saving its frames to its chain. See
    /// `ragwort_bytecode_vm::machine::Outer::park`.
    #[inline]
    pub fn is_parked(self, mc: &Mutation<'gc>) -> bool {
        self.0.park_base(mc) != 0
    }

    /// Returns the slot where the parked frames of the task end, or `None` if it is not parked.
    #[inline]
    pub fn parked_top(self, mc: &Mutation<'gc>) -> Option<usize> {
        let park = self.0.park_base(mc);
        if park == 0 {
            None
        } else {
            Some((self.0.park_fp(mc) + (park & 0xFF)) as usize)
        }
    }

    /// Reifies the task's parked frames onto its continuation chain (matching `ragwort_bytecode_vm::machine::Outer::keep`),
    /// required before inspecting a suspended task's chain (e.g. in [`Coroutine::compact`]).
    pub fn unpark(self, mc: &Mutation<'gc>) -> Result<(), Fault> {
        if !self.is_parked(mc) {
            return Ok(());
        }
        let task = self.0;
        let segment = task.segment(mc).ok_or(Fault::Malformed)?;
        let base = task.park_base(mc);
        let end = task.park_fp(mc).checked_add(base).ok_or(Fault::Malformed)?;
        let link = Link::to(task.park_pc(mc) as usize, base as u8).value().ok_or(Fault::Malformed)?;
        let record = Frames::new(mc, Some(segment), task.base(mc), end, link, task.attachments(mc), true, false, task.chain(mc))?;
        task.set_chain(mc, Value::object(mc, record));
        task.set_base(mc, end);
        task.set_park_base(mc, 0);
        Ok(())
    }

    /// Marks the task as abandoned after fuel exhaustion so only its `after` winders run: sets state to
    /// [`CLOSING`] (preventing yields) and stores `Value::VOID` in `body` as a sentinel.
    pub fn abandon(self, mc: &Mutation<'gc>) {
        self.set_state(mc, CLOSING);
        self.0.set_body(mc, Value::VOID);
    }

    /// Returns `true` if the task was marked abandoned by [`Coroutine::abandon`].
    pub fn is_abandoned(self, mc: &Mutation<'gc>) -> bool {
        self.state(mc) == CLOSING && self.0.body(mc) == Value::VOID
    }

    /// Resets a finished task back to [`PENDING`] with `body` as its entry procedure.
    #[inline]
    pub fn reset(self, mc: &Mutation<'gc>, body: Value<'gc>) {
        let task = self.0;
        task.set_body(mc, body);
        task.set_acc(mc, Value::VOID);
        task.set_values(mc, Value::NULL);
        self.set_state(mc, PENDING);
    }

    /// Stamps coroutine `self`, which is leaving its stack, with the current count of major collections, and lists it in the
    /// arena's idle list if it is not listed yet, so it keeps its stack segment. Returns a coroutine that left the list to make room
    /// under the host's limit, for the caller to compact. See [`Idle`].
    pub fn keep_idle(self, mc: &Mutation<'gc>) -> Result<Option<Gc<'gc, Task>>, OutOfMemory> {
        let task = self.0;
        let bits = task.state_bits(mc);
        // The stamp is written at every yield, so a coroutine that keeps running never turns cold.
        task.set_state_bits(mc, bits & !(STAMP_MASK << STAMP) | (mc.majors() & STAMP_MASK) << STAMP);
        if (bits >> POSITION) & POSITION_MASK != 0 {
            return Ok(None);
        }
        Idle(mc).list(task)
    }

    /// Compacts a suspended task's frames into a tightly-sized segment if its continuation chain contains
    /// all frames below base and no external continuation references them, freeing the original segment.
    /// Only shallow stacks (within one frame window) are compacted to avoid repeated copying costs for
    /// deep call stacks.
    pub fn compact(self, mc: &Mutation<'gc>) -> Result<Option<Gc<'gc, Segment>>, Fault> {
        let task = self.0;
        // A task of a chain that waits for the host has left its stack, as a suspended one has: at the call that waits, or at its
        // resume of the next task.
        let left = self.has_left(mc);
        let Some(segment) = task.segment(mc).filter(|_| left) else { return Ok(None) };
        self.unpark(mc)?;
        let (base, chain) = (task.base(mc) as usize, task.chain(mc));
        let Some(count) = Self::held(mc, chain, segment, base).filter(|_| base <= WINDOW) else { return Ok(None) };
        if base > 0 {
            let frames = segment.slots(mc).slice(0..base).ok_or(Fault::Malformed)?;
            let copy = Segment::holding(mc, frames)?;
            frames.fill(mc, Value::VOID);
            for record in Chains(mc).records(chain).take(count) {
                record.set_segment(mc, Some(copy));
            }
        }
        task.set_segment(mc, None);
        Ok(Some(segment))
    }

    /// Counts contiguous one-shot, non-owning records at the head of `chain` covering `segment[0..end]`,
    /// returning `None` if any gap or shared/owning record is encountered.
    #[inline]
    pub fn held(mc: &Mutation<'gc>, chain: Value<'gc>, segment: Gc<'gc, Segment>, mut end: usize) -> Option<usize> {
        let mut count = 0;
        let mut records = Chains(mc).records(chain);
        while end > 0 {
            let record = records.next()?;
            if record.segment(mc) != Some(segment) || !record.one_shot(mc) || record.owns(mc) || record.end(mc) as usize != end {
                return None;
            }
            count += 1;
            end = record.start(mc) as usize;
        }
        Some(count)
    }
}

/// The arena's idle list: the coroutines that left their stack and keep their stack segment, so a resume switches to one
/// without copying. A sweep compacts the ones that went two major collections without leaving their stack again. The
/// machine sweeps a few entries at the start of each run, so many sleeping coroutines do not stall one run.
///
/// The list is a vector in an arena root ([`Mutation::idle_coroutines`]): a header, then the entries in no order. Each listed
/// task stores its 1-based entry in `state_bits`, so it leaves the list in O(1). There is no limit by default. With a limit set
/// by the host, a coroutine that joins a full list takes the entry at a rotating clock position.
#[derive(Clone, Copy)]
pub struct Idle<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'m, 'gc> Idle<'m, 'gc> {
    /// Adds unlisted `task` to the list. Returns a coroutine that left the list to make room under its limit.
    fn list(self, task: Gc<'gc, Task>) -> Result<Option<Gc<'gc, Task>>, OutOfMemory> {
        let mc = self.0;
        let mut list = match IdleList::of(mc) {
            Some(list) => list,
            None => IdleList::rebuild(mc, None, FIRST_CAPACITY, Value::FALSE)?,
        };
        let count = list.number(COUNT);
        let limit = list.limit();
        if let Some(limit) = limit
            && count >= limit
        {
            // A list with no room evicts the coroutine at once.
            if count == 0 {
                return Ok(Some(task));
            }
            let clock = list.number(CLOCK) % count;
            let evicted = list.entry(mc, clock);
            if let Some(evicted) = evicted {
                Coroutine(evicted).set_position(mc, 0);
            }
            list.put(mc, clock, task);
            list.set_number(mc, CLOCK, (clock + 1) % count);
            return Ok(evicted);
        }
        if count == list.capacity() {
            let mut capacity = count.saturating_mul(2).max(FIRST_CAPACITY);
            if let Some(limit) = limit {
                capacity = capacity.min(limit);
            }
            list = IdleList::rebuild(mc, Some(list), capacity, list.0.get(LIMIT))?;
        }
        list.put(mc, count, task);
        list.set_number(mc, COUNT, count + 1);
        Ok(None)
    }

    /// Removes `task` from the list by moving the last entry into its place.
    pub fn unlist(self, task: Gc<'gc, Task>) {
        let mc = self.0;
        let position = Coroutine(task).position(mc);
        if position == 0 {
            return;
        }
        Coroutine(task).set_position(mc, 0);
        let Some(list) = IdleList::of(mc) else { return };
        let entry = position - 1;
        let count = list.number(COUNT);
        // A position that does not match the list leaves the list as it is.
        if entry >= count || list.0.get(ENTRIES + entry) != Value::object(mc, task) {
            return;
        }
        let last = count - 1;
        if last != entry
            && let Some(moved) = list.entry(mc, last)
        {
            list.put(mc, entry, moved);
        }
        list.0.set(mc, ENTRIES + last, Value::FALSE);
        list.set_number(mc, COUNT, last);
    }

    /// Sets the most coroutines that the list holds, or no limit for `None`. Coroutines past a smaller limit leave the list and
    /// are compacted. Their old segments are left to the collector.
    pub fn set_limit(self, limit: Option<usize>) -> Result<(), Fault> {
        let mc = self.0;
        // A limit too large for a fixnum is no limit.
        let (stored, limit) = match limit.and_then(|limit| i64::try_from(limit).ok().and_then(Value::fixnum)) {
            Some(stored) => (stored, limit),
            None => (Value::FALSE, None),
        };
        let old = IdleList::of(mc);
        let count = old.map_or(0, |list| list.number(COUNT));
        let mut kept = count;
        let mut capacity = count.max(FIRST_CAPACITY);
        if let Some(limit) = limit {
            kept = kept.min(limit);
            capacity = capacity.min(limit);
        }
        IdleList::rebuild(mc, old, capacity, stored)?;
        let Some(old) = old else { return Ok(()) };
        // Every dropped coroutine leaves the list before any is compacted. So a failed compaction leaves no position that refers to
        // the old list.
        for entry in kept..count {
            if let Some(task) = old.entry(mc, entry) {
                Coroutine(task).set_position(mc, 0);
            }
        }
        for entry in kept..count {
            if let Some(task) = old.entry(mc, entry) {
                Coroutine(task).compact(mc)?;
            }
        }
        Ok(())
    }

    /// Compacts the listed coroutines that went two major collections without leaving their stack, examining at most `batch`
    /// entries. The sweep starts over after each major collection and goes on where the last call stopped. A freed segment
    /// becomes the spare segment of `to`.
    ///
    /// A coroutine is stamped when it joins the list or leaves its stack again, so none turns cold until the next major collection.
    /// A caller that saw the sweep done can skip it until [`Mutation::majors`] changes.
    pub fn sweep(self, to: Gc<'gc, Task>, batch: usize) -> Result<Swept, Fault> {
        let mc = self.0;
        let Some(list) = IdleList::of(mc) else { return Ok(Swept { work: 0, done: true }) };
        let now = mc.majors() & STAMP_MASK;
        let swept = usize::try_from(now).unwrap_or(0);
        if list.number(SWEPT) != swept {
            list.set_number(mc, SWEPT, swept);
            list.set_number(mc, CURSOR, 0);
        }
        let mut cursor = list.number(CURSOR);
        let (mut examined, mut compacted) = (0, 0);
        while examined < batch && cursor < list.number(COUNT) {
            examined += 1;
            let Some(task) = list.entry(mc, cursor) else { break };
            if !Coroutine(task).has_left(mc) || !Coroutine(task).is_cold(mc, now) {
                cursor += 1;
                continue;
            }
            compacted += 1;
            let segment = Coroutine(task).compact(mc)?;
            // The last entry moves into this one, so the cursor stays.
            self.unlist(task);
            if let Some(segment) = segment {
                Coroutine(to).give(mc, segment);
            }
        }
        list.set_number(mc, CURSOR, cursor);
        Ok(Swept { work: examined + compacted, done: cursor >= list.number(COUNT) })
    }

    /// Compacts every listed coroutine that has left its stack, however recently. A freed segment becomes the spare segment of
    /// `to`. It shrinks memory now, for example before a collection. Returns the entries examined plus the coroutines
    /// compacted, which the caller charges as fuel.
    pub fn compact_all(self, to: Gc<'gc, Task>) -> Result<usize, Fault> {
        let mc = self.0;
        let Some(list) = IdleList::of(mc) else { return Ok(0) };
        let mut work = 0;
        let mut entry = 0;
        while entry < list.number(COUNT) {
            let Some(task) = list.entry(mc, entry) else { break };
            work += 1;
            if !Coroutine(task).has_left(mc) {
                entry += 1;
                continue;
            }
            let segment = Coroutine(task).compact(mc)?;
            self.unlist(task);
            if let Some(segment) = segment {
                work += 1;
                Coroutine(to).give(mc, segment);
            }
        }
        Ok(work)
    }
}

/// What [`Idle::sweep`] did.
pub struct Swept {
    /// The entries examined plus the coroutines compacted. The caller charges it as fuel.
    pub work: usize,
    /// Whether the sweep reached the end of the list.
    pub done: bool,
}

/// The index of the number of entries in an idle list. See [`Idle`].
const COUNT: usize = 0;
/// The index of the next entry that the current sweep examines.
const CURSOR: usize = 1;
/// The index of the stamp of the major collection count when the current sweep began.
const SWEPT: usize = 2;
/// The index of the limit: a fixnum, or `#f` for no limit.
const LIMIT: usize = 3;
/// The index of the next entry that a full list evicts.
const CLOCK: usize = 4;
/// The index of the first entry.
const ENTRIES: usize = 5;

/// Initial capacity for a newly allocated idle list (capped by the limit).
const FIRST_CAPACITY: usize = 4;

/// The slots of the arena's idle list. See [`Idle`].
#[derive(Clone, Copy)]
struct IdleList<'gc>(Slots<'gc>);

impl<'gc> IdleList<'gc> {
    /// Returns the arena's idle list, if it has one.
    #[inline]
    fn of(mc: &Mutation<'gc>) -> Option<Self> {
        Some(IdleList(Vector::of(mc.idle_coroutines())?.items(mc)))
    }

    /// Allocates a new idle list with room for `capacity` entries and limit `limit`, copies the header and the first entries of
    /// `old` that fit, and stores it in the arena root.
    fn rebuild(mc: &Mutation<'gc>, old: Option<IdleList<'gc>>, capacity: usize, limit: Value<'gc>) -> Result<Self, OutOfMemory> {
        let vector = Vectors::new(mc).make(ENTRIES + capacity, Value::FALSE)?;
        let list = IdleList(vector.items(mc));
        list.0.set(mc, LIMIT, limit);
        let mut kept = 0;
        if let Some(old) = old {
            kept = old.number(COUNT).min(capacity);
            for index in [CURSOR, SWEPT, CLOCK] {
                list.0.set(mc, index, old.0.get(index));
            }
            for entry in 0..kept {
                if let Some(task) = old.entry(mc, entry) {
                    list.put(mc, entry, task);
                }
            }
        } else {
            for index in [CURSOR, SWEPT, CLOCK] {
                list.set_number(mc, index, 0);
            }
        }
        list.set_number(mc, COUNT, kept);
        mc.set_idle_coroutines(vector.value(mc));
        Ok(list)
    }

    /// Returns the number of entries the list has room for.
    fn capacity(self) -> usize {
        self.0.len().saturating_sub(ENTRIES)
    }

    /// Returns the limit, or `None` for no limit.
    fn limit(self) -> Option<usize> {
        self.0.get(LIMIT).as_fixnum().and_then(|number| usize::try_from(number).ok())
    }

    /// Returns the number stored at `index`.
    fn number(self, index: usize) -> usize {
        self.0.get(index).as_fixnum().and_then(|number| usize::try_from(number).ok()).unwrap_or(0)
    }

    fn set_number(self, mc: &Mutation<'gc>, index: usize, number: usize) {
        let number = i64::try_from(number).ok().and_then(Value::fixnum).expect("idle list numbers are fixnums");
        self.0.set(mc, index, number);
    }

    /// Returns the task of entry `entry`, if it holds one.
    fn entry(self, mc: &Mutation<'gc>, entry: usize) -> Option<Gc<'gc, Task>> {
        Coroutine::task_of(mc, self.0.get(ENTRIES + entry))
    }

    /// Stores `task` as entry `entry`, and records the position in `task`.
    fn put(self, mc: &Mutation<'gc>, entry: usize, task: Gc<'gc, Task>) {
        self.0.set(mc, ENTRIES + entry, Value::object(mc, task));
        Coroutine(task).set_position(mc, entry + 1);
    }
}
