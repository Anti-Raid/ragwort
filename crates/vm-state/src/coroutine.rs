//! Asymmetric coroutines modeled after Lua. Each coroutine is represented as a [`Task`] with its own
//! stack, executed via `co/resume` until it yields, terminates, or encounters an uncaught error.
//! Coroutines maintain independent continuation marks, prompts, and metacontinuations, preserving
//! delimited context across yields.
//!
//! Switching coroutines moves the VM stack to the target task's segment and parks the previous task
//! in place, recording its resume frame and instruction without copying or allocating. Parked frames
//! are only reified into the continuation chain if an error or compaction needs to inspect them
//! (see `ragwort_vm::machine::Outer::park`).
//!
//! Suspended coroutines do not need stack headroom beyond their live frames. Unreferenced segments
//! are compacted into tightly-sized segments and recycled as the active task's spare segment, while
//! a bounded idle list retains recent segments so alternating coroutines switch without copying
//! (see [`Coroutine::keep_idle`]).
//!
//! The machine's root task is also a task, but it never yields: a yield there raises an error in the program.

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Gc, Mutation, OutOfMemory, Segment, Slots, Stack, Value, WINDOW};
use ragwort_types::vector::{Vector, Vectors};

use crate::segments::Chains;
use crate::frame::Link;
use crate::objects::{Frames, FramesFields, Task, TaskFields};
use crate::Fault;

/// The initial capacity allocated for a coroutine's first stack segment: accommodates one frame window
/// plus 64 slots for immediate calls. Deeper calls trigger segment overflow and allocate larger
/// segments.
pub const FIRST_SEGMENT: usize = WINDOW + 64;

/// Default number of suspended coroutines that retain their stack segment, overridable via
/// `ragwort_vm::Machine::set_idle_coroutines`. See [`Coroutine::keep_idle`].
pub const IDLE: usize = 4;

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
/// See `ragwort_vm::machine::Outer::park`.
pub const PARKED: usize = WINDOW;

/// Bitmask for a task's state within `state_bits`.
const STATE: u64 = 0x7f;

/// Bit of `state_bits` that is set while a task waits for the host at a call of a host function, and on the first task of a chain
/// that waits this way. The task keeps its state, so a coroutine that is being closed can wait too. See [`Coroutine::mark_waiting`].
const WAITS: u64 = 0x80;

/// Bit shift of the 1-based idle-list position in `state_bits` (0 means unlisted; 56 bits suffice for 32-bit arena indices).
const POSITION: u32 = 8;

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
        Task::new(mc, Value::VOID, none, Value::NULL, Value::NULL, Value::NULL, None, 0, body, none, none, none, none, None, 0, u64::from(state), 0, 0, 0)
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
        usize::try_from(self.0.state_bits(mc) >> POSITION).unwrap_or(0)
    }

    fn set_position(self, mc: &Mutation<'gc>, position: usize) {
        let position = u64::try_from(position).expect("an idle position fits in 56 bits");
        self.0.set_state_bits(mc, self.0.state_bits(mc) & (STATE | WAITS) | position << POSITION);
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
    /// `ragwort_vm::machine::Outer::park`.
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

    /// Reifies the task's parked frames onto its continuation chain (matching `ragwort_vm::machine::Outer::keep`),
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

    /// Inserts suspending coroutine `from` into the idle list of this root task (up to `limit` entries) so it keeps its stack
    /// segment without copying. Returns any evicted oldest coroutine for the caller to compact.
    ///
    /// The idle list is a ring buffer stored in the root's `idle` vector (`[oldest, count, entries...]`),
    /// growing lazily from 4 slots up to `limit`. Each task stores its 1-based slot index in
    /// `state_bits` for O(1) membership checks and removal ([`Coroutine::unlist`]). A coroutine belongs to at most
    /// one machine's idle list; already-listed coroutines keep their slot.
    pub fn keep_idle(self, mc: &Mutation<'gc>, from: Gc<'gc, Task>, limit: usize) -> Result<Option<Gc<'gc, Task>>, OutOfMemory> {
        let root = self.0;
        // With no room in the list, the coroutine is evicted at once.
        if limit == 0 {
            return Ok(Some(from));
        }
        if Coroutine(from).position(mc) != 0 {
            return Ok(None);
        }
        let mut list = match Vector::of(root.idle(mc)) {
            Some(list) => IdleList(list.items(mc)),
            None => IdleList::rebuild(mc, root, None, limit.min(FIRST_CAPACITY), 0)?,
        };
        let mut capacity = list.capacity();
        let count = list.number(COUNT);
        if count == capacity && capacity < limit {
            capacity = limit.min(capacity.saturating_mul(2).max(FIRST_CAPACITY));
            list = IdleList::rebuild(mc, root, Some(list), capacity, count)?;
        }
        let oldest = list.number(OLDEST);
        if count < capacity {
            list.put(mc, (oldest + count) % capacity, from);
            list.set_number(mc, COUNT, count + 1);
            return Ok(None);
        }
        // The list is full. The new entry takes the place of the oldest one.
        let evicted = list.entry(mc, oldest);
        if let Some(task) = evicted {
            Coroutine(task).set_position(mc, 0);
        }
        list.put(mc, oldest, from);
        list.set_number(mc, OLDEST, (oldest + 1) % capacity);
        Ok(evicted)
    }

    /// Shrinks the idle list of this root task to at most `limit` entries and compacts any evicted oldest coroutines (see
    /// [`Coroutine::keep_idle`]).
    pub fn resize_idle(self, mc: &Mutation<'gc>, limit: usize) -> Result<(), Fault> {
        let root = self.0;
        let Some(vector) = Vector::of(root.idle(mc)) else { return Ok(()) };
        let list = IdleList(vector.items(mc));
        let capacity = list.capacity();
        // A list with room for no more than `limit` entries grows only up to `limit`.
        if capacity <= limit {
            return Ok(());
        }
        let oldest = list.number(OLDEST);
        let count = list.number(COUNT);
        let kept = count.min(limit);
        let dropped = count - kept;
        if limit == 0 {
            root.set_idle(mc, Value::FALSE);
        } else {
            IdleList::rebuild(mc, root, Some(list), limit.min(kept.max(FIRST_CAPACITY)), kept)?;
        }
        // Every dropped coroutine leaves the list before any is compacted. So a failed compaction leaves no position that refers to the old list.
        for entry in 0..dropped {
            if let Some(task) = list.entry(mc, (oldest + entry) % capacity) {
                Coroutine(task).set_position(mc, 0);
            }
        }
        for entry in 0..dropped {
            // The segment of a compacted coroutine is no longer used.
            if let Some(task) = list.entry(mc, (oldest + entry) % capacity) {
                Coroutine(task).compact(mc)?;
            }
        }
        Ok(())
    }

    /// Removes `task` from the idle list of this root task by swapping in the newest entry (see [`Coroutine::keep_idle`]).
    pub fn unlist(self, mc: &Mutation<'gc>, task: Gc<'gc, Task>) {
        let position = Coroutine(task).position(mc);
        if position == 0 {
            return;
        }
        let Some(vector) = Vector::of(self.0.idle(mc)) else { return };
        let list = IdleList(vector.items(mc));
        let entry = position - 1;
        let capacity = list.capacity();
        // The task can be in the list of another machine, which can be longer than this one. See [`Coroutine::keep_idle`].
        if entry >= capacity || list.0.get(ENTRIES + entry) != Value::object(mc, task) {
            return;
        }
        Coroutine(task).set_position(mc, 0);
        let count = list.number(COUNT);
        let newest = (list.number(OLDEST) + count - 1) % capacity;
        if newest != entry
            && let Some(moved) = list.entry(mc, newest)
        {
            list.put(mc, entry, moved);
        }
        list.0.set(mc, ENTRIES + newest, Value::FALSE);
        list.set_number(mc, COUNT, count - 1);
    }

    /// Compacts a suspended task's frames into a tightly-sized segment if its continuation chain contains
    /// all frames below base and no external continuation references them, freeing the original segment.
    /// Only shallow stacks (within one frame window) are compacted to avoid repeated copying costs for
    /// deep call stacks.
    pub fn compact(self, mc: &Mutation<'gc>) -> Result<Option<Gc<'gc, Segment>>, Fault> {
        let task = self.0;
        // A task of a chain that waits for the host has left its stack, as a suspended one has: at the call that waits, or at its
        // resume of the next task.
        let left = self.state(mc) == PENDING || self.waits(mc);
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

/// The index of the oldest entry's offset in an idle list. See [`Coroutine::keep_idle`].
const OLDEST: usize = 0;
/// The index of the number of entries in an idle list.
const COUNT: usize = 1;
/// The index of the first entry in an idle list.
const ENTRIES: usize = 2;

/// Initial ring-buffer capacity for a newly allocated idle list (capped by the configured limit).
const FIRST_CAPACITY: usize = 4;

/// The slots of a root task's idle list: `[oldest, count, entries...]`. See [`Coroutine::keep_idle`].
#[derive(Clone, Copy)]
struct IdleList<'gc>(Slots<'gc>);

impl<'gc> IdleList<'gc> {
    /// Allocates a new idle list with room for `capacity` entries, copying the newest `kept` entries of `old` (oldest first),
    /// and stores it in `root`.
    fn rebuild(mc: &Mutation<'gc>, root: Gc<'gc, Task>, old: Option<IdleList<'gc>>, capacity: usize, kept: usize) -> Result<Self, OutOfMemory> {
        let vector = Vectors::new(mc).make(ENTRIES + capacity, Value::FALSE)?;
        let list = IdleList(vector.items(mc));
        list.set_number(mc, OLDEST, 0);
        list.set_number(mc, COUNT, kept);
        if let Some(old) = old {
            let old_capacity = old.capacity();
            let first = old.number(OLDEST) + old.number(COUNT) - kept;
            for entry in 0..kept {
                if let Some(task) = old.entry(mc, (first + entry) % old_capacity) {
                    list.put(mc, entry, task);
                }
            }
        }
        root.set_idle(mc, vector.value(mc));
        Ok(list)
    }

    /// Returns the number of entries the list has room for.
    fn capacity(self) -> usize {
        self.0.len().saturating_sub(ENTRIES)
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
