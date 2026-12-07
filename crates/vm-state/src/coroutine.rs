//! Asymmetric coroutines modeled after Lua. Each coroutine is represented as a [`Task`] with its own
//! stack, executed via `co/resume` until it yields, terminates, or encounters an uncaught error.
//! Coroutines maintain independent continuation marks, prompts, and metacontinuations, preserving
//! delimited context across yields.
//!
//! A switch between coroutines moves the VM stack to the other task's segment. The task that switches
//! away is parked. It records the frame and the instruction where it resumes, and its frames stay in
//! place on its segment. When values are returned to it, it resumes there, and nothing is copied or
//! allocated. Its frames are saved to its continuation chain only if something else happens to the
//! task first, such as an error raised into it. See `ragwort_vm::machine::Outer::park`.
//!
//! Suspended coroutines require no stack headroom beyond their live frames. When a coroutine suspends
//! and another task runs, if its underlying segment is not referenced by any continuation, its live
//! frames are compacted into a tightly-sized segment and the original segment is recycled as the
//! active task's spare segment. A few suspended coroutines keep their segment, so coroutines that run
//! in turn switch without any frame copying. See [`idle`].
//!
//! The machine's root task is also structured as a coroutine; yielding from the root task suspends the
//! machine and returns control to the host.

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Gc, Mutation, OutOfMemory, Segment, Slots, Stack, Value, WINDOW};
use ragwort_types::vector::{Vector, Vectors};

use crate::segments::records;
use crate::frame::Link;
use crate::objects::{Frames, FramesFields, Task, TaskFields};
use crate::Fault;

/// The initial capacity allocated for a coroutine's first stack segment: accommodates one frame window
/// plus 64 slots for immediate calls. Deeper calls trigger segment overflow and allocate larger
/// segments.
pub const FIRST_SEGMENT: usize = WINDOW + 64;

/// The number of suspended coroutines of a machine that keep the stack segment they ran on, unless the embedder sets another number
/// with `ragwort_vm::Machine::set_idle_coroutines`. See [`idle`].
pub const IDLE: usize = 4;

pub const PENDING: u32 = 0;
pub const RUNNING: u32 = 1;
pub const DEAD: u32 = 2;
pub const FAILED: u32 = 3;
/// The state of a coroutine while `co/close` or `co/reset` runs its `after` winders. It counts as running everywhere, except that it cannot yield.
pub const CLOSING: u32 = 4;

/// The maximum number of frame slots below the parked frame that a parked task leaves live on its
/// stack. See `ragwort_vm::machine::Outer::park`.
pub const PARKED: usize = WINDOW;

/// Flag bit in a task's `park_base`, above the register number. It is set for a task parked by
/// `co/try-resume`.
///
/// Such a task has a guard record on its chain. The record was pushed after the task parked, so it is
/// above the parked frames. Values returned to the task pass through the record first. The parked
/// frames are never saved to the chain, because the guard catches every value raised into the task.
pub const TRIED: u32 = 1 << 8;

/// The bits of a task's `state_bits` that hold its state.
const STATE: u64 = 0xff;

/// The shift of the idle-list position in a task's `state_bits`. Positions count from 1. Position 0 means that the task is not in an idle list.
///
/// The position has 56 bits. An idle list is an arena vector, and arena indexes are 32 bits, so every position fits.
const POSITION: u32 = 8;

/// Returns the state of `task`: [`PENDING`], [`RUNNING`], [`DEAD`], [`FAILED`] or [`CLOSING`].
#[inline]
pub fn state<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> u32 {
    (task.state_bits(mc) & STATE) as u32
}

/// Sets the state of `task`. Its position in the idle list stays.
#[inline]
pub fn set_state<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, state: u32) {
    task.set_state_bits(mc, task.state_bits(mc) & !STATE | u64::from(state));
}

/// Returns the position of `task` in an idle list, counting from 1, or 0 if it is in none.
#[inline]
fn position<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> usize {
    usize::try_from(task.state_bits(mc) >> POSITION).unwrap_or(0)
}

fn set_position<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, position: usize) {
    let position = u64::try_from(position).expect("an idle position fits in 56 bits");
    task.set_state_bits(mc, task.state_bits(mc) & STATE | position << POSITION);
}

/// Creates a pending coroutine initialized to invoke procedure `body` upon its first resumption.
#[inline]
pub fn new<'gc>(mc: &Mutation<'gc>, body: Value<'gc>) -> Result<Gc<'gc, Task>, OutOfMemory> {
    task(mc, body, PENDING)
}

/// Creates the root task for a machine, initialized in the running state.
#[inline]
pub fn root<'gc>(mc: &Mutation<'gc>) -> Result<Gc<'gc, Task>, OutOfMemory> {
    task(mc, Value::FALSE, RUNNING)
}

fn task<'gc>(mc: &Mutation<'gc>, body: Value<'gc>, state: u32) -> Result<Gc<'gc, Task>, OutOfMemory> {
    let none = Value::FALSE;
    Task::new(mc, Value::VOID, none, Value::NULL, Value::NULL, Value::NULL, None, 0, body, none, none, none, none, None, 0, u64::from(state), 0, 0, 0)
}

#[inline]
pub fn of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<Gc<'gc, Task>> {
    value.downcast::<Task>(mc)
}

/// Returns the currently active task in a machine rooted at `root` by traversing to the innermost
/// resumed coroutine.
#[inline]
pub fn current<'gc>(mc: &Mutation<'gc>, root: Gc<'gc, Task>) -> Gc<'gc, Task> {
    let mut task = root;
    while let Some(inner) = of(mc, task.resumed(mc)) {
        task = inner;
    }
    task
}

/// Assigns unreferenced `segment` as `task`'s spare segment if `task` does not already hold one.
#[inline]
pub fn give<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, segment: Gc<'gc, Segment>) {
    if task.spare(mc).is_none() {
        task.set_spare(mc, Some(segment));
        task.set_spare_base(mc, 0);
    }
}


/// Records the position of the running task `task` on `stack`, before the stack moves to another
/// task. All frames of `task` below the base of the stack are already in its chain.
pub fn leave<'gc>(mc: &Mutation<'gc>, stack: &Stack, task: Gc<'gc, Task>) -> Result<(), Fault> {
    let base = stack.base();
    // The frames of a parked task stay live above `base`, up to the register of its request.
    stack.set_top(parked_top(mc, task).unwrap_or(base));
    // The `segment` field is written only when it changes. A task that keeps returning to the same segment skips the write.
    let segment = stack.segment(mc);
    if task.segment(mc) != Some(segment) {
        task.set_segment(mc, Some(segment));
    }
    task.set_base(mc, u32::try_from(base).map_err(|_| Fault::Malformed)?);
    Ok(())
}

/// Marks `co` as running in `state`, resumed by `from`.
pub fn resumed<'gc>(mc: &Mutation<'gc>, from: Gc<'gc, Task>, co: Gc<'gc, Task>, state: u32) {
    from.set_resumed(mc, Value::object(mc, co));
    co.set_resumer(mc, Value::object(mc, from));
    set_state(mc, co, state);
}

/// Marks `from` as suspended. `to` is the task that resumed `from`, and it runs next.
pub fn suspended<'gc>(mc: &Mutation<'gc>, from: Gc<'gc, Task>, to: Gc<'gc, Task>) {
    // Clear any cached spare segment so a suspended coroutine retains only segments holding live frames.
    if from.spare(mc).is_some() {
        from.set_spare(mc, None);
    }
    set_state(mc, from, PENDING);
    from.set_resumer(mc, Value::FALSE);
    to.set_resumed(mc, Value::FALSE);
}

/// Returns the frame that parks for a request, and the link where that frame resumes. The link holds
/// the instruction to resume at and the register of the pending request or call. The frame's
/// registers below that register stay live. The request is at register `base` of the frame at `fp`,
/// and `pc` is that frame's next instruction.
///
/// `caller` is the frame's own link if the request is in tail position, and `None` otherwise. A request
/// in tail position returns its result to the frame's caller. So the frame is dropped, as a return
/// would drop it, and the caller is the frame that parks.
///
/// Returns `None` in two cases, in which the frames have to be saved instead. The first is a bottom
/// frame, because its caller is on the chain. The second is a frame that was entered with marks,
/// because its marks and handlers stay in effect until the request is over.
#[inline]
pub fn place(fp: usize, pc: usize, base: u8, caller: Option<Link>) -> Option<(usize, Link)> {
    let Some(link) = caller else { return Some((fp, Link::to(pc, base))) };
    if link.is_bottom() || link.marks {
        return None;
    }
    Some((fp.checked_sub(usize::from(link.base))?, Link::to(link.pc, link.base)))
}

/// Records that `task` is parked in the frame at `fp` and resumes at the link `at`. `tried` is set for
/// `co/try-resume`. See [`TRIED`]. Returns `false` and records nothing if `fp` or the instruction
/// index does not fit in the task's 32-bit fields.
#[inline]
pub fn park<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, fp: usize, at: Link, tried: bool) -> bool {
    let (Ok(fp), Ok(pc)) = (u32::try_from(fp), u32::try_from(at.pc)) else { return false };
    task.set_park_fp(mc, fp);
    task.set_park_pc(mc, pc);
    task.set_park_base(mc, u32::from(at.base) | if tried {
        TRIED
    } else {
        0
    });
    true
}

/// Returns whether `task` switched away at a request without saving its frames to its chain. See
/// `ragwort_vm::machine::Outer::park`.
#[inline]
pub fn is_parked<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> bool {
    task.park_base(mc) != 0
}

/// Returns the slot where the parked frames of `task` end, or `None` if it is not parked.
#[inline]
pub fn parked_top<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Option<usize> {
    let park = task.park_base(mc);
    if park == 0 {
        None
    } else {
        Some((task.park_fp(mc) + (park & 0xFF)) as usize)
    }
}

/// Saves the parked frames of the suspended task `task` to its chain. The record is the same as the
/// record `ragwort_vm::machine::Outer::keep` would have pushed when the task switched away. This is needed before code
/// reads the frames of a suspended task through its chain, as [`compact`] does.
pub fn unpark<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Result<(), Fault> {
    // This function is for suspended coroutines only. A task parked by `co/try-resume` is still running, so it stays parked.
    if !is_parked(mc, task) || task.park_base(mc) & TRIED != 0 {
        return Ok(());
    }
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

/// Marks the running task `task` as abandoned: a machine that ran out of fuel is ending it, and only its `after` winders still
/// run. It is in state [`CLOSING`], so it cannot yield. Its `body` field holds void, which no close stores there.
pub fn abandon<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) {
    set_state(mc, task, CLOSING);
    task.set_body(mc, Value::VOID);
}

/// Returns whether `task` is being ended by [`abandon`].
pub fn is_abandoned<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> bool {
    state(mc, task) == CLOSING && task.body(mc) == Value::VOID
}

/// Makes `task`, which has ended and holds nothing, a pending coroutine again with the procedure `body`
/// as its body.
#[inline]
pub fn reset<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, body: Value<'gc>) {
    task.set_body(mc, body);
    task.set_acc(mc, Value::VOID);
    task.set_values(mc, Value::NULL);
    set_state(mc, task, PENDING);
}

/// The index of the oldest entry's offset in an idle list. See [`idle`].
const OLDEST: usize = 0;
/// The index of the number of entries in an idle list.
const COUNT: usize = 1;
/// The index of the first entry in an idle list.
const ENTRIES: usize = 2;

/// Returns the number stored at `index` of an idle list.
fn number(items: Slots<'_>, index: usize) -> usize {
    items.get(index).as_fixnum().and_then(|number| usize::try_from(number).ok()).unwrap_or(0)
}

fn set_number<'gc>(mc: &Mutation<'gc>, items: Slots<'gc>, index: usize, number: usize) {
    let number = i64::try_from(number).ok().and_then(Value::fixnum).expect("idle list numbers are fixnums");
    items.set(mc, index, number);
}

/// The number of entries that a new idle list has room for, unless the limit is lower.
const FIRST_CAPACITY: usize = 4;

/// Copies the newest `kept` entries of the idle list `items` into a new list with room for `capacity` entries, oldest first. Stores the new
/// list in `root` and returns its items. With no `items`, the new list is empty.
fn rebuild<'gc>(mc: &Mutation<'gc>, root: Gc<'gc, Task>, items: Option<Slots<'gc>>, capacity: usize, kept: usize) -> Result<Slots<'gc>, OutOfMemory> {
    let list = Vectors::new(mc).make(ENTRIES + capacity, Value::FALSE)?;
    let entries = list.items(mc);
    set_number(mc, entries, OLDEST, 0);
    set_number(mc, entries, COUNT, kept);
    if let Some(items) = items {
        let old_capacity = items.len().saturating_sub(ENTRIES);
        let first = number(items, OLDEST) + number(items, COUNT) - kept;
        for entry in 0..kept {
            if let Some(task) = of(mc, items.get(ENTRIES + (first + entry) % old_capacity)) {
                put(mc, entries, entry, task);
            }
        }
    }
    root.set_idle(mc, list.value(mc));
    Ok(entries)
}

/// Stores `task` as entry `entry` of an idle list, and records the position in `task`.
fn put<'gc>(mc: &Mutation<'gc>, items: Slots<'gc>, entry: usize, task: Gc<'gc, Task>) {
    items.set(mc, ENTRIES + entry, Value::object(mc, task));
    set_position(mc, task, entry + 1);
}

/// Adds `from`, which is suspending, to the idle list of the machine whose root task is `root`.
/// Returns the coroutine that was evicted from the list to make room, if any. The caller compacts
/// the evicted coroutine.
///
/// An idle coroutine keeps its frames on the segment it ran on, so resuming it copies nothing. The
/// list limits the number of such coroutines to `limit`.
///
/// The list is a ring, as in a `VecDeque`. It is a vector in the `idle` field of `root`. The vector holds the offset of the oldest entry, then the number
/// of entries, then the places for entries. Each listed task holds its position in its state word, so every operation on the list takes constant time.
/// The list is allocated when the first coroutine is added, with room for 4. A full list doubles until it reaches `limit`. So a large limit costs
/// nothing until coroutines go idle.
///
/// - A coroutine that is already in the list keeps its position. So a few coroutines that run in
///   turn all stay in the list, and none of them is copied out and back on each switch.
/// - A coroutine that is not in the list is added as the newest entry. If the list is full, the oldest entry is
///   evicted.
/// - A coroutine that ends is removed from the list. See [`unlist`].
///
/// A coroutine is in at most one idle list, because it has one position. A coroutine that several machines resume in turn stays in the list
/// of the machine that added it. Another machine leaves it there. That is safe, because [`compact`] checks the state of the task it is given.
pub fn idle<'gc>(mc: &Mutation<'gc>, root: Gc<'gc, Task>, from: Gc<'gc, Task>, limit: usize) -> Result<Option<Gc<'gc, Task>>, OutOfMemory> {
    // With no room in the list, the coroutine is evicted at once.
    if limit == 0 {
        return Ok(Some(from));
    }
    if position(mc, from) != 0 {
        return Ok(None);
    }
    let mut items = match Vector::of(root.idle(mc)) {
        Some(list) => list.items(mc),
        None => rebuild(mc, root, None, limit.min(FIRST_CAPACITY), 0)?,
    };
    let mut capacity = items.len().saturating_sub(ENTRIES);
    let count = number(items, COUNT);
    if count == capacity && capacity < limit {
        capacity = limit.min(capacity.saturating_mul(2).max(FIRST_CAPACITY));
        items = rebuild(mc, root, Some(items), capacity, count)?;
    }
    let oldest = number(items, OLDEST);
    if count < capacity {
        put(mc, items, (oldest + count) % capacity, from);
        set_number(mc, items, COUNT, count + 1);
        return Ok(None);
    }
    // The list is full. The new entry takes the place of the oldest one.
    let evicted = of(mc, items.get(ENTRIES + oldest));
    if let Some(task) = evicted {
        set_position(mc, task, 0);
    }
    put(mc, items, oldest, from);
    set_number(mc, items, OLDEST, (oldest + 1) % capacity);
    Ok(evicted)
}

/// Makes the idle list of `root` hold at most `limit` coroutines. The oldest coroutines that no longer fit are compacted. See [`idle`].
pub fn resize_idle<'gc>(mc: &Mutation<'gc>, root: Gc<'gc, Task>, limit: usize) -> Result<(), Fault> {
    let Some(list) = Vector::of(root.idle(mc)) else { return Ok(()) };
    let items = list.items(mc);
    let capacity = items.len().saturating_sub(ENTRIES);
    // A list with room for no more than `limit` entries grows only up to `limit`.
    if capacity <= limit {
        return Ok(());
    }
    let oldest = number(items, OLDEST);
    let count = number(items, COUNT);
    let kept = count.min(limit);
    let dropped = count - kept;
    if limit == 0 {
        root.set_idle(mc, Value::FALSE);
    } else {
        rebuild(mc, root, Some(items), limit.min(kept.max(FIRST_CAPACITY)), kept)?;
    }
    // Every dropped coroutine leaves the list before any is compacted. So a failed compaction leaves no position that refers to the old list.
    for entry in 0..dropped {
        if let Some(task) = of(mc, items.get(ENTRIES + (oldest + entry) % capacity)) {
            set_position(mc, task, 0);
        }
    }
    for entry in 0..dropped {
        // The segment of a compacted coroutine is no longer used.
        if let Some(task) = of(mc, items.get(ENTRIES + (oldest + entry) % capacity)) {
            compact(mc, task)?;
        }
    }
    Ok(())
}

/// Removes `task` from the idle list of `root`. `task` no longer keeps frames on a segment. See [`idle`].
///
/// The newest entry moves into the gap, as in `VecDeque::swap_remove_back`.
pub fn unlist<'gc>(mc: &Mutation<'gc>, root: Gc<'gc, Task>, task: Gc<'gc, Task>) {
    let position = position(mc, task);
    if position == 0 {
        return;
    }
    let Some(list) = Vector::of(root.idle(mc)) else { return };
    let items = list.items(mc);
    let entry = position - 1;
    let capacity = items.len().saturating_sub(ENTRIES);
    // The task can be in the list of another machine, which can be longer than this one. See [`idle`].
    if entry >= capacity || items.get(ENTRIES + entry) != Value::object(mc, task) {
        return;
    }
    set_position(mc, task, 0);
    let count = number(items, COUNT);
    let newest = (number(items, OLDEST) + count - 1) % capacity;
    if newest != entry
        && let Some(moved) = of(mc, items.get(ENTRIES + newest))
    {
        put(mc, items, entry, moved);
    }
    items.set(mc, ENTRIES + newest, Value::FALSE);
    set_number(mc, items, COUNT, count - 1);
}

/// Compacts a suspended task's frames into a tightly-sized segment if its continuation chain contains
/// all frames below base and no external continuation references them, freeing the original segment.
/// Only shallow stacks (within one frame window) are compacted to avoid repeated copying costs for
/// deep call stacks.
pub fn compact<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Result<Option<Gc<'gc, Segment>>, Fault> {
    let Some(segment) = task.segment(mc).filter(|_| state(mc, task) == PENDING) else { return Ok(None) };
    unpark(mc, task)?;
    let (base, chain) = (task.base(mc) as usize, task.chain(mc));
    let Some(count) = held(mc, chain, segment, base).filter(|_| base <= WINDOW) else { return Ok(None) };
    if base > 0 {
        let frames = segment.slots(mc).slice(0..base).ok_or(Fault::Malformed)?;
        let copy = Segment::holding(mc, frames)?;
        frames.fill(mc, Value::VOID);
        for record in records(mc, chain).take(count) {
            record.set_segment(mc, Some(copy));
        }
    }
    task.set_segment(mc, None);
    Ok(Some(segment))
}

/// Counts the one-shot records at the head of `chain` that together hold all the frames of `segment` below `end`, without owning the segment. Returns `None` if the head of the chain is not such a run of records. The count lets the caller walk the same records again, so nothing is allocated to remember them.
#[inline]
pub fn held<'gc>(mc: &Mutation<'gc>, chain: Value<'gc>, segment: Gc<'gc, Segment>, mut end: usize) -> Option<usize> {
    let mut count = 0;
    let mut records = records(mc, chain);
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
