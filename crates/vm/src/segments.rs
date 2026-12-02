//! Segmented stack implementation based on Chez Scheme. Active execution frames reside on the current
//! stack segment, while older continuation frames are reified into a linked chain of immutable
//! [`Frames`] records.
//!
//! The frame at the stack's `base` contains a sentinel [`Link::BOTTOM`] return link, causing a return
//! to trigger an underflow that restores the topmost continuation record from the chain. Reifying
//! frames cuts the active stack rather than copying it, and continuation records are immutable,
//! allowing continuations to be invoked multiple times. One-shot continuation records (unreferenced by
//! any stored continuation) are reclaimed in place, while multi-shot records are copied back onto the
//! stack in chunks of [`CHUNK`] slots as needed.
//!
//! Continuation marks (analogous to Chez Scheme continuation attachments) are maintained as an
//! association list in the task. Each continuation record preserves the mark list of its top frame
//! and restores it upon resumption. Frames that set marks for a call store them directly beneath the
//! callee's frame, ensuring stack cuts preserve mark state across delimited extents.

use ragwort_types::gc::raw::Raw;
use ragwort_types::gc::{Frame, Gc, Mutation, Segment, Stack, Value, WINDOW};
use ragwort_types::pair::{Pair, Pairs};

use crate::{Capture, Fault, GuardRange};
use crate::frame::{self, Caller, Kept, Link};
use crate::objects::{BytecodeFields, Closure, ClosureFields, Frames, FramesFields, Guard, GuardTableFields, Native, NativeFields, Spill, SpillFields, Task, TaskFields};
use crate::wind::Kind;

/// The maximum number of stack slots copied from a multi-shot continuation record at one time. The
/// topmost frame is always copied in full, while deep continuations are copied back incrementally in
/// chunks as frames return.
pub const CHUNK: usize = 1024;

/// Resume state for the inner loop, specifying the active frame pointer `fp` and instruction counter
/// `pc`.
pub(crate) struct Resume {
    pub(crate) fp: usize,
    pub(crate) pc: usize,
}

/// Encapsulates a task's active stack segment and its underlying chain of continuation records.
pub(crate) struct Segments<'a, 'gc> {
    pub(crate) mc: &'a Mutation<'gc>,
    pub(crate) stack: &'a mut Stack,
    pub(crate) task: Gc<'gc, Task>,
    /// The capacity (in slots) allocated for newly created stack segments.
    pub(crate) size: usize,
}

impl<'gc> Segments<'_, 'gc> {
    /// Reifies the live stack frames below `end` into a one-shot continuation record on the chain,
    /// writing `link` as the return link for the frame at `end`. If no frames exist below `end`, the frame
    /// at `end` is already at the base of the stack and the chain remains unchanged.
    pub(crate) fn reify(&mut self, end: usize, link: Link) -> Result<(), Fault> {
        let start = self.stack.base();
        if end <= start {
            return Ok(());
        }
        let segment = self.stack.segment(self.mc);
        let marks = self.marks_under(end, link)?;
        self.stack.capture(self.mc, end).ok_or(Fault::Malformed)?;
        self.push(segment, start, end, link, marks, false)
    }

    /// Handles segment overflow by transferring the call frame at `fp` (up to `end`) onto a new stack
    /// segment as the bottom frame, requiring `need` slots. Frames below `fp` are reified into a one-shot
    /// record owning the remainder of the current segment. Returns the frame's new pointer on the fresh
    /// segment.
    pub(crate) fn overflow(&mut self, fp: usize, end: usize, need: usize) -> Result<usize, Fault> {
        let mc = self.mc;
        let len = end.checked_sub(fp).filter(|&size| size <= WINDOW).ok_or(Fault::Malformed)?;
        let (start, old) = (self.stack.base(), self.stack.segment(mc));
        let caller = self.frame(fp)?;
        let link = frame::link_of(mc, caller)?;
        let marks = if fp > start {
            self.marks_under(fp, link)?
        } else {
            Value::NULL
        };
        let mut moved = [Value::VOID; WINDOW];
        for (i, slot) in moved[..len].iter_mut().enumerate() {
            *slot = caller.get(i as u8);
        }
        self.stack.set_top(fp);
        self.move_to(need)?;
        if fp > start {
            self.push(old, start, fp, link, marks, true)?;
        }
        let at = self.stack.base();
        let dst = self.frame(at)?;
        for (i, &val) in moved[..len].iter().enumerate() {
            dst.set(i as u8, val);
        }
        frame::set_link(mc, dst, Link::BOTTOM)?;
        Ok(at)
    }

    /// Gives the head record of the task's chain a segment of its own, for `call/1cc`. Returns whether the record can stay one-shot.
    ///
    /// The record holds the frames below the stack's base. It takes the rest of the current segment, and the stack moves to another
    /// segment. So nothing but the record uses those slots, and a one-shot continuation can hold it. Its frames are taken back in place
    /// when the continuation is used, as Chez Scheme does. A record that owns its segment already stays as it is.
    ///
    /// Returns `false` if the head of the chain is not a one-shot record that ends at the stack's base. Then the continuation holds
    /// frames that other continuations can hold too, and it is captured as `call/cc` captures.
    pub(crate) fn split(&mut self) -> Result<bool, Fault> {
        let record = match head(self.mc, self.stack, self.task) {
            Head::Own => return Ok(true),
            Head::Shared => return Ok(false),
            Head::Split(record) => record,
        };
        let base = self.stack.base();
        self.stack.set_top(base);
        self.move_to(SPLIT)?;
        record.set_owns(self.mc, true);
        Ok(true)
    }

    /// Handles stack underflow by restoring the topmost continuation record from the chain (analogous to
    /// Chez Scheme's `dounderflow`), restoring its continuation marks. Reclaims one-shot records in
    /// place; splits deep multi-shot records and copies their topmost frames onto the stack. Returns
    /// `None` if the continuation chain is empty.
    ///
    /// A record that owns its segment is taken back in place, and then it gives up its segment. A one-shot continuation that holds
    /// the record can then see that it was used. A record without a segment fails with [`Fault::ContinuationUsed`], because its
    /// frames ran already. The error is raised in the rest of the chain.
    pub(crate) fn underflow(&mut self) -> Result<Option<Resume>, Fault> {
        /// Returns the position `base` slots below `at`. Fails if `base` is zero or the position is before `start`.
        #[inline(always)]
        fn below(start: usize, at: usize, base: u8) -> Result<usize, Fault> {
            at.checked_sub(usize::from(base)).filter(|&lower| lower >= start && base > 0).ok_or(Fault::Malformed)
        }
        let (mc, task) = (self.mc, self.task);
        let head = task.chain(mc);
        if head == Value::FALSE {
            return Ok(None);
        }
        let record = head.downcast::<Frames>(mc).ok_or(Fault::Malformed)?;
        let Some(segment) = record.segment(mc) else {
            task.set_chain(mc, record.next(mc));
            task.set_attachments(mc, restored(mc, record.next(mc)));
            return Err(Fault::ContinuationUsed);
        };
        let (start, end) = (record.start(mc) as usize, record.end(mc) as usize);
        let link = Link::of(record.link(mc)).ok_or(Fault::Malformed)?;
        let top = below(start, end, link.base)?;
        task.set_attachments(mc, record.attachments(mc));
        if record.one_shot(mc) {
            let current = self.stack.segment(mc);
            if segment == current && end == self.stack.base() {
                if !self.stack.reclaim(mc, start) {
                    return Err(Fault::Malformed);
                }
                task.set_chain(mc, record.next(mc));
                return Ok(Some(Resume { fp: top, pc: link.pc }));
            }
            if segment != current && record.owns(mc) {
                let base = self.stack.base();
                self.stack.set_top(base);
                task.set_spare(mc, Some(current));
                task.set_spare_base(mc, slot(base)?);
                if !self.stack.resume(mc, segment, start) {
                    return Err(Fault::Malformed);
                }
                self.moved();
                record.set_segment(mc, None);
                task.set_chain(mc, record.next(mc));
                return Ok(Some(Resume { fp: top, pc: link.pc }));
            }
        }
        match copy_back(mc, self.stack, task, record)? {
            Copied::Done(resume) => Ok(Some(resume)),
            Copied::NoRoom(need) => {
                let base = self.stack.base();
                self.stack.set_top(base);
                self.move_to(need + WINDOW)?;
                match copy_back(mc, self.stack, task, record)? {
                    Copied::Done(resume) => Ok(Some(resume)),
                    Copied::NoRoom(_) | Copied::Used => Err(Fault::Malformed),
                }
            }
            Copied::Used => Err(Fault::Malformed),
        }
    }

    /// Returns whether a base frame with `len` underlying slots can fit within the current stack segment.
    pub(crate) fn fits(&self, len: usize) -> bool {
        self.stack.base() + len + WINDOW <= self.stack.segment(self.mc).len(self.mc)
    }

    /// Determines the frame pointer for a bottom frame requiring `len` underlying slots: places it at the
    /// current segment base if space permits, or allocates a new segment.
    pub(crate) fn bottom(&mut self, len: usize) -> Result<usize, Fault> {
        let base = self.stack.base();
        if self.fits(len) {
            return Ok(base);
        }
        self.stack.set_top(base);
        self.move_to(len + WINDOW)?;
        Ok(self.stack.base())
    }

    /// Sets continuation mark `key` on the base stack frame. Replaces any existing mark for `key`
    /// belonging to this frame rather than prepending a new entry, ensuring tail-recursive loops setting
    /// marks operate in constant space.
    pub(crate) fn set_mark(&self, key: Value<'gc>, value: Value<'gc>) -> Result<(), Fault> {
        let (mc, task) = (self.mc, self.task);
        task.set_attachments(mc, marked(mc, task.attachments(mc), restored(mc, task.chain(mc)), key, value)?);
        Ok(())
    }

    pub(crate) fn frame(&self, fp: usize) -> Result<Frame<'_, 'gc>, Fault> {
        self.stack.frame(self.mc, fp).ok_or(Fault::Malformed)
    }

    /// Switches the stack to the task's spare segment if it provides `need` available slots, or allocates
    /// a new segment doubling the current capacity (up to `Segments.size`), allowing coroutine stacks to
    /// grow dynamically from an initial small size.
    fn move_to(&mut self, need: usize) -> Result<(), Fault> {
        let (mc, task) = (self.mc, self.task);
        if let Some(spare) = task.spare(mc) {
            task.set_spare(mc, None);
            let base = task.spare_base(mc) as usize;
            if base + need <= spare.len(mc) && self.stack.resume(mc, spare, base) {
                self.moved();
                return Ok(());
            }
        }
        if need > self.size {
            return Err(Fault::Malformed);
        }
        let len = self.stack.segment(mc).len(mc).saturating_mul(2).clamp(need, self.size);
        self.stack.switch(mc, Segment::new(mc, len)?);
        self.moved();
        Ok(())
    }

    /// Clears the running task's `segment` field after its stack has moved to another segment. The
    /// task records its segment when it switches away. It keeps the field while it runs, so that
    /// switching away again on the same segment writes nothing. If the field were kept after a move,
    /// it would keep alive a segment that the task no longer uses.
    fn moved(&self) {
        if self.task.segment(self.mc).is_some() {
            self.task.set_segment(self.mc, None);
        }
    }

    /// Retrieves the continuation marks belonging to the caller of the frame at `fp` (governed by
    /// `link`): returns the task's active marks unless the call established marks, in which case previous
    /// marks were preserved directly beneath the frame.
    fn marks_under(&self, fp: usize, link: Link) -> Result<Value<'gc>, Fault> {
        if !link.marks {
            return Ok(self.task.attachments(self.mc));
        }
        self.stack.get(self.mc, Kept::under(fp, self.stack.base())?.marks).ok_or(Fault::Malformed)
    }

    fn push(&self, segment: Gc<'gc, Segment>, start: usize, end: usize, link: Link, marks: Value<'gc>, owns: bool) -> Result<(), Fault> {
        let (mc, task) = (self.mc, self.task);
        let (start, end, link) = (slot(start)?, slot(end)?, link.value().ok_or(Fault::Malformed)?);
        let record = Frames::new(mc, Some(segment), start, end, link, marks, true, owns, task.chain(mc))?;
        task.set_chain(mc, Value::object(mc, record));
        Ok(())
    }
}

/// The room that [`Segments::split`] asks of the segment that the stack moves to: a frame, and a frame that it calls.
pub(crate) const SPLIT: usize = 2 * WINDOW;

/// What the head of a task's chain is, for a one-shot continuation. See [`Segments::split`].
pub(crate) enum Head<'gc> {
    /// A one-shot record that owns its segment. The continuation can hold it as it is.
    Own,
    /// A one-shot record on the current segment that ends at the stack's base. It must take the rest of the segment first.
    Split(Gc<'gc, Frames>),
    /// Anything else. The continuation holds frames that other continuations can hold too.
    Shared,
}

/// Returns what the head of `task`'s chain is, for a one-shot continuation.
pub(crate) fn head<'gc>(mc: &Mutation<'gc>, stack: &Stack, task: Gc<'gc, Task>) -> Head<'gc> {
    let Some(record) = task.chain(mc).downcast::<Frames>(mc).filter(|record| record.one_shot(mc)) else { return Head::Shared };
    let Some(segment) = record.segment(mc) else { return Head::Shared };
    if segment != stack.segment(mc) {
        if record.owns(mc) {
            return Head::Own;
        }
        return Head::Shared;
    }
    if record.owns(mc) || record.end(mc) as usize != stack.base() {
        return Head::Shared;
    }
    Head::Split(record)
}

/// Does what [`Segments::split`] does, for the inner loop, when the head of the chain is [`Head::Split`]. The stack moves to `spare`, the
/// task's spare segment, with its base at `at`. Returns the length of `spare`.
///
/// See [`Stack::resume_frame`]: the inner loop must not write a frame that it held before the call.
pub(crate) fn split_running<'gc>(mc: &Mutation<'gc>, stack: &Stack, task: Gc<'gc, Task>, spare: Gc<'gc, Segment>, at: usize) -> Result<usize, Fault> {
    let Head::Split(record) = head(mc, stack, task) else { return Err(Fault::Malformed) };
    // Nothing is live above the base: the frames below the call were captured, and the call goes to the spare segment.
    stack.set_top(stack.base());
    let (_, len) = stack.resume_frame(mc, spare, at, at).ok_or(Fault::Malformed)?;
    record.set_owns(mc, true);
    task.set_spare(mc, None);
    if task.segment(mc).is_some() {
        task.set_segment(mc, None);
    }
    Ok(len)
}

/// Takes the frames of `record`, the head of the task's chain, back in place on the segment that the record owns, for the inner loop.
/// The stack leaves its current segment, which becomes the task's spare segment. The record gives up its segment, as in
/// [`Segments::underflow`]. Returns where to resume and the length of the record's segment. Returns `None` and changes nothing if the
/// record is not a one-shot record that owns another segment.
///
/// See [`Stack::resume_frame`]: the inner loop must not write a frame that it held before the call.
pub(crate) fn resume_owned_running<'gc>(mc: &Mutation<'gc>, stack: &Stack, task: Gc<'gc, Task>, record: Gc<'gc, Frames>) -> Result<Option<(Resume, usize)>, Fault> {
    let current = stack.segment(mc);
    let Some(segment) = record.segment(mc).filter(|&segment| segment != current) else { return Ok(None) };
    if !record.one_shot(mc) || !record.owns(mc) {
        return Ok(None);
    }
    let (start, end) = (record.start(mc) as usize, record.end(mc) as usize);
    let link = Link::of(record.link(mc)).ok_or(Fault::Malformed)?;
    let top = end.checked_sub(usize::from(link.base)).filter(|&top| top >= start && link.base > 0).ok_or(Fault::Malformed)?;
    if top + WINDOW > segment.len(mc) {
        return Ok(None);
    }
    let base = stack.base();
    // Nothing is live above the base: the bottom frame returned.
    stack.set_top(base);
    let (_, len) = stack.resume_frame(mc, segment, start, top).ok_or(Fault::Malformed)?;
    task.set_spare(mc, Some(current));
    task.set_spare_base(mc, slot(base)?);
    if task.segment(mc).is_some() {
        task.set_segment(mc, None);
    }
    record.set_segment(mc, None);
    task.set_attachments(mc, record.attachments(mc));
    task.set_chain(mc, record.next(mc));
    Ok(Some((Resume { fp: top, pc: link.pc }, len)))
}

/// Does what [`Segments::reify`] does, through a shared borrow of the stack, for the inner loop. See [`Stack::capture_running`]: the
/// inner loop must not write the frames below `end` afterwards. Those frames are heap memory then, and a frame's writes skip the
/// write barrier that heap memory needs.
pub(crate) fn reify_running<'gc>(mc: &Mutation<'gc>, stack: &Stack, task: Gc<'gc, Task>, end: usize, link: Link) -> Result<(), Fault> {
    let start = stack.base();
    if end <= start {
        return Ok(());
    }
    let segment = stack.segment(mc);
    let marks = if link.marks {
        stack.get(mc, Kept::under(end, start)?.marks).ok_or(Fault::Malformed)?
    } else {
        task.attachments(mc)
    };
    stack.capture_running(mc, end).ok_or(Fault::Malformed)?;
    let record = Frames::new(mc, Some(segment), slot(start)?, slot(end)?, link.value().ok_or(Fault::Malformed)?, marks, true, false, task.chain(mc))?;
    task.set_chain(mc, Value::object(mc, record));
    Ok(())
}

/// Returns whether [`Segments::underflow`] takes the frames of `record`, the head of the chain, back in place. Only a one-shot record
/// can be taken back: either it ends at the stack's base on the current segment, or it owns another segment. The frames of any other
/// record are copied back with [`copy_back`].
pub(crate) fn in_place<'gc>(mc: &Mutation<'gc>, stack: &Stack, record: Gc<'gc, Frames>) -> bool {
    if !record.one_shot(mc) {
        return false;
    }
    let (segment, current) = (record.segment(mc), stack.segment(mc));
    if segment == Some(current) {
        record.end(mc) as usize == stack.base()
    } else {
        record.owns(mc)
    }
}

/// Takes the frames of `record`, the head of the task's chain, back in place, for the inner loop. Does it only when the record ends
/// at the stack's base on the current segment, and returns `None` otherwise. See [`Stack::reclaim_running`].
pub(crate) fn reclaim_running<'gc>(mc: &Mutation<'gc>, stack: &Stack, task: Gc<'gc, Task>, record: Gc<'gc, Frames>) -> Result<Option<Resume>, Fault> {
    let (start, end) = (record.start(mc) as usize, record.end(mc) as usize);
    if record.segment(mc) != Some(stack.segment(mc)) || end != stack.base() {
        return Ok(None);
    }
    let link = Link::of(record.link(mc)).ok_or(Fault::Malformed)?;
    let top = end.checked_sub(usize::from(link.base)).filter(|&top| top >= start && link.base > 0).ok_or(Fault::Malformed)?;
    if !stack.reclaim_running(mc, start) {
        return Err(Fault::Malformed);
    }
    task.set_attachments(mc, record.attachments(mc));
    task.set_chain(mc, record.next(mc));
    Ok(Some(Resume { fp: top, pc: link.pc }))
}

/// The result of [`copy_back`].
pub(crate) enum Copied {
    /// The frames were copied. The stack resumes in the top one.
    Done(Resume),
    /// The frames need this many slots, more than the current segment has above the stack's base. Nothing was changed.
    NoRoom(usize),
    /// The record has no frames, because a one-shot continuation used them. Nothing was changed. See [`Segments::underflow`].
    Used,
}

/// Copies the frames of `record`, the head of the task's chain, back onto the stack at its base, and removes the record from the chain.
/// A record of more than [`CHUNK`] slots is split. The frames below the split stay behind in a new record.
///
/// It only writes the stack above its base, as calls do. So the inner loop can call it while it holds a frame.
pub(crate) fn copy_back<'gc>(mc: &Mutation<'gc>, stack: &Stack, task: Gc<'gc, Task>, record: Gc<'gc, Frames>) -> Result<Copied, Fault> {
    /// Returns the position `base` slots below `at`. Fails if `base` is zero or the position is before `start`.
    #[inline(always)]
    fn below(start: usize, at: usize, base: u8) -> Result<usize, Fault> {
        at.checked_sub(usize::from(base)).filter(|&lower| lower >= start && base > 0).ok_or(Fault::Malformed)
    }
    let Some(segment) = record.segment(mc) else { return Ok(Copied::Used) };
    let (start, end) = (record.start(mc) as usize, record.end(mc) as usize);
    let link = Link::of(record.link(mc)).ok_or(Fault::Malformed)?;
    let top = below(start, end, link.base)?;
    let slots = segment.slots(mc);
    if end > slots.len() {
        return Err(Fault::Malformed);
    }
    // Finds the frame to split at. `kept` is the link and the marks of the frames that stay behind, if any do.
    let (mut split, mut marks, mut kept) = (top, record.attachments(mc), None);
    while split > start {
        let link = frame::link_at(mc, slots, split)?;
        let under = below(start, split, link.base)?;
        let caller_marks = if link.marks {
            slots.get(Kept::under(split, start)?.marks)
        } else {
            marks
        };
        if end - under > CHUNK {
            kept = Some((link.value().ok_or(Fault::Malformed)?, caller_marks));
            break;
        }
        (split, marks) = (under, caller_marks);
    }
    let need = end - split;
    let base = stack.base();
    if base + need + WINDOW > stack.segment(mc).len(mc) {
        return Ok(Copied::NoRoom(need));
    }
    let rest = match kept {
        None => record.next(mc),
        Some((link, caller_marks)) => {
            let one_shot = record.one_shot(mc);
            // The frames below the split stay behind in a record. A few frames get a segment of their own size. Sharing the record's segment would keep all of it alive for them, and a program that captures a continuation at every level of a deep recursion would then hold a chunk of stack for each level.
            let remainder = if split - start <= CHUNK {
                let held = Segment::holding(mc, slots.slice(start..split).ok_or(Fault::Malformed)?)?;
                Frames::new(mc, Some(held), 0, slot(split - start)?, link, caller_marks, one_shot, false, record.next(mc))?
            } else {
                Frames::new(mc, Some(segment), slot(start)?, slot(split)?, link, caller_marks, one_shot, false, record.next(mc))?
            };
            Value::object(mc, remainder)
        }
    };
    if !stack.write(mc, base, slots.slice(split..end).ok_or(Fault::Malformed)?) {
        return Err(Fault::Malformed);
    }
    own_spills(mc, stack, base..base + need)?;
    frame::set_link(mc, stack.frame(mc, base).ok_or(Fault::Malformed)?, Link::BOTTOM)?;
    task.set_attachments(mc, record.attachments(mc));
    task.set_chain(mc, rest);
    Ok(Copied::Done(Resume { fp: base + (top - split), pc: link.pc }))
}

/// Duplicates spill tables for frames copied into `slots`, ensuring newly active frames have
/// independent spill storage while preserving original spills in multi-shot continuation records for
/// future resumptions.
fn own_spills<'gc>(mc: &Mutation<'gc>, stack: &Stack, slots: std::ops::Range<usize>) -> Result<(), Fault> {
    let copied = stack.segment(mc).slots(mc).slice(slots.clone()).ok_or(Fault::Malformed)?;
    for (offset, at) in slots.enumerate() {
        let Some(spill) = copied.get(offset).downcast::<Spill>(mc) else { continue };
        let items = spill.items(mc);
        let copy = Spill::new(mc, items.len(), Value::VOID)?;
        let copied_items = copy.items(mc);
        for slot in 0..items.len() {
            copied_items.set(mc, slot, items.get(slot));
        }
        if !stack.set(mc, at, Value::object(mc, copy)) {
            return Err(Fault::Malformed);
        }
    }
    Ok(())
}

/// Returns the marks `attachments` with `key` marked `value` on the frame that owns the marks above `under`. `under` is the tail of `attachments` that belongs to the frame's caller. A mark the frame already has for `key` is replaced, so a loop that sets a mark in tail position runs in constant space.
pub(crate) fn marked<'gc>(mc: &Mutation<'gc>, attachments: Value<'gc>, under: Value<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let (pairs, mut at, mut own) = (Pairs::new(mc), attachments, Vec::new());
    while at != under {
        let cell = Pair::of(at).ok_or(Fault::Malformed)?;
        own.push(Pair::of(cell.head(mc)).ok_or(Fault::Malformed)?);
        at = cell.tail(mc);
    }
    if !own.iter().any(|mark| mark.head(mc) == key) {
        return Ok(pairs.cons(pairs.cons(key, value)?.value(mc), attachments)?.value(mc));
    }
    let mut marks = under;
    for mark in own.into_iter().rev() {
        let value = if mark.head(mc) == key {
            value
        } else {
            mark.tail(mc)
        };
        marks = pairs.cons(pairs.cons(mark.head(mc), value)?.value(mc), marks)?.value(mc);
    }
    Ok(marks)
}

/// Marks one-shot continuation records in `chain` as multi-shot, ensuring they are copied rather than
/// resumed in place when reinstated by captured continuations. Traversal stops at the first multi-shot
/// record since one-shot records only ever reside at the head of the chain.
pub(crate) fn promote<'gc>(mc: &Mutation<'gc>, chain: Value<'gc>) {
    for record in records(mc, chain) {
        if !record.one_shot(mc) {
            break;
        }
        record.set_one_shot(mc, false);
    }
}

/// Returns the records of `chain` that hold frames, innermost first. Native records are passed over.
pub(crate) fn records<'m, 'gc>(mc: &'m Mutation<'gc>, chain: Value<'gc>) -> Records<'m, 'gc> {
    Records { mc, at: chain }
}

/// Walks the frame records of a continuation chain, as [`records`] describes.
pub(crate) struct Records<'m, 'gc> {
    mc: &'m Mutation<'gc>,
    at: Value<'gc>,
}

impl<'gc> Iterator for Records<'_, 'gc> {
    type Item = Gc<'gc, Frames>;

    fn next(&mut self) -> Option<Gc<'gc, Frames>> {
        while let Some(native) = self.at.downcast::<Native>(self.mc) {
            self.at = native.next(self.mc);
        }
        let record = self.at.downcast::<Frames>(self.mc)?;
        self.at = record.next(self.mc);
        Some(record)
    }
}

/// What catches a raise in a continuation chain. See [`catcher_in`].
pub(crate) enum Catcher<'gc> {
    /// A guard in the code of a frame. The cut resumes the frame at the guard's handler, which takes the raised value as a returned
    /// value. `winders` is the `dynamic-wind` state that the frame saved at the start of the guard. It is `None` if the guard's body
    /// makes no call.
    Frame { winders: Option<Value<'gc>>, traced: bool },
    /// The guard record of a `co/try-resume`.
    Record(Gc<'gc, Guard>),
}

/// Finds what catches a raise in `chain`, and cuts the chain there. The catcher is the innermost frame whose code has a guard around
/// the instruction that the frame runs, or the guard record of a `co/try-resume`, whichever comes first. Returns `None` if nothing in
/// `chain` catches.
///
/// The cut for a frame ends at the frame, and resumes it at the guard's handler with the marks the frame had. A frame's marks are the
/// marks of the frame above it, unless the link of that frame has `marks` set. They were then saved under that frame. The records
/// under the cut are shared, not copied.
pub(crate) fn catcher_in<'gc>(mc: &Mutation<'gc>, mut chain: Value<'gc>) -> Result<Option<(Catcher<'gc>, Cut<'gc>)>, Fault> {
    loop {
        if let Some(native) = chain.downcast::<Native>(mc) {
            if native.kind(mc) == Kind::Guarded as u32 {
                let guard = native.a(mc).downcast::<Guard>(mc).ok_or(Fault::Malformed)?;
                let chain = native.next(mc);
                let cut = Cut { chain, marks: native.attachments(mc), free: free(mc, chain, None), split: owning(mc, chain) };
                return Ok(Some((Catcher::Record(guard), cut)));
            }
            chain = native.next(mc);
            continue;
        }
        let Some(record) = chain.downcast::<Frames>(mc) else { return Ok(None) };
        // A one-shot continuation used the frames of a record without a segment. No guard is left in them.
        let Some(segment) = record.segment(mc) else {
            chain = record.next(mc);
            continue;
        };
        let slots = segment.slots(mc);
        let (start, end) = (record.start(mc) as usize, record.end(mc) as usize);
        if end > slots.len() {
            return Err(Fault::Malformed);
        }
        let link = Link::of(record.link(mc)).ok_or(Fault::Malformed)?;
        // The start and the link of the frame above the frame looked at, and the marks of the frame looked at.
        let (mut above, mut above_link, mut marks) = (end, link, record.attachments(mc));
        for caller in frame::callers(mc, slots, start, end, link) {
            let Caller { at, pc, link: own } = caller?;
            if let Some(range) = covering(mc, slots.get(at), pc)? {
                let winders = match range.winders {
                    Some(place) => {
                        let index = at + usize::from(register(place)?);
                        if index >= slots.len() {
                            return Err(Fault::Malformed);
                        }
                        Some(saved(mc, place, slots.get(index))?)
                    }
                    None => None,
                };
                let resume = Link { pc: range.handler as usize, base: above_link.base, marks: false, tail: false };
                let cut = Frames::new(mc, Some(segment), slot(start)?, slot(above)?, resume.value().ok_or(Fault::Malformed)?, marks, record.one_shot(mc), false, record.next(mc))?;
                let cut = Cut { chain: Value::object(mc, cut), marks, free: free(mc, chain, Some(above)), split: owning(mc, chain) };
                return Ok(Some((Catcher::Frame { winders, traced: range.traced }, cut)));
            }
            if own.marks {
                marks = slots.get(Kept::under(at, start)?.marks);
            }
            (above, above_link) = (at, own);
        }
        chain = record.next(mc);
    }
}

/// Returns the range of the innermost guard around the instruction before `pc` in the code of `closure`, if there is one. That
/// instruction is the call that a waiting frame made, or the instruction that faulted.
pub(crate) fn covering<'gc>(mc: &Mutation<'gc>, closure: Value<'gc>, pc: usize) -> Result<Option<GuardRange>, Fault> {
    let code = closure.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)).ok_or(Fault::Malformed)?;
    let Some(table) = code.guards(mc) else { return Ok(None) };
    let ranges = table.ranges(mc).ok_or(Fault::Malformed)?;
    let Some(at) = pc.checked_sub(1).and_then(|at| u32::try_from(at).ok()) else { return Ok(None) };
    let index = ranges.partition_point(|range| range.end <= at);
    Ok(ranges.get(index).filter(|range| range.start <= at).copied())
}

/// Returns the register of a frame that holds the value a guard saved at `place`: the value itself, or the frame's spill array.
pub(crate) fn register(place: Capture) -> Result<u8, Fault> {
    match place {
        Capture::Register(register) => Ok(register),
        Capture::Spill { spill, .. } => Ok(spill),
        Capture::Upvalue(_) => Err(Fault::Malformed),
    }
}

/// Returns the value a guard saved at `place`, given `held`, the value of [`register`] for `place`.
pub(crate) fn saved<'gc>(mc: &Mutation<'gc>, place: Capture, held: Value<'gc>) -> Result<Value<'gc>, Fault> {
    match place {
        Capture::Spill { slot, .. } => {
            let items = held.downcast::<Spill>(mc).ok_or(Fault::Malformed)?.items(mc);
            if slot as usize >= items.len() {
                return Err(Fault::Malformed);
            }
            Ok(items.get(slot as usize))
        }
        _ => Ok(held),
    }
}

/// Represents a continuation sliced at a guard boundary via [`catcher_in`]: contains the resumed
/// continuation chain, active marks, and, if the topmost record was one-shot, its segment bounds so
/// the stack can reclaim the freed segment space.
pub(crate) struct Cut<'gc> {
    pub(crate) chain: Value<'gc>,
    pub(crate) marks: Value<'gc>,
    pub(crate) free: Option<(Gc<'gc, Segment>, usize)>,
    /// The record that the cut goes back into, if it is one-shot and owns its segment. The cut can share its frames. When the cut is
    /// installed, the record must become multi-shot, so that its frames are copied and never taken back in place. A one-shot
    /// continuation from `call/1cc` can hold the record, and it stays usable, as in Chez Scheme.
    pub(crate) split: Option<Gc<'gc, Frames>>,
}

/// Returns the head record of `chain` if it is one-shot and owns its segment. See [`Cut::split`].
fn owning<'gc>(mc: &Mutation<'gc>, chain: Value<'gc>) -> Option<Gc<'gc, Frames>> {
    chain.downcast::<Frames>(mc).filter(|record| record.one_shot(mc) && record.owns(mc))
}

/// Returns the segment and free offset for the head record of `chain` if it is one-shot, returning
/// either `at` (if cut at a specific boundary) or the record's natural end offset.
fn free<'gc>(mc: &Mutation<'gc>, chain: Value<'gc>, at: Option<usize>) -> Option<(Gc<'gc, Segment>, usize)> {
    let record = chain.downcast::<Frames>(mc).filter(|record| record.one_shot(mc))?;
    Some((record.segment(mc)?, at.unwrap_or(record.end(mc) as usize)))
}

/// Returns the continuation marks restored by the topmost record in `chain`, or `Value::NULL` if the
/// chain is empty.
pub(crate) fn restored<'gc>(mc: &Mutation<'gc>, chain: Value<'gc>) -> Value<'gc> {
    if let Some(record) = chain.downcast::<Frames>(mc) {
        record.attachments(mc)
    } else if let Some(native) = chain.downcast::<Native>(mc) {
        native.attachments(mc)
    } else {
        Value::NULL
    }
}

fn slot(index: usize) -> Result<u32, Fault> {
    u32::try_from(index).map_err(|_| Fault::Malformed)
}
