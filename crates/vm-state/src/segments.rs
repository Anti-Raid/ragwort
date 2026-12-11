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
use ragwort_types::gc::{Frame, Gc, Mutation, Segment, Slots, Stack, Value, WINDOW};
use ragwort_types::pair::{Pair, Pairs};

use crate::{Capture, Fault, GuardRange};
use crate::frame::{Caller, Kept, Link, Linkage};
use crate::wind::Kind;
use crate::objects::{BytecodeFields, Closure, ClosureFields, Frames, FramesFields, GuardTableFields, Native, NativeFields, Spill, SpillFields, Task, TaskFields};

pub use ragwort_vm_core::runner::CHUNK;

/// Resume state for the inner loop, specifying the active frame pointer `fp` and instruction counter
/// `pc`.
pub struct Resume {
    pub fp: usize,
    pub pc: usize,
}

/// Encapsulates a task's active stack segment and its underlying chain of continuation records.
pub struct Segments<'a, 'gc> {
    pub mc: &'a Mutation<'gc>,
    pub stack: &'a mut Stack,
    pub task: Gc<'gc, Task>,
    /// The capacity (in slots) allocated for newly created stack segments.
    pub size: usize,
}

impl<'gc> Segments<'_, 'gc> {
    /// Reifies the live stack frames below `end` into a one-shot continuation record on the chain,
    /// writing `link` as the return link for the frame at `end`. If no frames exist below `end`, the frame
    /// at `end` is already at the base of the stack and the chain remains unchanged.
    pub fn reify(&mut self, end: usize, link: Link) -> Result<(), Fault> {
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
    pub fn overflow(&mut self, fp: usize, end: usize, need: usize) -> Result<usize, Fault> {
        let mc = self.mc;
        let len = end.checked_sub(fp).filter(|&size| size <= WINDOW).ok_or(Fault::Malformed)?;
        let (start, old) = (self.stack.base(), self.stack.segment(mc));
        let caller = self.frame(fp)?;
        let link = Linkage(mc).link_of(caller)?;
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
        Linkage(mc).set_link(dst, Link::BOTTOM)?;
        Ok(at)
    }

    /// Gives the head continuation record exclusive ownership of the current segment for `call/1cc`,
    /// moving the active stack to another segment. Returns `true` if the record can stay one-shot and
    /// be reclaimed in place (as in Chez Scheme), or `false` if it must be captured as multi-shot.
    pub fn split(&mut self) -> Result<bool, Fault> {
        let record = match Chains(self.mc).head(self.stack, self.task) {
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
    /// An owning one-shot record is reclaimed in place and clears its segment pointer so any one-shot
    /// continuation referencing it detects reuse. Underflowing a record with no segment fails with
    /// [`Fault::ContinuationUsed`] in the remaining chain.
    pub fn underflow(&mut self) -> Result<Option<Resume>, Fault> {
        let (mc, task) = (self.mc, self.task);
        let head = task.chain(mc);
        if head == Value::FALSE {
            return Ok(None);
        }
        let record = head.downcast::<Frames>(mc).ok_or(Fault::Malformed)?;
        let Some(segment) = record.segment(mc) else {
            task.set_chain(mc, record.next(mc));
            task.set_attachments(mc, Chains(mc).restored(record.next(mc)));
            return Err(Fault::ContinuationUsed);
        };
        let (start, end) = (record.start(mc) as usize, record.end(mc) as usize);
        let link = Link::of(record.link(mc)).ok_or(Fault::Malformed)?;
        let top = Chains::below(start, end, link.base)?;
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
                task.set_spare_base(mc, Chains::slot(base)?);
                if !self.stack.resume(mc, segment, start) {
                    return Err(Fault::Malformed);
                }
                self.moved();
                record.set_segment(mc, None);
                task.set_chain(mc, record.next(mc));
                return Ok(Some(Resume { fp: top, pc: link.pc }));
            }
        }
        match Chains(mc).copy_back(self.stack, task, record)? {
            Copied::Done(resume) => Ok(Some(resume)),
            Copied::NoRoom(need) => {
                let base = self.stack.base();
                self.stack.set_top(base);
                self.move_to(need + WINDOW)?;
                match Chains(mc).copy_back(self.stack, task, record)? {
                    Copied::Done(resume) => Ok(Some(resume)),
                    Copied::NoRoom(_) | Copied::Used => Err(Fault::Malformed),
                }
            }
            Copied::Used => Err(Fault::Malformed),
        }
    }

    /// Returns whether a base frame with `len` underlying slots can fit within the current stack segment.
    #[inline]
    pub fn fits(&self, len: usize) -> bool {
        self.stack.base() + len + WINDOW <= self.stack.segment(self.mc).len(self.mc)
    }

    /// Determines the frame pointer for a bottom frame requiring `len` underlying slots: places it at the
    /// current segment base if space permits, or allocates a new segment.
    pub fn bottom(&mut self, len: usize) -> Result<usize, Fault> {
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
    #[inline]
    pub fn set_mark(&self, key: Value<'gc>, value: Value<'gc>) -> Result<(), Fault> {
        let (mc, task) = (self.mc, self.task);
        task.set_attachments(mc, Chains(mc).marked(task.attachments(mc), Chains(mc).restored(task.chain(mc)), key, value)?);
        Ok(())
    }

    #[inline]
    pub fn frame(&self, fp: usize) -> Result<Frame<'_, 'gc>, Fault> {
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

    /// Clears `task`'s cached `segment` after moving to a new segment so the old segment is not
    /// kept alive unnecessarily. (The field is otherwise retained while running to avoid redundant
    /// writes on repeated switches on the same segment.)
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
        let (start, end, link) = (Chains::slot(start)?, Chains::slot(end)?, link.value().ok_or(Fault::Malformed)?);
        let record = Frames::new(mc, Some(segment), start, end, link, marks, true, owns, task.chain(mc))?;
        task.set_chain(mc, Value::object(mc, record));
        Ok(())
    }
}

/// Minimum slots [`Segments::split`] requests in the destination segment (one caller frame plus one callee frame).
pub const SPLIT: usize = 2 * WINDOW;

/// Ownership status of the head continuation record for one-shot capture (see [`Segments::split`]).
pub enum Head<'gc> {
    /// One-shot record that already owns its segment; can be captured directly.
    Own,
    /// One-shot record on the current segment ending at the stack base; must claim the segment first.
    Split(Gc<'gc, Frames>),
    /// Shared or non-one-shot record; must be captured as multi-shot.
    Shared,
}

/// Continuation chain and record operations, including the inner loop's stack paths: `Chains(mc).copy_back(stack, task, record)`.
#[derive(Clone, Copy)]
pub struct Chains<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'m, 'gc> Chains<'m, 'gc> {
    /// Returns the position `base` slots below `at`. Fails if `base` is zero or the position is before `start`.
    #[inline(always)]
    fn below(start: usize, at: usize, base: u8) -> Result<usize, Fault> {
        at.checked_sub(usize::from(base)).filter(|&lower| lower >= start && base > 0).ok_or(Fault::Malformed)
    }

    /// Classifies the head of `task`'s continuation chain for one-shot capture.
    pub fn head(self, stack: &Stack, task: Gc<'gc, Task>) -> Head<'gc> {
        let mc = self.0;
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

    /// Inner-loop equivalent of [`Segments::split`] for [`Head::Split`]: moves the stack to `spare`
    /// starting at `at` and returns `spare`'s length.
    ///
    /// See [`Stack::resume_frame`]: callers must not write to any frame held before this call.
    pub fn split_running(self, stack: &Stack, task: Gc<'gc, Task>, spare: Gc<'gc, Segment>, at: usize) -> Result<usize, Fault> {
        let mc = self.0;
        let Head::Split(record) = self.head(stack, task) else { return Err(Fault::Malformed) };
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

    /// Inner-loop fast path for reclaiming an owning one-shot `record` on another segment (see
    /// [`Segments::underflow`]). Moves the stack to `record`'s segment, saves the old segment as
    /// `task`'s spare, clears `record`'s segment, and returns `(Resume, segment_len)`, or `None` if
    /// inapplicable.
    ///
    /// See [`Stack::resume_frame`]: callers must not write to any frame held before this call.
    pub fn resume_owned_running(self, stack: &Stack, task: Gc<'gc, Task>, record: Gc<'gc, Frames>) -> Result<Option<(Resume, usize)>, Fault> {
        let mc = self.0;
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
        task.set_spare_base(mc, Self::slot(base)?);
        if task.segment(mc).is_some() {
            task.set_segment(mc, None);
        }
        record.set_segment(mc, None);
        task.set_attachments(mc, record.attachments(mc));
        task.set_chain(mc, record.next(mc));
        Ok(Some((Resume { fp: top, pc: link.pc }, len)))
    }

    /// Inner-loop equivalent of [`Segments::reify`] using a shared stack borrow. See
    /// [`Stack::capture_running`]: callers must not write below `end` afterward because those slots are
    /// now heap-visible and bypass write barriers.
    pub fn reify_running(self, stack: &Stack, task: Gc<'gc, Task>, end: usize, link: Link) -> Result<(), Fault> {
        let mc = self.0;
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
        let record = Frames::new(mc, Some(segment), Self::slot(start)?, Self::slot(end)?, link.value().ok_or(Fault::Malformed)?, marks, true, false, task.chain(mc))?;
        task.set_chain(mc, Value::object(mc, record));
        Ok(())
    }

    /// Returns `true` if [`Segments::underflow`] can reclaim `record` in place (one-shot, either ending
    /// at the current stack base or owning another segment) rather than copying via [`Chains::copy_back`].
    pub fn in_place(self, stack: &Stack, record: Gc<'gc, Frames>) -> bool {
        let mc = self.0;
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

    /// Inner-loop fast path to reclaim `record` in place when it ends at the current stack base.
    /// Returns `None` otherwise. See [`Stack::reclaim_running`].
    pub fn reclaim_running(self, stack: &Stack, task: Gc<'gc, Task>, record: Gc<'gc, Frames>) -> Result<Option<Resume>, Fault> {
        let mc = self.0;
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

    /// Copies `record`'s frames onto the stack at its base and pops `record` from the chain, splitting
    /// records larger than [`CHUNK`] slots into a remainder record. Only writes above the stack base, so
    /// the inner loop can call it while holding a frame.
    pub fn copy_back(self, stack: &Stack, task: Gc<'gc, Task>, record: Gc<'gc, Frames>) -> Result<Copied, Fault> {
        let mc = self.0;
        let Some(segment) = record.segment(mc) else { return Ok(Copied::Used) };
        let (start, end) = (record.start(mc) as usize, record.end(mc) as usize);
        let link = Link::of(record.link(mc)).ok_or(Fault::Malformed)?;
        let top = Self::below(start, end, link.base)?;
        let slots = segment.slots(mc);
        if end > slots.len() {
            return Err(Fault::Malformed);
        }
        // Finds the frame to split at. `kept` is the link and the marks of the frames that stay behind, if any do.
        let (mut split, mut marks, mut kept) = (top, record.attachments(mc), None);
        while split > start {
            let link = Linkage(mc).link_at(slots, split)?;
            let under = Self::below(start, split, link.base)?;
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
                // Copy small remainders into a right-sized segment so deep recursive captures do not retain full segments per level.
                let remainder = if split - start <= CHUNK {
                    let held = Segment::holding(mc, slots.slice(start..split).ok_or(Fault::Malformed)?)?;
                    Frames::new(mc, Some(held), 0, Self::slot(split - start)?, link, caller_marks, one_shot, false, record.next(mc))?
                } else {
                    Frames::new(mc, Some(segment), Self::slot(start)?, Self::slot(split)?, link, caller_marks, one_shot, false, record.next(mc))?
                };
                Value::object(mc, remainder)
            }
        };
        if !stack.write(mc, base, slots.slice(split..end).ok_or(Fault::Malformed)?) {
            return Err(Fault::Malformed);
        }
        self.own_spills(stack, base..base + need)?;
        Linkage(mc).set_link(stack.frame(mc, base).ok_or(Fault::Malformed)?, Link::BOTTOM)?;
        task.set_attachments(mc, record.attachments(mc));
        task.set_chain(mc, rest);
        Ok(Copied::Done(Resume { fp: base + (top - split), pc: link.pc }))
    }

    /// Duplicates spill tables for frames copied into `slots`, ensuring newly active frames have
    /// independent spill storage while preserving original spills in multi-shot continuation records for
    /// future resumptions.
    fn own_spills(self, stack: &Stack, slots: std::ops::Range<usize>) -> Result<(), Fault> {
        let mc = self.0;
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

    /// Sets mark `key` to `value` within the current frame's mark prefix (above caller tail `under`),
    /// replacing any existing entry for `key` so tail-recursive mark updates run in constant space.
    pub fn marked(self, attachments: Value<'gc>, under: Value<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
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
    pub fn promote(self, chain: Value<'gc>) {
        let mc = self.0;
        for record in self.records(chain) {
            if !record.one_shot(mc) {
                break;
            }
            record.set_one_shot(mc, false);
        }
    }

    /// Iterates over frame records in `chain` from innermost to outermost, skipping native records.
    #[inline]
    pub fn records(self, chain: Value<'gc>) -> Records<'m, 'gc> {
        let mc = self.0;
        Records { mc, at: chain }
    }

    /// Locates the innermost guard in `chain`, a guard of a frame, and returns it
    /// along with a [`Cut`] resuming at its handler with the frame's marks. Underlying records are shared.
    ///
    /// `current` is the winder list of the chain. A guard inside a `dynamic-wind` that the task is leaving is passed over: its
    /// saved winders are no tail of `current`.
    ///
    /// `work` grows by one for each record, frame, guard and winder that the search looks at. The caller charges fuel for it.
    pub fn catcher_in(self, mut chain: Value<'gc>, current: Value<'gc>, work: &mut u64) -> Result<Option<(Catcher<'gc>, Cut<'gc>)>, Fault> {
        let mc = self.0;
        loop {
            *work += 1;
            if let Some(native) = chain.downcast::<Native>(mc) {
                if native.kind(mc) == Kind::TryReply as u32
                    && let Some(found) = self.catching(native, current, work)?
                {
                    return Ok(Some(found));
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
            for caller in Linkage(mc).callers(slots, start, end, link) {
                let Caller { at, pc, link: own } = caller?;
                *work += 1;
                let mut covers = self.covering(slots.get(at), pc)?;
                let mut winders = None;
                if let Some(range) = covers {
                    winders = self.saved_by(slots, at, range)?;
                    // A guard inside a `dynamic-wind` that the task is leaving catches nothing more. See `entered`.
                    if winders.is_some_and(|saved| saved != current && !self.is_tail(saved, current, work)) {
                        (covers, winders) = self.entered(slots, at, range, current, work)?;
                    }
                }
                if let Some(range) = covers {
                    let resume = Link { pc: range.handler as usize, base: above_link.base, marks: false, tail: false };
                    let cut = Frames::new(mc, Some(segment), Self::slot(start)?, Self::slot(above)?, resume.value().ok_or(Fault::Malformed)?, marks, record.one_shot(mc), false, record.next(mc))?;
                    let cut = Cut { chain: Value::object(mc, cut), marks, free: self.free(chain, Some(above)), split: self.owning(chain) };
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

    /// Returns the catcher of the [`Kind::TryReply`] record `native` and the chain cut below it, unless the task has left the
    /// winders of its call. As for a guard, a raise in an `after` thunk of a `dynamic-wind` around the call goes past it.
    #[cold]
    #[inline(never)]
    fn catching(self, native: Gc<'gc, Native>, current: Value<'gc>, work: &mut u64) -> Result<Option<(Catcher<'gc>, Cut<'gc>)>, Fault> {
        let mc = self.0;
        let winders = Pair::of(native.a(mc)).ok_or(Fault::Malformed)?.tail(mc);
        if winders != current && !self.is_tail(winders, current, work) {
            return Ok(None);
        }
        let below = native.next(mc);
        let cut = Cut { chain: below, marks: native.attachments(mc), free: self.free(below, None), split: None };
        Ok(Some((Catcher::Reply { record: native, winders }, cut)))
    }

    /// Returns the winders that the guard `range` of the frame at `at` saved, if it saved them.
    #[inline]
    fn saved_by(self, slots: Slots<'gc>, at: usize, range: GuardRange) -> Result<Option<Value<'gc>>, Fault> {
        let Some(place) = range.winders else { return Ok(None) };
        let index = at + usize::from(Self::register(place)?);
        if index >= slots.len() {
            return Err(Fault::Malformed);
        }
        Ok(Some(self.saved(place, slots.get(index))?))
    }

    /// Returns the innermost guard around the guard `inner` in the frame at `at` that the task is still inside, with the winders
    /// that the guard saved.
    ///
    /// An `after` thunk runs on top of the frames of the `dynamic-wind` body that is left. A guard in that body saved a winder
    /// list that holds the winder of the thunk, so the list is no tail of `current`. `inner` is such a guard. The guard around a
    /// guard in the same frame is the one that covers its handler.
    #[cold]
    #[inline(never)]
    fn entered(self, slots: Slots<'gc>, at: usize, inner: GuardRange, current: Value<'gc>, work: &mut u64) -> Result<(Option<GuardRange>, Option<Value<'gc>>), Fault> {
        let closure = slots.get(at);
        // Each step goes to a guard further out, so the number of ranges bounds the steps.
        let mut left = self.guard_count(closure)?;
        let mut pc = inner.handler as usize + 1;
        while let Some(range) = self.covering(closure, pc)? {
            *work += 1;
            let winders = self.saved_by(slots, at, range)?;
            let inside = match winders {
                Some(saved) => self.is_tail(saved, current, work),
                None => true,
            };
            if inside {
                return Ok((Some(range), winders));
            }
            if left == 0 {
                break;
            }
            left -= 1;
            pc = range.handler as usize + 1;
        }
        Ok((None, None))
    }

    /// Returns whether the winder list `saved` is a tail of the winder list `current`.
    ///
    /// The walk also goes from `saved` towards `current`, so it ends after as many steps as the shorter way takes.
    fn is_tail(self, saved: Value<'gc>, current: Value<'gc>, work: &mut u64) -> bool {
        let mc = self.0;
        let (mut ahead, mut behind) = (current, Some(saved));
        loop {
            if ahead == saved {
                return true;
            }
            *work += 1;
            let Some(cell) = Pair::of(ahead) else { return false };
            ahead = cell.tail(mc);
            if let Some(at) = behind {
                if at == current {
                    return false;
                }
                behind = Pair::of(at).map(|cell| cell.tail(mc));
            }
        }
    }

    fn guard_count(self, closure: Value<'gc>) -> Result<usize, Fault> {
        let mc = self.0;
        let code = closure.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)).ok_or(Fault::Malformed)?;
        let Some(table) = code.guards(mc) else { return Ok(0) };
        Ok(table.ranges(mc).ok_or(Fault::Malformed)?.len())
    }

    /// Returns the innermost guard range covering the instruction before `pc` (the active call or
    /// faulting instruction) in `closure`.
    pub fn covering(self, closure: Value<'gc>, pc: usize) -> Result<Option<GuardRange>, Fault> {
        let mc = self.0;
        let code = closure.downcast::<Closure>(mc).and_then(|closure| closure.code(mc)).ok_or(Fault::Malformed)?;
        let Some(table) = code.guards(mc) else { return Ok(None) };
        let ranges = table.ranges(mc).ok_or(Fault::Malformed)?;
        let Some(at) = pc.checked_sub(1).and_then(|at| u32::try_from(at).ok()) else { return Ok(None) };
        let index = ranges.partition_point(|range| range.end <= at);
        Ok(ranges.get(index).filter(|range| range.start <= at).copied())
    }

    /// Returns the frame register holding a guard's saved value (directly or via a spill array).
    pub fn register(place: Capture) -> Result<u8, Fault> {
        match place {
            Capture::Register(register) => Ok(register),
            Capture::Spill { spill, .. } => Ok(spill),
            Capture::Upvalue(_) => Err(Fault::Malformed),
        }
    }

    /// Reads the value saved at `place` from `held` (the register value returned by [`Chains::register`]).
    pub fn saved(self, place: Capture, held: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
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

    /// Returns `chain`'s head record if it is one-shot and owns its segment (see [`Cut::split`]).
    fn owning(self, chain: Value<'gc>) -> Option<Gc<'gc, Frames>> {
        let mc = self.0;
        chain.downcast::<Frames>(mc).filter(|record| record.one_shot(mc) && record.owns(mc))
    }

    /// Returns the segment and free offset for the head record of `chain` if it is one-shot, returning
    /// either `at` (if cut at a specific boundary) or the record's natural end offset.
    fn free(self, chain: Value<'gc>, at: Option<usize>) -> Option<(Gc<'gc, Segment>, usize)> {
        let mc = self.0;
        let record = chain.downcast::<Frames>(mc).filter(|record| record.one_shot(mc))?;
        Some((record.segment(mc)?, at.unwrap_or(record.end(mc) as usize)))
    }

    /// Returns the continuation marks restored by the topmost record in `chain`, or `Value::NULL` if the
    /// chain is empty.
    pub fn restored(self, chain: Value<'gc>) -> Value<'gc> {
        let mc = self.0;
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
}

/// Result of [`Chains::copy_back`].
pub enum Copied {
    /// Frames were copied; resume at the returned position.
    Done(Resume),
    /// Current segment lacks the required slots above its base; state unchanged.
    NoRoom(usize),
    /// One-shot record was already consumed (no segment); state unchanged. See [`Segments::underflow`].
    Used,
}

/// Iterator over frame records in a continuation chain (see [`Chains::records`]).
pub struct Records<'m, 'gc> {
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

/// Exception handler found in a continuation chain (see [`Chains::catcher_in`]).
pub enum Catcher<'gc> {
    /// Bytecode guard in a frame; resumes at the guard handler with the raised value. `winders` is
    /// the saved `dynamic-wind` state at guard entry, or `None` if the guard body makes no calls.
    Frame { winders: Option<Value<'gc>>, traced: bool },
    /// A [`Kind::TryReply`] record. Its catch operation runs with the raised value. `winders` are the winders of its call.
    Reply { record: Gc<'gc, Native>, winders: Value<'gc> },
}

/// Represents a continuation sliced at a guard boundary via [`Chains::catcher_in`]: contains the resumed
/// continuation chain, active marks, and, if the topmost record was one-shot, its segment bounds so
/// the stack can reclaim the freed segment space.
pub struct Cut<'gc> {
    pub chain: Value<'gc>,
    pub marks: Value<'gc>,
    pub free: Option<(Gc<'gc, Segment>, usize)>,
    /// Owning one-shot record cut into, if any. Must be promoted to multi-shot when installed so its
    /// frames are copied rather than reclaimed in place, keeping any `call/1cc` continuation valid.
    pub split: Option<Gc<'gc, Frames>>,
}

