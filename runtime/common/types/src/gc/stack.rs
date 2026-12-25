use std::cell::Cell;
use std::fmt;
use std::marker::PhantomData;
use std::ops::Range;
use std::rc::Rc;

use super::raw::Raw;
use super::slot::Refs;
use super::{Brand, Desc, Gc, Heap, Items, Mutation, Object, OutOfMemory, RegionWords, Slots, Value, WINDOW, Work};

/// Flag in a segment's field word set while attached to a stack.
/// Low 32 bits store the end of ordinary GC-traced slots (`0..base` while active, `0..top` when retired).
const ATTACHED: u64 = 1 << 32;

/// Flag in a segment's field word set while the segment is lingering: a stack has left it, and the work of
/// [`StackRecord::retire`] is still owed.
///
/// Retiring a segment costs a write barrier over its live slots and the clearing of its dead ones. Two coroutines that switch to
/// each other paid that at every switch. A stack now leaves its segment as it is, and notes in the field word what it knew of
/// it: the low 32 bits hold the base, and the [`LIVE`] and [`DEAD`] bits count the live slots from the base and the dead slots
/// above them that may still hold values. The collector retires the lingering segments before it does anything else
/// ([`Heap::settle_stacks`]). Until then no object was freed or moved, so the segment is exactly as its stack left it. A stack
/// that comes back first takes the segment over as it is, and nothing was paid.
const LINGERING: u64 = 1 << 33;

/// Flag in a segment's field word set while the segment is in the list that [`Heap::settle_stacks`] reads. The segment is
/// listed when it first lingers, and it stays listed while a stack uses it again.
const LISTED: u64 = 1 << 34;

/// Bit position in a lingering segment's field word of the number of its live slots.
const LIVE: u32 = 35;

/// Bit position in a lingering segment's field word of the number of its dead slots that may still hold values.
const DEAD: u32 = 49;

/// The largest number of slots that the [`LIVE`] or the [`DEAD`] bits can count. A stack with more retires its segment at once.
const COUNTED: u64 = (1 << 14) - 1;

/// The most segments that are listed at a time. A stack that leaves one more retires it at once.
const MAX_LINGERING: usize = 256;

/// Contiguous value-slot segment backing a [`Stack`].
/// Field 0 holds `ATTACHED` when active and the ordinary-slot end index in its low 32 bits.
pub struct Segment;

impl Object for Segment {
    const DESC: Desc = Desc::of::<Segment>(1).items(Items::Values).numbered(1);
}

impl Segment {
    /// Allocates a `len`-slot segment initialized to void. A frame requires [`WINDOW`] slots from its base.
    pub fn new<'gc>(mc: &Mutation<'gc>, len: usize) -> Result<Gc<'gc, Segment>, OutOfMemory> {
        mc.heap.alloc_segment(&Segment::DESC, &[0], len, Value::VOID.word).map(Gc::new)
    }

    /// Allocates a segment copying `frames` as ordinary GC-traced slots (e.g., for detached continuation frames).
    ///
    /// Unlike [`Segment::new`], all slots are immediately traced by GC without attaching a stack.
    pub fn holding<'gc>(mc: &Mutation<'gc>, frames: Slots<'gc>) -> Result<Gc<'gc, Segment>, OutOfMemory> {
        let ordinary = u32::try_from(frames.len()).map_err(|_| OutOfMemory)?;
        let segment = mc.alloc_items::<Segment, 1>([u64::from(ordinary)], frames.len(), Value::VOID)?;
        segment.slots(mc).copy_from(mc, frames);
        Ok(segment)
    }
}

/// Budget overhead charged per [`Stack`] beyond its segment.
pub(crate) const STACK_COST: usize = 64;

/// Collector record for a [`Stack`]. Shared between the arena and the `Stack`; when the `Stack` is
/// dropped, GC traces this record once more, detaches the segment, and removes it.
pub(crate) struct StackRecord {
    /// Current segment index (updated on evacuation).
    segment: Cell<u32>,
    base: Cell<u32>,
    top: Cell<u32>,
    parked: Cell<bool>,
    /// High-water mark of slots written without a write barrier.
    written: Cell<u32>,
    /// The region word of the segment's first slot, and its slot count. [`StackRecord::set_segment`] keeps them current.
    start: Cell<u32>,
    len: Cell<u32>,
}

impl StackRecord {
    /// Returns `base..top`, clamped to `len`.
    fn live(&self, len: usize) -> Range<usize> {
        let base = (self.base.get() as usize).min(len);
        base..(self.top.get() as usize).clamp(base, len)
    }

    /// End of the dead-slot range to reset to void (`written` clamped to `live.end..=len`).
    fn written_end(&self, live: &Range<usize>, len: usize) -> usize {
        (self.written.get() as usize).min(len).max(live.end)
    }

    fn set_ordinary(&self, heap: Heap<'_>, end: usize, attached: bool) {
        if let Some(word) = heap.words().get(self.segment.get() as usize + 1) {
            let flag = if attached {
                ATTACHED
            } else {
                0
            };
            // A listed segment stays listed. See [`LISTED`].
            word.set(flag | word.get() & LISTED | u64::from(end.try_into().unwrap_or(u32::MAX)));
        }
    }

    /// Marks the segment, traces `base..top` as roots, and resets dead barrierless slots above `top` to void.
    /// When `dropped` is true, detaches the segment and promotes live slots to ordinary GC memory.
    pub(crate) fn trace(&self, heap: Heap<'_>, work: &mut Work, dropped: bool) {
        let segment = self.segment.get();
        heap.mark(segment, work);
        if self.parked.get() {
            if dropped {
                let end = heap.words().get(segment as usize + 1).map_or(0, |word| word.get() as u32 as usize);
                self.set_ordinary(heap, end, false);
            }
            return;
        }
        let slots = heap.segment_slots(segment);
        let live = self.live(slots.len());
        let evacuating = dropped && heap.m.evacuating.get();
        for (offset, slot) in slots[live.clone()].iter().enumerate() {
            let word = slot.get();
            if word & super::TAG == super::OBJECT {
                let target = (word >> 32) as u32;
                heap.mark(target, work);
                if evacuating && heap.in_evacuation(target) {
                    // Dropped records are removed before `fix` runs, so record fixups here (offset = 1 header + 1 field + slot index).
                    work.fixups.push((segment, (2 + live.start + offset) as u32));
                }
            }
        }
        for slot in &slots[live.end..self.written_end(&live, slots.len())] {
            slot.set(Value::VOID.word);
        }
        self.written.set(live.end as u32);
        if dropped {
            self.set_ordinary(heap, live.end, false);
            self.parked.set(true);
        } else {
            self.set_ordinary(heap, live.start, true);
        }
    }

    /// Sets the current segment, which has `len` slots, and caches where its slots are.
    fn set_segment(&self, segment: u32, len: usize) {
        self.segment.set(segment);
        self.start.set(segment.saturating_add(2));
        self.len.set(len.try_into().unwrap_or(0));
    }

    /// Updates the segment index and live-slot references after evacuation.
    pub(crate) fn fix(&self, heap: Heap<'_>) {
        let segment = heap.resolve(self.segment.get());
        self.set_segment(segment, slots_in(heap.words(), segment).len());
        if self.parked.get() {
            return;
        }
        let slots = heap.segment_slots(segment);
        for slot in &slots[self.live(slots.len())] {
            heap.fix_value(slot);
        }
    }

    /// Promotes live slots to ordinary GC memory by applying a range write barrier and clearing dead slots above `top`.
    fn retire(&self, heap: Heap<'_>) {
        if self.parked.get() {
            return;
        }
        let segment = self.segment.get();
        let slots = heap.segment_slots(segment);
        let live = self.live(slots.len());
        heap.barrier_range(segment as usize + 2 + live.start, &slots[live.clone()], segment, Refs::Values);
        for slot in &slots[live.end..self.written_end(&live, slots.len())] {
            slot.set(Value::VOID.word);
        }
        self.written.set(live.end as u32);
        self.set_ordinary(heap, live.end, true);
    }

    /// Leaves the segment for another one, and lets it linger in place of retiring it. See [`LINGERING`]. The segment is
    /// retired at once if nothing is owed for it, if its slots are too many to count, or if the list is full.
    fn linger(&self, heap: Heap<'_>) {
        let segment = self.segment.get();
        let Some(word) = heap.words().get(segment as usize + 1) else { return };
        let len = heap.segment_slots(segment).len();
        let live = self.live(len);
        let (kept, dead) = (live.len() as u64, (self.written_end(&live, len) - live.end) as u64);
        // A parked stack has retired its segment already.
        if self.parked.get() || kept + dead == 0 || kept > COUNTED || dead > COUNTED {
            return self.retire_and_detach(heap, word);
        }
        if word.get() & LISTED == 0 {
            let mut list = heap.m.lingering.borrow_mut();
            if list.len() == MAX_LINGERING {
                drop(list);
                return self.retire_and_detach(heap, word);
            }
            list.push(segment);
        }
        word.set(LINGERING | LISTED | kept << LIVE | dead << DEAD | live.start as u64);
    }

    /// Retires the segment and clears its attached flag. `word` is the segment's field word.
    fn retire_and_detach(&self, heap: Heap<'_>, word: &Cell<u64>) {
        self.retire(heap);
        word.set(word.get() & !ATTACHED);
    }
}

impl<'a> Heap<'a> {
    /// Retires every lingering segment. The collector calls this before it marks, frees or moves anything, so a lingering
    /// segment always holds what its stack left in it. See [`LINGERING`].
    ///
    /// Every entry point of the collector must call it first: `minor`, `start` and `work` do. The collector's marking, sweeping
    /// and moving routines assert in debug builds that nothing lingers, so a new entry point that forgets the call fails the tests.
    pub(crate) fn settle_stacks(self) {
        let mut list = self.m.lingering.borrow_mut();
        for &segment in list.iter() {
            self.settle_segment(segment);
            if let Some(word) = self.words().get(segment as usize + 1) {
                word.set(word.get() & !LISTED);
            }
        }
        list.clear();
    }

    /// Retires `segment` if it lingers: its live slots take the write barrier, and its dead slots are cleared.
    fn settle_segment(self, segment: u32) {
        let Some(word) = self.words().get(segment as usize + 1) else { return };
        let noted = word.get();
        if noted & LINGERING == 0 {
            return;
        }
        let slots = self.segment_slots(segment);
        let base = (noted as u32 as usize).min(slots.len());
        let end = (base + (noted >> LIVE & COUNTED) as usize).min(slots.len());
        let written = (end + (noted >> DEAD & COUNTED) as usize).min(slots.len());
        self.barrier_range(segment as usize + 2 + base, &slots[base..end], segment, Refs::Values);
        for slot in &slots[end..written] {
            slot.set(Value::VOID.word);
        }
        word.set(noted & LISTED | end as u64);
    }

    /// Returns the slots of `segment`.
    #[inline]
    fn segment_slots(self, segment: u32) -> &'a [Cell<u64>] {
        slots_in(self.words(), segment)
    }
}

/// Returns the slots of `segment` in `words`.
#[inline(always)]
fn slots_in(words: &RegionWords, segment: u32) -> &[Cell<u64>] {
    let at = segment as usize;
    let len = words.get(at).map_or(0, |header| (header.get() >> 32) as usize);
    words.get(at + 2..at + 2 + len).unwrap_or(&[])
}

/// Retires any dropped stack still attached to `segment`. Panics if another live stack uses it
/// (ignoring the caller's own stack when `mine` is true).
#[inline]
fn ensure_free<'gc>(mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, mine: bool) {
    if segment.word(mc, 0) & ATTACHED != 0 {
        retire_dropped(mc, segment, mine);
    }
}

#[cold]
#[inline(never)]
fn retire_dropped<'gc>(mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, mine: bool) {
    let stacks = mc.heap.m.stacks.borrow();
    let mut live = 0;
    for other in stacks.iter().filter(|stack| stack.segment.get() == segment.index) {
        if Rc::strong_count(other) == 1 {
            // Retire dropped stack immediately so its final trace cannot clobber slots written by the new stack.
            other.retire(mc.heap);
            other.parked.set(true);
        } else {
            live += 1;
        }
    }
    assert!(live <= usize::from(mine), "segment is already in use by another stack");
}

/// Attaches `segment` to `record` from `base` upward (requires [`ensure_free`] first).
/// Initializes `record.written` from the segment's previous ordinary-slot end.
fn attach<'gc>(mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, record: &StackRecord, base: usize) {
    let mut word = segment.word(mc, 0);
    if word & LINGERING != 0 {
        let left = word as u32 as usize;
        if base <= left {
            // The live slots are a stack's again, and the collector has not run since they were left. So nothing is owed.
            let written = left as u64 + (word >> LIVE & COUNTED) + (word >> DEAD & COUNTED);
            record.written.set(written as u32);
            segment.set_word(mc, 0, ATTACHED | LISTED | base as u64);
            return;
        }
        // Some of the slots that were live stay below the new base as ordinary memory. So the segment is retired first.
        mc.heap.settle_segment(segment.index);
        word = segment.word(mc, 0);
    }
    record.written.set(word as u32);
    segment.set_word(mc, 0, ATTACHED | word & LISTED | base as u64);
}

/// Segmented VM stack (Chez Scheme style) backed by [`Segment`] objects.
///
/// Active frames in `base..top` are written without write barriers; each GC traces `base..top` as
/// roots and resets dead slots above `top` to void.
///
/// Slots below `base` belong to captured continuations ([`Stack::capture`]) and are read-only to
/// the stack. Continuations restore frames by copying ([`Stack::write`]) or in-place when uniquely
/// held ([`Stack::reclaim`], [`Stack::resume`]).
///
/// Unbranded so it can live outside the arena (e.g., in a task). Panics if used with another
/// arena's [`Mutation`]; dropped stacks are detached on the next GC.
pub struct Stack {
    arena: u64,
    record: Rc<StackRecord>,
}

impl<'gc> Mutation<'gc> {
    /// Creates a [`Stack`] on `segment` (`base = 0`, `top = segment.len()`). Panics if another stack uses `segment`.
    pub fn stack(&self, segment: Gc<'gc, Segment>) -> Result<Stack, OutOfMemory> {
        let meta = self.heap.m;
        meta.budget.count_allocation()?;
        meta.budget.charge(STACK_COST)?;
        let record = Rc::new(StackRecord {
            segment: Cell::new(segment.index),
            base: Cell::new(0),
            top: Cell::new(segment.len(self).try_into().unwrap_or(u32::MAX)),
            parked: Cell::new(false),
            written: Cell::new(0),
            start: Cell::new(0),
            len: Cell::new(0),
        });
        record.set_segment(segment.index, segment.len(self));
        ensure_free(self, segment, false);
        attach(self, segment, &record, 0);
        meta.stacks.borrow_mut().push(record.clone());
        Ok(Stack { arena: meta.id, record })
    }
}

impl Stack {
    #[inline]
    fn check(&self, mc: &Mutation<'_>) {
        assert_eq!(self.arena, mc.heap.m.id, "stack belongs to a different arena");
    }

    pub fn segment<'gc>(&self, mc: &Mutation<'gc>) -> Gc<'gc, Segment> {
        self.check(mc);
        Gc::new(self.record.segment.get())
    }

    /// First writable slot index.
    pub fn base(&self) -> usize {
        self.record.base.get() as usize
    }

    /// End of live frames; slots from `top` upward are reset to void on the next GC.
    pub fn top(&self) -> usize {
        self.record.top.get() as usize
    }

    /// Sets the live-frame end to `top` and unparks the stack. Call before the mutation ends so the
    /// next GC resets dead slots above `top` to void.
    pub fn set_top(&self, top: usize) {
        self.record.top.set(top.try_into().unwrap_or(u32::MAX));
        self.record.parked.set(false);
    }

    /// Sets the live-frame end to `top` after writes that the stack did not see, such as compiled code's writes through the
    /// segment's address. The next collection resets every slot above `top` to void, so a slot that the stack later covers
    /// again holds no dead object.
    pub fn set_top_after_unseen_writes(&self, top: usize) {
        self.set_top(top);
        self.record.written.set(self.record.len.get());
    }

    /// Returns a [`Frame`] starting at `fp`, or `None` if `fp < base` or `fp + WINDOW` exceeds the segment.
    /// Borrows the stack to prevent capture, parking, or switching while barrierless writes are active.
    #[inline]
    pub fn frame<'s, 'gc: 's>(&'s self, mc: &Mutation<'gc>, fp: usize) -> Option<Frame<'s, 'gc>> {
        let slots = self.live(mc, fp, WINDOW)?.first_chunk()?;
        #[cfg(debug_assertions)]
        let place = Place { record: &self.record, segment: self.record.segment.get(), fp };
        Some(Frame {
            slots,
            #[cfg(debug_assertions)]
            place,
            _brand: PhantomData,
        })
    }

    /// Returns a [`Running`] view for the interpreter loop.
    /// It checks the arena and unparks the stack once, so [`Running::frame`] skips both.
    /// Panics if the stack belongs to another arena.
    #[inline]
    pub fn running<'s, 'gc: 's>(&'s self, mc: &Mutation<'gc>) -> Running<'s, 'gc> {
        self.check(mc);
        let record = &*self.record;
        if record.parked.replace(false) {
            record.set_ordinary(mc.heap, record.base.get() as usize, true);
        }
        Running { record, words: mc.heap.words(), _brand: PhantomData }
    }

    /// Unparks the stack and returns `at..at + count` for barrierless writes, or `None` if below `base` or out of bounds.
    #[inline]
    fn live<'gc>(&self, mc: &Mutation<'gc>, at: usize, count: usize) -> Option<&'gc [Cell<u64>]> {
        self.check(mc);
        let record = &*self.record;
        if at < record.base.get() as usize {
            return None;
        }
        let end = at.checked_add(count)?;
        let slots = mc.heap.segment_slots(record.segment.get()).get(at..end)?;
        if record.written.get() < end as u32 {
            record.written.set(end as u32);
        }
        if record.parked.replace(false) {
            record.set_ordinary(mc.heap, record.base.get() as usize, true);
        }
        Some(slots)
    }

    pub fn get<'gc>(&self, mc: &Mutation<'gc>, index: usize) -> Option<Value<'gc>> {
        self.check(mc);
        mc.heap.segment_slots(self.record.segment.get()).get(index).map(|slot| Value::from_bits(slot.get()))
    }

    /// Writes `value` to slot `index` (`>= base`). Returns `false` if out of range.
    pub fn set<'gc>(&self, mc: &Mutation<'gc>, index: usize, value: Value<'gc>) -> bool {
        let Some(slot) = self.live(mc, index, 1) else { return false };
        slot[0].set(value.word);
        true
    }

    /// Copies `src` (which may overlap) into slots starting at `at` (`>= base`). Returns `false` if out of range.
    pub fn write<'gc>(&self, mc: &Mutation<'gc>, at: usize, src: Slots<'gc>) -> bool {
        let Some(dst) = self.live(mc, at, src.len()) else { return false };
        let dst_at = self.record.segment.get() as usize + 2 + at;
        if dst_at > src.at {
            dst.iter().zip(src.words).rev().for_each(|(target, source)| target.set(source.get()));
        } else {
            dst.iter().zip(src.words).for_each(|(target, source)| target.set(source.get()));
        }
        true
    }

    /// Captures `base..at` for a continuation, promoting those slots to ordinary GC memory and advancing `base` to `at`.
    /// Returns `None` if `at` is below `base` or past the segment end.
    pub fn capture<'gc>(&mut self, mc: &Mutation<'gc>, at: usize) -> Option<Range<usize>> {
        self.capture_running(mc, at)
    }

    /// Shared-borrow variant of [`Stack::capture`] for interpreter loops holding active [`Frame`]s.
    ///
    /// Callers must not write to previously held frames below `at` (which now belong to a continuation
    /// and require write barriers); frames at or above `at` remain writable.
    pub fn capture_running<'gc>(&self, mc: &Mutation<'gc>, at: usize) -> Option<Range<usize>> {
        self.check(mc);
        let record = &*self.record;
        let (base, segment) = (record.base.get() as usize, record.segment.get());
        let captured = mc.heap.segment_slots(segment).get(base..at)?;
        mc.heap.barrier_range(segment as usize + 2 + base, captured, segment, Refs::Values);
        record.base.set(at as u32);
        record.top.set(record.top.get().max(at as u32));
        if !record.parked.get() {
            record.set_ordinary(mc.heap, at, true);
        }
        Some(base..at)
    }

    /// Reclaims captured frames `at..base` in place by lowering `base` to `at` (for uniquely held continuations).
    /// Returns `false` if `at > base`.
    pub fn reclaim(&mut self, mc: &Mutation<'_>, at: usize) -> bool {
        self.reclaim_running(mc, at)
    }

    /// Shared-borrow variant of [`Stack::reclaim`] for interpreter loops holding active [`Frame`]s.
    /// Callers must ensure the reclaimed continuation is uniquely held.
    pub fn reclaim_running(&self, mc: &Mutation<'_>, at: usize) -> bool {
        self.check(mc);
        let record = &*self.record;
        let old_base = record.base.get();
        if at > old_base as usize {
            return false;
        }
        record.written.set(record.written.get().max(old_base));
        record.base.set(at as u32);
        record.parked.set(false);
        record.set_ordinary(mc.heap, at, true);
        true
    }

    /// Switches to `segment` starting at `base` (like [`Stack::switch`], preserving captured slots below `base`).
    /// Use when resuming a uniquely held continuation on a previous segment. Returns `false` if `base > segment.len()`.
    pub fn resume<'gc>(&mut self, mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, base: usize) -> bool {
        self.check(mc);
        let len = segment.len(mc);
        if base > len {
            return false;
        }
        self.move_to(mc, segment, base, len);
        true
    }

    /// Shared-borrow variant of [`Stack::resume`] for coroutine switching, returning `(frame_at_fp, segment_len)`.
    ///
    /// Callers must not write through [`Frame`]s held before this call (they belong to the retired
    /// segment and require write barriers; debug builds panic on stale writes).
    /// Returns `None` without modifying state if `base > fp` or the frame exceeds the segment.
    pub fn resume_frame<'s, 'gc: 's>(&'s self, mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, base: usize, fp: usize) -> Option<(Frame<'s, 'gc>, usize)> {
        self.check(mc);
        let slots = mc.heap.segment_slots(segment.index);
        let end = fp.checked_add(WINDOW)?;
        if base > fp {
            return None;
        }
        let frame = slots.get(fp..end)?.first_chunk()?;
        self.move_to(mc, segment, base, slots.len());
        let record = &*self.record;
        // Record barrierless write range up to `end`, matching `Stack::frame`.
        record.written.set(record.written.get().max(end as u32));
        #[cfg(debug_assertions)]
        let place = Place { record, segment: segment.index, fp };
        let frame = Frame {
            slots: frame,
            #[cfg(debug_assertions)]
            place,
            _brand: PhantomData,
        };
        Some((frame, slots.len()))
    }

    /// Moves the stack to `segment` (`base = 0`, `top = segment.len()`), retiring the old segment's live frames.
    /// Panics if another stack uses `segment`.
    pub fn switch<'gc>(&mut self, mc: &Mutation<'gc>, segment: Gc<'gc, Segment>) {
        self.switch_running(mc, segment);
    }

    /// Shared-borrow variant of [`Stack::switch`]. Callers must not write through frames held before the call (see [`Stack::resume_frame`]).
    fn switch_running<'gc>(&self, mc: &Mutation<'gc>, segment: Gc<'gc, Segment>) {
        self.check(mc);
        self.move_to(mc, segment, 0, segment.len(mc));
    }

    /// Common segment-transition path for [`Stack::switch`], [`Stack::resume`], and [`Stack::resume_frame`].
    /// Retires the old segment's live frames and attaches `segment` with `base` and `top = len`.
    /// Panics if another stack uses `segment`.
    #[inline(always)]
    fn move_to<'gc>(&self, mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, base: usize, len: usize) {
        debug_assert_eq!(len, segment.len(mc), "`len` is the segment's length");
        let record = &*self.record;
        let old = Gc::<Segment>::new(record.segment.get());
        let mine = old == segment;
        ensure_free(mc, segment, mine);
        if mine {
            record.retire(mc.heap);
        } else {
            record.linger(mc.heap);
        }
        attach(mc, segment, record, base);
        record.set_segment(segment.index, len);
        record.base.set(base as u32);
        record.top.set(len.try_into().unwrap_or(u32::MAX));
        record.parked.set(false);
    }

    /// Parks an idle stack (e.g., for a suspended task), promoting live frames to ordinary GC memory
    /// so GC stops scanning them as roots until the next write.
    pub fn park(&mut self, mc: &Mutation<'_>) {
        self.check(mc);
        self.record.retire(mc.heap);
        self.record.parked.set(true);
    }
}

/// A [`Stack`] that the interpreter loop runs on.
///
/// It borrows the stack, so the stack can't be parked while the view lives.
/// It reads the stack's record on each use, so it follows segment changes and base moves.
#[derive(Clone, Copy)]
pub struct Running<'s, 'gc> {
    record: &'s StackRecord,
    words: &'gc RegionWords,
    _brand: Brand<'gc>,
}

impl<'s, 'gc: 's> Running<'s, 'gc> {
    /// Returns the [`Frame`] at `fp`, like [`Stack::frame`].
    #[inline(always)]
    pub fn frame(self, fp: usize) -> Option<Frame<'s, 'gc>> {
        let record = self.record;
        let end = fp.checked_add(WINDOW)?;
        if fp < record.base.get() as usize || end > record.len.get() as usize {
            return None;
        }
        let at = record.start.get() as usize + fp;
        let slots = self.words.get(at..at + WINDOW)?.first_chunk()?;
        if record.written.get() < end as u32 {
            record.written.set(end as u32);
        }
        #[cfg(debug_assertions)]
        let place = Place { record, segment: record.segment.get(), fp };
        Some(Frame {
            slots,
            #[cfg(debug_assertions)]
            place,
            _brand: PhantomData,
        })
    }
}

impl fmt::Debug for Stack {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let record = &self.record;
        formatter.debug_struct("Stack")
            .field("base", &record.base.get())
            .field("top", &record.top.get())
            .field("parked", &record.parked.get())
            .finish()
    }
}

/// Register window of [`WINDOW`] barrierless slots starting at a frame pointer.
///
/// Borrows the stack so it cannot outlive `capture`, `park`, or `switch` (which promote slots to
/// ordinary GC memory requiring write barriers):
///
/// ```
/// # use ragwort_common_types::gc::*;
/// let mut arena = Arena::new(1 << 20, 1);
/// arena.mutate(|mc| {
///     let mut stack = mc.stack(Segment::new(mc, 512).unwrap()).unwrap();
///     let frame = stack.frame(mc, 0).unwrap();
///     frame.set(0, Value::NULL);
///     stack.capture(mc, 8);
/// });
/// ```
///
/// ```compile_fail
/// # use ragwort_common_types::gc::*;
/// let mut arena = Arena::new(1 << 20, 1);
/// arena.mutate(|mc| {
///     let mut stack = mc.stack(Segment::new(mc, 512).unwrap()).unwrap();
///     let frame = stack.frame(mc, 0).unwrap();
///     stack.capture(mc, 8);
///     frame.set(0, Value::NULL);
/// });
/// ```
///
/// Debug builds also verify on [`Frame::set`] that the frame is still live on the stack
/// (catching writes through stale frames held across [`Stack::capture_running`]).
#[derive(Clone, Copy)]
pub struct Frame<'s, 'gc> {
    slots: &'s [Cell<u64>; WINDOW],
    #[cfg(debug_assertions)]
    place: Place<'s>,
    _brand: Brand<'gc>,
}

/// Debug-only snapshot of a [`Frame`]'s stack location.
#[cfg(debug_assertions)]
#[derive(Clone, Copy)]
struct Place<'s> {
    record: &'s StackRecord,
    segment: u32,
    fp: usize,
}

impl<'gc> Frame<'_, 'gc> {
    #[inline]
    pub fn get(self, register: u8) -> Value<'gc> {
        Value::from_bits(self.slots[usize::from(register) % WINDOW].get())
    }

    /// Writes `value` to `register` without a write barrier.
    /// Debug builds panic if the stack moved to another segment or `base` advanced past the slot.
    #[inline]
    pub fn set(self, register: u8, value: Value<'gc>) {
        #[cfg(debug_assertions)]
        self.check_on_stack(register);
        self.slots[usize::from(register) % WINDOW].set(value.word);
    }

    #[cfg(debug_assertions)]
    fn check_on_stack(self, register: u8) {
        let Place { record, segment, fp } = self.place;
        let slot = fp + usize::from(register) % WINDOW;
        assert!(record.segment.get() == segment, "a frame wrote slot {slot} of a segment that its stack has left");
        assert!(slot >= record.base.get() as usize, "a frame wrote slot {slot}, below its stack's base {}: a continuation owns that slot", record.base.get());
    }
}
