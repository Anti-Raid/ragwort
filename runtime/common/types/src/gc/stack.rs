use std::cell::Cell;
use std::fmt;
use std::ops::Range;
use std::rc::Rc;

use super::raw::Raw;
use super::slot::Refs;
use super::{Desc, Gc, Heap, Items, Mutation, Object, OutOfMemory, RegionWords, Value, Work};

/// Flag in a segment's field word set while attached to a stack.
/// Low 32 bits store the end of ordinary GC-traced slots (`0` while active, `top` when retired).
const ATTACHED: u64 = 1 << 32;

/// Flag in a segment's field word set while the segment is lingering: a stack has left it, and the work of
/// [`StackRecord::retire`] is still owed.
///
/// Retiring a segment costs a write barrier over its live slots and the clearing of its dead ones. Two coroutines that switch to
/// each other paid that at every switch. A stack now leaves its segment as it is, and notes in the field word what it knew of
/// it: the [`LIVE`] and [`DEAD`] bits count the live slots and the dead slots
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
    /// Allocates a `len`-slot segment initialized to void.
    pub fn new<'gc>(mc: &Mutation<'gc>, len: usize) -> Result<Gc<'gc, Segment>, OutOfMemory> {
        mc.heap.alloc_segment(&Segment::DESC, &[0], len, Value::VOID.word).map(Gc::new)
    }
}

/// Budget overhead charged per [`Stack`] beyond its segment.
pub(crate) const STACK_COST: usize = 64;

/// Collector record for a [`Stack`]. Shared between the arena and the `Stack`; when the `Stack` is
/// dropped, GC traces this record once more, detaches the segment, and removes it.
pub(crate) struct StackRecord {
    /// Current segment index (updated on evacuation).
    segment: Cell<u32>,
    top: Cell<u32>,
    /// Whether the stack was dropped and its segment is already retired.
    parked: Cell<bool>,
    /// High-water mark of slots written without a write barrier.
    written: Cell<u32>,
    /// The segment's slot count. [`StackRecord::set_segment`] keeps it current.
    len: Cell<u32>,
}

impl StackRecord {
    /// Returns `0..top`, clamped to `len`.
    fn live(&self, len: usize) -> Range<usize> {
        0..(self.top.get() as usize).min(len)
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

    /// Marks the segment, traces `0..top` as roots, and resets dead barrierless slots above `top` to void.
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

    /// Sets the current segment, which has `len` slots.
    fn set_segment(&self, segment: u32, len: usize) {
        self.segment.set(segment);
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
        if kept + dead == 0 || kept > COUNTED || dead > COUNTED {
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
        word.set(LINGERING | LISTED | kept << LIVE | dead << DEAD);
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
        let end = ((noted >> LIVE & COUNTED) as usize).min(slots.len());
        let written = (end + (noted >> DEAD & COUNTED) as usize).min(slots.len());
        self.barrier_range(segment as usize + 2, &slots[..end], segment, Refs::Values);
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

/// Attaches `segment` to `record` (requires [`ensure_free`] first).
/// Initializes `record.written` from the segment's previous ordinary-slot end.
fn attach<'gc>(mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, record: &StackRecord) {
    let word = segment.word(mc, 0);
    if word & LINGERING != 0 {
        // The live slots are a stack's again, and the collector has not run since they were left. So nothing is owed.
        let written = (word >> LIVE & COUNTED) + (word >> DEAD & COUNTED);
        record.written.set(written as u32);
    } else {
        record.written.set(word as u32);
    }
    segment.set_word(mc, 0, ATTACHED | word & LISTED);
}

/// A stack that moves between [`Segment`] objects.
///
/// The slots in `0..top` are written without write barriers; each GC traces `0..top` as roots and resets dead slots above
/// `top` to void.
///
/// Unbranded so it can live outside the arena (e.g., in a task). Panics if used with another
/// arena's [`Mutation`]; dropped stacks are detached on the next GC.
pub struct Stack {
    arena: u64,
    record: Rc<StackRecord>,
}

impl<'gc> Mutation<'gc> {
    /// Creates a [`Stack`] on `segment` (`top = segment.len()`). Panics if another stack uses `segment`.
    pub fn stack(&self, segment: Gc<'gc, Segment>) -> Result<Stack, OutOfMemory> {
        let meta = self.heap.m;
        meta.budget.count_allocation()?;
        meta.budget.charge(STACK_COST)?;
        let record = Rc::new(StackRecord {
            segment: Cell::new(segment.index),
            top: Cell::new(segment.len(self).try_into().unwrap_or(u32::MAX)),
            parked: Cell::new(false),
            written: Cell::new(0),
            len: Cell::new(0),
        });
        record.set_segment(segment.index, segment.len(self));
        ensure_free(self, segment, false);
        attach(self, segment, &record);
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

    /// End of live frames; slots from `top` upward are reset to void on the next GC.
    pub fn top(&self) -> usize {
        self.record.top.get() as usize
    }

    /// Sets the live-frame end to `top`, so the next GC resets dead slots above it to void.
    pub(crate) fn set_top(&self, top: usize) {
        self.record.top.set(top.try_into().unwrap_or(u32::MAX));
    }

    /// Sets the live-frame end to `top` after writes that the stack did not see, such as compiled code's writes through the
    /// segment's address. The next collection resets every slot above `top` to void, so a slot that the stack later covers
    /// again holds no dead object.
    pub fn set_top_after_unseen_writes(&self, top: usize) {
        self.set_top(top);
        self.record.written.set(self.record.len.get());
    }

    /// Moves the stack to `segment` (`top = segment.len()`), retiring the old segment's live frames.
    /// Panics if another stack uses `segment`.
    pub fn switch<'gc>(&mut self, mc: &Mutation<'gc>, segment: Gc<'gc, Segment>) {
        self.check(mc);
        let record = &*self.record;
        let mine = record.segment.get() == segment.index;
        ensure_free(mc, segment, mine);
        if mine {
            record.retire(mc.heap);
        } else {
            record.linger(mc.heap);
        }
        attach(mc, segment, record);
        let len = segment.len(mc);
        record.set_segment(segment.index, len);
        record.top.set(len.try_into().unwrap_or(u32::MAX));
    }
}

/// Reads and writes of single slots, for tests. Compiled code writes the slots through the segment's address.
#[cfg(test)]
impl Stack {
    pub(crate) fn get<'gc>(&self, mc: &Mutation<'gc>, index: usize) -> Option<Value<'gc>> {
        self.check(mc);
        mc.heap.segment_slots(self.record.segment.get()).get(index).map(|slot| Value::from_bits(slot.get()))
    }

    /// Writes `value` to slot `index` without a write barrier. Returns `false` if out of range.
    pub(crate) fn set<'gc>(&self, mc: &Mutation<'gc>, index: usize, value: Value<'gc>) -> bool {
        self.check(mc);
        let record = &*self.record;
        let Some(slot) = mc.heap.segment_slots(record.segment.get()).get(index) else { return false };
        record.written.set(record.written.get().max(index as u32 + 1));
        slot.set(value.word);
        true
    }
}

impl fmt::Debug for Stack {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let record = &self.record;
        formatter.debug_struct("Stack")
            .field("top", &record.top.get())
            .field("parked", &record.parked.get())
            .finish()
    }
}
