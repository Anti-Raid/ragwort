use super::*;

#[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
enum Kind<'gc> {
    Num(Gc<'gc, Num>),
    Pair(Gc<'gc, Pair>),
}

/// An object that holds a number, so that a test can check whether the object is still alive.
#[derive(Object)]
struct Num { n: i64 }

#[derive(Object)]
struct Pair { car: slot::Value, cdr: slot::Value }

fn arena() -> Arena {
    Arena::new(4 << 20, 1)
}

fn num<'gc>(mc: &Mutation<'gc>, n: i64) -> Value<'gc> {
    Value::object(mc, Num::new(mc, n).unwrap())
}

fn read<'gc>(mc: &Mutation<'gc>, v: Value<'gc>) -> Option<i64> {
    Some(v.downcast::<Num>(mc)?.n(mc))
}

/// Returns the number of objects in the heap: every object allocated and not freed by a sweep.
fn objects(arena: &mut Arena) -> usize {
    let heap = arena.heap();
    (0..heap.m.used.get()).flat_map(|page| heap.bitmap(page, Bits::Starts)).map(|w| w.get().count_ones() as usize).sum()
}

fn dirty_cards(arena: &mut Arena) -> u32 {
    let heap = arena.heap();
    (0..heap.m.used.get()).filter_map(|page| heap.cards(page)).map(|cards| cards.get().count_ones()).sum()
}

fn is_marked(arena: &mut Arena, index: u32) -> bool {
    arena.heap().has_bit(index as usize, Bits::Marks)
}

fn new_stack(arena: &mut Arena, len: usize) -> Stack {
    arena.mutate(|mc| {
        let segment = Segment::new(mc, len).unwrap();
        mc.set_root(0, Value::object(mc, segment));
        mc.stack(segment).unwrap()
    })
}

/// Fills registers `0..n` of the frame at `fp` with new numbers `first..`.
fn fill(arena: &mut Arena, stack: &Stack, fp: usize, n: u8, first: i64) {
    arena.mutate(|mc| {
        let frame = stack.frame(mc, fp).unwrap();
        for r in 0..n {
            frame.set(r, num(mc, first + r as i64));
        }
    });
}

fn frame_values(arena: &mut Arena, stack: &Stack, fp: usize, n: u8) -> Vec<Option<i64>> {
    arena.mutate(|mc| (0..n).map(|r| read(mc, stack.frame(mc, fp).unwrap().get(r))).collect())
}

fn expected(n: u8, first: i64) -> Vec<Option<i64>> {
    (0..n as i64).map(|i| Some(first + i)).collect()
}

/// Returns the values in `range` of the segment that root 0 holds.
fn rooted_segment(arena: &mut Arena, range: Range<usize>) -> Vec<Option<i64>> {
    arena.mutate(|mc| {
        let slots = mc.root(0).downcast::<Segment>(mc).unwrap().slots(mc);
        range.map(|i| read(mc, slots.get(i))).collect()
    })
}

fn segment_index(arena: &mut Arena, stack: &Stack) -> u32 {
    arena.mutate(|mc| stack.segment(mc).index)
}

/// Overwrites freed memory, so that a value that was wrongly freed reads back as something else.
fn churn(arena: &mut Arena) {
    arena.mutate(|mc| {
        for _ in 0..100_000 {
            num(mc, -1);
        }
    });
}

/// A segment made to hold a copy of frames keeps their values alive, although no stack ever uses it.
#[test]
fn a_segment_holding_frames_keeps_their_values_alive() {
    let mut arena = arena();
    arena.mutate(|mc| {
        let frames = Segment::new(mc, 8).unwrap().slots(mc);
        for i in 0..8 {
            frames.set(mc, i, num(mc, i as i64));
        }
        let held = Segment::holding(mc, frames).unwrap();
        assert_eq!(held.len(mc), 8);
        mc.set_root(0, Value::object(mc, held));
    });
    arena.collect();
    churn(&mut arena);
    arena.collect();
    assert_eq!(rooted_segment(&mut arena, 0..8), expected(8, 0));
}

#[test]
fn frame_writes_skip_the_barrier_and_minor_collections_see_them() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 512);
    arena.collect();
    let segment = segment_index(&mut arena, &stack);
    assert!(is_marked(&mut arena, segment));
    fill(&mut arena, &stack, 0, 16, 100);
    assert_eq!(dirty_cards(&mut arena), 0, "frame writes dirtied cards");
    arena.collect_minor();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 16), expected(16, 100));
    arena.collect();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 16), expected(16, 100));
}

#[test]
fn frame_writes_while_marking_are_traced_before_the_cycle_ends() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 512);
    let segment = segment_index(&mut arena, &stack);
    arena.mutate(|mc| {
        let pair = Pair::new(mc, num(mc, 7), Value::object(mc, stack.segment(mc))).unwrap();
        mc.set_root(0, Value::object(mc, pair));
    });
    arena.collect();
    // Root 0 is marked before the stack's segment, and the gray list is a stack. So the first slice traces the segment and leaves the pair untraced.
    arena.collect_slice(1);
    assert_eq!(arena.phase(), Phase::Marking);
    let pair = arena.mutate(|mc| mc.root(0).downcast::<Pair>(mc).unwrap().index);
    assert!(arena.heap().has_bit(segment as usize, Bits::Marks));
    assert!(arena.meta.work.borrow().gray.contains(&pair), "the pair was traced first");
    arena.mutate(|mc| {
        let pair = mc.root(0).downcast::<Pair>(mc).unwrap();
        stack.frame(mc, 0).unwrap().set(0, pair.car(mc));
        pair.set_car(mc, Value::VOID);
    });
    arena.collect_slice(usize::MAX);
    assert_eq!(arena.phase(), Phase::Idle);
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 1), [Some(7)]);
}

#[test]
fn slots_above_top_are_voided_by_collections() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 512);
    arena.collect();
    fill(&mut arena, &stack, 0, 20, 0);
    stack.set_top(10);
    let before = objects(&mut arena);
    arena.collect_minor();
    assert_eq!(objects(&mut arena), before - 10);
    let values = frame_values(&mut arena, &stack, 0, 20);
    assert_eq!(values[..10], expected(10, 0)[..]);
    assert!(values[10..].iter().all(Option::is_none));
    arena.mutate(|mc| assert!(stack.get(mc, 15) == Some(Value::VOID)));
}

#[test]
fn captured_frames_become_ordinary_memory() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 512);
    arena.collect();
    fill(&mut arena, &stack, 0, 8, 50);
    let captured = arena.mutate(|mc| stack.capture(mc, 8));
    assert_eq!(captured, Some(0..8));
    assert_eq!(stack.base(), 8);
    arena.collect_minor();
    churn(&mut arena);
    assert_eq!(rooted_segment(&mut arena, 0..8), expected(8, 50));
    arena.mutate(|mc| {
        assert!(stack.frame(mc, 7).is_none() && stack.frame(mc, 8).is_some());
        assert!(!stack.set(mc, 7, Value::TRUE) && stack.set(mc, 8, Value::TRUE));
        let slots = stack.segment(mc).slots(mc);
        assert!(!stack.write(mc, 7, slots.slice(0..2).unwrap()));
        assert!(stack.capture(mc, 7).is_none() && stack.capture(mc, 513).is_none());
    });
    // A continuation copies its frames back above `base`.
    arena.mutate(|mc| {
        let slots = stack.segment(mc).slots(mc);
        assert!(stack.write(mc, 8, slots.slice(0..8).unwrap()));
    });
    arena.collect_minor();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 8, 8), expected(8, 50));
}

#[test]
fn captured_frames_are_taken_back_in_place() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 512);
    fill(&mut arena, &stack, 0, 8, 50);
    arena.mutate(|mc| {
        stack.capture(mc, 8);
        let pair = Pair::new(mc, num(mc, 7), Value::object(mc, stack.segment(mc))).unwrap();
        mc.set_root(0, Value::object(mc, pair));
    });
    arena.collect();
    arena.mutate(|mc| {
        assert!(!stack.reclaim(mc, 9));
        assert!(stack.reclaim(mc, 0));
    });
    assert_eq!(stack.base(), 0);
    assert_eq!(frame_values(&mut arena, &stack, 0, 8), expected(8, 50));

    // The frames are written in place again during a cycle, without the barrier. They are traced as
    // part of the live range before the cycle ends.
    arena.collect_slice(1);
    assert_eq!(arena.phase(), Phase::Marking);
    fill(&mut arena, &stack, 0, 8, 60);
    arena.collect_slice(usize::MAX);
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 8), expected(8, 60));
}

#[test]
fn stacks_resume_segments_they_left() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 512);
    fill(&mut arena, &stack, 0, 8, 10);
    fill(&mut arena, &stack, 8, 8, 30);
    arena.mutate(|mc| stack.capture(mc, 8));
    stack.set_top(16);
    let first = arena.mutate(|mc| {
        let first = stack.segment(mc);
        stack.switch(mc, Segment::new(mc, 300).unwrap());
        first.index
    });
    arena.collect();
    churn(&mut arena);
    arena.mutate(|mc| {
        let first = mc.root(0).downcast::<Segment>(mc).unwrap();
        assert!(!stack.resume(mc, first, 513));
        assert!(stack.resume(mc, first, 8));
    });
    assert_eq!((stack.base(), segment_index(&mut arena, &stack)), (8, first));
    assert_eq!(frame_values(&mut arena, &stack, 8, 8), expected(8, 30));
    fill(&mut arena, &stack, 8, 8, 70);
    arena.collect();
    churn(&mut arena);
    assert_eq!(rooted_segment(&mut arena, 0..8), expected(8, 10));
    assert_eq!(frame_values(&mut arena, &stack, 8, 8), expected(8, 70));
}

#[test]
fn stacks_resume_a_frame_on_a_segment_they_left() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 512);
    fill(&mut arena, &stack, 0, 8, 10);
    fill(&mut arena, &stack, 8, 8, 30);
    arena.mutate(|mc| stack.capture(mc, 8));
    stack.set_top(16);
    let first = arena.mutate(|mc| {
        let first = stack.segment(mc);
        stack.switch(mc, Segment::new(mc, 300).unwrap());
        first.index
    });
    arena.collect();
    churn(&mut arena);
    arena.mutate(|mc| {
        let first = mc.root(0).downcast::<Segment>(mc).unwrap();
        // A base above the frame, or a frame past the end of the segment, is refused, and the stack stays where it is.
        assert!(stack.resume_frame(mc, first, 9, 8).is_none());
        assert!(stack.resume_frame(mc, first, 8, 512 - WINDOW + 1).is_none());
        assert_eq!(stack.segment(mc).len(mc), 300);
        let (_, len) = stack.resume_frame(mc, first, 8, 8).unwrap();
        assert_eq!(len, 512);
    });
    assert_eq!((stack.base(), stack.top(), segment_index(&mut arena, &stack)), (8, 512, first));
    assert_eq!(frame_values(&mut arena, &stack, 8, 8), expected(8, 30));
    fill(&mut arena, &stack, 8, 8, 70);
    arena.collect();
    churn(&mut arena);
    assert_eq!(rooted_segment(&mut arena, 0..8), expected(8, 10));
    assert_eq!(frame_values(&mut arena, &stack, 8, 8), expected(8, 70));
}

/// A stack that leaves a segment and comes back before the collector runs finds it as it left it. Nothing was done to the segment.
#[test]
fn a_stack_takes_a_lingering_segment_back_as_it_left_it() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 512);
    arena.collect();
    fill(&mut arena, &stack, 0, 8, 10);
    arena.mutate(|mc| assert!(stack.set(mc, 100, num(mc, 99))));
    stack.set_top(8);
    let dirty = dirty_cards(&mut arena);
    arena.mutate(|mc| stack.switch(mc, Segment::new(mc, 300).unwrap()));
    // The barrier over the live slots is owed until the collector runs, and the dead slot keeps its value.
    assert_eq!(dirty_cards(&mut arena), dirty);
    assert_eq!(rooted_segment(&mut arena, 100..101), [Some(99)]);
    arena.mutate(|mc| assert!(stack.resume(mc, mc.root(0).downcast::<Segment>(mc).unwrap(), 0)));
    assert_eq!(dirty_cards(&mut arena), dirty);
    assert_eq!(frame_values(&mut arena, &stack, 0, 8), expected(8, 10));
    arena.collect();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 8), expected(8, 10));
    // The stack leaves again, and comes back above some of the slots that were live. Those are ordinary memory now, so the
    // segment is retired on the way.
    stack.set_top(8);
    arena.mutate(|mc| {
        stack.switch(mc, Segment::new(mc, 300).unwrap());
        assert!(stack.resume(mc, mc.root(0).downcast::<Segment>(mc).unwrap(), 4));
    });
    assert!(dirty_cards(&mut arena) > 0, "the slots below the new base didn't take the barrier");
    arena.collect_minor();
    churn(&mut arena);
    assert_eq!(rooted_segment(&mut arena, 0..8), expected(8, 10));
}

/// Only so many segments linger at a time. A stack that leaves more retires them at once, and every one keeps its values.
#[test]
fn segments_past_the_lingering_limit_are_retired_at_once() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 64);
    arena.collect();
    arena.mutate(|mc| {
        let mut list = Value::NULL;
        for n in 0..400 {
            stack.frame(mc, 0).unwrap().set(0, num(mc, n));
            stack.set_top(1);
            list = Value::object(mc, Pair::new(mc, Value::object(mc, stack.segment(mc)), list).unwrap());
            stack.switch(mc, Segment::new(mc, 64).unwrap());
        }
        mc.set_root(0, list);
    });
    arena.collect();
    churn(&mut arena);
    arena.mutate(|mc| {
        let mut list = mc.root(0);
        for n in (0..400).rev() {
            let pair = list.downcast::<Pair>(mc).unwrap();
            let segment = pair.car(mc).downcast::<Segment>(mc).unwrap();
            assert_eq!(read(mc, segment.slots(mc).get(0)), Some(n));
            list = pair.cdr(mc);
        }
    });
}

#[test]
fn switching_segments_retires_the_old_one() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 512);
    arena.collect();
    fill(&mut arena, &stack, 0, 8, 10);
    arena.mutate(|mc| assert!(stack.set(mc, 100, num(mc, 99))));
    stack.set_top(8);
    arena.mutate(|mc| stack.switch(mc, Segment::new(mc, 300).unwrap()));
    assert_eq!((stack.base(), stack.top()), (0, 300));
    // The old segment lingers: the collector retires it when it runs.
    arena.collect_minor();
    churn(&mut arena);
    assert_eq!(rooted_segment(&mut arena, 0..8), expected(8, 10));
    assert_eq!(rooted_segment(&mut arena, 100..101), [None]);
    fill(&mut arena, &stack, 0, 4, 20);
    arena.collect();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 4), expected(4, 20));
}

#[test]
fn parked_stacks_keep_their_frames() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 512);
    arena.collect();
    fill(&mut arena, &stack, 0, 8, 30);
    stack.set_top(8);
    arena.mutate(|mc| stack.park(mc));
    arena.collect_minor();
    arena.collect();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 8), expected(8, 30));
    // Getting a frame unparks the stack, so new writes are traced again.
    fill(&mut arena, &stack, 0, 8, 40);
    arena.collect_minor();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 8), expected(8, 40));
}

#[test]
fn dropped_stacks_are_traced_once_more() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 512);
    arena.collect();
    fill(&mut arena, &stack, 0, 8, 60);
    stack.set_top(8);
    drop(stack);
    arena.collect_minor();
    churn(&mut arena);
    assert_eq!(rooted_segment(&mut arena, 0..8), expected(8, 60));
    assert!(arena.meta.stacks.borrow().is_empty());
    arena.collect();
    churn(&mut arena);
    assert_eq!(rooted_segment(&mut arena, 0..8), expected(8, 60));
}

#[test]
fn moved_segments_keep_working() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 300);
    fill(&mut arena, &stack, 0, 16, 70);
    arena.collect();
    let before = segment_index(&mut arena, &stack);
    arena.set_evacuate_all(true);
    arena.collect();
    arena.set_evacuate_all(false);
    assert_ne!(segment_index(&mut arena, &stack), before, "the segment didn't move");
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 16), expected(16, 70));
    fill(&mut arena, &stack, 0, 16, 80);
    arena.collect_minor();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 16), expected(16, 80));
}

/// A frame slot that is written while marking, with a reference to an object being evacuated, is updated when the object moves.
#[test]
fn frame_writes_while_marking_are_fixed_by_evacuation() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 512);
    arena.mutate(|mc| {
        let pair = Pair::new(mc, num(mc, 5), Value::object(mc, stack.segment(mc))).unwrap();
        mc.set_root(0, Value::object(mc, pair));
    });
    arena.collect();
    arena.set_evacuate_all(true);
    arena.collect_slice(1);
    arena.mutate(|mc| {
        let pair = mc.root(0).downcast::<Pair>(mc).unwrap();
        stack.frame(mc, 0).unwrap().set(3, pair.car(mc));
    });
    arena.collect_slice(usize::MAX);
    arena.set_evacuate_all(false);
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 4)[3], Some(5));
    arena.mutate(|mc| {
        let pair = mc.root(0).downcast::<Pair>(mc).unwrap();
        assert!(stack.frame(mc, 0).unwrap().get(3) == pair.car(mc));
    });
}

#[test]
fn frames_check_their_bounds() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 300);
    arena.mutate(|mc| {
        assert!(stack.frame(mc, 0).is_some() && stack.frame(mc, 300 - WINDOW).is_some());
        assert!(stack.frame(mc, 301 - WINDOW).is_none() && stack.frame(mc, usize::MAX).is_none());
        assert!(stack.get(mc, 299).is_some() && stack.get(mc, 300).is_none());
        assert!(!stack.set(mc, 300, Value::TRUE));
        let two = stack.segment(mc).slots(mc).slice(0..2).unwrap();
        assert!(!stack.write(mc, 299, two) && !stack.write(mc, usize::MAX, two));
    });
}

/// A copy between overlapping slots of the stack's own segment behaves as `copy_within`
/// does, in either direction.
#[test]
fn writes_from_overlapping_slots_move_them() {
    for shift in [-3isize, -1, 1, 3] {
        let mut arena = arena();
        let stack = new_stack(&mut arena, 512);
        fill(&mut arena, &stack, 0, 20, 100);
        let mut want = expected(20, 100);
        want.resize(30, Some(-1));
        let (from, to) = (5, (5 + shift) as usize);
        want.copy_within(from..from + 10, to);
        arena.mutate(|mc| {
            for i in 20..30 {
                stack.set(mc, i, num(mc, -1));
            }
            let slots = stack.segment(mc).slots(mc);
            assert!(stack.write(mc, to, slots.slice(from..from + 10).unwrap()));
        });
        arena.collect();
        assert_eq!(frame_values(&mut arena, &stack, 0, 30), want, "shifted by {shift}");
    }
}

#[test]
#[should_panic(expected = "different arena")]
fn stacks_belong_to_one_arena() {
    let mut a = arena();
    let mut b = arena();
    let stack = new_stack(&mut a, 300);
    new_stack(&mut b, 300);
    b.mutate(|mc| {
        stack.frame(mc, 0);
    });
}

#[test]
#[should_panic(expected = "already in use")]
fn a_segment_belongs_to_one_stack() {
    let mut arena = arena();
    let _stack = new_stack(&mut arena, 300);
    arena.mutate(|mc| {
        let _ = mc.stack(mc.root(0).downcast::<Segment>(mc).unwrap());
    });
}

#[test]
#[should_panic(expected = "already in use")]
fn switching_to_a_used_segment_panics() {
    let mut arena = arena();
    let _first = new_stack(&mut arena, 300);
    let mut second = arena.mutate(|mc| mc.stack(Segment::new(mc, 300).unwrap()).unwrap());
    arena.mutate(|mc| second.switch(mc, mc.root(0).downcast::<Segment>(mc).unwrap()));
}

#[test]
fn segments_can_be_reused_once_free() {
    let mut arena = arena();
    let mut first = new_stack(&mut arena, 300);
    assert_eq!(first.top(), 300);
    // Switching to the segment it already uses is fine.
    arena.mutate(|mc| first.switch(mc, first.segment(mc)));
    arena.mutate(|mc| first.switch(mc, Segment::new(mc, 300).unwrap()));
    let second = arena.mutate(|mc| mc.stack(mc.root(0).downcast::<Segment>(mc).unwrap()).unwrap());
    // A dropped stack frees its segment at once. Its last trace does not reset the slots that the
    // segment's next stack wrote.
    fill(&mut arena, &second, 0, 8, 1);
    second.set_top(0);
    drop(second);
    let third = arena.mutate(|mc| mc.stack(mc.root(0).downcast::<Segment>(mc).unwrap()).unwrap());
    fill(&mut arena, &third, 0, 8, 90);
    third.set_top(8);
    arena.collect();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &third, 0, 8), expected(8, 90));
    assert_eq!(arena.meta.stacks.borrow().len(), 2);
}

#[test]
fn lowering_top_while_parked_voids_the_rest() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 512);
    fill(&mut arena, &stack, 0, 20, 0);
    stack.set_top(20);
    arena.mutate(|mc| stack.park(mc));
    stack.set_top(10);
    arena.collect();
    let values = frame_values(&mut arena, &stack, 0, 20);
    assert_eq!(values[..10], expected(10, 0)[..]);
    assert!(values[10..].iter().all(Option::is_none));
}

#[test]
fn dropped_stacks_void_what_is_above_top() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 512);
    fill(&mut arena, &stack, 0, 8, 10);
    arena.mutate(|mc| assert!(stack.set(mc, 20, num(mc, 99))));
    stack.set_top(8);
    drop(stack);
    arena.collect();
    churn(&mut arena);
    assert_eq!(rooted_segment(&mut arena, 0..8), expected(8, 10));
    assert_eq!(rooted_segment(&mut arena, 20..21), [None]);
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// Runs random frame writes, captures, switches and parks, with a collection slice after every
/// step. The slots are checked against a model of the value that each slot should hold.
#[test]
fn random_stack_traffic_under_stress() {
    const LEN: usize = 600;
    for (seed, evacuate) in [(0x9e37_79b9_7f4a_7c15, false), (0x2545_f491_4f6c_dd1d, true)] {
        let mut arena = arena();
        let mut stack = new_stack(&mut arena, LEN);
        arena.set_stress(Some(2048));
        arena.set_evacuate_all(evacuate);
        let mut rng = Rng(seed);
        // The model. `live` holds the live slots of the current segment. `captured` holds the captured range of every segment.
        // Root 0 keeps the segments as a list, newest first.
        let mut live = vec![None; LEN];
        let mut captured: Vec<Vec<Option<i64>>> = vec![Vec::new()];
        let mut next = 0;
        for _ in 0..400 {
            let op = rng.below(20);
            let top = stack.top().min(LEN);
            arena
                .mutate_and_collect(|mc| match op {
                    0 if stack.base() + 1 < top => {
                        let at = stack.base() + 1 + rng.below(top - stack.base() - 1);
                        let range = stack.capture(mc, at).unwrap();
                        captured.last_mut().unwrap().extend_from_slice(&live[range]);
                    }
                    1 => {
                        let segment = Segment::new(mc, LEN).unwrap();
                        stack.switch(mc, segment);
                        let list = Pair::new(mc, Value::object(mc, segment), mc.root(0)).unwrap();
                        mc.set_root(0, Value::object(mc, list));
                        live = vec![None; LEN];
                        captured.push(Vec::new());
                    }
                    2 => stack.park(mc),
                    _ => {
                        let fp = stack.base() + rng.below(LEN - WINDOW - stack.base().min(LEN - WINDOW) + 1);
                        if let Some(frame) = stack.frame(mc, fp) {
                            for _ in 0..rng.below(8) {
                                let r = rng.below(WINDOW) as u8;
                                // Slots from `top` up are dead, and collections reset them to void. So the test does not write them.
                                if fp + r as usize >= top {
                                    continue;
                                }
                                frame.set(r, num(mc, next));
                                live[fp + r as usize] = Some(next);
                                next += 1;
                            }
                        }
                    }
                })
                .unwrap();
            if rng.below(4) == 0 {
                let top = stack.base() + rng.below(LEN - stack.base() + 1);
                stack.set_top(top);
                live[top..].fill(None);
            }
            arena.mutate(|mc| {
                for (i, want) in live.iter().enumerate().skip(stack.base()) {
                    if want.is_some() {
                        assert_eq!(read(mc, stack.get(mc, i).unwrap()), *want, "slot {i}");
                    }
                }
                let mut list = mc.root(0);
                for want in captured.iter().rev() {
                    let (segment, rest) = match list.downcast::<Pair>(mc) {
                        Some(pair) => (pair.car(mc), pair.cdr(mc)),
                        None => (list, Value::NULL),
                    };
                    let slots = segment.downcast::<Segment>(mc).unwrap().slots(mc);
                    for (i, w) in want.iter().enumerate() {
                        if w.is_some() {
                            assert_eq!(read(mc, slots.get(i)), *w, "captured slot {i}");
                        }
                    }
                    list = rest;
                }
            });
        }
    }
}

#[test]
fn stack_allocation_obeys_failure_injection_without_attaching() {
    let mut arena = arena();
    arena.mutate(|mc| mc.set_root(0, Value::object(mc, Segment::new(mc, 512).unwrap())));
    let used = arena.used();
    arena.fail_after(Some(0));
    arena.mutate(|mc| assert!(matches!(mc.stack(mc.root(0).downcast::<Segment>(mc).unwrap()), Err(OutOfMemory))));
    assert_eq!(arena.used(), used);
    assert!(arena.meta.stacks.borrow().is_empty());
    let stack = arena.mutate(|mc| mc.stack(mc.root(0).downcast::<Segment>(mc).unwrap()).unwrap());
    fill(&mut arena, &stack, 0, 1, 7);
    arena.collect();
    assert_eq!(frame_values(&mut arena, &stack, 0, 1), [Some(7)]);
}

/// A slot is written while marking, and is left above `top` before the segment is popped from the gray
/// stack. The incremental `drain` must not trace that slot.
#[test]
fn dead_slots_written_while_marking_are_not_traced_by_drain() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 512);
    let handle = arena.mutate(|mc| {
        mc.set_root(0, Value::VOID);
        let inner = Pair::new(mc, num(mc, 1), Value::NULL).unwrap();
        let outer = Pair::new(mc, Value::object(mc, inner), Value::NULL).unwrap();
        Root::new(mc, outer).unwrap()
    });
    arena.collect();
    // Root handles are marked after stacks. So a 1-byte slice pops `outer` and marks `inner`,
    // without tracing `inner` yet. Both `inner` and the segment are left on `work.gray`.
    arena.collect_slice(1);
    assert_eq!(arena.phase(), Phase::Marking);
    let seg = segment_index(&mut arena, &stack);
    assert!(arena.meta.work.borrow().gray.contains(&seg));
    let target = arena.mutate(|mc| {
        let outer = handle.get(mc).unwrap();
        let inner = outer.car(mc).downcast::<Pair>(mc).unwrap();
        let old = inner.car(mc);
        inner.set_car(mc, Value::VOID);
        stack.frame(mc, 0).unwrap().set(20, old);
        old.downcast::<Num>(mc).unwrap().index
    });
    stack.set_top(0);
    assert!(!is_marked(&mut arena, target));
    arena.collect_slice(usize::MAX);
    assert_eq!(arena.phase(), Phase::Idle);
    assert!(!is_marked(&mut arena, target), "drain traced a dead slot above top");
}

/// The stack leaves a segment, a collection runs while the stack is on another segment with a low `top`, and the stack then resumes the first
/// segment. A collection must still reset the old frames of the first segment to void when `top` drops below the value it had when the segment was retired.
#[test]
fn resuming_a_segment_keeps_its_retired_written_bound() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 512);
    fill(&mut arena, &stack, 0, 20, 100);
    stack.set_top(20);
    arena.mutate(|mc| stack.switch(mc, Segment::new(mc, 512).unwrap()));
    stack.set_top(2);
    arena.collect();
    arena.mutate(|mc| {
        let first = mc.root(0).downcast::<Segment>(mc).unwrap();
        assert!(stack.resume(mc, first, 0));
    });
    stack.set_top(5);
    arena.collect();
    let values = rooted_segment(&mut arena, 0..20);
    assert_eq!(values[..5], expected(5, 100)[..]);
    assert!(values[5..].iter().all(Option::is_none), "slots 5..20 were not voided after resume");
}

/// A frame held across [`Stack::capture_running`] cannot write the captured slots in a debug build. The slots at the new base and
/// above stay writable.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "below its stack's base")]
fn a_frame_cannot_write_captured_slots_in_debug_builds() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 512);
    arena.mutate(|mc| {
        let frame = stack.frame(mc, 0).unwrap();
        stack.capture_running(mc, 8).unwrap();
        stack.frame(mc, 8).unwrap().set(0, Value::NULL);
        frame.set(8, Value::NULL);
        frame.set(7, Value::NULL);
    });
}

/// Segments sit on pages of their own. Dropping them frees whole pages, although small objects made between them stay live.
#[test]
fn dropped_segments_free_their_pages() {
    let mut arena = arena();
    arena.collect();
    let empty = arena.occupied_bytes();
    arena.mutate(|mc| {
        let mut kept = Value::NULL;
        let mut segments = Value::NULL;
        for index in 0..200 {
            let segment = Segment::new(mc, 128).unwrap();
            segments = Value::object(mc, Pair::new(mc, Value::object(mc, segment), segments).unwrap());
            kept = Value::object(mc, Pair::new(mc, num(mc, index), kept).unwrap());
        }
        mc.set_root(0, Value::object(mc, Pair::new(mc, kept, segments).unwrap()));
    });
    arena.collect();
    let full = arena.occupied_bytes();
    arena.mutate(|mc| {
        let both = mc.root(0).downcast::<Pair>(mc).unwrap();
        both.set_cdr(mc, Value::NULL);
    });
    arena.collect();
    let after = arena.occupied_bytes();
    // 200 segments of 129 words take about 200 KB. The 200 small pairs left take a few pages.
    assert!(full - empty >= 200 << 10, "{full} - {empty}");
    assert!(after - empty <= 32 << 10, "{after} - {empty}");
}
