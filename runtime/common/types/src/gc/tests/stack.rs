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
        for r in 0..n as usize {
            assert!(stack.set(mc, fp + r, num(mc, first + r as i64)));
        }
    });
}

fn frame_values(arena: &mut Arena, stack: &Stack, fp: usize, n: u8) -> Vec<Option<i64>> {
    arena.mutate(|mc| (0..n as usize).map(|r| read(mc, stack.get(mc, fp + r).unwrap())).collect())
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
        assert!(stack.set(mc, 0, pair.car(mc)));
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
    arena.mutate(|mc| stack.switch(mc, mc.root(0).downcast::<Segment>(mc).unwrap()));
    assert_eq!(dirty_cards(&mut arena), dirty);
    assert_eq!(frame_values(&mut arena, &stack, 0, 8), expected(8, 10));
    stack.set_top(8);
    arena.collect();
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 8), expected(8, 10));
    // The stack still knew of the dead slot, so the collection cleared it.
    arena.mutate(|mc| assert!(stack.get(mc, 100) == Some(Value::VOID)));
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
            stack.set(mc, 0, num(mc, n));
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

/// A segment that is retired at once takes the write barrier then, so a minor collection keeps the young values in an old segment.
#[test]
fn old_segments_past_the_lingering_limit_keep_young_values() {
    let mut arena = arena();
    let mut stack = new_stack(&mut arena, 64);
    arena.mutate(|mc| {
        let mut list = Value::NULL;
        for _ in 0..400 {
            list = Value::object(mc, Pair::new(mc, Value::object(mc, Segment::new(mc, 64).unwrap()), list).unwrap());
        }
        mc.set_root(0, list);
    });
    arena.collect();
    arena.mutate(|mc| {
        let mut list = mc.root(0);
        for n in 0..400 {
            let pair = list.downcast::<Pair>(mc).unwrap();
            stack.switch(mc, pair.car(mc).downcast::<Segment>(mc).unwrap());
            stack.set(mc, 0, num(mc, n));
            stack.set_top(1);
            list = pair.cdr(mc);
        }
    });
    arena.collect_minor();
    churn(&mut arena);
    arena.mutate(|mc| {
        let mut list = mc.root(0);
        for n in 0..400 {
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
    assert_eq!(stack.top(), 300);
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
        stack.set(mc, 3, pair.car(mc));
    });
    arena.collect_slice(usize::MAX);
    arena.set_evacuate_all(false);
    churn(&mut arena);
    assert_eq!(frame_values(&mut arena, &stack, 0, 4)[3], Some(5));
    arena.mutate(|mc| {
        let pair = mc.root(0).downcast::<Pair>(mc).unwrap();
        assert!(stack.get(mc, 3) == Some(pair.car(mc)));
    });
}

#[test]
fn slots_check_their_bounds() {
    let mut arena = arena();
    let stack = new_stack(&mut arena, 300);
    arena.mutate(|mc| {
        assert!(stack.get(mc, 299).is_some() && stack.get(mc, 300).is_none());
        assert!(!stack.set(mc, 300, Value::TRUE));
    });
}

#[test]
#[should_panic(expected = "different arena")]
fn stacks_belong_to_one_arena() {
    let mut a = arena();
    let mut b = arena();
    let stack = new_stack(&mut a, 300);
    new_stack(&mut b, 300);
    b.mutate(|mc| {
        stack.get(mc, 0);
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

/// Runs random slot writes and switches, to new segments and back to old ones, with a collection slice after every step. The
/// slots are checked against a model of the value that each slot should hold.
#[test]
fn random_stack_traffic_under_stress() {
    const LEN: usize = 600;
    for (seed, evacuate) in [(0x9e37_79b9_7f4a_7c15, false), (0x2545_f491_4f6c_dd1d, true)] {
        let mut arena = arena();
        let mut stack = new_stack(&mut arena, LEN);
        arena.set_stress(Some(2048));
        arena.set_evacuate_all(evacuate);
        let mut rng = Rng(seed);
        // The model holds the live slots of every segment. Root 0 keeps the segments as a list, newest first.
        let mut model: Vec<Vec<Option<i64>>> = vec![vec![None; LEN]];
        arena.mutate(|mc| {
            let list = Pair::new(mc, mc.root(0), Value::NULL).unwrap();
            mc.set_root(0, Value::object(mc, list));
        });
        let mut current = 0;
        let mut next = 0;
        for _ in 0..400 {
            let op = rng.below(20);
            let top = stack.top().min(LEN);
            arena
                .mutate_and_collect(|mc| match op {
                    0 => {
                        let segment = Segment::new(mc, LEN).unwrap();
                        stack.switch(mc, segment);
                        let list = Pair::new(mc, Value::object(mc, segment), mc.root(0)).unwrap();
                        mc.set_root(0, Value::object(mc, list));
                        current = model.len();
                        model.push(vec![None; LEN]);
                    }
                    1 => {
                        // The stack visits another segment first, so the one that it leaves lingers for a moment.
                        for _ in 0..2 {
                            current = rng.below(model.len());
                            stack.switch(mc, segments(mc)[current]);
                        }
                    }
                    _ => {
                        for _ in 0..rng.below(8) {
                            // Slots from `top` up are dead, and collections reset them to void. So the test does not write them.
                            let index = rng.below(LEN);
                            if index < top {
                                stack.set(mc, index, num(mc, next));
                                model[current][index] = Some(next);
                                next += 1;
                            }
                        }
                    }
                })
                .unwrap();
            if rng.below(4) == 0 {
                let top = rng.below(LEN + 1);
                stack.set_top(top);
                model[current][top..].fill(None);
            }
            arena.mutate(|mc| {
                for (n, (segment, want)) in segments(mc).into_iter().zip(&model).enumerate() {
                    let slots = segment.slots(mc);
                    for (i, want) in want.iter().enumerate() {
                        if want.is_some() {
                            assert_eq!(read(mc, slots.get(i)), *want, "segment {n}, slot {i}");
                        }
                    }
                }
            });
        }
    }
}

/// Returns the segments in the list that root 0 holds, oldest first.
fn segments<'gc>(mc: &Mutation<'gc>) -> Vec<Gc<'gc, Segment>> {
    let mut found = Vec::new();
    let mut list = mc.root(0);
    while let Some(pair) = list.downcast::<Pair>(mc) {
        found.push(pair.car(mc).downcast::<Segment>(mc).unwrap());
        list = pair.cdr(mc);
    }
    found.reverse();
    found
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
        stack.set(mc, 20, old);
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
        stack.switch(mc, first);
    });
    stack.set_top(5);
    arena.collect();
    let values = rooted_segment(&mut arena, 0..20);
    assert_eq!(values[..5], expected(5, 100)[..]);
    assert!(values[5..].iter().all(Option::is_none), "slots 5..20 were not voided after resume");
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
