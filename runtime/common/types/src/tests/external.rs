use crate::gc::Arena;
use crate::pair::Pairs;
use crate::vector::Vectors;

use super::*;

/// Returns whether the bit of `index` is set.
fn bit(arena: &Arena, index: usize) -> bool {
    let window = arena.mark_window();
    assert!(index < window.len.get());
    arena.is_index_marked(index as u64)
}

#[test]
fn a_reference_holds_a_kind_and_a_number() {
    let mut arena = Arena::new(1 << 20, 1);
    arena.mutate(|mc| {
        let externals = ExternalRefs::new(mc);
        let made = externals.make(3, u32::MAX).unwrap();
        assert_eq!((ExternalRef::of(made.value(mc)), ExternalRef::of(Value::NULL)), (Some(made), None));
        mc.set_root(0, made.value(mc));
    });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.mutate(|mc| {
        let made = ExternalRef::of(mc.root(0)).unwrap();
        assert_eq!((made.kind(mc), made.number(mc)), (3, u32::MAX));
    });
}

#[test]
fn references_are_equal_when_both_the_kind_and_the_number_are() {
    Arena::new(1 << 20, 0).mutate(|mc| {
        let externals = ExternalRefs::new(mc);
        let (ann, again, bo, channel) = (externals.make(1, 7).unwrap(), externals.make(1, 7).unwrap(), externals.make(1, 8).unwrap(), externals.make(2, 7).unwrap());
        assert!(ann != again && ann.same(mc, again) && ann.same(mc, ann));
        assert!(!ann.same(mc, bo) && !ann.same(mc, channel));
        assert_eq!(ann.hash(mc), again.hash(mc));
        assert!(ann.hash(mc) != bo.hash(mc) && ann.hash(mc) != channel.hash(mc));
    });
}

/// A full collection leaves the bits of the indexes that a live reference names, and no other bit. A number that is no index marks
/// nothing.
#[test]
fn a_full_collection_finds_the_indexes_that_are_still_named() {
    for evacuate in [false, true] {
        let mut arena = Arena::new(1 << 20, 1);
        arena.set_evacuate_all(evacuate);
        arena.mutate(|mc| {
            mc.grow_marks(100).unwrap();
            let externals = ExternalRefs::new(mc);
            let kept = externals.make(ExternalRef::INDEXED, 70).unwrap().value(mc);
            externals.make(ExternalRef::INDEXED | 5, 71).unwrap();
            let plain = externals.make(5, 72).unwrap().value(mc);
            mc.set_root(0, Pairs::new(mc).list(&[kept, plain]).unwrap());
        });
        // The one that made a reference set its bit.
        assert_eq!((bit(&arena, 70), bit(&arena, 71), bit(&arena, 72)), (true, true, false));
        let marked = arena.mark_window().cycles.get();
        arena.collect();
        assert_eq!((bit(&arena, 70), bit(&arena, 71), bit(&arena, 72)), (true, false, false));
        assert!(arena.mark_window().cycles.get() > marked);
        // A second collection finds it again, now that it is old.
        arena.collect();
        assert!(bit(&arena, 70));
    }
}

/// A minor collection frees the indexes of young references that died. It leaves the bits of old references, dead or alive, since it
/// does not trace them again.
#[test]
fn a_minor_collection_finds_the_young_indexes_that_are_still_named() {
    let mut arena = Arena::new(1 << 20, 2);
    arena.mutate(|mc| {
        mc.grow_marks(200).unwrap();
        let externals = ExternalRefs::new(mc);
        let old = externals.make(ExternalRef::INDEXED, 1).unwrap().value(mc);
        mc.set_root(0, Vectors::new(mc).make(4, old).unwrap().value(mc));
        mc.set_root(1, externals.make(ExternalRef::INDEXED, 2).unwrap().value(mc));
    });
    arena.collect();
    let marked = arena.mark_window().cycles.get();
    for round in 0..3 {
        arena.mutate(|mc| {
            let externals = ExternalRefs::new(mc);
            externals.make(ExternalRef::INDEXED, 70).unwrap();
            // Only an old vector names this one, and the old reference in the other root dies.
            let young = externals.make(ExternalRef::INDEXED, 130 + round).unwrap().value(mc);
            let holder = Vectors::new(mc).vector(mc.root(0)).unwrap();
            holder.set(mc, 1 + round as usize, young).unwrap();
            mc.set_root(1, Value::NULL);
        });
        assert!(bit(&arena, 70));
        arena.collect_minor();
        assert_eq!(arena.mark_window().cycles.get(), marked + 1 + round as usize);
        assert_eq!((bit(&arena, 1), bit(&arena, 2), bit(&arena, 70)), (true, true, false), "round {round}");
        for kept in 0..=round {
            assert!(bit(&arena, 130 + kept as usize), "index {kept} in round {round}");
        }
    }
    // Growing the table keeps what the next minor collection needs.
    arena.mutate(|mc| mc.grow_marks(1_000).unwrap());
    arena.collect_minor();
    assert_eq!((bit(&arena, 1), bit(&arena, 70), bit(&arena, 132)), (true, false, true));
    arena.collect();
    assert_eq!((bit(&arena, 1), bit(&arena, 2), bit(&arena, 132)), (true, false, true));
}

/// A reference made at any point of a full collection has its bit after the minor collection that follows.
#[test]
fn a_reference_made_during_a_full_collection_keeps_its_index_through_the_next_minor_one() {
    let mut arena = Arena::new(4 << 20, 1);
    arena.mutate(|mc| {
        mc.grow_marks(4_096).unwrap();
        let mut list = Value::NULL;
        for _ in 0..20_000 {
            list = Pairs::new(mc).cons(Value::TRUE, list).unwrap().value(mc);
        }
        mc.set_root(0, list);
    });
    let (before, _) = arena.collections();
    let marked = arena.mark_window().cycles.get();
    let (mut made, mut while_it_swept) = (0, 0);
    while arena.collections().0 == before {
        arena.collect_slice(1 << 10);
        while_it_swept += usize::from(arena.collections().0 == before && arena.mark_window().cycles.get() != marked);
        arena.mutate(|mc| {
            let external = ExternalRefs::new(mc).make(ExternalRef::INDEXED, made).unwrap().value(mc);
            mc.set_root(0, Pairs::new(mc).cons(external, mc.root(0)).unwrap().value(mc));
        });
        made += 1;
    }
    // The search for room sweeps too, so the sweep takes few slices.
    assert!(while_it_swept > 0 && made as usize > while_it_swept + 1, "{made} made, {while_it_swept} of them while it swept");
    for _ in 0..2 {
        arena.collect_minor();
        for index in 0..made {
            assert!(bit(&arena, index as usize), "index {index} of {made}");
        }
    }
}

/// A host whose references all die young gets their indexes and bytes back from minor collections alone, also if two of them report
/// more bytes than the arena holds.
#[test]
fn young_references_bring_no_full_collection() {
    for (against_budget, bytes, count) in [(false, 1_024, 20_000), (true, 1_024, 20_000), (false, 1 << 20, 200), (true, 1 << 20, 200)] {
        let mut arena = Arena::new(64 << 20, 1);
        arena.mutate(|mc| mc.grow_marks(1 << 16).unwrap());
        // Live data, so that a full collection would cost something.
        let _full = arena.mutate_and_collect(|mc| {
            let mut list = Value::NULL;
            for _ in 0..50_000 {
                list = Pairs::new(mc).cons(Value::TRUE, list).unwrap().value(mc);
            }
            mc.set_root(0, list);
        });
        arena.collect();
        let (before, minors) = arena.collections();
        let mut marked = arena.mark_window().cycles.get();
        let (mut used, mut most) = (0, 0);
        for _ in 0..count {
            if arena.mark_window().cycles.get() != marked {
                marked = arena.mark_window().cycles.get();
                for index in 0..used {
                    assert!(!bit(&arena, index as usize));
                }
                arena.mutate(|mc| mc.refund_outer(used as usize * bytes, against_budget));
                used = 0;
            }
            arena.mutate_and_collect(|mc| {
                mc.charge_outer(bytes, against_budget).unwrap();
                ExternalRefs::new(mc).make(ExternalRef::INDEXED, used).unwrap();
            }).unwrap();
            used += 1;
            most = most.max(used);
        }
        let after = arena.collections();
        assert_eq!(after.0, before, "{bytes} bytes each, against the budget: {against_budget}");
        assert!(after.1 > minors + 2 && most < count / 2, "{} minor collections, {most} references at once", after.1 - minors);
    }
}

/// A reference made while a collection marks keeps its bit until the next one, also if the marker passed its holder already.
#[test]
fn a_reference_made_while_a_collection_marks_keeps_its_index() {
    let mut arena = Arena::new(4 << 20, 2);
    arena.mutate(|mc| {
        mc.grow_marks(64).unwrap();
        let mut list = Value::NULL;
        for _ in 0..20_000 {
            list = Pairs::new(mc).cons(Value::TRUE, list).unwrap().value(mc);
        }
        mc.set_root(0, list);
    });
    let marked = arena.mark_window().cycles.get();
    arena.collect_slice(1);
    assert_eq!(arena.mark_window().cycles.get(), marked, "the collection still marks");
    arena.mutate(|mc| mc.set_root(1, ExternalRefs::new(mc).make(ExternalRef::INDEXED, 9).unwrap().value(mc)));
    while arena.mark_window().cycles.get() == marked {
        arena.collect_slice(1 << 12);
    }
    assert!(bit(&arena, 9));
}

/// Bytes that the host reports bring a full collection, whether or not they count against the budget.
#[test]
fn outer_bytes_bring_a_collection() {
    for against_budget in [false, true] {
        let mut arena = Arena::new(64 << 20, 0);
        arena.collect();
        let (before, _) = arena.collections();
        for _ in 0..40 {
            // The host never gives any back, so no more than one collection for each doubling is due.
            let _full = arena.mutate_and_collect(|mc| mc.charge_outer(1 << 20, against_budget).unwrap());
        }
        let collections = arena.collections().0 - before;
        assert!((1..=12).contains(&collections), "{collections} full collections, against the budget: {against_budget}");
        let mut quiet = Arena::new(64 << 20, 0);
        quiet.collect();
        let (before, _) = quiet.collections();
        for _ in 0..40 {
            let _full = quiet.mutate_and_collect(|_| ());
        }
        assert_eq!(quiet.collections().0, before);
    }
}

/// Bytes that only pace may pass the limit. A heap that keeps that much alive is not collected every time.
#[test]
fn paced_bytes_may_pass_the_limit() {
    let mut arena = Arena::new(4 << 20, 0);
    arena.mutate(|mc| mc.charge_outer(100 << 20, false).unwrap());
    arena.collect();
    let (before, _) = arena.collections();
    for _ in 0..1_000 {
        let _full = arena.mutate_and_collect(|mc| {
            for _ in 0..100 {
                Pairs::new(mc).cons(Value::NULL, Value::NULL).unwrap();
            }
        });
    }
    assert_eq!(arena.collections().0, before);
}

#[test]
fn outer_bytes_against_the_budget_take_room_and_give_it_back() {
    let mut arena = Arena::new(8 << 20, 0);
    let used = arena.used();
    arena.mutate(|mc| {
        assert!(mc.charge_outer(6 << 20, true).is_ok());
        assert!(mc.charge_outer(6 << 20, true).is_err(), "12 MB do not fit in 8");
        mc.refund_outer(6 << 20, true);
        assert!(mc.charge_outer(6 << 20, true).is_ok());
        // More than was charged gives back only that.
        mc.refund_outer(usize::MAX, true);
    });
    assert_eq!(arena.used(), used);
    // The failed charge did not fail the arena.
    assert!(arena.mutate_and_collect(|_| ()).is_ok());
}

/// Once the host gives its bytes back, the next collection comes as soon as it would have without them.
#[test]
fn giving_outer_bytes_back_lowers_the_next_threshold() {
    let mut arena = Arena::new(256 << 20, 0);
    arena.mutate(|mc| mc.charge_outer(60 << 20, false).unwrap());
    arena.collect();
    arena.mutate(|mc| mc.refund_outer(60 << 20, false));
    let (before, _) = arena.collections();
    for _ in 0..40 {
        let _full = arena.mutate_and_collect(|mc| mc.charge_outer(1 << 20, false).unwrap());
    }
    assert!(arena.collections().0 > before, "40 MB are more than twice what was left");
}

/// The bits stay when their table grows, and the budget pays for it.
#[test]
fn growing_the_marks_keeps_the_bits() {
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        assert!(!mc.mark_index(0), "no index has a bit yet");
        mc.grow_marks(1).unwrap();
        assert!(mc.mark_index(63) && !mc.mark_index(64));
        mc.grow_marks(65).unwrap();
        assert!(mc.mark_index(64));
        assert!(mc.grow_marks(1 << 30).is_err(), "128 MB do not fit the budget");
        assert!(mc.grow_marks(usize::MAX).is_err());
    });
    assert_eq!((bit(&arena, 62), bit(&arena, 63), bit(&arena, 64), arena.mark_window().len.get()), (false, true, true, 128));
}
