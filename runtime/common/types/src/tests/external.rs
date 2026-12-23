use crate::gc::Arena;
use crate::pair::Pairs;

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
        let made = externals.make(3, u64::MAX).unwrap();
        assert_eq!((ExternalRef::of(made.value(mc)), ExternalRef::of(Value::NULL)), (Some(made), None));
        mc.set_root(0, made.value(mc));
    });
    arena.set_evacuate_all(true);
    arena.collect();
    arena.mutate(|mc| {
        let made = ExternalRef::of(mc.root(0)).unwrap();
        assert_eq!((made.kind(mc), made.number(mc)), (3, u64::MAX));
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
            let _full = arena.step(|mc| mc.charge_outer(1 << 20, against_budget).unwrap());
        }
        let collections = arena.collections().0 - before;
        assert!((1..=12).contains(&collections), "{collections} full collections, against the budget: {against_budget}");
        let mut quiet = Arena::new(64 << 20, 0);
        quiet.collect();
        let (before, _) = quiet.collections();
        for _ in 0..40 {
            let _full = quiet.step(|_| ());
        }
        assert_eq!(quiet.collections().0, before);
    }
}

/// Bytes that only pace may pass the limit. A heap that keeps that much alive is not collected at every step.
#[test]
fn paced_bytes_may_pass_the_limit() {
    let mut arena = Arena::new(4 << 20, 0);
    arena.mutate(|mc| mc.charge_outer(100 << 20, false).unwrap());
    arena.collect();
    let (before, _) = arena.collections();
    for _ in 0..1_000 {
        let _full = arena.step(|mc| {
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
    assert!(arena.step(|_| ()).is_ok());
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
        let _full = arena.step(|mc| mc.charge_outer(1 << 20, false).unwrap());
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
