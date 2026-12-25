use super::*;

#[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
enum Kind<'gc> {
    Pair(Gc<'gc, Pair>),
}

#[derive(Object)]
struct Pair { car: slot::Value, cdr: slot::Value }

fn pair<'gc>(mc: &Mutation<'gc>, car: Value<'gc>, cdr: Value<'gc>) -> Result<Value<'gc>, OutOfMemory> {
    Ok(Value::object(mc, Pair::new(mc, car, cdr)?))
}

/// Makes a list of `count` pairs that nothing keeps, so it is garbage once this returns.
fn garbage(mc: &Mutation<'_>, count: usize) -> Result<(), OutOfMemory> {
    let mut list = Value::NULL;
    for _ in 0..count {
        list = pair(mc, Value::NULL, list)?;
    }
    Ok(())
}

/// Builds a list of `count` pairs whose head `head` keeps.
fn build_kept<'gc>(mc: &Mutation<'gc>, head: &Kept<'gc>, count: usize) -> Result<(), OutOfMemory> {
    for index in 0..count {
        let number = Value::fixnum(index as i64).expect("a small number");
        head.set(pair(mc, number, head.get())?);
    }
    Ok(())
}

fn length<'gc>(mc: &Mutation<'gc>, mut list: Value<'gc>) -> usize {
    let mut count = 0;
    while let Some(pair) = list.downcast::<Pair>(mc) {
        count += 1;
        list = pair.cdr(mc);
    }
    count
}

/// About 5 MB of garbage and a 4 MB list do not fit together under an 8 MB limit.
const GARBAGE: usize = 220_000;
const KEPT: usize = 175_000;

/// The garbage made earlier in the mutation stays until a collection, so the list does not fit.
#[test]
fn without_a_collection_garbage_from_the_mutation_stays() {
    let mut arena = Arena::new(8 << 20, 1);
    let built = arena.mutate_and_collect(|mc| {
        garbage(mc, GARBAGE)?;
        let head = mc.keep(Value::NULL)?;
        build_kept(mc, &head, KEPT)
    });
    assert!(!matches!(built, Ok(Ok(()))), "the list fit without a collection: {built:?}");
}

/// A collection inside the mutation frees the garbage made earlier in it, so the list fits.
#[test]
fn a_collection_frees_the_garbage_of_its_mutation() {
    let mut arena = Arena::new(8 << 20, 1);
    let built = arena.mutate_and_collect(|mc| {
        garbage(mc, GARBAGE)?;
        assert!(mc.collect_nonmoving());
        let head = mc.keep(Value::NULL)?;
        build_kept(mc, &head, KEPT)?;
        Ok::<_, OutOfMemory>(length(mc, head.get()))
    });
    assert_eq!(built.expect("room after the mutation").expect("the list fits"), KEPT);
}

/// A collection inside a mutation frees what no root reaches and keeps what a `Kept` reaches.
#[test]
fn kept_values_survive_and_unreached_ones_die() {
    let mut arena = Arena::new(8 << 20, 1);
    arena
        .mutate_and_collect(|mc| {
            let kept = mc.keep(pair(mc, Value::fixnum(1).expect("a small number"), Value::NULL)?)?;
            let weak = Handle::new(mc, pair(mc, Value::NULL, Value::NULL)?).expect("a handle").downgrade();
            assert!(mc.collect_nonmoving());
            assert!(weak.upgrade().is_none(), "an unreached pair survived");
            let first = kept.get().downcast::<Pair>(mc).expect("the kept pair").car(mc);
            assert_eq!(first, Value::fixnum(1).expect("a small number"));
            Ok::<_, OutOfMemory>(())
        })
        .expect("room after the mutation")
        .expect("the allocations fit");
}

/// A collection inside a mutation finishes a cycle in progress without evacuating its candidates, so no object moves.
#[test]
fn a_collection_inside_a_mutation_moves_nothing() {
    let mut arena = Arena::new(8 << 20, 1);
    arena.mutate(|mc| {
        let mut list = Value::NULL;
        for _ in 0..20_000 {
            list = pair(mc, Value::NULL, list).expect("room");
        }
        mc.set_root(0, list);
    });
    // Every page is a candidate, and the cycle is left in the middle of marking.
    arena.set_evacuate_all(true);
    arena.collect_slice(1);
    assert_eq!(arena.phase(), Phase::Marking);
    let before = arena.mutate(|mc| mc.root(0).to_bits());
    arena
        .mutate_and_collect(|mc| {
            assert!(mc.collect_nonmoving());
            // The new pairs would overwrite the list if its memory had been freed.
            garbage(mc, 10_000)?;
            assert_eq!(mc.root(0).to_bits(), before, "the rooted list moved");
            assert_eq!(length(mc, mc.root(0)), 20_000);
            Ok::<_, OutOfMemory>(())
        })
        .expect("room after the mutation")
        .expect("the allocations fit");
    arena.set_evacuate_all(false);
}

/// Makes `count` frozen values of `bytes` bytes each that nothing keeps, as long strings that are dropped at once.
fn frozen_garbage(mc: &Mutation<'_>, count: usize, bytes: usize) -> Result<(), OutOfMemory> {
    for _ in 0..count {
        mc.frozen_owning(vec![0u8; bytes].into_boxed_slice(), bytes)?;
    }
    Ok(())
}

/// Dead frozen values keep their charge until a collection.
#[test]
fn without_a_collection_dead_frozen_values_stay_charged() {
    let mut arena = Arena::new(8 << 20, 1);
    let made = arena.mutate_and_collect(|mc| frozen_garbage(mc, 16, 1 << 20));
    assert!(!matches!(made, Ok(Ok(()))), "16 MB of frozen values fit under 8 MB: {made:?}");
}

/// A collection inside the mutation refunds dead frozen values, and all of them are freed after it.
#[test]
fn a_collection_refunds_dead_frozen_values() {
    let mut arena = Arena::new(8 << 20, 1);
    let made = arena.mutate_and_collect(|mc| {
        for _ in 0..4 {
            frozen_garbage(mc, 4, 1 << 20)?;
            assert!(mc.collect_nonmoving());
        }
        Ok::<_, OutOfMemory>(())
    });
    made.expect("room after the mutation").expect("the values fit");
    assert!(arena.frozen_values() <= 8, "{} frozen values left after the mutation", arena.frozen_values());
    assert!(arena.used() <= arena.limit());
}

/// Collects inside the mutation: a full collection, or the work that comes due while garbage is made.
fn collect_inside(mc: &Mutation<'_>, full: bool) {
    if full {
        assert!(mc.collect_nonmoving());
        return;
    }
    for _ in 0..40 {
        garbage(mc, 10_000).expect("the garbage fits");
        assert!(mc.maybe_collect_nonmoving());
    }
}

/// Collections inside a mutation finish a cycle that has candidates without moving an object.
#[test]
fn no_collection_inside_a_mutation_counts_as_a_move() {
    for full in [true, false] {
        let mut arena = Arena::new(8 << 20, 1);
        arena.mutate(|mc| {
            let head = mc.keep(Value::NULL).expect("a slot");
            build_kept(mc, &head, 20_000).expect("the list fits");
            mc.set_root(0, head.get());
        });
        arena.set_evacuate_all(true);
        arena.collect_slice(1);
        assert_eq!(arena.phase(), Phase::Marking);
        let majors = arena.collections().0;
        arena.mutate(|mc| {
            let moves = mc.moves();
            collect_inside(mc, full);
            // Two moves can bring an object back to where it was, so its address alone does not show them.
            assert_eq!(mc.moves(), moves, "full: {full}");
            assert_eq!(length(mc, mc.root(0)), 20_000);
        });
        assert!(arena.collections().0 > majors, "the cycle did not finish, full: {full}");
    }
}

/// The memory of dead values that a collection inside the mutation refunded is freed at once after it, not in batches.
#[test]
fn refunded_frozen_values_are_freed_at_once() {
    for full in [true, false] {
        let mut arena = Arena::new(8 << 20, 1);
        arena.mutate(|mc| {
            frozen_garbage(mc, 2 * FREE_BATCH, 1).expect("the values fit");
            collect_inside(mc, full);
        });
        assert_eq!(arena.frozen_values(), 2 * FREE_BATCH);
        arena.free_refunded();
        assert_eq!(arena.frozen_values(), 0, "full: {full}");
    }
}

/// A held borrow of a host value would make the collection panic, so none runs while one is held.
#[test]
fn a_borrowed_host_value_prevents_collection() {
    let arena = Arena::new(4 << 20, 1);
    arena.mutate(|mc| {
        let host = mc.host(String::from("held")).expect("room");
        let held = host.get(mc).expect("a live host value");
        assert!(!mc.collect_nonmoving());
        assert_eq!(held.as_str(), "held");
        drop(held);
        assert!(mc.collect_nonmoving());
    });
}
