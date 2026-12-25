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

/// Without a scope, the garbage made earlier in the mutation stays until it ends, so the list does not fit.
#[test]
fn without_a_scope_garbage_from_the_mutation_stays() {
    let mut arena = Arena::new(8 << 20, 1);
    let built = arena.mutate_and_collect(|mc| {
        garbage(mc, GARBAGE)?;
        let head = mc.keep(Value::NULL)?;
        build_kept(mc, &head, KEPT)
    });
    assert!(!matches!(built, Ok(Ok(()))), "the list fit without a collection: {built:?}");
}

/// In a scope, an allocation that would draw on the reserve collects the garbage first. The kept list survives.
#[test]
fn a_scope_collects_the_garbage_of_its_mutation() {
    let mut arena = Arena::new(8 << 20, 1);
    let built = arena.mutate_and_collect(|mc| {
        garbage(mc, GARBAGE)?;
        let _scope = mc.collecting();
        let head = mc.keep(Value::NULL)?;
        let before = mc.nonmoving_collections();
        build_kept(mc, &head, KEPT)?;
        Ok::<_, OutOfMemory>((mc.nonmoving_collections() - before, length(mc, head.get())))
    });
    let (collections, length) = built.expect("room after the mutation").expect("the list fits");
    assert!(collections >= 1, "no collection ran inside the mutation");
    assert_eq!(length, KEPT);
}

/// A collection inside a mutation frees what no root reaches and keeps what a `Kept` reaches.
#[test]
fn kept_values_survive_and_unreached_ones_die() {
    let mut arena = Arena::new(8 << 20, 1);
    arena
        .mutate_and_collect(|mc| {
            let _scope = mc.collecting();
            let kept = mc.keep(pair(mc, Value::fixnum(1).expect("a small number"), Value::NULL)?)?;
            let weak = Handle::new(mc, pair(mc, Value::NULL, Value::NULL)?).expect("a handle").downgrade();
            let before = mc.nonmoving_collections();
            while mc.nonmoving_collections() == before {
                garbage(mc, 10_000)?;
            }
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
            let _scope = mc.collecting();
            let start = mc.nonmoving_collections();
            while mc.nonmoving_collections() == start {
                garbage(mc, 10_000)?;
            }
            assert_eq!(mc.root(0).to_bits(), before, "the rooted list moved");
            assert_eq!(length(mc, mc.root(0)), 20_000);
            Ok::<_, OutOfMemory>(())
        })
        .expect("room after the mutation")
        .expect("the allocations fit");
    arena.set_evacuate_all(false);
}

/// A nested mutation runs inside code that holds values the collector does not know, so it never collects.
#[test]
fn a_nested_mutation_does_not_collect() {
    let arena = Arena::new(4 << 20, 1);
    arena.mutate(|_| {
        arena.mutate(|mc| {
            let _scope = mc.collecting();
            let before = mc.nonmoving_collections();
            assert!(garbage(mc, 1_000_000).is_err(), "the garbage fit under the limit");
            assert_eq!(mc.nonmoving_collections(), before);
        });
    });
}

/// When live data fills the heap, collections inside the mutation are spaced out, and the allocation fails.
#[test]
fn a_full_heap_collects_a_few_times_and_fails() {
    let mut arena = Arena::new(4 << 20, 1);
    let before = arena.meta.nonmoving_collections.get();
    // The failed allocation is recorded.
    let failed = arena.mutate_and_collect(|mc| {
        let _scope = mc.collecting();
        let head = mc.keep(Value::NULL).expect("a slot");
        assert!(build_kept(mc, &head, usize::MAX).is_err());
    });
    assert!(failed.is_err());
    let collections = arena.meta.nonmoving_collections.get() - before;
    assert!((1..=9).contains(&collections), "{collections} collections");
}

/// A scope closes when it is dropped, and the next mutation starts with none open.
#[test]
fn scopes_close() {
    let mut arena = Arena::new(1 << 20, 1);
    arena.mutate(|mc| {
        let scope = mc.collecting();
        drop(scope);
        std::mem::forget(mc.collecting());
    });
    assert_eq!(arena.meta.collecting.get(), 1);
    arena.mutate_and_collect(|_| ()).expect("room after the mutation");
    assert_eq!(arena.meta.collecting.get(), 0);
}

/// The wait after a collection inside a mutation ends when the arena collects after it.
#[test]
fn a_collection_between_mutations_ends_the_wait() {
    let mut arena = Arena::new(1 << 20, 1);
    assert!(arena.mutate(|mc| mc.collect_nonmoving()));
    assert_ne!(arena.meta.collected_at.get(), 0);
    arena.maybe_collect().unwrap();
    assert_eq!(arena.meta.collected_at.get(), 0);
}

/// Makes `count` frozen values of `bytes` bytes each that nothing keeps, as long strings that are dropped at once.
fn frozen_garbage(mc: &Mutation<'_>, count: usize, bytes: usize) -> Result<(), OutOfMemory> {
    for _ in 0..count {
        mc.frozen_owning(vec![0u8; bytes].into_boxed_slice(), bytes)?;
    }
    Ok(())
}

/// Without a scope, dead frozen values keep their charge until the mutation ends.
#[test]
fn without_a_scope_dead_frozen_values_stay_charged() {
    let mut arena = Arena::new(8 << 20, 1);
    let made = arena.mutate_and_collect(|mc| frozen_garbage(mc, 16, 1 << 20));
    assert!(!matches!(made, Ok(Ok(()))), "16 MB of frozen values fit under 8 MB: {made:?}");
}

/// In a scope, a collection inside the mutation refunds dead frozen values, and all of them are freed after it.
#[test]
fn a_scope_refunds_dead_frozen_values() {
    let mut arena = Arena::new(8 << 20, 1);
    let made = arena.mutate_and_collect(|mc| {
        let _scope = mc.collecting();
        let before = mc.nonmoving_collections();
        frozen_garbage(mc, 16, 1 << 20)?;
        Ok::<_, OutOfMemory>(mc.nonmoving_collections() - before)
    });
    let collections = made.expect("room after the mutation").expect("the values fit");
    assert!(collections >= 1, "no collection ran inside the mutation");
    assert!(arena.frozen_values() <= 8, "{} frozen values left after the mutation", arena.frozen_values());
    assert!(arena.used() <= arena.limit());
}

/// A held borrow of a host value would make the collection panic, so the scope does not collect while one is held.
#[test]
fn a_borrowed_host_value_prevents_collection() {
    let mut arena = Arena::new(4 << 20, 1);
    let _ = arena.mutate_and_collect(|mc| {
        let _scope = mc.collecting();
        let host = mc.host(String::from("held")).expect("room");
        let held = host.get(mc).expect("a live host value");
        let before = mc.nonmoving_collections();
        assert!(garbage(mc, 1_000_000).is_err(), "the garbage fit under the limit");
        assert_eq!(mc.nonmoving_collections(), before);
        assert_eq!(held.as_str(), "held");
    });
}

/// After the garbage, a large allocation would draw on the reserve. Only the outermost instruction loop may stop for it.
#[test]
fn only_the_outermost_loop_runs_an_operation_again() {
    let arena = Arena::new(8 << 20, 1);
    arena.mutate(|mc| {
        garbage(mc, GARBAGE).expect("the garbage fits");
        let bytes = KEPT * 3 * size_of::<u64>();
        assert!(!mc.needs_collection(bytes), "outside a loop");
        let outer = mc.enter_loop();
        assert!(mc.needs_collection(bytes), "in the outermost loop");
        assert!(!mc.needs_collection(64), "a small allocation fits");
        let inner = mc.enter_loop();
        assert!(!mc.needs_collection(bytes), "in a loop inside another");
        drop(inner);
        let scope = mc.collecting();
        assert!(!mc.needs_collection(bytes), "inside a scope");
        drop(scope);
        drop(outer);
    });
}

/// A scope that is open when a loop starts is closed until the loop ends, and open again after it.
#[test]
fn a_loop_closes_the_scopes_that_are_open() {
    let mut arena = Arena::new(8 << 20, 1);
    let built = arena.mutate_and_collect(|mc| {
        garbage(mc, GARBAGE)?;
        let _scope = mc.collecting();
        let head = mc.keep(Value::NULL)?;
        let in_loop = mc.enter_loop();
        // `needs_collection` is false inside a scope.
        assert!(mc.needs_collection(KEPT * 3 * size_of::<u64>()), "the scope is open inside the loop");
        drop(in_loop);
        build_kept(mc, &head, KEPT)?;
        assert!(mc.nonmoving_collections() > 0, "the scope did not open again");
        Ok::<(), OutOfMemory>(())
    });
    assert!(matches!(built, Ok(Ok(()))), "{built:?}");
}

/// An allocation smaller than a page draws on the reserve instead of stopping for a collection, even when the room is short.
#[test]
fn an_allocation_below_a_page_does_not_stop() {
    let arena = Arena::new(8 << 20, 1);
    arena.mutate(|mc| {
        while mc.heap.m.budget.fits_before_reserve(PAGE_COST) {
            garbage(mc, 100).expect("the garbage fits");
        }
        let _in_loop = mc.enter_loop();
        assert!(!mc.needs_collection(PAGE_COST - 1));
        assert!(mc.needs_collection(PAGE_COST));
    });
}
