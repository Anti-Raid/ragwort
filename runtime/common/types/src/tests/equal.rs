use super::*;
use crate::gc::Arena;
use crate::vector::Vectors;

/// Returns a one-item vector that holds itself.
fn looped<'gc>(mc: &Mutation<'gc>) -> Value<'gc> {
    let vector = Vectors::new(mc).make(1, Value::NULL).expect("room");
    vector.items(mc).set(mc, 0, vector.value(mc));
    vector.value(mc)
}

#[test]
fn two_cycles_of_the_same_shape_are_equal() {
    Arena::new(4 << 20, 1).mutate(|mc| {
        let (first, second) = (looped(mc), looped(mc));
        let (same, _) = Equality(mc).equal(NoContent, first, second, u64::MAX).expect("equal");
        assert!(same);
    });
}

#[test]
fn a_comparison_past_the_bound_runs_out_of_work() {
    Arena::new(4 << 20, 1).mutate(|mc| {
        let pairs = crate::pair::Pairs::new(mc);
        let mut first = Value::NULL;
        let mut second = Value::NULL;
        for number in 0..100 {
            let item = Value::fixnum(number).expect("fixnum");
            first = pairs.cons(item, first).expect("room").value(mc);
            second = pairs.cons(item, second).expect("room").value(mc);
        }
        assert_eq!(Equality(mc).equal(NoContent, first, second, 50), Err(Error::OutOfWork));
        assert!(matches!(Equality(mc).equal(NoContent, first, second, 1000), Ok((true, _))));
    });
}

#[test]
fn values_of_different_shapes_are_not_equal() {
    Arena::new(4 << 20, 1).mutate(|mc| {
        let vector = Vectors::new(mc).make(1, Value::NULL).expect("room").value(mc);
        let pair = crate::pair::Pairs::new(mc).cons(Value::NULL, Value::NULL).expect("room").value(mc);
        assert!(matches!(Equality(mc).equal(NoContent, vector, pair, u64::MAX), Ok((false, _))));
    });
}

/// The values that are the same word are skipped in one go, and still count as work.
#[test]
fn equal_tables_count_every_value_that_they_hold() {
    Arena::new(4 << 20, 1).mutate(|mc| {
        let tables = crate::table::Tables::new(mc);
        let mut keys = Vec::new();
        for number in 0..60 {
            keys.push(Value::fixnum(number).expect("fixnum"));
        }
        let shape = tables.shape(&keys).expect("a shape");
        let first = tables.shaped(shape, keys.iter().map(|&key| Some(key))).expect("room").value(mc);
        let second = tables.shaped(shape, keys.iter().map(|&key| Some(key))).expect("room").value(mc);
        let (same, compared) = Equality(mc).equal(NoContent, first, second, 1000).expect("enough work");
        assert!(same);
        assert!(compared >= 60, "{compared}");
    });
}

/// Returns the first random numbers of a comparison in a new arena whose seed is `seed`.
fn numbers(seed: u64) -> [u64; 3] {
    Arena::new(4 << 20, 1).mutate(|mc| {
        Symbols::with_seed(mc, seed).expect("room");
        let mut phases = Phases::new(mc);
        [(); 3].map(|()| phases.next_random(mc).expect("room"))
    })
}

#[test]
fn the_seed_of_the_arena_decides_when_a_comparison_looks_for_cycles() {
    assert_eq!(numbers(1 << 40), numbers(1 << 40));
    assert_ne!(numbers(1 << 40), numbers(1 << 41));
    assert_ne!(numbers(0)[0], numbers(0)[1]);
}
