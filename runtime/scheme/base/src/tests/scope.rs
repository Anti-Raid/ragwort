use ragwort_common_types::gc::Arena;

use super::*;

/// Returns the hash of a scope set in a new arena whose seed is `seed`.
fn hash(seed: u64) -> u64 {
    Arena::new(4 << 20, 1).mutate(|mc| {
        Symbols::with_seed(mc, seed).expect("room");
        Seeded::of(mc).expect("room").hash_one([TOP, BASE])
    })
}

#[test]
fn the_tables_of_an_expansion_use_the_seed_of_the_arena() {
    assert_eq!(hash(1 << 40), hash(1 << 40));
    assert_ne!(hash(1 << 40), hash(1 << 41));
}
