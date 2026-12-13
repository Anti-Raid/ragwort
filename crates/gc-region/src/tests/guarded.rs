use crate::{GUARD_RESERVATION_BYTES, GUARD_SIZE_BYTES, GuardedRegion};

#[test]
fn guarded_region_reads_writes_and_releases() {
    let words_per_wasm_page = 65_536 / 8;
    let mut region = GuardedRegion::new(words_per_wasm_page * 2).expect("guarded region");
    assert_eq!(region.len(), words_per_wasm_page * 2);
    assert_eq!(region.reservation_bytes(), GUARD_RESERVATION_BYTES);
    assert_eq!(region.guard_bytes(), GUARD_SIZE_BYTES);

    let words = region.words();
    assert_eq!(words[0].get(), 0);
    words[0].set(0xdead_beef);
    words[words.len() - 1].set(0xcafe_babe);
    assert_eq!(words[0].get(), 0xdead_beef);
    assert_eq!(words[words.len() - 1].get(), 0xcafe_babe);

    let released = region.release(0..words_per_wasm_page);
    assert_eq!(released, 0..words_per_wasm_page);
    assert_eq!(region.words()[0].get(), 0);
    assert_eq!(region.words()[words_per_wasm_page * 2 - 1].get(), 0xcafe_babe);
}

#[test]
fn guarded_region_rejects_zero_and_unaligned_sizes() {
    assert!(GuardedRegion::new(0).is_none());
    assert!(GuardedRegion::new(1).is_none());
}
