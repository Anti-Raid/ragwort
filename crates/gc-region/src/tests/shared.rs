use crate::SharedRegion;

#[test]
fn shared_region_keeps_mapping_alive_across_clones_and_releases() {
    let words_per_wasm_page = 65_536 / 8;
    let region = SharedRegion::new(words_per_wasm_page * 2).expect("shared region");
    let clone = region.clone();
    assert!(!region.is_guarded());
    assert_eq!(region.reservation_bytes(), 0);
    assert_eq!(region.guard_bytes(), 0);

    region.words()[0].set(42);
    region.words()[words_per_wasm_page * 2 - 1].set(99);
    assert_eq!(clone.words()[0].get(), 42);

    let released = region.release(0..words_per_wasm_page);
    assert_eq!(released, 0..words_per_wasm_page);
    assert_eq!(clone.words()[0].get(), 0);
    assert_eq!(clone.words()[words_per_wasm_page * 2 - 1].get(), 99);

    drop(region);
    // `clone` still keeps the mapping alive and usable.
    clone.words()[0].set(77);
    assert_eq!(clone.words()[0].get(), 77);
}

#[cfg(feature = "guard-pages")]
#[test]
fn shared_guarded_region_reads_writes_and_releases() {
    let words_per_wasm_page = 65_536 / 8;
    let region = SharedRegion::new_guarded(words_per_wasm_page * 2).expect("shared guarded");
    assert!(region.is_guarded());
    assert_eq!(region.reservation_bytes(), crate::GUARD_RESERVATION_BYTES);
    assert_eq!(region.guard_bytes(), crate::GUARD_SIZE_BYTES);

    region.words()[0].set(123);
    let clone = region.clone();
    assert_eq!(clone.words()[0].get(), 123);
    assert_eq!(region.release(0..words_per_wasm_page), 0..words_per_wasm_page);
    assert_eq!(clone.words()[0].get(), 0);
}
