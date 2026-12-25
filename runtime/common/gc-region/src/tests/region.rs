use super::Region;

/// The length of the regions that the tests fill. Miri checks every word, so it gets fewer.
const WORDS: usize = if cfg!(miri) { 1 << 12 } else { 1 << 20 };

#[test]
fn words_start_zeroed_and_hold_writes() {
    let region = Region::new(WORDS).unwrap();
    let words = region.words();
    assert_eq!(words.len(), WORDS);
    assert!(words.iter().step_by(512).all(|w| w.get() == 0));
    words[WORDS - 7].set(7);
    assert_eq!(region.words()[WORDS - 7].get(), 7);
}

/// Two views of the words can be alive at once, and each sees the other's writes.
#[test]
fn views_share_the_words() {
    let region = Region::new(4096).unwrap();
    let (first, second) = (region.words(), region.words());
    first[100].set(3);
    assert_eq!(second[100].get(), 3);
    second[4095].set(9);
    assert_eq!(first[4095].get(), 9);
}

#[test]
fn an_empty_region_has_no_words() {
    assert!(Region::new(0).is_some_and(|region| region.words().is_empty()));
}
