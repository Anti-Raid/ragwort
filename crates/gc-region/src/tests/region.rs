use std::ops::Range;

use super::Region;

/// The length of the regions that the tests fill. Miri checks every word, so it gets fewer.
const WORDS: usize = if cfg!(miri) { 1 << 12 } else { 1 << 20 };
/// The words that `released_words_stay_usable` releases.
const RELEASED: Range<usize> = if cfg!(miri) { 100..3900 } else { 1000..900_000 };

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

/// Released words stay usable: they read as zero or as before, and take new writes.
#[test]
fn released_words_stay_usable() {
    let mut region = Region::new(WORDS).unwrap();
    for (i, w) in region.words().iter().enumerate() {
        w.set(i as u64);
    }
    region.release(RELEASED);
    let words = region.words();
    for (i, w) in words.iter().enumerate() {
        let v = w.get();
        if RELEASED.contains(&i) {
            assert!(v == 0 || v == i as u64);
        } else {
            assert_eq!(v, i as u64);
        }
    }
    words[WORDS / 2].set(1);
    assert_eq!(words[WORDS / 2].get(), 1);
}

#[test]
fn odd_ranges_are_harmless() {
    let mut region = Region::new(4096).unwrap();
    region.words()[0].set(1);
    #[allow(clippy::reversed_empty_ranges)]
    region.release(10..5);
    region.release(0..1);
    region.release(4000..usize::MAX);
    region.release(usize::MAX - 1..usize::MAX);
    assert_eq!(region.words()[0].get(), 1);
    assert!(Region::new(0).is_some_and(|r| r.is_empty()));
}

/// A release returns memory to the system, so the memory that the process holds drops.
#[cfg(all(feature = "mmap", unix))]
#[cfg_attr(miri, ignore = "reads the memory that the system counts as held")]
#[test]
fn release_gives_memory_back() {
    use crate::mmap::held_bytes;
    const LEN: usize = 32 << 20;
    let mut region = Region::new(LEN / 8).unwrap();
    region.words().iter().step_by(512).for_each(|w| w.set(1));
    let touched = held_bytes();
    region.release(0..LEN / 8);
    let released = held_bytes();
    assert!(touched.saturating_sub(released) > LEN / 2, "{touched} -> {released} bytes held");
    // Writing to the pages again commits them again.
    region.words().iter().step_by(512).for_each(|w| w.set(2));
    assert!(held_bytes() > released + LEN / 2);
}
