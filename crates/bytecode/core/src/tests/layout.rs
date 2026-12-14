use ragwort_common_core::layout::Key;

use super::*;

#[test]
fn a_kind_run_starts_wherever_the_kind_changes() {
    let descriptor = descriptor();
    let runs = descriptor.all(Key::KindOfTypes);
    assert_eq!(runs.first().map(|run| run >> 8), Some(0));
    for number in 0..=KIND_TYPES {
        let mut kind = None;
        for &run in &runs {
            if run >> 8 <= u64::from(number) {
                kind = Some((run & 0xFF) as u8);
            }
        }
        assert_eq!(kind, Some(kind_of_type(number).number()), "type {number}");
    }
}
