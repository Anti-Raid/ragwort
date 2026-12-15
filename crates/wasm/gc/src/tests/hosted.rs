//! Host strings on a native build, which has no host: every read of a host's text fails. An operation that succeeds read no text.

use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::Value;

use crate::abi::*;
use crate::hosted::host_text_area;
use crate::{ERROR_SENTINEL, OK};

fn fix(number: i64) -> u64 {
    Value::fixnum(number).expect("a fixnum").to_bits()
}

/// Calls the intrinsic `name` on `args` through the running segment.
fn call(name: &str, args: &[u64]) -> u64 {
    let number = u32::from(Intrinsic::find(name).expect("an intrinsic").to_u16());
    for arg in args {
        assert!(crate::coroutines::push(*arg) >= 0);
    }
    gc_intrinsic(number, args.len() as u32)
}

/// The length, `eq?`, a shared part of ASCII text and storing the string read no text. Reading it fails, and so does every later
/// read, while the lengths stay those the host gave.
#[test]
fn a_host_string_is_read_only_for_its_characters() {
    assert_eq!(gc_init(16 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let text = gc_make_host_string(7, 100, 100);
    assert_ne!(text, ERROR_SENTINEL);
    assert_eq!(call("string-length", &[text]), fix(100));
    assert_eq!(call("string-byte-length", &[text]), fix(100));
    assert_eq!(call("eq?", &[text, text]), Value::TRUE.to_bits());
    let part = call("substring", &[text, fix(10), fix(90)]);
    assert_ne!(part, ERROR_SENTINEL);
    assert_eq!(call("string-length", &[part]), fix(80));
    assert_eq!(gc_string_host_text(part), 7);
    assert_eq!(host_text_area(), (10, 80));
    let table = gc_make_table();
    assert_eq!(gc_table_set(table, fix(1), text), OK);
    assert_eq!(crate::last_error(), OK as u32);

    assert_eq!(call("string-upcase", &[text]), ERROR_SENTINEL);
    assert_ne!(crate::last_error(), OK as u32);
    assert_eq!(call("string-length", &[text]), fix(100));
    assert_eq!(call("string->symbol", &[text]), ERROR_SENTINEL);
    assert_eq!(gc_end_step(), OK);
    crate::reset();
}

/// A part of text that is not ASCII needs the characters to find its bytes, so it reads the text.
#[test]
fn a_part_of_text_that_is_not_ascii_reads_it() {
    assert_eq!(gc_init(16 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let text = gc_make_host_string(8, 200, 100);
    assert_ne!(text, ERROR_SENTINEL);
    assert_eq!(call("string-length", &[text]), fix(100));
    assert_eq!(call("substring", &[text, fix(0), fix(70)]), ERROR_SENTINEL);
    assert_eq!(gc_end_step(), OK);
    crate::reset();
}

/// Counts that no UTF-8 text has make no string, and the handle goes back at once. A collected string gives its handle back.
#[test]
fn the_handle_of_a_host_string_goes_back() {
    assert_eq!(gc_init(16 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_make_host_string(9, 10, 20), ERROR_SENTINEL);
    assert_eq!(gc_dead_handle(), 9);
    assert_eq!(gc_string_host_text(fix(3)), 0);
    assert_eq!(crate::last_error(), OK as u32);
    assert_ne!(gc_make_host_string(10, 64, 64), ERROR_SENTINEL);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    assert_eq!(gc_dead_handle(), 10);
    crate::reset();
}
