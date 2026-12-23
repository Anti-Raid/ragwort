//! Host strings on a native build, which has no host: every read of a host's text fails. An operation that succeeds read no text.

use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::Value;

use crate::abi::*;
use crate::hosted::host_text_area;
use crate::test_ops::set_root;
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

/// Copying a host string to the scratch buffer reads its text, so it reports the failed read. The next copy is not affected.
#[test]
fn a_host_string_that_cannot_be_read_is_not_copied_out() {
    assert_eq!(gc_init(16 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    let text = gc_make_host_string(7, 1000, 1000);
    assert!(gc_string_to_scratch(text) < 0);
    assert_ne!(crate::last_error(), OK as u32);
    let own = call("make-string", &[fix(1000), Value::char('x').to_bits()]);
    assert_eq!(gc_string_to_scratch(own), 1000);
    assert_eq!(crate::last_error(), OK as u32);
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

/// Host strings that nothing holds make room for the next one, and each handle comes back once.
#[test]
fn host_strings_fit_once_garbage_is_freed_and_give_each_handle_back_once() {
    const COUNT: u64 = 40;
    assert_eq!(gc_init(8 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    for handle in 1..=COUNT {
        // Between the large strings, a little garbage on the pages.
        for _ in 0..5000 {
            assert_ne!(gc_cons(fix(1), fix(2)), ERROR_SENTINEL);
        }
        assert_ne!(gc_make_host_string(handle, 3 << 20, 3 << 20), ERROR_SENTINEL, "string {handle}");
    }
    // One that never fits gives its handle back too.
    assert_eq!(gc_make_host_string(COUNT + 1, 9 << 20, 9 << 20), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), crate::ERR_OUT_OF_MEMORY as u32);
    assert_eq!(gc_end_step(), OK);
    assert_eq!(gc_collect(), OK);
    let mut dead = Vec::new();
    loop {
        let handle = gc_dead_handle();
        if handle == 0 {
            break;
        }
        dead.push(handle);
    }
    dead.sort_unstable();
    assert_eq!(dead, (1..=COUNT + 1).collect::<Vec<_>>());
    crate::reset();
}

/// An external keeps the bit of its index while it is in use, however often making one collects first.
#[test]
fn an_external_keeps_its_index_through_a_second_try() {
    const INDEXED: u32 = ragwort_wasm_layout::EXTERNAL_INDEXED;
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_grow_external_marks(128), OK);
    for number in 0..200_000 {
        let made = gc_make_external(INDEXED, number % 128);
        assert_ne!(made, ERROR_SENTINEL, "external {number}");
        set_root(0, made);
        assert!(crate::with_arena_mut(false, |rt| rt.arena.is_index_marked(number % 128)), "external {number}");
    }
    assert!(crate::with_arena_mut(0, |rt| rt.arena.mark_window().cycles.get()) > 0, "a full collection ran");
    assert_eq!(gc_end_step(), OK);
    crate::reset();
}

/// If making the object fails after it took the handle, the handle goes back once and the call fails. A second try would use a
/// handle that the host has freed.
#[test]
fn a_failure_after_an_object_took_its_handle_is_not_tried_again() {
    for allocations in 0..4 {
        for case in ["string", "table", "vector"] {
            assert_eq!(gc_init(8 << 20, 1), OK);
            assert_eq!(gc_begin_step(), OK);
            // The builtin types of the object are made now, so only the object itself is left to allocate.
            assert_ne!(make_held(case, 1), ERROR_SENTINEL);
            crate::with_arena_mut((), |rt| {
                std::rc::Rc::get_mut(&mut rt.arena).expect("the only owner").fail_after(Some(allocations));
            });
            let made = make_held(case, 2);
            crate::with_arena_mut((), |rt| {
                std::rc::Rc::get_mut(&mut rt.arena).expect("the only owner").fail_after(None);
            });
            if made != ERROR_SENTINEL {
                set_root(0, made);
            }
            // The step may fail after the injected failure. The collection runs either way.
            gc_end_step();
            gc_collect();
            let mut returned = 0;
            loop {
                match gc_dead_handle() {
                    0 => break,
                    2 => returned += 1,
                    _ => {}
                }
            }
            assert_eq!(returned, u32::from(made == ERROR_SENTINEL), "{case}, {allocations} allocations");
            crate::reset();
            while gc_dead_handle() != 0 {}
        }
    }
}

/// Makes an object of the kind `case` that holds the host's `handle`.
fn make_held(case: &str, handle: u64) -> u64 {
    match case {
        "string" => gc_make_host_string(handle, 1000, 1000),
        "table" => gc_make_host_table(handle, Value::FALSE.to_bits(), 0, 0, 0),
        "vector" => gc_make_host_vector(handle, 10, 0, 0, 0),
        _ => gc_make_external(1, handle),
    }
}
