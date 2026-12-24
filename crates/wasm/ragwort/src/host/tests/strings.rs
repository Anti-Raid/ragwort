//! Strings that the host makes and reads: inside the value word, in the arena, and outside it.

use super::support::{FUEL, Loader, runtime};
use crate::host::base::{Export, Kind, Word, records};
use crate::host::{Fault, PrintMode};

/// The heap of the runtimes of these tests.
const HEAP: u32 = 16 << 20;

/// Texts of every length around the ones where the place of the text changes: 7 bytes and 512.
fn texts() -> Vec<String> {
    let mut texts = vec!["\u{e9}t\u{e9}".to_string(), "\u{1f600}abc".to_string(), "\u{1f600}abcd".to_string(), "\u{e9}".repeat(300)];
    for len in (0..=25).chain(505..=520).chain([5_000, 70_000]) {
        let mut text = String::new();
        for index in 0..len {
            text.push(char::from(b'a' + (index % 26) as u8));
        }
        texts.push(text);
    }
    texts
}

#[test]
fn a_string_of_any_length_keeps_its_text() {
    let mut runtime = runtime(HEAP);
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    for text in texts() {
        let slot = host.push_string(&text).expect("room");
        assert_eq!(host.read_string(slot).expect("a string"), text);
        let value = host.base().slot(slot).expect("the string");
        assert_eq!(value.kind(), Kind::String);
        let read = value.text().expect("sound memory");
        if text.len() <= 512 {
            assert_eq!(read.expect("a text within reach"), text);
        } else {
            assert!(read.is_none(), "{} bytes are outside the arena", text.len());
        }
        // The runtime agrees on the length, and would make the same word for a short string.
        let string = value.word();
        let len = host.base_mut().call_status(Export::StringByteLen, &[string.bits()]).expect("a string");
        assert_eq!(len as usize, text.len());
        host.base_mut().write_scratch(text.as_bytes()).expect("room");
        let made = host.base_mut().call_value(Export::StringFromScratch, &[text.len() as u64]).expect("room").word();
        if text.len() <= 512 {
            assert_eq!(made, string, "{text}");
        }
        assert_eq!(Word::short_string(&text).is_some(), text.len() <= 7);
        host.base_mut().pop_args(1).expect("the string");
    }
}

#[test]
fn several_texts_become_strings_in_order() {
    let mut runtime = runtime(HEAP);
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let all = texts();
    let mut long = Vec::new();
    let mut short = Vec::new();
    for text in &all {
        if text.len() <= 7 {
            short.push(text.as_str());
        } else {
            long.push(text.as_str());
        }
    }
    let mut mixed: Vec<&str> = all.iter().map(String::as_str).collect();
    mixed.push("");
    // More short texts than fit the array on the host's side, and more texts than the stack segment has room for.
    let many_short = ["short"; 40];
    let many: Vec<String> = (0..5_000).map(|number| format!("text number {number}")).collect();
    let many: Vec<&str> = many.iter().map(String::as_str).collect();
    for texts in [&short[..], &long, &mixed, &many_short, &many, &[]] {
        let top = host.base().stack_top().expect("a stack");
        let first = host.push_strings(texts).expect("room");
        assert_eq!(first, top);
        assert_eq!(host.base().stack_top(), Ok(first.above(texts.len() as u32)));
        for (index, text) in texts.iter().enumerate() {
            let slot = first.above(index as u32);
            assert_eq!(host.read_string(slot).as_deref(), Ok(*text));
            if text.len() <= 512 {
                // The same word as the string that is made on its own.
                let alone = host.push_string(text).expect("room");
                assert_eq!(host.base().slot(slot).expect("a slot").word(), host.base().slot(alone).expect("a slot").word());
                host.base_mut().pop_to(alone).expect("the string");
            }
        }
        host.base_mut().pop_to(first).expect("the strings");
    }
}

#[test]
fn strings_that_cannot_be_made_leave_the_stack_alone() {
    let mut runtime = runtime(4 << 20);
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let kept = host.push_string("a text before it").expect("room");
    let top = host.base().stack_top();
    let large = "x".repeat(200 << 20);
    assert_eq!(host.push_strings(&["a first text", &large]), Err(Fault::OutOfMemory));
    // It fits the scratch buffer and not the heap of the program.
    let large = "x".repeat(5 << 20);
    assert_eq!(host.push_strings(&["a first text", &large]), Err(Fault::OutOfMemory));
    assert_eq!(host.base().stack_top(), top);
    // The runtime charges for the text, but not for texts that need no call.
    host.set_fuel(0).expect("a running runtime");
    assert_eq!(host.push_strings(&["a first text", "a second text"]), Err(Fault::OutOfFuel));
    assert_eq!(host.new_shape(&["id"]).err(), Some(Fault::OutOfFuel));
    assert_eq!(host.base().stack_top(), top);
    let short = host.push_strings(&["one", "two"]).expect("no call");
    assert_eq!(host.read_string(short.above(1)).as_deref(), Ok("two"));
    assert_eq!(host.read_string(kept).as_deref(), Ok("a text before it"));
}

/// The runtime's addresses are 32 bits wide, so the size of the lengths of this many texts does not fit one.
#[test]
fn a_number_of_texts_that_no_memory_holds_is_a_fault() {
    let mut runtime = runtime(HEAP);
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let host = host.base_mut();
    let len = u64::from(host.write_scratch_texts(&["a first text", "a second text"]).expect("room"));
    for count in [3, 100, 1 << 30, (1 << 30) + 2, u32::MAX] {
        assert_eq!(host.call_status(Export::StringsFromScratch, &[u64::from(count), len]), Err(Fault::OutOfRange), "{count}");
        assert_eq!(host.call_value(Export::ShapeFromScratch, &[u64::from(count), len]).err(), Some(Fault::OutOfRange), "{count}");
    }
    assert!(host.call_status(Export::StringsFromScratch, &[2, len]).is_ok());
}

#[test]
fn strings_made_together_live_through_collections() {
    let mut runtime = runtime(4 << 20);
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let kept = host.push_strings(&["the first kept text", "short", "the last kept text"]).expect("room");
    // Garbage of several times the heap.
    for round in 0..3_000 {
        let first = format!("{round} {}", "a".repeat(400));
        let last = format!("{round} {}", "b".repeat(4_000));
        let made = host.push_strings(&[&first, "short", &last]).expect("room");
        assert_eq!(host.read_string(made).as_deref(), Ok(first.as_str()));
        assert_eq!(host.read_string(made.above(2)).as_deref(), Ok(last.as_str()));
        host.base_mut().pop_to(made).expect("the strings");
    }
    host.base_mut().call_status(Export::CollectInStep, &[]).expect("a collection");
    for (index, text) in ["the first kept text", "short", "the last kept text"].into_iter().enumerate() {
        assert_eq!(host.read_string(kept.above(index as u32)).as_deref(), Ok(text));
    }
}

#[test]
fn a_table_holds_the_strings_of_the_host() {
    let mut loader = Loader::bare(HEAP);
    let lib = loader.last("(rg/intr make-table)");
    {
        let mut step = loader.runtime.step().expect("a step");
        let mut host = step.host().expect("memory");
        let table = host.push_root(&lib).expect("room");
        for text in ["name", "a longer name"] {
            let key = host.push_string(text).expect("room");
            host.table_set(table, key, key).expect("room");
        }
    }
    let printed = loader.print(&lib, PrintMode::Write);
    assert!(printed.contains("\"name\"") && printed.contains("\"a longer name\""), "{printed}");
}

#[test]
fn short_strings_and_reads_in_place_need_no_call() {
    let mut runtime = runtime(HEAP);
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let flat = host.push_string("twelve bytes").expect("room");
    let long = host.push_string(&"long".repeat(200)).expect("room");
    // The runtime charges for each byte of text that it handles, so without fuel only its own work fails.
    host.set_fuel(0).expect("a running runtime");
    let short = host.push_string("seven b").expect("no call");
    assert_eq!(host.read_string(short).as_deref(), Ok("seven b"));
    assert_eq!(host.read_string(flat).as_deref(), Ok("twelve bytes"));
    assert_eq!(host.read_string(long), Err(Fault::OutOfFuel));
    assert_eq!(host.push_string("twelve bytes"), Err(Fault::OutOfFuel));
}

#[test]
fn a_value_that_is_no_string_has_no_text() {
    let mut runtime = runtime(HEAP);
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    let table = host.push_table().expect("room");
    let number = host.base_mut().push_args(&[super::support::fixnum(5)]).expect("room");
    for slot in [table, number] {
        assert!(host.base().slot(slot).expect("a slot").text().expect("sound memory").is_none());
        assert_eq!(host.read_string(slot), Err(Fault::WrongType));
        assert_eq!(host.load_problem(slot), Err(Fault::WrongType));
        assert_eq!(host.error_message(slot).err(), Some(Fault::WrongType));
        assert_eq!(host.error_irritants(slot).err(), Some(Fault::WrongType));
    }
    assert_eq!(host.read_strings(number), Ok(Vec::new()), "the end of a list");
}

#[test]
fn the_scratch_window_follows_the_buffer() {
    let mut runtime = runtime(HEAP);
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let host = host.base_mut();
    for len in [10, 1_000, 100, 200_000, 3] {
        let text = "x".repeat(len);
        host.write_scratch(text.as_bytes()).expect("room");
        let window = host.view_record::<records::Scratch>().expect("sound memory");
        let (base, room) = (window.base(), window.len());
        assert!(room as usize >= len, "{room} bytes for {len}");
        assert_eq!(host.scratch(len as u32).expect("the buffer"), text.as_bytes());
        assert_eq!(host.scratch(room + 1), Err(Fault::OutOfRange));
        // A call that needs no more room leaves the buffer where it is.
        assert_eq!(host.call(Export::ScratchReserve, &[u64::from(room)]), Ok(u64::from(base)));
        let after = host.view_record::<records::Scratch>().expect("sound memory");
        assert_eq!((after.base(), after.len()), (base, room));
    }
}

#[test]
fn a_string_that_is_not_utf8_is_a_fault() {
    let mut runtime = runtime(HEAP);
    let mut step = runtime.step().expect("a step");
    let host = step.host().expect("memory");
    // 0xFF is in no UTF-8 text.
    let broken = Word::from_bits(Word::short_string("a").expect("a short text").bits() | 0xFF << 8);
    assert_eq!(host.base().value(broken).expect("memory").text().err(), Some(Fault::Malformed));
}

#[test]
fn a_text_that_the_heap_has_no_room_for_is_a_fault() {
    let mut runtime = runtime(HEAP);
    let mut step = runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let start = host.base().view().expect("memory").from(0).expect("memory")[..64].to_vec();
    assert_eq!(host.push_string(&"x".repeat(200 << 20)), Err(Fault::OutOfMemory));
    // Nothing was written at address 0, which stands for the failure.
    assert_eq!(host.base().view().expect("memory").from(0).expect("memory")[..64], start[..]);
    let kept = host.push_string("a text after it").expect("room");
    assert_eq!(host.read_string(kept).as_deref(), Ok("a text after it"));
}
