use ragwort_common_types::gc::Value;
use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_core::kind::Kind;
use ragwort_common_core::Fault;

use crate::test_ops::*;
use crate::abi::*;
use crate::{ERR_DUPLICATE, ERR_IMMUTABLE, ERR_INVALID_ARG, ERR_NO_FIELD, ERR_NOT_FOUND, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERR_TYPE, ERROR_SENTINEL, OK, with_arena_mut};

fn fix(n: i64) -> u64 {
    Value::fixnum(n).expect("fixnum").to_bits()
}

/// Returns the symbol `name`.
fn sym(name: &str) -> u64 {
    write_text(name);
    gch_intern_from_scratch(name.len() as u32)
}

/// Makes a string of `text` through a bytevector.
fn string(text: &str) -> u64 {
    let bytes = make_bytevector(text.len() as u32, 0);
    for (index, byte) in text.bytes().enumerate() {
        assert_eq!(bytevector_set(bytes, index as u32, u32::from(byte)), OK);
    }
    string_from_bv(bytes, 0, text.len() as u32)
}

/// Calls the intrinsic `name` on `args` through the running segment.
fn call(name: &str, args: &[u64]) -> u64 {
    intrinsic(name, args)
}

/// Returns the fault of the last call, by its name in [`Fault::KINDS`].
fn last_fault() -> Option<&'static str> {
    let kind = gch_last_fault();
    if kind < 0 {
        return None;
    }
    Some(Fault::KINDS[kind as usize])
}

/// Returns the name of `fault` in [`Fault::KINDS`].
fn kind_name(fault: Fault) -> &'static str {
    Fault::KINDS[fault.kind()]
}

/// Makes a list of `items`.
fn list(items: &[u64]) -> u64 {
    let mut made = Value::NULL.to_bits();
    for item in items.iter().rev() {
        made = gc_cons(*item, made);
    }
    made
}

/// Returns the symbol `name`.
fn symbol(name: &str) -> u64 {
    call("string->symbol", &[string(name)])
}

/// Returns the number of the fault kind `name`.
fn kind_number(name: &str) -> u32 {
    Fault::KINDS.iter().position(|known| *known == name).expect("a fault kind") as u32
}

/// Returns the status with which the runtime refuses an error object of `kind`, `irritants` and `calls`.
fn refused(kind: u32, irritants: u64, calls: u64) -> i32 {
    assert_eq!(gch_make_error_object(kind, Value::VOID.to_bits(), irritants, calls), ERROR_SENTINEL);
    crate::last_error() as i32
}

#[test]
fn a_host_makes_error_objects_of_any_kind_a_guard_can_see() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    let (no, void, empty) = (Value::FALSE.to_bits(), Value::VOID.to_bits(), list(&[]));
    let (procedure, file) = (symbol("f"), string("a.rg"));
    let gap = list(&[no, string("(...tail calls...)"), no]);
    let calls = list(&[list(&[procedure, file, fix(3)]), gap, list(&[no, no, no])]);
    let irritants = list(&[fix(1), symbol("two")]);
    let made = gch_make_error_object(kind_number("wrong-type"), string("not a row"), irritants, calls);
    assert_eq!(gch_error_kind(made), kind_number("wrong-type") as i32);
    assert_eq!(call("equal?", &[gch_error_message(made), string("not a row")]), Value::TRUE.to_bits());
    assert_eq!(call("equal?", &[gc_error_irritants(made), irritants]), Value::TRUE.to_bits());
    assert_eq!(gcc_error_who(made), no);
    // The calls read back as they were given, a gap included.
    assert_eq!(call("equal?", &[gcc_error_traceback(made), calls]), Value::TRUE.to_bits());
    // A void message stands for the kind's own words.
    let made = gch_make_error_object(kind_number("divide-by-zero"), void, empty, empty);
    assert_eq!(call("equal?", &[call("error-object-message", &[made]), string("division by zero")]), Value::TRUE.to_bits());

    let error = kind_number("error");
    assert_eq!(refused(Fault::KINDS.len() as u32, empty, empty), ERR_OUT_OF_BOUNDS);
    for kind in ["malformed", "out-of-memory", "finished", "out-of-fuel", "cancelled"] {
        assert_eq!(refused(kind_number(kind), empty, empty), ERR_OUT_OF_BOUNDS, "{kind}");
    }
    assert_eq!(refused(error, gc_cons(fix(1), fix(2)), empty), ERR_TYPE);
    assert_eq!(refused(error, empty, fix(5)), ERR_TYPE);
    let malformed = [
        fix(5),
        list(&[procedure]),
        list(&[procedure, file, fix(1), fix(2)]),
        list(&[file, file, fix(1)]),
        list(&[procedure, procedure, fix(1)]),
        list(&[procedure, file, procedure]),
    ];
    for (index, bad) in malformed.into_iter().enumerate() {
        assert_eq!(refused(error, empty, list(&[bad])), ERR_TYPE, "{index}");
    }
    for line in [0, -1, 1 << 32] {
        assert_eq!(refused(error, empty, list(&[list(&[procedure, file, fix(line)])])), ERR_OUT_OF_BOUNDS, "{line}");
    }
    let long = string(&"a".repeat(4097));
    assert_eq!(refused(error, empty, list(&[list(&[procedure, long, fix(1)])])), ERR_OUT_OF_BOUNDS);
}

/// A host may handle a failed call and go on, so the arguments noted for the next raise must neither go stale nor be blamed
/// for a later failure.
#[test]
fn the_arguments_of_a_failed_call_stay_valid_until_it_is_forgotten() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    // Only the noted failure holds the vector, while garbage takes the place of every dead one.
    let vector = make_vector(100, fix(77));
    assert_eq!(call("+", &[vector, fix(1)]), ERROR_SENTINEL);
    for _ in 0..20_000 {
        assert_ne!(make_vector(100, fix(1)), ERROR_SENTINEL);
    }
    assert_eq!((vector_ref(vector, 0), vector_ref(vector, 99)), (fix(77), fix(77)));
    // A host that reads the fault has handled the failure.
    assert_eq!(call("+", &[vector, fix(1)]), ERROR_SENTINEL);
    assert_eq!(last_fault(), Some(kind_name(Fault::WrongType)));
    assert!(crate::intrinsics::take_origin(Fault::WrongType).is_none());
    // Objects may move in a collection between two runs.
    assert_eq!(call("+", &[vector, fix(1)]), ERROR_SENTINEL);
    assert_eq!(gch_collect(), OK);
    assert!(crate::intrinsics::take_origin(Fault::WrongType).is_none());
}

#[test]
fn calls_that_cannot_run_are_refused_and_pop_their_arguments() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    // Fewer slots than arguments: nothing is popped.
    assert_eq!(run("car", 1), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_BOUNDS as u32);
    assert_eq!(last_fault(), None);
    // A count that the arity refuses, including an odd count for `table`.
    assert_eq!(call("car", &[fix(1), fix(2)]), ERROR_SENTINEL);
    assert_eq!(last_fault(), Some(kind_name(Fault::Arity)));
    assert_eq!(crate::coroutines::depth(), 0);
    assert_eq!(call("table", &[fix(1), fix(2), fix(3)]), ERROR_SENTINEL);
    assert_eq!(last_fault(), Some(kind_name(Fault::Arity)));
    let table = call("table", &[fix(1), fix(2)]);
    assert_eq!(call("table-ref", &[table, fix(1), Value::FALSE.to_bits()]), fix(2));
    // A fault of the operation itself.
    assert_eq!(call("car", &[fix(1)]), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_TYPE as u32);
    assert_eq!(last_fault(), Some(kind_name(Fault::WrongType)));
    assert_eq!(crate::coroutines::depth(), 0);
    let pair = call("cons", &[fix(1), fix(2)]);
    assert_eq!(call("car", &[pair]), fix(1));
    assert_eq!(last_fault(), None);
    gch_reset();
}

#[test]
fn operations_spend_the_shared_allowance() {
    assert_eq!(gch_init(16 << 20, 1, 1), OK);
    assert_eq!(gch_set_work(u64::MAX / 4), OK);
    let text = string(&"x".repeat(100_000));
    let before = gch_work_left();
    // Upcasing copies every character.
    let upper = call("string-upcase", &[text]);
    assert_ne!(upper, ERROR_SENTINEL);
    assert_eq!(call("string-length", &[upper]), fix(100_000));
    let spent = before - gch_work_left();
    assert!(spent >= 100_000, "spent only {spent}");
    // An allowance too small for the copy runs out, and is spent.
    assert_eq!(gch_set_work(PER_FUEL * 10 + 7), OK);
    assert_eq!(call("string-upcase", &[text]), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_WORK as u32);
    assert_eq!(gch_work_left(), 0);
    assert_eq!(crate::coroutines::depth(), 0);
    gch_reset();
}

/// Makes a list of the fixnums `numbers`.
fn list_of(numbers: &[i64]) -> u64 {
    let mut list = Value::NULL.to_bits();
    for number in numbers.iter().rev() {
        list = gc_cons(fix(*number), list);
    }
    list
}

#[test]
fn a_spread_call_spreads_its_list_onto_the_stack_then_calls_the_intrinsic() {
    assert_eq!(gch_init(16 << 20, 1, 1), OK);
    assert_eq!(gch_set_work(u64::MAX / 4), OK);
    // `(rg/intr/apply + 1 '(2 3 4))`: the list's items take its slot, then `+` runs on all of them.
    assert!(crate::coroutines::push(fix(1)) >= 0);
    assert!(crate::coroutines::push(list_of(&[2, 3, 4])) >= 0);
    assert_eq!(gcc_stack_spread(2), 4);
    assert_eq!(crate::coroutines::depth(), 4);
    assert_eq!(run("+", 4), fix(10));
    assert_eq!(crate::coroutines::depth(), 0);
    // The irritants of a failing operation are the arguments it got: the list's elements in its place.
    assert!(crate::coroutines::push(fix(1)) >= 0);
    let mixed = gc_cons(fix(2), gc_cons(Value::TRUE.to_bits(), Value::NULL.to_bits()));
    assert!(crate::coroutines::push(mixed) >= 0);
    assert_eq!(gcc_stack_spread(2), 3);
    assert_eq!(run("+", 3), ERROR_SENTINEL);
    let origin = crate::intrinsics::take_origin(Fault::WrongType).expect("the failure's origin");
    assert_eq!(last_fault(), Some(kind_name(Fault::WrongType)));
    // Reading the fault forgets it.
    assert_eq!(last_fault(), None);
    assert_eq!(origin.1, vec![fix(1), fix(2), Value::TRUE.to_bits()]);
    assert_eq!(crate::coroutines::depth(), 0);
    // An improper list, or a last argument that is no list, is refused without spreading. The spread pops the slots that the
    // caller pushed, and its error is the refused fault (`-1`) in the last-error word.
    for last in [gc_cons(fix(2), fix(3)), fix(9)] {
        assert!(crate::coroutines::push(fix(1)) >= 0);
        assert!(crate::coroutines::push(last) >= 0);
        assert_eq!(gcc_stack_spread(2), -1);
        assert_eq!(crate::coroutines::depth(), 0);
        assert_eq!(crate::last_error() as i32, -1);
    }
    // Spreading charges one unit of work for each item.
    let long: Vec<i64> = (0..200_000).collect();
    let list = list_of(&long);
    assert!(crate::coroutines::push(list) >= 0);
    let before = gch_work_left();
    assert_eq!(gcc_stack_spread(1), 200_000);
    assert!(before - gch_work_left() >= 200_000, "spent only {}", before - gch_work_left());
    crate::coroutines::pop(200_000);
    // An allowance too small for the walk runs out before anything is spread.
    assert_eq!(gch_set_work(PER_FUEL * 10 + 7), OK);
    assert!(crate::coroutines::push(list) >= 0);
    assert!(gcc_stack_spread(1) < 0);
    assert_eq!(crate::last_error(), ERR_OUT_OF_WORK as u32);
    assert_eq!(crate::coroutines::depth(), 0);
    gch_reset();
}

#[test]
fn collections_between_calls_keep_the_stack() {
    assert_eq!(gch_init(1 << 20, 1, 1), OK);
    crate::stress_collections(true);
    let majors = gch_majors();
    let mut list = Value::NULL.to_bits();
    for item in 0..200 {
        list = call("cons", &[fix(item), list]);
        assert_ne!(list, ERROR_SENTINEL);
        assert_eq!(crate::coroutines::depth(), 0);
        // Between calls the list lives only in a root.
        set_root(0, list);
    }
    assert!(gch_majors() > majors, "no collection ran");
    crate::stress_collections(false);
    assert_eq!(call("length", &[list]), fix(200));
    assert_eq!(call("car", &[list]), fix(199));
    gch_reset();
}

#[test]
fn wasm_backend_intrinsics_classify_wasm_closures_continuations_and_coroutines() {
    assert_eq!(gch_init(4 << 20, 8, 1), OK);
    assert_eq!(gch_set_work(u64::MAX / 4), OK);

    let cl = gcc_make_closure(1, 0, 0);
    let co = gc_make_coroutine(cl, 0);
    assert_ne!(co, ERROR_SENTINEL);
    let cont = with_arena_mut(ERROR_SENTINEL, |rt| {
        rt.arena.mutate(|mc| {
            let kind = ragwort_wasm_layout::ContinuationKind::Full as u32;
            let made = crate::WasmContinuation::new(mc, Value::NULL, Value::NULL, Value::FALSE, Value::NULL, 0, 0, 0, kind, false, 0, Value::NULL)
            .expect("allocate continuation");
            Value::object(mc, made).to_bits()
        })
    });
    let t = Value::TRUE.to_bits();
    let f = Value::FALSE.to_bits();
    let type_name = |v: u64| call("symbol->string", &[call("type-of", &[v])]);

    // `type-of` and `kind-index`
    assert_eq!(call("string=?", &[type_name(cl), string("procedure")]), t);
    assert_eq!(call("string=?", &[type_name(cont), string("procedure")]), t);
    assert_eq!(call("string=?", &[type_name(co), string("coroutine")]), t);
    assert_eq!(call("kind-index", &[cl]), fix(i64::from(Kind::Procedure.number())));
    assert_eq!(call("kind-index", &[co]), fix(i64::from(Kind::Coroutine.number())));

    // `procedure?`, `coroutine?`, `continuation?` through their exports
    assert_eq!(call("procedure?", &[cl]), t);
    assert_eq!(call("procedure?", &[cont]), t);
    assert_eq!(call("procedure?", &[co]), f);
    assert_eq!(call("coroutine?", &[co]), t);
    assert_eq!(call("coroutine?", &[cl]), f);
    assert_eq!(call("continuation?", &[cont]), t);
    assert_eq!(call("continuation?", &[cl]), f);
    assert_eq!(call("continuation?", &[co]), f);

    gch_reset();
}

#[test]
fn a_call_that_runs_out_of_memory_pays_for_the_collection_of_its_second_try() {
    assert_eq!(gch_init(8 << 20, 1, 1), OK);
    // 100,000 live pairs, which each collection traces.
    let mut list = Value::NULL.to_bits();
    for item in 0..100_000 {
        list = gc_cons(fix(item), list);
        assert_ne!(list, ERROR_SENTINEL);
        set_root(0, list);
    }
    // Ten times the limit never fits.
    let len: u32 = 10 << 20;
    assert_eq!(gch_set_work(u64::MAX / 4), OK);
    let before = gch_work_left();
    assert_eq!(call("make-vector", &[fix(i64::from(len)), fix(0)]), ERROR_SENTINEL);
    assert_eq!(last_fault(), Some(kind_name(Fault::OutOfMemory)));
    let paid = before - gch_work_left() - 2 * u64::from(len);
    assert!(paid >= 100_000 * 24, "paid only {paid} for the collection");
    // An allowance that covers the first try alone runs out.
    assert_eq!(gch_set_work(u64::from(len) + 1000), OK);
    assert_eq!(call("make-vector", &[fix(i64::from(len)), fix(0)]), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_WORK as u32);
    gch_reset();
}

#[test]
fn a_shaped_table_takes_the_slots_on_the_stack() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    assert!(crate::coroutines::push(fix(7)) >= 0);
    let shape = shape_of(&[fix(1), fix(2), fix(3)]);
    assert_eq!(gch_set_work(1_000), OK);
    let table = shaped_table(shape, &[fix(10), fix(20), fix(30)]);
    for key in 1..4 {
        assert_eq!(gch_table_get(table, fix(key)), fix(10 * key));
    }
    assert_eq!((crate::coroutines::depth(), gch_work_left()), (1, 997));
    // A failure pops the slots too.
    let numbers: Vec<u64> = (0..65).map(fix).collect();
    assert_eq!((shaped_table(shape, &numbers), crate::last_error()), (ERROR_SENTINEL, ERR_OUT_OF_BOUNDS as u32));
    assert_eq!((shaped_table(table, &[fix(1)]), crate::last_error()), (ERROR_SENTINEL, ERR_TYPE as u32));
    assert_eq!(crate::coroutines::depth(), 1);
    // A key without a value is absent.
    let short = shaped_table(shape, &[fix(10), fix(20)]);
    assert_eq!((gch_table_get(short, fix(2)), gch_table_len(short)), (fix(20), 2));
    assert_eq!((gch_table_get(short, fix(3)), crate::last_error()), (ERROR_SENTINEL, ERR_NOT_FOUND as u32));
    assert_eq!(crate::coroutines::depth(), 1);
    // More slots than there are: the stack stays as it is.
    assert_eq!((gch_shaped_table(shape, 3), crate::last_error()), (ERROR_SENTINEL, ERR_OUT_OF_BOUNDS as u32));
    assert_eq!(crate::coroutines::depth(), 1);
}

#[test]
fn one_text_in_the_scratch_buffer_is_charged_once() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    let long = "x".repeat(5_000);
    for text in ["short", "a text of the arena", &long] {
        let len = text.len() as u32;
        write_text(text);
        // The first lookup makes the symbol, and the second one finds it.
        for made in [gch_string_from_scratch, gch_intern_from_scratch, gch_intern_from_scratch] {
            assert_eq!(gch_set_work(100_000), OK);
            assert_ne!(made(len), ERROR_SENTINEL);
            assert_eq!(100_000 - gch_work_left(), u64::from(len));
        }
        assert_eq!(gch_set_work(100_000), OK);
        assert_ne!(gch_bytevector_from_scratch(len, 0), ERROR_SENTINEL);
        assert_eq!(100_000 - gch_work_left(), u64::from(len));
        assert_eq!(gch_set_work(u64::from(len) - 1), OK);
        assert_eq!((gch_string_from_scratch(len), crate::last_error()), (ERROR_SENTINEL, ERR_OUT_OF_WORK as u32));
    }
    gch_reset();
}

#[test]
fn names_in_the_scratch_buffer_make_a_shape() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    let names = ["id", "a much longer name", "", "\u{e9}t\u{e9}"];
    let mut keys = Vec::new();
    for name in names {
        write_text(name);
        keys.push(gch_intern_from_scratch(name.len() as u32));
    }
    let (count, len) = write_texts(&names);
    assert_eq!(gch_set_work(1_000), OK);
    let shape = gch_shape_from_scratch(count, len);
    assert_eq!(gch_work_left(), 1_000 - u64::from(len));
    assert_eq!(shape_of(&keys), shape);
    keys.reverse();
    assert_ne!(shape_of(&keys), shape);
    let (count, len) = write_texts(&[]);
    assert_eq!(gch_shape_from_scratch(count, len), shape_of(&[]));

    let many: Vec<String> = (0..65).map(|number| format!("key-{number}")).collect();
    let many: Vec<&str> = many.iter().map(String::as_str).collect();
    for (names, status) in [(&["a", "b", "a"][..], ERR_DUPLICATE), (&many[..], ERR_OUT_OF_BOUNDS)] {
        let (count, len) = write_texts(names);
        assert_eq!((gch_shape_from_scratch(count, len), crate::last_error()), (ERROR_SENTINEL, status as u32));
    }
    let (count, len) = write_texts(&many[..64]);
    assert_ne!(gch_shape_from_scratch(count, len), ERROR_SENTINEL);
}

#[test]
fn names_in_the_scratch_buffer_make_a_table_type() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    let no = Value::FALSE.to_bits();
    let (first, second) = (sym("id"), sym("a much longer name"));
    let (count, len) = write_texts(&["kind", "id", "a much longer name"]);
    let kind = gch_table_type(count, len, 0b10, no);
    let made = shaped_table(kind, &[fix(1), fix(2)]);
    assert!(is_of_type(made, kind));
    assert_eq!((gch_table_set(made, first, fix(5)), gch_table_set(made, second, fix(5))), (-ERR_IMMUTABLE, OK));
    assert_eq!((gch_table_get(made, first), gch_table_get(made, second)), (fix(1), fix(5)));
    assert_eq!(gch_table_set(made, sym("other"), fix(5)), -ERR_NO_FIELD);
    // Each call makes a type of its own, unlike a shape.
    let (count, len) = write_texts(&["kind", "id", "a much longer name"]);
    assert!(!is_of_type(made, gch_table_type(count, len, 0b10, no)));
    let meta = gch_make_table();
    let (count, len) = write_texts(&["empty"]);
    let empty = shaped_table(gch_table_type(count, len, 0, meta), &[]);
    assert_eq!(intrinsic("table-meta", &[empty]), meta);

    let many: Vec<String> = (0..66).map(|number| format!("key-{number}")).collect();
    let many: Vec<&str> = many.iter().map(String::as_str).collect();
    let refused = [
        (&["kind", "a", "a"][..], 0, no, ERR_DUPLICATE),
        (&["kind", "a"], 0b10, no, ERR_OUT_OF_BOUNDS),
        (&["kind"], 1, no, ERR_OUT_OF_BOUNDS),
        (&["kind", "a"], 0, fix(1), ERR_TYPE),
        (&[], 0, no, ERR_INVALID_ARG),
        (&many[..], 0, no, ERR_OUT_OF_BOUNDS),
    ];
    for (names, mutable, meta, status) in refused {
        let (count, len) = write_texts(names);
        assert_eq!((gch_table_type(count, len, mutable, meta), crate::last_error()), (ERROR_SENTINEL, status as u32), "{names:?}");
    }
    let (count, len) = write_texts(&many[..65]);
    assert_ne!(gch_table_type(count, len, u64::MAX, no), ERROR_SENTINEL);
}

#[test]
fn a_host_adds_variants_to_an_enum() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    let (no, meta) = (Value::FALSE.to_bits(), gch_make_table());
    let whole = gch_enum_type(string("Event"), meta);
    let (count, len) = write_texts(&["Event:Message", "id", "content"]);
    let message = gch_variant_type(whole, count, len);
    let (count, len) = write_texts(&["Event:Ready"]);
    let ready = gch_variant_type(whole, count, len);
    let (first, second) = (shaped_table(message, &[fix(1), fix(2)]), shaped_table(ready, &[]));
    assert_eq!([is_of_type(first, message), is_of_type(first, whole), is_of_type(first, ready), is_of_type(second, whole)], [true, true, false, true]);
    assert_eq!([first, second, fix(1)].map(|value| intrinsic("variant-index", &[value, whole])), [fix(0), fix(1), no]);
    assert_eq!((intrinsic("table-meta", &[first]), gch_table_set(first, sym("id"), fix(5))), (meta, -ERR_IMMUTABLE));

    // A refused variant takes no number.
    let many: Vec<String> = (0..66).map(|number| format!("key-{number}")).collect();
    let many: Vec<&str> = many.iter().map(String::as_str).collect();
    let refused = [(whole, &["Event:Twice", "a", "a"][..], ERR_DUPLICATE), (whole, &many[..], ERR_OUT_OF_BOUNDS), (whole, &[], ERR_INVALID_ARG), (message, &["Event:Late"], ERR_TYPE), (fix(1), &["Event:Late"], ERR_TYPE)];
    for (kind, names, status) in refused {
        let (count, len) = write_texts(names);
        assert_eq!((gch_variant_type(kind, count, len), crate::last_error()), (ERROR_SENTINEL, status as u32), "{names:?}");
    }
    let (count, len) = write_texts(&many[..65]);
    let widest = shaped_table(gch_variant_type(whole, count, len), &[fix(1); 64]);
    assert_eq!(intrinsic("variant-index", &[widest, whole]), fix(2));
    for (name, meta) in [(fix(1), no), (string("Event"), fix(1))] {
        assert_eq!((gch_enum_type(name, meta), crate::last_error()), (ERROR_SENTINEL, ERR_TYPE as u32));
    }
}

/// The bits that say which keys can change look like a reference here, which a collection must not follow.
#[test]
fn a_collection_does_not_take_the_bits_of_keys_for_a_value() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    let names: Vec<String> = (0..64).map(|number| format!("key-{number}")).collect();
    let mut texts: Vec<&str> = names.iter().map(String::as_str).collect();
    let bits = ragwort_wasm_layout::PAIR.reference_bits() | (ragwort_wasm_layout::INDEX_MASK - 8) << ragwort_wasm_layout::INDEX_SHIFT;
    let (count, len) = write_texts(&texts);
    let shape = gch_shape_from_scratch(count, len);
    set_root(0, shape);
    texts.insert(0, "kind");
    let (count, len) = write_texts(&texts);
    crate::stress_collections(true);
    // The collection comes only after something was allocated.
    assert_ne!(gc_cons(fix(1), fix(2)), ERROR_SENTINEL);
    let locked = gch_shape_freeze_keys(root(0), bits);
    assert_ne!(gc_cons(fix(1), fix(2)), ERROR_SENTINEL);
    let kind = gch_table_type(count, len, bits, Value::FALSE.to_bits());
    crate::stress_collections(false);
    assert_ne!((locked, kind), (ERROR_SENTINEL, ERROR_SENTINEL));
}

#[test]
fn texts_in_the_scratch_buffer_become_strings_on_the_stack() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    assert!(crate::coroutines::push(fix(7)) >= 0);
    let long = "x".repeat(5_000);
    let texts = ["short", "", "a text of the arena", &long, "\u{1f600} is one character"];
    let (count, len) = write_texts(&texts);
    assert_eq!(gch_set_work(100_000), OK);
    assert_eq!(gch_strings_from_scratch(count, len), 1);
    assert_eq!((crate::coroutines::depth(), gch_work_left()), (6, 100_000 - u64::from(len)));
    for (index, text) in texts.iter().enumerate() {
        let string = crate::coroutines::slot(1 + index);
        let copied = gch_string_to_scratch(string);
        let bytes = with_arena_mut(Vec::new(), |rt| rt.scratch.bytes[..copied as usize].to_vec());
        assert_eq!(bytes, text.as_bytes());
    }
    // More strings than the segment has room for.
    let many: Vec<String> = (0..20_000).map(|number| format!("text number {number}")).collect();
    let many: Vec<&str> = many.iter().map(String::as_str).collect();
    let (count, len) = write_texts(&many);
    assert_eq!(gch_set_work(u64::MAX / 4), OK);
    assert_eq!(gch_strings_from_scratch(count, len), 6);
    assert_eq!(crate::coroutines::depth(), 20_006);
    write_text(many[19_999]);
    assert_eq!(crate::coroutines::slot(20_005), gch_string_from_scratch(many[19_999].len() as u32));
    let (count, len) = write_texts(&[]);
    assert_eq!(gch_strings_from_scratch(count, len), 20_006);
}

/// A collection that is due runs before the first string or symbol is made, since only the stack keeps them.
#[test]
fn texts_from_the_scratch_buffer_ask_for_a_collection_first() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    let names = ["a first new name", "a second new name", "a third new name"];
    crate::stress_collections(true);
    for shape in [true, false] {
        // The collection comes only after something was allocated.
        assert_ne!(gc_cons(fix(1), fix(2)), ERROR_SENTINEL);
        let (count, len) = write_texts(&names);
        let collections = (gch_majors(), gch_minors());
        if shape {
            assert_ne!(gch_shape_from_scratch(count, len), ERROR_SENTINEL);
        } else {
            assert_eq!(gch_strings_from_scratch(count, len), 0);
        }
        assert_ne!((gch_majors(), gch_minors()), collections, "shape: {shape}");
    }
    crate::stress_collections(false);
    for (index, name) in names.into_iter().enumerate() {
        write_text(name);
        assert_eq!(crate::coroutines::slot(index), gch_string_from_scratch(name.len() as u32));
    }
}

/// Each failure makes nothing and leaves the stack and the buffer as they were.
#[test]
fn texts_that_do_not_fit_the_scratch_buffer_are_refused() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    let (count, len) = write_texts(&["first text", "second text"]);
    let capacity = with_arena_mut(0, |rt| rt.scratch.bytes.len()) as u32;
    // Fewer bytes than the texts have, no room for the lengths, a count whose lengths no memory holds, and more than the buffer.
    let mut refused = vec![(count, len - 1, ERR_OUT_OF_BOUNDS), (count, 7, ERR_OUT_OF_BOUNDS), (u32::MAX, len, ERR_OUT_OF_BOUNDS)];
    refused.push((count, capacity + 1, ERR_OUT_OF_BOUNDS));
    for (count, len, status) in refused {
        assert_eq!((gch_shape_from_scratch(count, len), crate::last_error()), (ERROR_SENTINEL, status as u32), "{count}, {len}");
        assert_eq!((gch_strings_from_scratch(count, len), crate::last_error()), (-status, status as u32), "{count}, {len}");
    }
    // The length of a text reaches far past the end, and then a text ends inside a character.
    with_arena_mut((), |rt| rt.scratch.bytes[4..8].copy_from_slice(&u32::MAX.to_le_bytes()));
    assert_eq!((gch_strings_from_scratch(count, len), crate::last_error()), (-ERR_OUT_OF_BOUNDS, ERR_OUT_OF_BOUNDS as u32));
    let (count, len) = write_texts(&["\u{e9}"]);
    with_arena_mut((), |rt| rt.scratch.bytes[0] = 1);
    assert_eq!((gch_shape_from_scratch(count, len), crate::last_error()), (ERROR_SENTINEL, ERR_INVALID_ARG as u32));
    assert_eq!((gch_strings_from_scratch(count, len), crate::last_error()), (-ERR_INVALID_ARG, ERR_INVALID_ARG as u32));
    // Without work left, nothing is read.
    let (count, len) = write_texts(&["first text", "second text"]);
    assert_eq!(gch_set_work(u64::from(len) - 1), OK);
    assert_eq!(gch_strings_from_scratch(count, len), -ERR_OUT_OF_WORK);
    assert_eq!(gch_set_work(100), OK);
    assert_eq!((crate::coroutines::depth(), gch_strings_from_scratch(count, len)), (0, 0));
}

#[test]
fn a_vector_of_the_slots_on_the_stack_blames_nothing() {
    assert_eq!(gch_init(4 << 20, 1, 1), OK);
    assert_eq!(gch_set_work(u64::MAX / 4), OK);
    assert!(crate::coroutines::push(fix(7)) >= 0);
    for number in 0..20 {
        assert!(crate::coroutines::push(fix(number)) >= 0);
    }
    let vector = gch_vector(20);
    assert_eq!((vector_len(vector), crate::coroutines::depth()), (20, 1));
    for index in 0..20 {
        assert_eq!(vector_ref(vector, index as u32), fix(index));
    }
    assert_eq!(vector_len(gch_vector(0)), 0);
    // More slots than there are: the stack stays as it is.
    assert_eq!((gch_vector(2), crate::last_error()), (ERROR_SENTINEL, ERR_OUT_OF_BOUNDS as u32));
    assert_eq!(crate::coroutines::depth(), 1);
    // Vectors that the stack keeps, until memory runs out. The failure pops the items, and is not kept for a later raise.
    let mut kept = 1;
    loop {
        for number in 0..1_000 {
            assert!(crate::coroutines::push(fix(number)) >= 0);
        }
        let vector = gch_vector(1_000);
        if vector == ERROR_SENTINEL {
            break;
        }
        assert!(crate::coroutines::push(vector) >= 0);
        kept += 1;
    }
    assert_eq!(crate::last_error(), ERR_OUT_OF_MEMORY as u32);
    assert!(kept > 300, "{kept}");
    assert_eq!((gch_last_fault(), crate::coroutines::depth()), (-1, kept));
}
