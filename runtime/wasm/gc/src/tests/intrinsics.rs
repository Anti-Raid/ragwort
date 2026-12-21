use ragwort_common_types::gc::Value;
use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_core::kind::Kind;
use ragwort_common_core::Fault;
use ragwort_common_intrinsics::Intrinsic;

use crate::test_ops::*;
use crate::abi::*;
use crate::{ERR_INVALID_ARG, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_WORK, ERR_TYPE, ERROR_SENTINEL, OK, with_arena_mut};

fn fix(n: i64) -> u64 {
    Value::fixnum(n).expect("fixnum").to_bits()
}

/// Makes a string of `text` through a bytevector.
fn string(text: &str) -> u64 {
    let bytes = make_bytevector(text.len() as u32, 0);
    for (index, byte) in text.bytes().enumerate() {
        assert_eq!(bytevector_set(bytes, index as u32, u32::from(byte)), OK);
    }
    string_from_bv(bytes, 0, text.len() as u32)
}

/// Returns the number of the intrinsic `name`.
fn find(name: &str) -> u32 {
    u32::from(Intrinsic::find(name).expect("operation").to_u16())
}

/// Calls the intrinsic `name` on `args` through the running segment.
fn call(name: &str, args: &[u64]) -> u64 {
    let number = find(name);
    for arg in args {
        assert!(crate::coroutines::push(*arg) >= 0);
    }
    gc_intrinsic(number, args.len() as u32)
}

/// Returns the fault of the last call, by its name in [`Fault::KINDS`].
fn last_fault() -> Option<&'static str> {
    let kind = gc_last_fault();
    if kind < 0 {
        return None;
    }
    Some(Fault::KINDS[kind as usize])
}

/// Returns the name of `fault` in [`Fault::KINDS`].
fn kind_name(fault: Fault) -> &'static str {
    Fault::KINDS[fault.kind()]
}

#[test]
fn calls_that_cannot_run_are_refused_and_pop_their_arguments() {
    assert_eq!(gc_init(4 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    // Fewer slots than arguments: nothing is popped.
    let car = find("car");
    assert_eq!(gc_intrinsic(car, 1), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_BOUNDS as u32);
    assert_eq!(last_fault(), None);
    // No such operation.
    assert!(crate::coroutines::push(fix(1)) >= 0);
    assert_eq!(gc_intrinsic(Intrinsic::COUNT as u32, 1), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_INVALID_ARG as u32);
    assert_eq!(last_fault(), Some("malformed"));
    assert_eq!(crate::coroutines::depth(), 0);
    assert!(crate::coroutines::push(fix(1)) >= 0);
    assert_eq!(gc_intrinsic(u32::from(u16::MAX) + 1, 1), ERROR_SENTINEL);
    assert_eq!(last_fault(), Some("malformed"));
    assert_eq!(crate::coroutines::depth(), 0);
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
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn operations_spend_the_shared_allowance() {
    assert_eq!(gc_init(16 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_set_work(u64::MAX / 4), OK);
    let text = string(&"x".repeat(100_000));
    let before = gc_work_left();
    // Upcasing copies every character.
    let upper = call("string-upcase", &[text]);
    assert_ne!(upper, ERROR_SENTINEL);
    assert_eq!(call("string-length", &[upper]), fix(100_000));
    let spent = before - gc_work_left();
    assert!(spent >= 100_000, "spent only {spent}");
    // An allowance too small for the copy runs out, and is spent.
    assert_eq!(gc_set_work(PER_FUEL * 10 + 7), OK);
    assert_eq!(call("string-upcase", &[text]), ERROR_SENTINEL);
    assert_eq!(crate::last_error(), ERR_OUT_OF_WORK as u32);
    assert_eq!(gc_work_left(), 0);
    assert_eq!(crate::coroutines::depth(), 0);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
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
    assert_eq!(gc_init(16 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_set_work(u64::MAX / 4), OK);
    // `(rg/intr/apply + 1 '(2 3 4))`: the list's items take its slot, then `gc_intrinsic` runs on all of them.
    assert!(crate::coroutines::push(fix(1)) >= 0);
    assert!(crate::coroutines::push(list_of(&[2, 3, 4])) >= 0);
    assert_eq!(gc_stack_spread(2), 4);
    assert_eq!(crate::coroutines::depth(), 4);
    assert_eq!(gc_intrinsic(find("+"), 4), fix(10));
    assert_eq!(crate::coroutines::depth(), 0);
    // The irritants of a failing operation are the arguments it got: the list's elements in its place.
    assert!(crate::coroutines::push(fix(1)) >= 0);
    let mixed = gc_cons(fix(2), gc_cons(Value::TRUE.to_bits(), Value::NULL.to_bits()));
    assert!(crate::coroutines::push(mixed) >= 0);
    assert_eq!(gc_stack_spread(2), 3);
    assert_eq!(gc_intrinsic(find("+"), 3), ERROR_SENTINEL);
    assert_eq!(last_fault(), Some(kind_name(Fault::WrongType)));
    let origin = crate::intrinsics::take_origin(Fault::WrongType).expect("the failure's origin");
    assert_eq!(origin.1, vec![fix(1), fix(2), Value::TRUE.to_bits()]);
    assert_eq!(crate::coroutines::depth(), 0);
    // An improper list, or a last argument that is no list, is refused without spreading. The spread pops the slots that the
    // caller pushed, and its error is the refused fault (`-1`) in the last-error word.
    for last in [gc_cons(fix(2), fix(3)), fix(9)] {
        assert!(crate::coroutines::push(fix(1)) >= 0);
        assert!(crate::coroutines::push(last) >= 0);
        assert_eq!(gc_stack_spread(2), -1);
        assert_eq!(crate::coroutines::depth(), 0);
        assert_eq!(crate::last_error() as i32, -1);
    }
    // Spreading charges one unit of work for each item.
    let long: Vec<i64> = (0..200_000).collect();
    let list = list_of(&long);
    assert!(crate::coroutines::push(list) >= 0);
    let before = gc_work_left();
    assert_eq!(gc_stack_spread(1), 200_000);
    assert!(before - gc_work_left() >= 200_000, "spent only {}", before - gc_work_left());
    crate::coroutines::pop(200_000);
    // An allowance too small for the walk runs out before anything is spread.
    assert_eq!(gc_set_work(PER_FUEL * 10 + 7), OK);
    assert!(crate::coroutines::push(list) >= 0);
    assert!(gc_stack_spread(1) < 0);
    assert_eq!(crate::last_error(), ERR_OUT_OF_WORK as u32);
    assert_eq!(crate::coroutines::depth(), 0);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn collections_between_calls_keep_the_stack() {
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_begin_step(), OK);
    crate::stress_collections(true);
    let majors = gc_majors();
    let mut list = Value::NULL.to_bits();
    for item in 0..200 {
        list = call("cons", &[fix(item), list]);
        assert_ne!(list, ERROR_SENTINEL);
        assert_eq!(crate::coroutines::depth(), 0);
        // Between calls the list lives only in a root.
        assert_eq!(gc_set_root(0, list), OK);
    }
    assert!(gc_majors() > majors, "no collection ran");
    crate::stress_collections(false);
    assert_eq!(call("length", &[list]), fix(200));
    assert_eq!(call("car", &[list]), fix(199));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn wasm_backend_intrinsics_classify_wasm_closures_continuations_and_coroutines() {
    assert_eq!(gc_init(4 << 20, 8), OK);
    assert_eq!(gc_set_support(0), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_set_work(u64::MAX / 4), OK);

    let cl = gc_make_closure(1, 0, 0);
    let co = gc_make_coroutine(cl, 0);
    assert_ne!(co, ERROR_SENTINEL);
    let cont = with_arena_mut(ERROR_SENTINEL, |rt| {
        rt.arena.mutate(|mc| {
            let made = crate::WasmContinuation::new(
                mc,
                Value::NULL,
                Value::NULL,
                Value::FALSE,
                0,
                0,
                0,
                ragwort_wasm_layout::ContinuationKind::Full as u32,
                false,
                Value::FALSE,
                0,
                0,
                Value::NULL,
            )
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

    // `procedure?`, `coroutine?`, `continuation?` through `gc_intrinsic`
    assert_eq!(call("procedure?", &[cl]), t);
    assert_eq!(call("procedure?", &[cont]), t);
    assert_eq!(call("procedure?", &[co]), f);
    assert_eq!(call("coroutine?", &[co]), t);
    assert_eq!(call("coroutine?", &[cl]), f);
    assert_eq!(call("continuation?", &[cont]), t);
    assert_eq!(call("continuation?", &[cl]), f);
    assert_eq!(call("continuation?", &[co]), f);

    assert_eq!(gc_end_step(), OK);
    gc_reset();
}
