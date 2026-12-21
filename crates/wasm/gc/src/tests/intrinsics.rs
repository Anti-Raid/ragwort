use ragwort_bytecode_intrinsics::Run;
use ragwort_common_types::gc::Value;
use ragwort_common_core::equal::{Equality, PER_FUEL};
use ragwort_common_core::builder::Builders;
use ragwort_common_core::objects::StringBuilderFields;
use ragwort_common_core::kind::Kind;
use ragwort_common_core::{ExpectedArity, Fault, Fuel};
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

/// Values of many kinds, made in the running step.
fn samples() -> Vec<u64> {
    let list = gc_cons(fix(1), gc_cons(fix(2), Value::NULL.to_bits()));
    let table = gc_make_table();
    assert_eq!(gc_table_set(table, fix(1), fix(2)), OK);
    vec![
        fix(0),
        fix(1),
        fix(-3),
        gc_flonum(2.5),
        num_mul(fix(1 << 40), fix(1 << 40)),
        string("abc"),
        Value::char('x').to_bits(),
        list,
        gc_make_vector(2, fix(7)),
        table,
        Value::FALSE.to_bits(),
        Value::NULL.to_bits(),
    ]
}

/// Returns the argument counts to try for an operation that takes `arity`, up to three.
fn counts(arity: ExpectedArity) -> Vec<usize> {
    let mut counts = Vec::new();
    for count in 0..=3 {
        if arity.takes(count) {
            counts.push(count);
        }
    }
    counts
}

/// Returns every tuple of `count` values of `values`.
fn tuples(values: &[u64], count: usize) -> Vec<Vec<u64>> {
    let mut tuples = vec![Vec::new()];
    for _ in 0..count {
        let mut longer = Vec::new();
        for tuple in &tuples {
            for value in values {
                let mut next = tuple.clone();
                next.push(*value);
                longer.push(next);
            }
        }
        tuples = longer;
    }
    tuples
}

/// Runs `op` on `args` in the runtime's arena as the VM runs it outside its loop.
fn run_vm(op: Intrinsic, args: &[u64]) -> Result<u64, Fault> {
    with_arena_mut(Err(Fault::Malformed), |rt| {
        rt.arena.mutate(|mc| {
            let values: Vec<Value<'_>> = args.iter().map(|bits| Value::from_bits(*bits)).collect();
            let mut fuel = Fuel { run: u64::MAX / 4, rest: 0 };
            op.run(mc, &values, &mut fuel).map(Value::to_bits)
        })
    })
}

/// Returns whether two results are the same value.
fn same_value(left: u64, right: u64) -> bool {
    left == right
        || with_arena_mut(false, |rt| {
            rt.arena.mutate(|mc| Equality(mc).equal(Value::from_bits(left), Value::from_bits(right), u64::MAX).is_ok_and(|(same, _)| same))
        })
}

#[test]
fn foldable_operations_give_what_the_vm_gives() {
    assert_eq!(gc_init(64 << 20, 1), OK);
    // The results are garbage. Collections inside the step free them, and move nothing.
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_set_work(u64::MAX / 4), OK);
    let values = samples();
    let kept = gc_make_vector(values.len() as u32, fix(0));
    for (index, value) in values.iter().enumerate() {
        assert_eq!(gc_vector_set(kept, index as u32, *value), OK);
    }
    assert_eq!(gc_set_root(0, kept), OK);
    let mut compared = 0;
    for intrinsic in Intrinsic::ALL {
        let op = intrinsic.def();
        if !op.is_pure_foldable() {
            continue;
        }
        for count in counts(op.expected_arity()) {
            let tried = if count == 3 {
                &values[..5]
            } else {
                &values[..]
            };
            for args in tuples(tried, count) {
                // A power with a bignum exponent runs out of memory on both sides, and that fails the whole step.
                if op.name == "expt" && args[1] == values[4] {
                    continue;
                }
                // The call can collect, so it runs first. Nothing collects until the comparison is done.
                let got = call(op.name, &args);
                let fault = last_fault();
                let expected = run_vm(intrinsic, &args);
                assert_eq!(crate::coroutines::depth(), 0);
                match expected {
                    Ok(bits) => {
                        assert_ne!(got, ERROR_SENTINEL, "{} {args:x?} failed with {fault:?}", op.name);
                        assert!(same_value(got, bits), "{} {args:x?}", op.name);
                    }
                    Err(expected) => {
                        assert_eq!(got, ERROR_SENTINEL, "{} {args:x?} should fail with {expected:?}", op.name);
                        assert_eq!(fault, Some(kind_name(expected)), "{} {args:x?}", op.name);
                    }
                }
                compared += 1;
            }
        }
    }
    assert!(compared > 10_000, "only {compared} calls compared");
    assert_eq!(gc_end_step(), OK);
    gc_reset();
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

/// Makes values of many kinds, mutable ones new each time, so that each side of a comparison changes its own.
fn fresh_samples() -> Vec<u64> {
    let list = gc_cons(fix(1), gc_cons(fix(2), Value::NULL.to_bits()));
    let table = gc_make_table();
    assert_eq!(gc_table_set(table, fix(1), fix(2)), OK);
    let boxed = call("box", &[fix(5)]);
    let builder = call("make-string-builder", &[fix(4)]);
    let buffer = call("make-string-buffer", &[fix(4)]);
    vec![
        fix(0),
        fix(2),
        fix(-1),
        string("abc"),
        Value::char('x').to_bits(),
        list,
        gc_make_vector(3, fix(7)),
        table,
        boxed,
        builder,
        buffer,
        Value::FALSE.to_bits(),
    ]
}

/// What one side did: its result or fault, and its arguments afterwards.
type Outcome = (Result<u64, &'static str>, Vec<u64>);

#[test]
fn changing_operations_do_what_the_vm_does() {
    assert_eq!(gc_init(256 << 20, 1), OK);
    let mut compared = 0;
    let mut mismatches = Vec::new();
    for intrinsic in Intrinsic::ALL {
        let op = intrinsic.def();
        if op.is_pure_foldable() {
            continue;
        }
        // Each operation gets a step of its own, and the arena collects between them.
        assert_eq!(gc_begin_step(), OK);
        assert_eq!(gc_set_work(u64::MAX / 4), OK);
        let picks: Vec<usize> = (0..fresh_samples().len()).collect();
        for count in counts(op.expected_arity()) {
            // Three arguments take their first from every sample, which reaches each kind of container.
            let rest = if count == 3 {
                &picks[..6]
            } else {
                &picks[..]
            };
            for chosen in tuples_of(&picks, rest, count) {
                let fresh = fresh_samples();
                let args: Vec<u64> = chosen.iter().map(|pick| fresh[*pick]).collect();
                let got = call(op.name, &args);
                let result = if got == ERROR_SENTINEL {
                    Err(last_fault().unwrap_or("status"))
                } else {
                    Ok(got)
                };
                let copy: Outcome = (result, args);
                let fresh = fresh_samples();
                let args: Vec<u64> = chosen.iter().map(|pick| fresh[*pick]).collect();
                let expected = run_vm(intrinsic, &args).map_err(kind_name);
                let vm: Outcome = (expected, args);
                if !same_outcome(&copy, &vm, NEW_NAMES.contains(&op.name)) {
                    mismatches.push(format!("{} {chosen:?}: {:x?} vs {:x?}", op.name, copy.0, vm.0));
                }
                compared += 1;
            }
        }
        assert_eq!(crate::coroutines::depth(), 0);
        assert_eq!(gc_end_step(), OK, "{}", op.name);
    }
    assert!(mismatches.is_empty(), "{} of {compared} differ:\n{}", mismatches.len(), mismatches.join("\n"));
    assert!(compared > 10_000, "only {compared} calls compared");
    gc_reset();
}

/// Returns every tuple of `count` items whose first is one of `first` and whose others are of `rest`.
fn tuples_of(first: &[usize], rest: &[usize], count: usize) -> Vec<Vec<usize>> {
    let mut tuples = vec![Vec::new()];
    for position in 0..count {
        let items = if position == 0 {
            first
        } else {
            rest
        };
        let mut longer = Vec::new();
        for tuple in &tuples {
            for item in items {
                let mut next = tuple.clone();
                next.push(*item);
                longer.push(next);
            }
        }
        tuples = longer;
    }
    tuples
}

/// Operations whose results differ on each call by design, so only their kinds are compared.
const NEW_NAMES: [&str; 1] = ["gensym"];

/// Returns whether two sides returned the same and left their arguments the same. With `kinds_only`, results of the
/// same kind count as the same.
fn same_outcome(copy: &Outcome, vm: &Outcome, kinds_only: bool) -> bool {
    let results = match (copy.0, vm.0) {
        (Ok(left), Ok(right)) if kinds_only => crate::kind_of(left) == crate::kind_of(right),
        (Ok(left), Ok(right)) => same_contents(left, right, 8),
        (Err(left), Err(right)) => left == right,
        _ => false,
    };
    results && copy.1.iter().zip(&vm.1).all(|(left, right)| same_contents(*left, *right, 8))
}

/// Returns whether two values are the same. `equal?` compares some kinds by identity, and the two sides never share
/// an object, so this walks pairs, vectors, tables, boxes, weak references and syntax to `depth` levels. It compares
/// string builders and buffers by their text, symbols by name, and objects that are new by design (prompt tags,
/// winders, error objects, ephemeron tables) only by kind.
fn same_contents(left: u64, right: u64, depth: u32) -> bool {
    if same_value(left, right) {
        return true;
    }
    let kind = Kind::ALL[crate::kind_of(left) as usize];
    if kind != Kind::ALL[crate::kind_of(right) as usize] {
        return false;
    }
    // A changed pair or vector can hold itself. Deep enough parts count as the same.
    if depth == 0 {
        return true;
    }
    let deeper = depth - 1;
    match kind {
        Kind::StringBuilder | Kind::StringBuffer => {
            let (Some(left_text), Some(right_text)) = (text_of(left), text_of(right)) else {
                return false;
            };
            same_value(left_text, right_text)
        }
        Kind::Pair => {
            let heads = same_contents(call("car", &[left]), call("car", &[right]), deeper);
            heads && same_contents(call("cdr", &[left]), call("cdr", &[right]), deeper)
        }
        Kind::Vector => same_items(left, right, deeper),
        Kind::Table => same_items(call("table->vector", &[left]), call("table->vector", &[right]), deeper),
        Kind::Box => same_contents(call("unbox", &[left]), call("unbox", &[right]), deeper),
        Kind::Weak => same_contents(call("weak/upgrade", &[left]), call("weak/upgrade", &[right]), deeper),
        Kind::Syntax => {
            let left_datum = call("syntax->datum", &[left]);
            same_contents(left_datum, call("syntax->datum", &[right]), deeper)
        }
        Kind::Symbol => same_value(call("symbol->string", &[left]), call("symbol->string", &[right])),
        Kind::Object | Kind::Error | Kind::EphemeronTable => true,
        _ => false,
    }
}

/// Returns whether two vectors have the same length and items.
fn same_items(left: u64, right: u64, depth: u32) -> bool {
    let length = gc_vector_len(left);
    if length < 0 || length != gc_vector_len(right) {
        return false;
    }
    let length = length as u32;
    (0..length).all(|index| same_contents(gc_vector_ref(left, index), gc_vector_ref(right, index), depth))
}

/// Returns the text of a string builder (all that it holds) or string buffer.
fn text_of(bits: u64) -> Option<u64> {
    with_arena_mut(None, |rt| {
        rt.arena.mutate(|mc| {
            let builders = Builders(mc);
            let mut fuel = Fuel { run: u64::MAX / 4, rest: 0 };
            let value = Value::from_bits(bits);
            let text = if let Ok(builder) = builders.builder_of(value) {
                builders.builder_to_string(builder, builder.written(mc) as usize, &mut fuel).ok()?
            } else {
                builders.buffer_to_string(builders.buffer_of(value).ok()?, &mut fuel).ok()?
            };
            Some(text.to_bits())
        })
    })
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
