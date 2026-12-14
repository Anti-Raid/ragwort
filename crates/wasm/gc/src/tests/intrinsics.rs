use ragwort_intrinsics::Run;
use ragwort_types::gc::Value;
use ragwort_vm_core::equal::{Equality, PER_FUEL};
use ragwort_vm_core::builder::Builders;
use ragwort_vm_core::objects::StringBuilderFields;
use ragwort_vm_core::kind::Kind;
use ragwort_vm_core::{CoreIntrinsic, ExpectedArity, Fault, Fuel, IntrinsicFn, IntrinsicOp, IntrinsicTable};
use ragwort_wasm_intrinsics::TABLES;

use crate::abi::*;
use crate::{ERR_INVALID_ARG, ERR_OUT_OF_BOUNDS, ERR_OUT_OF_WORK, ERR_TYPE, ERROR_SENTINEL, OK, with_arena_mut};

const VM_TABLES: &[&IntrinsicTable] = ragwort_intrinsics::TABLES;

fn fix(n: i64) -> u64 {
    Value::fixnum(n).expect("fixnum").to_bits()
}

/// Makes a string of `text` through a bytevector.
fn string(text: &str) -> u64 {
    let bytes = gc_make_bytevector(text.len() as u32, 0);
    for (index, byte) in text.bytes().enumerate() {
        assert_eq!(gc_bytevector_set(bytes, index as u32, u32::from(byte)), OK);
    }
    gc_string_from_bv(bytes, 0, text.len() as u32)
}

/// Returns the position of the group `group` and the index of its operation `name`.
fn find(group: &str, name: &str) -> (u32, u32) {
    let position = TABLES.iter().position(|table| table.name == group).expect("group");
    let index = TABLES[position].find(name).expect("operation");
    (position as u32, u32::from(index))
}

/// Calls operation `name` of group `group` on `args` through the shadow stack.
fn call(group: &str, name: &str, args: &[u64]) -> u64 {
    let (position, index) = find(group, name);
    for arg in args {
        assert!(gc_shadow_push(*arg) >= 0);
    }
    gc_intrinsic(position, index, args.len() as u32)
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

/// Asserts that two operations declare the same thing.
fn same_declaration(copy: &IntrinsicOp, original: &IntrinsicOp) {
    let name = original.name;
    assert_eq!(copy.name, name);
    assert_eq!(copy.arity, original.arity, "{name}");
    assert_eq!(copy.traits, original.traits, "{name}");
    assert_eq!(copy.calls(), original.calls(), "{name}");
    assert_eq!(copy.rule.is_some(), original.rule.is_some(), "{name}");
    assert_eq!(copy.makes, original.makes, "{name}");
    assert_eq!(copy.builds.map(|built| built.name), original.builds.map(|built| built.name), "{name}");
    assert_eq!(copy.returns(), original.returns(), "{name}");
    assert_eq!(copy.needs, original.needs, "{name}");
    assert_eq!(copy.test, original.test, "{name}");
}

/// Returns the operations of `table` that the VM's group at `position` does not have: the former core intrinsics.
fn added(position: usize, table: &'static IntrinsicTable) -> &'static [IntrinsicOp] {
    let shared = VM_TABLES.get(position).map_or(0, |original| original.ops.len());
    &table.ops[shared..]
}

#[test]
fn every_vm_operation_keeps_its_group_and_index() {
    assert_eq!(TABLES.len(), VM_TABLES.len() + 1);
    for (position, original) in VM_TABLES.iter().enumerate() {
        let copy = TABLES[position];
        assert_eq!(copy.name, original.name);
        assert!(copy.ops.len() >= original.ops.len(), "{}", copy.name);
        for (index, op) in original.ops.iter().enumerate() {
            same_declaration(&copy.ops[index], op);
        }
    }
    assert_eq!(TABLES[VM_TABLES.len()].name, "base");
}

#[test]
fn every_core_intrinsic_is_one_operation_of_a_group() {
    let mut count = 0;
    for (position, table) in TABLES.iter().enumerate() {
        count += added(position, table).len();
    }
    assert_eq!(count, CoreIntrinsic::ALL.len());
    for core in CoreIntrinsic::ALL {
        let name = core.name();
        let mut places = Vec::new();
        for (position, table) in TABLES.iter().enumerate() {
            for op in added(position, table) {
                if op.name == name {
                    places.push(op);
                }
            }
        }
        assert_eq!(places.len(), 1, "{name}");
        let op = places[0];
        let arity = core.expected_arity().unwrap_or(ExpectedArity::AtLeast(0));
        assert_eq!(op.expected_arity(), arity, "{name}");
        assert_eq!(op.traits, core.traits(), "{name}");
        assert_eq!(op.rule.is_some(), core.rule().is_some(), "{name}");
        assert_eq!(op.makes, core.makes(), "{name}");
        assert_eq!(op.returns(), core.returns(), "{name}");
        assert_eq!(op.needs, core.needs(), "{name}");
        assert_eq!(op.test, core.test(), "{name}");
    }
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
        gc_num_mul(fix(1 << 40), fix(1 << 40)),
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

/// Runs the VM's operation for `op` on `args` in the runtime's arena: its own core intrinsic, or the operation of its group.
fn run_vm(op: &IntrinsicOp, original: Option<&'static IntrinsicOp>, args: &[u64]) -> Result<u64, Fault> {
    with_arena_mut(Err(Fault::Malformed), |rt| {
        rt.arena.mutate(|mc| {
            let values: Vec<Value<'_>> = args.iter().map(|bits| Value::from_bits(*bits)).collect();
            let mut fuel = Fuel { run: u64::MAX / 4, rest: 0 };
            let Some(original) = original else {
                let core = CoreIntrinsic::ALL.iter().find(|core| core.name() == op.name).expect("core intrinsic");
                return core.run(mc, &values, &mut fuel).map(Value::to_bits);
            };
            let IntrinsicFn::Value(fns) = original.run else {
                return Err(Fault::Malformed);
            };
            let mut fault = Fault::WrongType;
            let value = (fns.slice)(mc, &mut fuel, None, &mut fault, &values);
            if value == Value::VALUES {
                return Err(fault);
            }
            Ok(value.to_bits())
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
    assert_eq!(gc_collect_inside_steps(1), OK);
    assert_eq!(gc_begin_step(), OK);
    assert_eq!(gc_set_work(u64::MAX / 4), OK);
    let values = samples();
    let kept = gc_make_vector(values.len() as u32, fix(0));
    for (index, value) in values.iter().enumerate() {
        assert_eq!(gc_vector_set(kept, index as u32, *value), OK);
    }
    assert_eq!(gc_set_root(0, kept), OK);
    let mut compared = 0;
    for (position, table) in TABLES.iter().enumerate() {
        for (index, op) in table.ops.iter().enumerate() {
            if op.calls() || !op.is_pure_foldable() {
                continue;
            }
            let original = VM_TABLES.get(position).and_then(|original| original.ops.get(index));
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
                    let got = call(table.name, op.name, &args);
                    let fault = last_fault();
                    let expected = run_vm(op, original, &args);
                    assert_eq!(gc_shadow_depth(), 0);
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
    let (car_group, car) = find("lists", "car");
    assert_eq!(gc_intrinsic(car_group, car, 1), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_OUT_OF_BOUNDS as u32);
    assert_eq!(last_fault(), None);
    // No such group or operation.
    assert!(gc_shadow_push(fix(1)) >= 0);
    assert_eq!(gc_intrinsic(TABLES.len() as u32, 0, 1), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_INVALID_ARG as u32);
    assert_eq!(last_fault(), Some("malformed"));
    assert_eq!(gc_shadow_depth(), 0);
    assert!(gc_shadow_push(fix(1)) >= 0);
    assert_eq!(gc_intrinsic(car_group, TABLES[car_group as usize].ops.len() as u32, 1), ERROR_SENTINEL);
    assert_eq!(last_fault(), Some("malformed"));
    assert_eq!(gc_shadow_depth(), 0);
    // A count that the arity refuses, including an odd count for `table`.
    assert_eq!(call("lists", "car", &[fix(1), fix(2)]), ERROR_SENTINEL);
    assert_eq!(last_fault(), Some(kind_name(Fault::Arity)));
    assert_eq!(gc_shadow_depth(), 0);
    assert_eq!(call("tables", "table", &[fix(1), fix(2), fix(3)]), ERROR_SENTINEL);
    assert_eq!(last_fault(), Some(kind_name(Fault::Arity)));
    let table = call("tables", "table", &[fix(1), fix(2)]);
    assert_eq!(call("tables", "table-ref", &[table, fix(1), Value::FALSE.to_bits()]), fix(2));
    // A fault of the operation itself.
    assert_eq!(call("lists", "car", &[fix(1)]), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_TYPE as u32);
    assert_eq!(last_fault(), Some(kind_name(Fault::WrongType)));
    assert_eq!(gc_shadow_depth(), 0);
    let pair = call("lists", "cons", &[fix(1), fix(2)]);
    assert_eq!(call("lists", "car", &[pair]), fix(1));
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
    let upper = call("text", "string-upcase", &[text]);
    assert_ne!(upper, ERROR_SENTINEL);
    assert_eq!(call("text", "string-length", &[upper]), fix(100_000));
    let spent = before - gc_work_left();
    assert!(spent >= 100_000, "spent only {spent}");
    // An allowance too small for the copy runs out, and is spent.
    assert_eq!(gc_set_work(PER_FUEL * 10 + 7), OK);
    assert_eq!(call("text", "string-upcase", &[text]), ERROR_SENTINEL);
    assert_eq!(gc_last_error(), ERR_OUT_OF_WORK as u32);
    assert_eq!(gc_work_left(), 0);
    assert_eq!(gc_shadow_depth(), 0);
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

#[test]
fn collections_between_calls_keep_the_shadow_stack() {
    assert_eq!(gc_init(1 << 20, 1), OK);
    assert_eq!(gc_collect_inside_steps(1), OK);
    assert_eq!(gc_begin_step(), OK);
    crate::stress_collections(true);
    let majors = gc_majors();
    let mut list = Value::NULL.to_bits();
    for item in 0..200 {
        list = call("lists", "cons", &[fix(item), list]);
        assert_ne!(list, ERROR_SENTINEL);
        assert_eq!(gc_shadow_depth(), 0);
        // Between calls the list lives only in a root.
        assert_eq!(gc_set_root(0, list), OK);
    }
    assert!(gc_majors() > majors, "no collection ran");
    crate::stress_collections(false);
    assert_eq!(call("lists", "length", &[list]), fix(200));
    assert_eq!(call("lists", "car", &[list]), fix(199));
    assert_eq!(gc_end_step(), OK);
    gc_reset();
}

/// Makes values of many kinds, mutable ones new each time, so that each side of a comparison changes its own.
fn fresh_samples() -> Vec<u64> {
    let list = gc_cons(fix(1), gc_cons(fix(2), Value::NULL.to_bits()));
    let table = gc_make_table();
    assert_eq!(gc_table_set(table, fix(1), fix(2)), OK);
    let boxed = call("base", "box", &[fix(5)]);
    let builder = call("builder", "make-string-builder", &[fix(4)]);
    let buffer = call("builder", "make-string-buffer", &[fix(4)]);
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
    for (position, table) in TABLES.iter().enumerate() {
        for (index, op) in table.ops.iter().enumerate() {
            if op.calls() || op.is_pure_foldable() {
                continue;
            }
            let original = VM_TABLES.get(position).and_then(|original| original.ops.get(index));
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
                    let got = call(table.name, op.name, &args);
                    let result = if got == ERROR_SENTINEL {
                        Err(last_fault().unwrap_or("status"))
                    } else {
                        Ok(got)
                    };
                    let copy: Outcome = (result, args);
                    let fresh = fresh_samples();
                    let args: Vec<u64> = chosen.iter().map(|pick| fresh[*pick]).collect();
                    let expected = run_vm(op, original, &args).map_err(kind_name);
                    let vm: Outcome = (expected, args);
                    if !same_outcome(&copy, &vm, NEW_NAMES.contains(&op.name)) {
                        mismatches.push(format!("{} {chosen:?}: {:x?} vs {:x?}", op.name, copy.0, vm.0));
                    }
                    compared += 1;
                }
            }
            assert_eq!(gc_shadow_depth(), 0);
            assert_eq!(gc_end_step(), OK, "{}", op.name);
        }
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
            let heads = same_contents(call("lists", "car", &[left]), call("lists", "car", &[right]), deeper);
            heads && same_contents(call("lists", "cdr", &[left]), call("lists", "cdr", &[right]), deeper)
        }
        Kind::Vector => same_items(left, right, deeper),
        Kind::Table => same_items(call("tables", "table->vector", &[left]), call("tables", "table->vector", &[right]), deeper),
        Kind::Box => same_contents(call("base", "unbox", &[left]), call("base", "unbox", &[right]), deeper),
        Kind::Weak => same_contents(call("weak", "weak/upgrade", &[left]), call("weak", "weak/upgrade", &[right]), deeper),
        Kind::Syntax => {
            let left_datum = call("syntax", "syntax->datum", &[left]);
            same_contents(left_datum, call("syntax", "syntax->datum", &[right]), deeper)
        }
        Kind::Symbol => same_value(call("text", "symbol->string", &[left]), call("text", "symbol->string", &[right])),
        Kind::PromptTag | Kind::Object | Kind::Error | Kind::EphemeronTable => true,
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
