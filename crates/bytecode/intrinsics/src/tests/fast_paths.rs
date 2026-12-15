use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::pair::Pairs;
use ragwort_common_types::string::{self, Strings};

use super::*;

/// Returns values of the kinds that the fast paths read, and some that they refuse.
fn samples<'gc>(mc: &Mutation<'gc>) -> Vec<Value<'gc>> {
    let mut values = vec![Value::TRUE, Value::FALSE, Value::NULL, Value::VOID];
    for number in [0, 1, -1, 7, 1 << 40, (1 << 61) - 1, -(1 << 61), i64::MAX, i64::MIN] {
        if let Some(value) = Value::fixnum(number) {
            values.push(value);
        }
    }
    for character in ['a', 'z', 'é', '😀'] {
        values.push(Value::char(character));
    }
    for (offset, text) in [(0, 1), (3, 1), (3, 2)] {
        if let Some(value) = Value::cursor(offset, text) {
            values.push(value);
        }
    }
    values.push(Pairs::new(mc).cons(Value::TRUE, Value::NULL).unwrap().value(mc));
    values.push(string::from_str(&Strings::new(mc), "abc").unwrap().value());
    values
}

/// Runs `intrinsic` on `args` through the code of its [`Def`].
fn slow<'gc>(mc: &Mutation<'gc>, intrinsic: Intrinsic, args: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
    intrinsic.run(mc, args, &mut Fuel { run: u64::MAX, rest: 0 })
}

/// A fast path of the loop gives what the intrinsic's own code gives, whenever it gives a result.
#[test]
fn fast_paths_agree_with_the_intrinsics() {
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let values = samples(mc);
        let mut compared = 0;
        let mut differ = Vec::new();
        for intrinsic in Intrinsic::ALL {
            for &operand in &values {
                if let Some(fast) = intrinsic.small1(mc, operand) {
                    let ran = slow(mc, intrinsic, &[operand]);
                    if ran != Ok(fast) {
                        differ.push(format!("{intrinsic:?} {operand:?}: {fast:?} vs {ran:?}"));
                    }
                    compared += 1;
                }
            }
            for &left in &values {
                for &right in &values {
                    if let Some(fast) = intrinsic.small(left, right) {
                        let ran = slow(mc, intrinsic, &[left, right]);
                        if ran != Ok(fast) {
                            differ.push(format!("{intrinsic:?} {left:?} {right:?}: {fast:?} vs {ran:?}"));
                        }
                        compared += 1;
                    }
                    if let Some(holds) = intrinsic.small_test(left, right) {
                        let ran = slow(mc, intrinsic, &[left, right]);
                        if ran != Ok(Value::boolean(holds)) {
                            differ.push(format!("{intrinsic:?} {left:?} {right:?}: {holds} vs {ran:?}"));
                        }
                        compared += 1;
                    }
                }
            }
        }
        assert!(differ.is_empty(), "{} of {compared} differ:\n{}", differ.len(), differ.join("\n"));
        assert!(compared > 1000, "only {compared} results compared");
    });
}

/// Each entry point of an intrinsic refuses the counts that its arity refuses.
#[test]
fn every_entry_point_refuses_the_counts_that_the_arity_refuses() {
    let arena = Arena::new(1 << 20, 0);
    arena.mutate(|mc| {
        let operands = [Value::VOID; 6];
        let mut wrong = Vec::new();
        for intrinsic in Intrinsic::ALL {
            let def = intrinsic.def();
            let fns = intrinsic.fns::<VmBackend>();
            for count in 0..operands.len() {
                if def.takes(count) {
                    continue;
                }
                let mut fuel = Fuel { run: u64::MAX, rest: 0 };
                let called = fns.call(mc, &mut fuel, &operands[..count]);
                let mut fault = Fault::WrongType;
                let sliced = ValueFns::checked((fns.slice)(mc, &mut fuel, &mut fault, &operands[..count]), fault);
                if called != Err(Fault::Arity) || sliced != Err(Fault::Arity) {
                    wrong.push(format!("{intrinsic:?} {count}: {called:?} {sliced:?}"));
                }
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    });
}
