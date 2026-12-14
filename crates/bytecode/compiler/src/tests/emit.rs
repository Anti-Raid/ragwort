use ragwort_common_alloc::Arena as Trees;
use ragwort_common_types::gc::{Arena, Value};
use ragwort_bytecode_vm::Intrinsic::Add;

use super::*;
use crate::ir::l4::{self, Clause, Closure, Id, L4, Node};

fn quote<'id, 'gc>(t: &mut L4<'id, 'gc>, v: Value<'gc>) -> Id<'id> {
    t.add(Node::Quote(v))
}

/// Builds deeply nested dead closures and arithmetic: `(if #f (lambda () (lambda () ... 0)) (+ (if
/// #t (+ ... 1) 0) 1))`. The result is `ADDS`.
fn deep<'id, 'gc>(t: &mut L4<'id, 'gc>) -> Id<'id> {
    let mut adds = quote(t, Value::fixnum(0).unwrap());
    for i in 0..ADDS {
        if i % 10 == 0 {
            let (test, other) = (quote(t, Value::TRUE), quote(t, Value::fixnum(0).unwrap()));
            adds = t.add(Node::If(test, adds, other));
        }
        let one = quote(t, Value::fixnum(1).unwrap());
        let args = t.list([adds, one]);
        adds = t.add(Node::Intrinsic(Prim::Intrinsic(Add), args));
    }
    let mut lambdas = quote(t, Value::fixnum(0).unwrap());
    for id in 0..LAMBDAS {
        let (params, captures) = (t.list([]), t.list([]));
        let clauses = t.list([Clause { optional: 0, params, rest: None, body: lambdas }]);
        let fun = t.closure(Closure { id, clauses, captures });
        lambdas = t.add(Node::Lambda(fun));
    }
    let test = quote(t, Value::FALSE);
    t.add(Node::If(test, lambdas, adds))
}

const ADDS: u32 = 100_000;
const LAMBDAS: u32 = 10_000;

/// Checks, lowers, emits, and drops deeply nested compiler trees on a small stack, then verifies
/// the generated program's result.
#[test]
fn deep_code_needs_no_stack() {
    fn compile(run: bool) {
        let arena = Arena::new(1 << 26, 0);
        arena.mutate(|mc| {
            let trees = Trees::new();
            l4::scope(|mut t| {
                let root = deep(&mut t);
                // The shared crate builds its checks with debug assertions only.
                #[cfg(debug_assertions)]
                t.verify(root).unwrap();
                let program = crate::l5::Program::lower(&trees, mc, &t, root).unwrap();
                #[cfg(debug_assertions)]
                program.verify().unwrap();
                assert_eq!(program.functions.len(), LAMBDAS as usize + 1);
                let thunk = program.emit(mc, None, &crate::ir::Origins::default(), &mut []).unwrap().thunk;
                if !run {
                    return;
                }
                let mut machine = ragwort_bytecode_vm::Machine::new(mc, ragwort_bytecode_vm::MIN_SEGMENT, thunk, &[]).unwrap();
                let value = loop {
                    match machine.run(mc).unwrap() {
                        ragwort_bytecode_vm::Outcome::Paused => {}
                        ragwort_bytecode_vm::Outcome::Done(value) => break value,
                        _ => panic!("the code only adds"),
                    }
                };
                assert_eq!(value, Value::fixnum(i64::from(ADDS)).unwrap());
            });
        });
    }
    std::thread::Builder::new().stack_size(256 << 10).spawn(move || compile(false)).expect("spawned").join().expect("compiled");
    // Run the VM separately: its debug-build stack requirements exceed this test's deliberately small
    // compiler stack.
    compile(true);
}
