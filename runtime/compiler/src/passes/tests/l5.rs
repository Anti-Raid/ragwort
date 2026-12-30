use ragwort_common_types::gc::{Arena, Mutation, Value};
use crate::front::Request;
use ragwort_common_intrinsics::Intrinsic::{Add, Car, Cons, Eq};

use std::vec::Vec;

use ragwort_common_alloc::{Arena as Trees, CollectIn};

use super::*;
use crate::passes::ir::l4;
use crate::front::{Core, Lambda, Place};

fn q<'gc>(n: i64) -> Core<'gc> {
    Core::Quote(Value::fixnum(n).unwrap())
}

fn var<'gc>(v: u32) -> Core<'gc> {
    Core::Ref(Place::Local(Var(v)))
}

/// Builds a module-variable reference whose value is unknown at compile time.
fn slot<'gc>(slot: u32) -> Core<'gc> {
    Core::Ref(Place::Slot { slot, checked: false })
}

fn prim<'gc>(prim: Prim, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Intrinsic(prim, args, None)
}

fn add<'gc>(a: Core<'gc>, b: Core<'gc>) -> Core<'gc> {
    prim(Prim::Intrinsic(Add), vec![a, b])
}

fn when<'gc>(test: Core<'gc>, then: Core<'gc>, other: Core<'gc>) -> Core<'gc> {
    Core::If(Box::new(test), Box::new(then), Box::new(other))
}

fn let_<'gc>(binds: Vec<(u32, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
    Core::Let(binds.into_iter().map(|(v, e)| (Var(v), e)).collect(), Box::new(body))
}

fn letrec<'gc>(binds: Vec<(u32, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
    Core::Letrec(binds.into_iter().map(|(v, e)| (Var(v), e)).collect(), Box::new(body))
}

/// Builds a sequence that binds `a` to unused variable `v`, then evaluates `b`.
fn seq<'gc>(v: u32, a: Core<'gc>, b: Core<'gc>) -> Core<'gc> {
    let_(vec![(v, a)], b)
}

fn lambda<'gc>(id: u32, params: &[u32], body: Core<'gc>) -> Core<'gc> {
    Core::Lambda(Lambda { id, params: params.iter().map(|&v| Var(v)).collect(), optional: 0, rest: None, body: Box::new(body), name: None, at: None })
}

fn app<'gc>(f: Core<'gc>, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::App(Box::new(f), args, None)
}

fn set<'gc>(v: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Set(Place::Local(Var(v)), Box::new(value))
}

/// Lowers the expression from `build` to L5 and validates the result.
fn l5_of(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> String {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let trees = ragwort_common_alloc::Arena::new();
        let pipeline = crate::passes::Pipeline { runtime: &crate::compiler::NoRuntime, options: crate::passes::CompilerOptions::DEFAULT };
        let f = pipeline.core_to_l5(mc, &trees, &build(mc), &mut crate::passes::ir::Origins::default()).unwrap();
        f.verify().unwrap_or_else(|e| panic!("{e}\n{f}"));
        f.to_string()
    })
}

/// (let ((total s0)) (let loop ((i 10)) (if (eq? i 0) total (begin (set! total (+ total i)) (loop (+ i -1))))))
fn summed<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let step = seq(3, set(0, add(var(0), var(2))), app(var(1), vec![add(var(2), q(-1))]));
    let loop_ = lambda(0, &[2], when(prim(Prim::Intrinsic(Eq), vec![var(2), q(0)]), var(0), step));
    let_(vec![(0, slot(0))], letrec(vec![(1, loop_)], app(var(1), vec![q(10)])))
}

/// (let ((x 1)) (if s0 (set! x 2) 5) (+ x 1))
fn merged<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let_(vec![(0, q(1))], seq(1, when(slot(0), set(0, q(2)), q(5)), add(var(0), q(1))))
}

/// (+ 1 (let loop ((i s0)) (if (eq? i 0) 10 (loop (+ i -1)))))
fn inner_loop<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let loop_ = lambda(1, &[1], when(prim(Prim::Intrinsic(Eq), vec![var(1), q(0)]), q(10), app(var(0), vec![add(var(1), q(-1))])));
    add(q(1), letrec(vec![(0, loop_)], app(var(0), vec![slot(0)])))
}

/// (let ((x s0)) (letrec ((even (lambda (n) (if (eq? n 0) x (odd (+ n -1))))) (odd (lambda (n) (even (+ n -1))))) (cons even odd)))
fn peers<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let even = lambda(2, &[3], when(prim(Prim::Intrinsic(Eq), vec![var(3), q(0)]), var(0), app(var(2), vec![add(var(3), q(-1))])));
    let odd = lambda(3, &[4], app(var(1), vec![add(var(4), q(-1))]));
    let_(vec![(0, slot(0))], letrec(vec![(1, even), (2, odd)], prim(Prim::Intrinsic(Cons), vec![var(1), var(2)])))
}

/// (let ((n 0)) (+ (let loop ((i s0)) (if (eq? i 0) n (begin (when s1 (set! n (+ n 1))) (loop (+ i -1))))) n))
fn counted<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let step = seq(3, when(slot(1), set(0, add(var(0), q(1))), q(0)), app(var(1), vec![add(var(2), q(-1))]));
    let loop_ = lambda(4, &[2], when(prim(Prim::Intrinsic(Eq), vec![var(2), q(0)]), var(0), step));
    let_(vec![(0, q(0))], add(letrec(vec![(1, loop_)], app(var(1), vec![slot(0)])), var(0)))
}

/// (begin (s0 (call/cc s1)) (call/cc s2))
fn calls<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    fn call<'gc>(procedure: u32) -> Core<'gc> {
        prim(Prim::Request(Request::CallCc), vec![slot(procedure)])
    }
    seq(0, app(slot(0), vec![call(1)]), call(2))
}

#[test]
fn lowers_to_blocks_taking_what_paths_meet_with() {
    // Pass `total` through the loop as a block parameter.
    assert_eq!(l5_of(summed), "\
function () closure v0:
b0:
  v1 = load-slot 0
  v2 = 10
  jump b1(v2 v1)
b1(v3 v4):
  v5 = 0
  v6 = eq? v3 v5
  branch v6 b2 b3
b2:
  return v4
b3:
  v7 = + v4 v3
  v8 = -1
  v9 = + v3 v8
  jump b1(v9 v7)
");
    // Merge the two branches using their respective values of `x`.
    assert_eq!(l5_of(merged), "\
function () closure v0:
b0:
  v1 = 1
  v2 = load-slot 0
  branch v2 b1 b2
b1:
  v3 = 2
  v4 = #<void>
  jump b3(v4 v3)
b2:
  v5 = 5
  jump b3(v5 v1)
b3(v6 v7):
  v8 = 1
  v9 = + v7 v8
  return v9
");
    // A loop in value position continues at a block that accepts its result.
    assert_eq!(l5_of(inner_loop), "\
function () closure v0:
b0:
  v1 = 1
  v2 = load-slot 0
  jump b1(v2)
b1(v3):
  v4 = 0
  v5 = eq? v3 v4
  branch v5 b2 b3
b2:
  v6 = 10
  jump b4(v6)
b3:
  v7 = -1
  v8 = + v3 v7
  jump b1(v8)
b4(v9):
  v10 = + v1 v9
  return v10
");
    // Closures made together capture each other.
    assert_eq!(l5_of(peers), "\
function () closure v0:
b0:
  v1 = load-slot 0
  v2 v3 = closures [2 v1 v3] [3 v2]
  v4 = cons v2 v3
  return v4
function 2 (v1) closure v0:
b0:
  v2 = 0
  v3 = eq? v1 v2
  branch v3 b1 b2
b1:
  v4 = upvalue 0
  return v4
b2:
  v5 = upvalue 1
  v6 = -1
  v7 = + v1 v6
  tail-call v5 v7
function 3 (v1) closure v0:
b0:
  v2 = upvalue 0
  v3 = -1
  v4 = + v1 v3
  tail-call v2 v4
");
    // Thread an assigned variable through the loop and conditional, then pass it out alongside the
    // loop's result.
    assert_eq!(l5_of(counted), "\
function () closure v0:
b0:
  v1 = 0
  v2 = load-slot 0
  jump b1(v2 v1)
b1(v3 v4):
  v5 = 0
  v6 = eq? v3 v5
  branch v6 b2 b3
b2:
  jump b7(v4 v4)
b3:
  v7 = load-slot 1
  branch v7 b4 b5
b4:
  v8 = 1
  v9 = + v4 v8
  v10 = #<void>
  jump b6(v10 v9)
b5:
  v11 = 0
  jump b6(v11 v4)
b6(v12 v13):
  v14 = -1
  v15 = + v3 v14
  jump b1(v15 v13)
b7(v16 v17):
  v18 = + v16 v17
  return v18
");
    // Lower argument-position `call/cc` as a call and tail-position `call/cc` as a tail request.
    assert_eq!(l5_of(calls), "\
function () closure v0:
b0:
  v1 = load-slot 0
  v2 = load-slot 1
  v3 = call/cc v2
  v4 = call v1 v3
  v5 = load-slot 2
  tail call/cc v5
");
}

#[test]
fn values_end_the_function_in_tail_position_and_are_an_instruction_elsewhere() {
    let returned = l5_of(|_| prim(Prim::Values, vec![slot(0), slot(1)]));
    assert!(returned.contains("return-values v"), "{returned}");
    let applied = l5_of(|_| Core::ApplyIntrinsic(Prim::Values, vec![slot(0)], None));
    assert!(applied.contains("return-values v") && applied != returned, "{applied}");
    // Where one value is needed, the block goes on: one argument is the value itself, and any other number is checked as it runs.
    let one = l5_of(|_| add(q(1), prim(Prim::Values, vec![slot(0)])));
    assert!(!one.contains("values"), "{one}");
    let two = l5_of(|_| add(q(1), prim(Prim::Values, vec![slot(0), slot(1)])));
    assert!(two.contains("= values v") && !two.contains("return-values"), "{two}");
}

fn function<'a, 'gc>(arena: &'a Trees, values: u32, blocks: Vec<BlockData<'a, 'gc>>) -> Function<'a, 'gc> {
    let blocks = blocks.into_iter().collect_in(arena);
    Function { id: None, this: Val(0), params: arena.vec(), optional: 0, rest: None, more: arena.vec(), takes_none: false, upvalues: 0, blocks, values, guards: arena.vec(), waits: Vec::new(), reps: Vec::new() }
}

fn block<'a, 'gc>(arena: &'a Trees, params: &[u32], insts: Vec<Inst<'a, 'gc>>, end: End<'a, 'gc>) -> BlockData<'a, 'gc> {
    let sites = vec![0; insts.len()];
    BlockData { params: params.iter().map(|&v| Val(v)).collect_in(arena), insts: insts.into_iter().collect_in(arena), sites, end, end_site: 0, guard: None }
}

#[test]
fn the_verifier_finds_what_is_malformed() {
    let trees = Trees::new();
    let a = &trees;
    fn vals<'a>(arena: &'a Trees, values: &[Val]) -> ragwort_common_alloc::Vec<'a, Val> {
        values.iter().copied().collect_in(arena)
    }
    fn one<'a, 'gc>() -> Inst<'a, 'gc> {
        Inst::Const(Val(1), Value::fixnum(1).unwrap())
    }
    let ok = function(a, 2, vec![block(a, &[], vec![one()], End::Return(Val(1)))]);
    assert_eq!(ok.verify(&[]), Ok(()));
    fn check(function: Function<'_, '_>) -> String {
        function.verify(&[]).unwrap_err()
    }
    assert_eq!(check(function(a, 2, vec![block(a, &[], vec![], End::Return(Val(1)))])), "v1, used in b0, isn't defined");
    assert_eq!(check(function(a, 2, vec![block(a, &[], vec![one(), one()], End::Return(Val(1)))])), "v1 is defined twice");
    assert_eq!(check(function(a, 1, vec![block(a, &[], vec![one()], End::Return(Val(0)))])), "v1 is past the function's values");
    let used_first = vec![Inst::Prim { dst: Val(2), prim: Prim::Intrinsic(Add), args: vals(a, &[Val(1), Val(1)]), spread: false }, one()];
    assert_eq!(check(function(a, 3, vec![block(a, &[], used_first, End::Return(Val(2)))])), "v1, used in b0, isn't defined on every way there");
    // b0 branches to b1 and b2, which both go to b3; v2 is defined only in b1.
    fn diamond<'a, 'gc>(arena: &'a Trees, returned: u32) -> Function<'a, 'gc> {
        let two = Inst::Const(Val(2), Value::fixnum(2).unwrap());
        function(arena, 3, vec![
            block(arena, &[], vec![one()], End::Branch { test: Val(1), then: Block(1), other: Block(2) }),
            block(arena, &[], vec![two], End::Jump(Block(3), vals(arena, &[]))),
            block(arena, &[], vec![], End::Jump(Block(3), vals(arena, &[]))),
            block(arena, &[], vec![], End::Return(Val(returned))),
        ])
    }
    assert_eq!(diamond(a, 1).verify(&[]), Ok(()));
    assert_eq!(check(diamond(a, 2)), "v2, used in b3, isn't defined on every way there");
    fn jumps<'a, 'gc>(arena: &'a Trees, args: Vec<Val>) -> Function<'a, 'gc> {
        function(arena, 3, vec![block(arena, &[], vec![one()], End::Jump(Block(1), vals(arena, &args))), block(arena, &[2], vec![], End::Return(Val(2)))])
    }
    assert_eq!(jumps(a, vec![Val(1)]).verify(&[]), Ok(()));
    assert_eq!(check(jumps(a, vec![])), "b0 jumps to b1 with 0 values, not 1");
    let branch = function(a, 3, vec![
        block(a, &[], vec![one()], End::Branch { test: Val(1), then: Block(1), other: Block(1) }),
        block(a, &[2], vec![], End::Return(Val(2))),
    ]);
    assert_eq!(check(branch), "b0 branches to b1, which takes parameters");
    let unreached = function(a, 2, vec![block(a, &[], vec![one()], End::Return(Val(1))), block(a, &[], vec![], End::Return(Val(1)))]);
    assert_eq!(check(unreached), "b1 can't be reached");
    let entry = function(a, 2, vec![block(a, &[], vec![one()], End::Jump(Block(0), vals(a, &[])))]);
    assert_eq!(check(entry), "b0 goes to the entry");
    let upvalue = function(a, 2, vec![block(a, &[], vec![Inst::Upvalue(Val(1), 0)], End::Return(Val(1)))]);
    assert_eq!(check(upvalue), "b0 loads upvalue 0 of 0");
}

fn quote<'id, 'gc>(t: &mut L4<'id, 'gc>, v: Value<'gc>) -> Id<'id> {
    t.add(Node::Quote(v))
}

fn guard<'gc>(v: u32, body: Core<'gc>, handler: Core<'gc>) -> Core<'gc> {
    Core::Guard(Box::new(crate::front::Guard { var: Var(v), body, handler, traced: true }))
}

/// (+ 1 (guard (e) (s0 5) e))
fn guarded_call<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    add(q(1), guard(0, app(slot(0), vec![q(5)]), var(0)))
}

/// (guard (e) (car s0) 7), in tail position.
fn guarded_tail<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    guard(0, prim(Prim::Intrinsic(Car), vec![slot(0)]), q(7))
}

/// (guard (e) (cons s0 s1) 7)
fn guarded_pure<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    guard(0, prim(Prim::Intrinsic(Cons), vec![slot(0), slot(1)]), q(7))
}

/// (let ((x 1)) (guard (e) (begin (set! x 2) (s0)) x) x)
fn assigned_in_guard<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let body = seq(2, set(0, q(2)), app(slot(0), vec![]));
    let_(vec![(0, q(1))], seq(3, guard(1, body, var(0)), var(0)))
}

#[test]
fn guards_become_blocks_with_a_handler() {
    // The handler is reached only from the block that starts the guard. The `dynamic-wind` state is saved because the body calls.
    assert_eq!(l5_of(guarded_call), "\
function () closure v0:
b0:
  v1 = 1
  v2 = winders
  guard b2 catch b1
b1:
  v6 = caught v2
  jump b3(v6)
b2: guard 0
  v3 = load-slot 0
  v4 = 5
  v5 = call v3 v4
  jump b3(v5)
b3(v7):
  v8 = + v1 v7
  return v8
");
    // A body without calls saves no state. In tail position, the body returns its value, and the handler returns its own.
    assert_eq!(l5_of(guarded_tail), "\
function () closure v0:
b0:
  guard b2 catch b1
b1:
  v3 = caught
  v4 = 7
  return v4
b2: guard 0
  v1 = load-slot 0
  v2 = car v1
  return v2
");
    // A body that cannot fault needs no guard.
    assert_eq!(l5_of(guarded_pure), "\
function () closure v0:
b0:
  v1 = load-slot 0
  v2 = load-slot 1
  v3 = cons v1 v2
  return v3
");
    // A variable assigned in the body has a home. The handler reads it from there, and the body's path keeps the plain value.
    assert_eq!(l5_of(assigned_in_guard), "\
function () closure v0:
b0:
  v1 = 1
  v2 = pin v1
  v3 = winders
  guard b2 catch b1
b1:
  v7 = caught v3
  jump b3(v2 v2)
b2: guard 0
  v4 = 2
  store v2 v4
  v5 = load-slot 0
  v6 = call v5
  jump b3(v6 v4)
b3(v8 v9):
  return v9
");
}

/// Builds `(guard (e) (outside guards (s0 5)) e)` inside `outer` more guards of the same kind. With `add`, the whole is the second
/// operand of `(+ 1 _)`.
fn outside_call<'id, 'gc>(t: &mut L4<'id, 'gc>, guards: u32, outer: u32, add: bool) -> Id<'id> {
    let none = t.list([]);
    let callee = t.add(Node::Intrinsic(Prim::Slot(SlotOp::Load, 0), none));
    let five = quote(t, Value::fixnum(5).unwrap());
    let args = t.list([five]);
    let call = t.add(Node::App(callee, args));
    let mut expr = t.add(Node::Outside(guards, call));
    for var in 0..=outer {
        let caught = t.add(Node::Ref(VarRef::Local(Var(var))));
        expr = t.add(Node::Guard(Var(var), true, expr, caught));
    }
    if !add {
        return expr;
    }
    let one = quote(t, Value::fixnum(1).unwrap());
    let args = t.list([one, expr]);
    t.add(Node::Intrinsic(Prim::Intrinsic(Add), args))
}

fn lowered_outside(guards: u32, outer: u32, add: bool) -> String {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let trees = Trees::new();
        l4::scope(|mut t| {
            let root = outside_call(&mut t, guards, outer, add);
            t.verify(root).unwrap();
            let program = crate::passes::l5::Program::lower(&trees, mc, &t, root).unwrap();
            program.verify().unwrap_or_else(|e| panic!("{e}\n{program}"));
            program.to_string()
        })
    })
}

#[test]
fn a_call_that_is_no_jump_leaves_its_guards_in_a_block_of_its_own() {
    // The callee and the argument are evaluated in the guard. The call is made in a block outside it, and its value is the guard's.
    assert_eq!(lowered_outside(1, 0, true), "\
function () closure v0:
b0:
  v1 = 1
  v2 = winders
  guard b2 catch b1
b1:
  v6 = caught v2
  jump b4(v6)
b2: guard 0
  v3 = load-slot 0
  v4 = 5
  jump b3()
b3:
  v5 = call v3 v4
  jump b4(v5)
b4(v7):
  v8 = + v1 v7
  return v8
");
    // Leaving both guards, the call is a tail call of the outer guard's context.
    assert_eq!(lowered_outside(2, 1, false), "\
function () closure v0:
b0:
  v1 = winders
  guard b2 catch b1
b1:
  v6 = caught v1
  return v6
b2: guard 0
  v2 = winders
  guard b4 catch b3
b3: guard 0
  v5 = caught v2
  return v5
b4: guard 1
  v3 = load-slot 0
  v4 = 5
  jump b5()
b5:
  tail-call v3 v4
");
}

/// `(+ 1 (if (and s0 s1) 7 (s2 9)))`, as `and` expands: `(if (let ((t s0)) (if t s1 t)) 7 (s2 9))`.
fn and_with_a_call_else<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let test = let_(vec![(0, slot(0))], when(var(0), slot(1), var(0)));
    add(q(1), when(test, q(7), app(slot(2), vec![q(9)])))
}

#[test]
fn an_and_test_with_a_call_else_writes_the_else_once_and_makes_no_closure() {
    let lowered = l5_of(and_with_a_call_else);
    // One function: the join of the `else` became a block of the frame, not a closure.
    assert_eq!(lowered.matches("function ").count(), 1, "{lowered}");
    assert!(!lowered.contains("closure v1"), "{lowered}");
    // The `else` call is written once.
    assert_eq!(lowered.matches("load-slot 2").count(), 1, "{lowered}");
    // Both tests branch straight to the code of the `then` or the `else`: the only block with a parameter is the one where the
    // `if` ends. Without the rewrite, the value of the `and` would also pass through a block parameter and be tested again.
    let merges = lowered.lines().filter(|line| line.starts_with('b') && line.contains('(')).count();
    assert_eq!(merges, 1, "{lowered}");
}

/// `(let ((x s3)) (if (and s0 s1 s2) x (s4 x)))` in tail position: a chain of `and`s whose `else` reads a local.
fn and3_with_a_local_else<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let inner = let_(vec![(2, slot(1))], when(var(2), slot(2), var(2)));
    let test = let_(vec![(1, slot(0))], when(var(1), inner, var(1)));
    let_(vec![(0, slot(3))], when(test, var(0), app(slot(4), vec![var(0)])))
}

#[test]
fn a_chain_of_ands_shares_one_join_for_its_else() {
    let lowered = l5_of(and3_with_a_local_else);
    assert_eq!(lowered.matches("function ").count(), 1, "{lowered}");
    assert_eq!(lowered.matches("load-slot 4").count(), 1, "{lowered}");
    // In tail position nothing merges: each test branches to the `then` or to the one `else`.
    let merges = lowered.lines().filter(|line| line.starts_with('b') && line.contains('(')).count();
    assert_eq!(merges, 0, "{lowered}");
}

/// `(fixnum? v)`.
fn is_fixnum<'gc>(v: u32) -> Core<'gc> {
    prim(Prim::Intrinsic(ragwort_common_intrinsics::Intrinsic::IsFixnum), vec![var(v)])
}

/// `(let ((x s0) (y s1)) (if (and (fixnum? x) (fixnum? y)) (+ x y) (s2 x y)))`: the shape of a prelude procedure with a fast
/// path for fixnums and a call for everything else.
fn fixnum_fast_path<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let test = let_(vec![(2, is_fixnum(0))], when(var(2), is_fixnum(1), var(2)));
    let_(vec![(0, slot(0)), (1, slot(1))], when(test, add(var(0), var(1)), app(slot(2), vec![var(0), var(1)])))
}

#[test]
fn a_fixnum_fast_path_joins_its_slow_call() {
    let lowered = l5_of(fixnum_fast_path);
    assert_eq!(lowered.matches("function ").count(), 1, "{lowered}");
    assert_eq!(lowered.matches("load-slot 2").count(), 1, "{lowered}");
    let merges = lowered.lines().filter(|line| line.starts_with('b') && line.contains('(')).count();
    assert_eq!(merges, 0, "{lowered}");
}

/// `(let ((x s0)) (let ((f (lambda () (+ x 1)))) (s1 (f) (f))))`: a thunk that a user wrote, called twice for two arguments. It is
/// no branch join, so cp0 integrates it at each call.
fn user_thunk<'gc>(_: &Mutation<'gc>) -> Core<'gc> {
    let calls = app(slot(1), vec![app(var(1), vec![]), app(var(1), vec![])]);
    let_(vec![(0, slot(0))], let_(vec![(1, lambda(1, &[], add(var(0), q(1))))], calls))
}

#[test]
fn a_thunk_that_a_user_wrote_is_integrated_at_each_call() {
    let lowered = l5_of(user_thunk);
    // One function: the thunk made no closure.
    assert_eq!(lowered.matches("function ").count(), 1, "{lowered}");
    // Its body is copied into both calls, and the only call left is the tail call of `s1`.
    assert_eq!(lowered.matches(" + ").count(), 2, "{lowered}");
    assert_eq!(lowered.matches("call ").count(), 1, "{lowered}");
    assert!(lowered.contains("tail-call"), "{lowered}");
}

/// Lowers `build` to L5, runs `optimize_l5` + `unbox`, validates `verify()`, and returns the printed IR.
fn unboxed_l5_of(build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>) -> String {
    let arena = Arena::new(1 << 24, 0);
    arena.mutate(|mc| {
        let trees = ragwort_common_alloc::Arena::new();
        let pipeline = crate::passes::Pipeline { runtime: &crate::compiler::NoRuntime, options: crate::passes::CompilerOptions::DEFAULT };
        let mut p = pipeline.core_to_l5(mc, &trees, &build(mc), &mut crate::passes::ir::Origins::default()).unwrap();
        pipeline.optimize_l5(&mut p);
        p.unbox(mc, &trees).unwrap();
        p.verify().unwrap_or_else(|e| panic!("{e}\n{p}"));
        p.to_string()
    })
}

#[test]
fn unbox_promotes_bounded_fixnum_loop() {
    use ragwort_common_intrinsics::Intrinsic::Lt;
    let ir = unboxed_l5_of(|_| {
        // (let loop ((i 0)) (if (< i 1000) (loop (+ i 1)) i))
        let loop_ = lambda(1, &[1], when(prim(Prim::Intrinsic(Lt), vec![var(1), q(1000)]), app(var(0), vec![add(var(1), q(1))]), var(1)));
        letrec(vec![(0, loop_)], app(var(0), vec![q(0)]))
    });
    assert!(ir.contains("i64.lt"), "{ir}");
    assert!(ir.contains("i64.add"), "{ir}");
    assert!(ir.contains("box.i64"), "{ir}");
    assert!(!ir.contains(" + "), "tagged add should be eliminated:\n{ir}");
    assert!(!ir.contains(" < "), "tagged lt should be eliminated:\n{ir}");
}

#[test]
fn unbox_promotes_float_and_mixed_loop() {
    use ragwort_common_intrinsics::Intrinsic::Lt;
    let ir = unboxed_l5_of(|mc| {
        let zero_f = Core::Quote(Value::flonum(mc, 0.0).unwrap());
        // (let loop ((i 0) (acc 0.0)) (if (< i 1000) (loop (+ i 1) (+ acc i)) acc))
        let loop_ = lambda(
            1,
            &[1, 2],
            when(
                prim(Prim::Intrinsic(Lt), vec![var(1), q(1000)]),
                app(var(0), vec![add(var(1), q(1)), add(var(2), var(1))]),
                var(2),
            ),
        );
        letrec(vec![(0, loop_)], app(var(0), vec![q(0), zero_f]))
    });
    assert!(ir.contains("i64.lt"), "{ir}");
    assert!(ir.contains("i64.add"), "{ir}");
    assert!(ir.contains("f64.convert_i64"), "{ir}");
    assert!(ir.contains("f64.add"), "{ir}");
    assert!(ir.contains("box.f64"), "{ir}");
    assert!(!ir.contains(" + "), "all adds should be unboxed:\n{ir}");
}

#[test]
fn unbox_preserves_overflow_when_unbounded() {
    // (+ MAX_FIXNUM 1) must NOT unbox into wrapping i64.add (it overflows to a bignum).
    let ir = unboxed_l5_of(|_| add(q(Value::MAX_FIXNUM), q(1)));
    assert!(!ir.contains("i64.add"), "overflowing add must stay tagged:\n{ir}");
}

#[test]
fn unbox_converges_on_long_rotating_loop() {
    use ragwort_common_intrinsics::Intrinsic::Lt;
    // Rotate 10 variables around a loop where the 10th starts as a non-number (#f);
    // fixed-point analysis must converge past 6 sweeps and refuse to unbox `(+ a0 1)`.
    let ir = unboxed_l5_of(|_| {
        // vars: 0 = loop, 1 = counter, 10..20 = rotating tuple
        let params: Vec<u32> = std::iter::once(1).chain(10..20).collect();
        let next_args: Vec<Core<'_>> = std::iter::once(add(var(1), q(1)))
            .chain((11..20).map(var))
            .chain(std::iter::once(var(10)))
            .collect();
        let body = when(
            prim(Prim::Intrinsic(Lt), vec![var(1), q(12)]),
            app(var(0), next_args),
            add(var(10), q(1)),
        );
        let init_args: Vec<Core<'_>> = std::iter::once(q(0))
            .chain((0..9).map(|_| q(0)))
            .chain(std::iter::once(Core::Quote(Value::FALSE)))
            .collect();
        letrec(vec![(0, lambda(1, &params, body))], app(var(0), init_args))
    });
    assert!(ir.contains(" + "), "rotating non-fixnum must keep final add tagged:\n{ir}");
}

#[test]
fn unbox_clears_stale_nested_if_refinement() {
    use ragwort_common_intrinsics::Intrinsic::Lt;
    // Loop with an inner `if`: `limit` starts at 10 on entry and widens to `MAX_FIXNUM` on the backedge,
    // while `i` starts at 0 and becomes `MAX_FIXNUM`. A stale refinement from sweep 0 must NOT survive!
    let ir = unboxed_l5_of(|_| {
        // vars: 0 = loop, 1 = i, 2 = limit, 3 = step
        let inner_add = add(var(1), q(1));
        let branch_inner = when(slot(0), inner_add, var(1));
        let body = when(
            prim(Prim::Intrinsic(Lt), vec![var(3), q(2)]),
            when(
                prim(Prim::Intrinsic(Lt), vec![var(1), var(2)]),
                app(var(0), vec![q(Value::MAX_FIXNUM), q(Value::MAX_FIXNUM), add(var(3), q(1))]),
                branch_inner,
            ),
            var(1),
        );
        letrec(vec![(0, lambda(1, &[1, 2, 3], body))], app(var(0), vec![q(0), q(10), q(0)]))
    });
    // The final `(+ i 1)` can execute with `i == MAX_FIXNUM` and MUST remain tagged.
    assert!(ir.contains(" + "), "nested-if add that can overflow must stay tagged:\n{ir}");
}

