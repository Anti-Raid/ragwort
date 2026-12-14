//! Benchmarks the run loop with these programs:
//!
//! - A tail-recursive countdown, which exercises calls and jumps in one frame. It reads itself from
//!   a register, from a module variable, or from a module variable with a check that it is defined.
//! - A deep non-tail sum, which exercises frames, segment overflow and underflow.
//! - A countdown that calls a closure on each iteration, compared with one that calls a reply
//!   operation of an intrinsic group and one that yields to the host. The host resumes each call immediately.
//!   The last two are disabled until host calls replace intrinsic groups.

use std::hint::black_box;
use std::time::Instant;

use ragwort_types::gc::{Arena, Gc, Mutation, Value};
use ragwort_types::vector::Vectors;
use ragwort_vm::Intrinsic::{Add, Eq};
use ragwort_vm::objects::{Bytecode, Closure, Module, ModuleFields};
use ragwort_vm::{Machine, Op, Outcome, SEGMENT};
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_vm::{Fault, HostArgs, HostContext, Reply};
use ragwort_vm_core::module::Modules;

/// `(define (count n) (if (eq? 0 n) 0 (count (+ n -1))))`
const COUNT: &[Op] = &[
    Op::LoadConst { dst: 3, index: 0 },
    Op::Move { dst: 4, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
    Op::LoadAcc { dst: 5 },
    Op::JumpIfFalse { test: 5, offset: 1 },
    Op::Return { src: 3 },
    Op::LoadConst { dst: 4, index: 1 },
    Op::Move { dst: 3, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
    Op::LoadAcc { dst: 7 },
    Op::Move { dst: 6, src: 0 },
    Op::TailCall { base: 6, args: 1 },
];

/// `(define (sum n) (if (eq? 0 n) 0 (+ n (sum (+ n -1)))))`
const SUM: &[Op] = &[
    Op::LoadConst { dst: 3, index: 0 },
    Op::Move { dst: 4, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
    Op::LoadAcc { dst: 5 },
    Op::JumpIfFalse { test: 5, offset: 1 },
    Op::Return { src: 3 },
    Op::LoadConst { dst: 4, index: 1 },
    Op::Move { dst: 3, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
    Op::LoadAcc { dst: 9 },
    Op::Move { dst: 8, src: 0 },
    Op::Call { base: 8, args: 1 },
    Op::LoadAcc { dst: 4 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
    Op::LoadAcc { dst: 3 },
    Op::Return { src: 3 },
];

/// `(define (count n) (if (eq? 0 n) 0 (begin (f n) (count (+ n -1)))))`, with `f` constant 2.
const CALLS: &[Op] = &[
    Op::LoadConst { dst: 3, index: 0 },
    Op::Move { dst: 4, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
    Op::LoadAcc { dst: 5 },
    Op::JumpIfFalse { test: 5, offset: 1 },
    Op::Return { src: 3 },
    Op::LoadConst { dst: 6, index: 2 },
    Op::Move { dst: 7, src: 1 },
    Op::Call { base: 6, args: 1 },
    Op::LoadConst { dst: 4, index: 1 },
    Op::Move { dst: 3, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
    Op::LoadAcc { dst: 7 },
    Op::Move { dst: 6, src: 0 },
    Op::TailCall { base: 6, args: 1 },
];

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// The same as [`CALLS`], with a reply operation as `f`. The operation is patched in by [`reply_calls`].
const HOST_CALLS: &[Op] = &[
    Op::LoadConst { dst: 3, index: 0 },
    Op::Move { dst: 4, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
    Op::LoadAcc { dst: 5 },
    Op::JumpIfFalse { test: 5, offset: 1 },
    Op::Return { src: 3 },
    Op::Move { dst: 6, src: 1 },
    Op::CallIntrinsic { base: 6, args: 1, index: 0 },
    Op::LoadConst { dst: 4, index: 1 },
    Op::Move { dst: 3, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
    Op::LoadAcc { dst: 7 },
    Op::Move { dst: 6, src: 0 },
    Op::TailCall { base: 6, args: 1 },
];

/// The same as [`COUNT`], except that it reads itself from variable 0 of its module, as a procedure defined at top level does.
const SLOT_COUNT: &[Op] = &[
    Op::LoadConst { dst: 3, index: 0 },
    Op::Move { dst: 4, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
    Op::LoadAcc { dst: 5 },
    Op::JumpIfFalse { test: 5, offset: 1 },
    Op::Return { src: 3 },
    Op::LoadConst { dst: 4, index: 1 },
    Op::Move { dst: 3, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
    Op::LoadAcc { dst: 7 },
    Op::LoadSlot { dst: 6, slot: 0 },
    Op::TailCall { base: 6, args: 1 },
];

/// The same as [`SLOT_COUNT`], except that it checks that the variable is defined.
const CHECKED_COUNT: &[Op] = &[
    Op::LoadConst { dst: 3, index: 0 },
    Op::Move { dst: 4, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
    Op::LoadAcc { dst: 5 },
    Op::JumpIfFalse { test: 5, offset: 1 },
    Op::Return { src: 3 },
    Op::LoadConst { dst: 4, index: 1 },
    Op::Move { dst: 3, src: 1 },
    Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
    Op::LoadAcc { dst: 7 },
    Op::LoadSlotChecked { dst: 6, slot: 0 },
    Op::TailCall { base: 6, args: 1 },
];

/// `(lambda (x) x)`
const IDENTITY: &[Op] = &[Op::Return { src: 1 }];

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// A group of two reply operations: `identity` returns its argument and `defer` yields to the host and waits for it.
#[derive(ragwort_vm::Group)]
#[group(name = "bench", number = 273, replies = reply)]
enum Bench {
    #[reply("identity", 1)] Identity,
    #[reply("defer", 1)] Defer,
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
fn reply<'s, 'gc>(op: Bench, _: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    match op {
        Bench::Identity => Ok(Reply::Value(args.get(0).ok_or(Fault::Arity)?)),
        Bench::Defer => Ok(Reply::HostYield(Value::NULL)),
    }
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
const REPLY_IDENTITY: u16 = Bench::Identity.op();
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
const REPLY_DEFER: u16 = Bench::Defer.op();

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
type Groups = ragwort_vm::intrinsics!(Bench);

/// The kind of procedure that [`CALLS`] or [`HOST_CALLS`] calls. `Reply` is a reply operation of [`Bench`]. `Slot` marks a
/// countdown that reads itself from a module variable.
#[derive(Clone, Copy)]
enum Callee {
    None,
    Closure,
    // Disabled until host calls replace intrinsic groups.
    #[cfg(any())]
    Reply,
    Slot,
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Returns [`HOST_CALLS`] with its call of operation 0 replaced by a call of `operation`. The machine has only the [`Bench`] group,
/// so the index of an operation is its number.
fn reply_calls(operation: u16) -> Vec<Op> {
    let mut ops = HOST_CALLS.to_vec();
    for op in &mut ops {
        if let Op::CallIntrinsic { base, args, .. } = *op {
            *op = Op::CallIntrinsic { base, args, index: operation };
        }
    }
    ops
}

/// Prints the best time per call when running `ops` with argument `n`, over `runs` runs. Replies to
/// each call that waits for the host with void.
fn time(name: &str, ops: &[Op], callee: Callee, n: i64, runs: usize) {
    fn fix<'gc>(number: i64) -> Value<'gc> {
        Value::fixnum(number).expect("fixnum")
    }
    fn closure<'gc>(mc: &Mutation<'gc>, owner: Gc<'gc, Module>, ops: &[Op], constants: Value<'gc>) -> Value<'gc> {
        let captures = mc.frozen(Box::from([])).expect("alloc");
        let code = Bytecode::new(mc, mc.frozen(Box::from(ops)).expect("alloc"), constants, captures, 1, Some(owner), Value::FALSE, Value::FALSE, 0, Value::FALSE, 0, 0, None, None, None).expect("alloc");
        Value::object(mc, Closure::new(mc, Some(code), 0, Value::VOID).expect("alloc"))
    }
    let mut arena = Arena::new(1 << 28, 1);
    let mut best = f64::MAX;
    for _ in 0..runs {
        arena.collect();
        let mut machine = arena.mutate(|mc| {
            let empty = Vectors::new(mc).immutable_from_slice(&[]).expect("alloc").value(mc);
            let owner = Modules(mc).make(Value::FALSE, &[fix(0)]).expect("alloc");
            let f = match callee {
                Callee::None => Value::VOID,
                Callee::Closure => closure(mc, owner, IDENTITY, empty),
                // Disabled until host calls replace intrinsic groups.
                #[cfg(any())]
                Callee::Reply => Value::VOID,
                Callee::Slot => Value::VOID,
            };
            let constants = Vectors::new(mc).immutable_from_slice(&[fix(0), fix(-1), f]).expect("alloc");
            let count = closure(mc, owner, ops, constants.value(mc));
            owner.items(mc).set(mc, 0, count);
            // The countdown runs in a coroutine, so that it can yield to the host.
            mc.set_root(0, ragwort_vm::Machine::make_coroutine(mc, count).expect("alloc"));
            Machine::empty(mc, SEGMENT).expect("machine")
        });
        let start = Instant::now();
        let mut entered = false;
        while !arena
            .step(|mc| {
                let mut outcome = if entered {
                    machine.run(mc).expect("run")
                } else {
                    entered = true;
                    machine.resume_coroutine(mc, mc.root(0), &[fix(n)]).expect("enter")
                };
                loop {
                    match black_box(outcome) {
                        Outcome::Yielded(_) => outcome = machine.resume_coroutine(mc, mc.root(0), &[Value::VOID]).expect("resume"),
                        Outcome::Done(_) => return true,
                        _ => return false,
                    }
                }
            })
            .expect("room")
        {}
        let ns = start.elapsed().as_nanos() as f64 / n as f64;
        best = best.min(ns);
    }
    println!("{name:<36} {best:>8.2} ns/call");
}

fn main() {
    time("tail-recursive countdown (1e7)", COUNT, Callee::None, 10_000_000, 5);
    time("countdown through a module variable", SLOT_COUNT, Callee::Slot, 10_000_000, 5);
    time("countdown through a checked variable", CHECKED_COUNT, Callee::Slot, 10_000_000, 5);
    time("non-tail sum, 1e6 deep", SUM, Callee::None, 1_000_000, 5);
    time("non-tail sum, 1e3 deep", SUM, Callee::None, 1_000, 2000);
    time("countdown calling a closure", CALLS, Callee::Closure, 1_000_000, 5);
    // Disabled until host calls replace intrinsic groups.
    #[cfg(any())]
    time("countdown calling a reply operation", &reply_calls(REPLY_IDENTITY), Callee::Reply, 1_000_000, 5);
    #[cfg(any())]
    time("countdown yielding to the host", &reply_calls(REPLY_DEFER), Callee::Reply, 1_000_000, 5);
}
