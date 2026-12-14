//! Compares the cost of one call of a core intrinsic, a value intrinsic and a reply intrinsic. Each does `(eq? n n)` on the counter of a
//! countdown loop of 10 million rounds. Run one variant per process and count its instructions:
//!
//! ```text
//! cargo build --release --example intrinsic_bench
//! /usr/bin/time -l target/release/examples/intrinsic_bench value
//! ```
//!
//! The variants are `none` (the loop alone), `core`, `value` and `reply`. `type-of` and `void?` call those core intrinsics on the counter. Two more yield each call to the host, which answers it:
//! `wait` answers in the same step, and `wait-step` in the next step, as an async host does. `outside` and `outside-step` make each
//! call a host call between steps ([`Reply::HostCall`]), which the host answers in the same step or the next one.
//!
//! The variants `value`, `reply`, `wait`, `wait-step`, `outside` and `outside-step` are disabled until host calls replace
//! intrinsic groups.
//!
//! With the environment variable `SLICES` set, the run prints the number of times that it paused and the time that it took. A run
//! pauses after each slice of fuel.

use ragwort_types::gc::{Arena, Mutation, Value};
use ragwort_types::vector::Vectors;
use ragwort_vm::Intrinsic::{Add, Eq};
use ragwort_vm::objects::{Bytecode, Closure, ModuleFields};
use ragwort_vm::{Machine, Op, Outcome, Reply, SEGMENT};
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_vm::{Fault, HostArgs, HostContext, Operands};
use ragwort_vm_core::module::Modules;

/// The rounds of the loop.
const ROUNDS: i64 = 10_000_000;

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// A group with two operations that are `eq?` of two values: `same?`, a value operation, and `reply-same?`, a reply operation.
/// `wait` yields to the host and waits for it.
#[derive(ragwort_vm::Group)]
#[group(name = "same", number = 272, calls = call, replies = reply)]
enum Bench {
    #[op("same?", 2, FOLD | DISCARD)] IsSame,
    #[reply("reply-same?", 2)] ReplySame,
    #[reply("wait", 2)] Wait,
    #[reply("outside", 2)] Outside,
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
fn call<'gc>(_: Bench, _: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    Ok(same(args.get(0), args.get(1)))
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
fn reply<'s, 'gc>(op: Bench, _: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    if op == Bench::Wait {
        return Ok(Reply::HostYield(Value::NULL));
    }
    if op == Bench::Outside {
        return Ok(Reply::HostCall);
    }
    Ok(Reply::Value(same(args.get(0).unwrap_or(Value::VOID), args.get(1).unwrap_or(Value::VOID))))
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
type Groups = ragwort_vm::intrinsics!(Bench);

/// Returns `#t` if `first` and `second` are the same value, and `#f` otherwise.
fn same<'gc>(first: Value<'gc>, second: Value<'gc>) -> Value<'gc> {
    if first == second {
        Value::TRUE
    } else {
        Value::FALSE
    }
}

/// Returns `(define (count n) (if (eq? 0 n) 0 (begin <body> (count (+ n -1)))))`. `body` writes register 6 or nothing.
fn countdown(body: &[Op]) -> Vec<Op> {
    let mut ops = vec![
        Op::LoadConst { dst: 3, index: 0 },
        Op::Move { dst: 4, src: 1 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: Eq.to_u16() },
        Op::LoadAcc { dst: 5 },
        Op::JumpIfFalse { test: 5, offset: 1 },
        Op::Return { src: 3 },
    ];
    ops.extend_from_slice(body);
    ops.extend([
        Op::LoadConst { dst: 4, index: 1 },
        Op::Move { dst: 3, src: 1 },
        Op::Intrinsic { base: 3, args: 2, intrinsic: Add.to_u16() },
        Op::LoadAcc { dst: 7 },
        Op::LoadSlot { dst: 6, slot: 0 },
        Op::TailCall { base: 6, args: 1 },
    ]);
    ops
}

fn fix<'gc>(number: i64) -> Value<'gc> {
    Value::fixnum(number).expect("fixnum")
}

/// Makes the countdown of `ops`, root 0 a coroutine that runs it, and a machine for the host to enter the coroutine.
fn start<'gc>(mc: &Mutation<'gc>, ops: Vec<Op>) -> Machine {
    let owner = Modules(mc).make(Value::FALSE, &[fix(0)]).expect("alloc");
    let constants = Vectors::new(mc).immutable_from_slice(&[fix(0), fix(-1)]).expect("alloc").value(mc);
    let captures = mc.frozen(Box::from([])).expect("alloc");
    let code = Bytecode::new(mc, mc.frozen(Box::from(ops)).expect("alloc"), constants, captures, 1, Some(owner), Value::FALSE, Value::FALSE, 0, Value::FALSE, 0, 0, None, None, None).expect("alloc");
    let count = Value::object(mc, Closure::new(mc, Some(code), 0, Value::VOID).expect("alloc"));
    owner.items(mc).set(mc, 0, count);
    mc.set_root(0, ragwort_vm::Machine::make_coroutine(mc, count).expect("alloc"));
    Machine::empty(mc, SEGMENT).expect("machine")
}

/// Answers the host call that `machine` waits for with `eq?` of its two arguments.
fn answer<'gc>(mc: &Mutation<'gc>, machine: &mut Machine) -> Outcome<'gc> {
    let call = machine.pending_call(mc).expect("a host call");
    let answer = same(call.args.get(0).unwrap_or(Value::VOID), call.args.get(1).unwrap_or(Value::VOID));
    machine.answer(mc, Reply::Value(answer)).expect("answer")
}

fn main() {
    let variant = std::env::args().nth(1).unwrap_or_default();
    let body: Vec<Op> = match variant.as_str() {
        "none" => vec![],
        "core" => vec![Op::Intrinsic2 { dst: 6, a: 1, b: 1, intrinsic: Eq.to_u16() }],
        "type-of" => vec![Op::Intrinsic1 { dst: 6, a: 1, intrinsic: ragwort_vm::Intrinsic::TypeOf.to_u16() }],
        "void?" => vec![Op::Intrinsic1 { dst: 6, a: 1, intrinsic: ragwort_vm::Intrinsic::IsVoid.to_u16() }],
        // Disabled until host calls replace intrinsic groups.
        #[cfg(any())]
        "value" => vec![Op::Intrinsic2 { dst: 6, a: 1, b: 1, index: 0 }],
        #[cfg(any())]
        "reply" => vec![Op::Move { dst: 6, src: 1 }, Op::Move { dst: 7, src: 1 }, Op::CallIntrinsic { base: 6, args: 2, index: 1 }, Op::LoadAcc { dst: 6 }],
        #[cfg(any())]
        "wait" | "wait-step" => vec![Op::Move { dst: 6, src: 1 }, Op::Move { dst: 7, src: 1 }, Op::CallIntrinsic { base: 6, args: 2, index: 2 }, Op::LoadAcc { dst: 6 }],
        #[cfg(any())]
        "outside" | "outside-step" => vec![Op::Move { dst: 6, src: 1 }, Op::Move { dst: 7, src: 1 }, Op::CallIntrinsic { base: 6, args: 2, index: 3 }, Op::LoadAcc { dst: 6 }],
        _ => {
            eprintln!("usage: intrinsic_bench none|core|type-of|void?");
            std::process::exit(2);
        }
    };
    let mut arena = Arena::new(1 << 28, 1);
    let mut machine = arena.mutate(|mc| start(mc, countdown(&body)));
    let same_step = variant == "wait" || variant == "outside";
    let mut entered = false;
    let mut waiting = false;
    let mut calling = false;
    let mut calls = 0u64;
    let mut pauses = 0u64;
    let started = std::time::Instant::now();
    while !arena
        .step(|mc| {
            let mut outcome = if !entered {
                entered = true;
                machine.resume_coroutine(mc, mc.root(0), &[fix(ROUNDS)]).expect("enter")
            } else if waiting {
                machine.resume_coroutine(mc, mc.root(0), &[Value::TRUE]).expect("resume")
            } else if calling {
                calling = false;
                calls += 1;
                answer(mc, &mut machine)
            } else {
                machine.run(mc).expect("run")
            };
            loop {
                match outcome {
                    Outcome::Done(_) => return true,
                    Outcome::Paused => {
                        waiting = false;
                        pauses += 1;
                        return false;
                    }
                    Outcome::Yielded(_) if same_step => outcome = machine.resume_coroutine(mc, mc.root(0), &[Value::TRUE]).expect("resume"),
                    Outcome::Yielded(_) => {
                        waiting = true;
                        return false;
                    }
                    Outcome::HostCall if same_step => {
                        calls += 1;
                        outcome = answer(mc, &mut machine);
                    }
                    Outcome::HostCall => {
                        calling = true;
                        return false;
                    }
                    _ => panic!("the countdown stopped"),
                }
            }
        })
        .expect("room")
    {}
    if std::env::var_os("SLICES").is_some() {
        let elapsed = started.elapsed();
        eprintln!("{pauses} pauses in {elapsed:?}: {:.1} microseconds for each", elapsed.as_secs_f64() * 1e6 / pauses.max(1) as f64);
        eprintln!("{calls} host calls");
    }
}
