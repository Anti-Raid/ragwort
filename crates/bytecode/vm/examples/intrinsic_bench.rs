//! Compares the cost of one call of a core intrinsic and of a host call on the counter of a countdown loop of 10 million rounds.
//! Run one variant per process and count its instructions:
//!
//! ```text
//! cargo build --release --example intrinsic_bench
//! /usr/bin/time -l target/release/examples/intrinsic_bench host
//! ```
//!
//! The variants are `none` (the loop alone), `core`, `host` and `host-reply`. `core` does `(eq? n n)`. `host` makes a host call that
//! returns its argument, and `host-reply` one that replies with a call of a procedure that returns it. `type-of` and `void?` call those core intrinsics on the counter. Two more yield each call to the host, which answers it:
//! `wait` answers in the same step, and `wait-step` in the next step, as an async host does.
//!
//! With the environment variable `SLICES` set, the run prints the number of times that it paused and the time that it took. A run
//! pauses after each slice of fuel.

use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::vector::Vectors;
use ragwort_bytecode_vm::Intrinsic::{Add, Eq};
use ragwort_bytecode_vm::objects::{Bytecode, Closure, ModuleFields};
use ragwort_bytecode_vm::{Machine, Op, Outcome, SEGMENT};
use ragwort_bytecode_vm::Fault;
use ragwort_bytecode_vm::host::{HostCx, HostLib, HostLibrary, Reply, host_call};
use ragwort_common_core::module::Modules;

/// The rounds of the loop.
const ROUNDS: i64 = 10_000_000;

/// Returns its argument.
#[host_call(crate = ragwort_bytecode_vm::host, name = "same")]
fn same<'gc, C: HostCx<'gc>>(_cx: &mut C, value: C::Value) -> C::Value {
    value
}

/// Calls `procedure` with `argument`.
#[host_call(crate = ragwort_bytecode_vm::host, name = "call-with")]
fn call_with<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, argument: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::Call(procedure, cx.list(&[argument])?))
}

/// Yields to the host and waits for it.
#[host_call(crate = ragwort_bytecode_vm::host, name = "wait")]
fn wait<'gc, C: HostCx<'gc>>(cx: &mut C, _value: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::HostYield(cx.list(&[])?))
}

/// The host calls of the bench, numbered in this order.
#[derive(HostLibrary)]
#[host_library(crate = ragwort_bytecode_vm::host)]
enum Bench {
    Same,
    CallWith,
    Wait,
}

static HOSTS: [HostLib; 1] = [HostLib::of::<Bench>()];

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

/// Makes the countdown of `ops`, root 0 a coroutine that runs it, and a machine for the host to enter the coroutine. Module slot 1
/// holds a procedure that returns its argument.
fn start<'gc>(mc: &Mutation<'gc>, ops: Vec<Op>) -> Machine {
    let symbols = ragwort_common_types::symbol::Symbols::with_seed(mc, 1).expect("alloc");
    let name = symbols.intern_str(&ragwort_common_types::string::Strings::new(mc), "bench").expect("alloc");
    let owner = Modules(mc).make(name, &[fix(0), fix(1)]).expect("alloc");
    let constants = Vectors::new(mc).immutable_from_slice(&[fix(0), fix(-1)]).expect("alloc").value(mc);
    let captures = mc.frozen(Box::from([])).expect("alloc");
    let code = Bytecode::new(mc, mc.frozen(Box::from(ops)).expect("alloc"), constants, captures, 1, Some(owner), Value::FALSE, Value::FALSE, 0, Value::FALSE, 0, 0, None, None, None).expect("alloc");
    let count = Value::object(mc, Closure::new(mc, Some(code), 0, Value::VOID).expect("alloc"));
    owner.items(mc).set(mc, 0, count);
    let returns = [Op::Return { src: 1 }];
    let identity_code = Bytecode::new(mc, mc.frozen(Box::from(returns)).expect("alloc"), constants, captures, 1, Some(owner), Value::FALSE, Value::FALSE, 0, Value::FALSE, 0, 0, None, None, None).expect("alloc");
    owner.items(mc).set(mc, 1, Value::object(mc, Closure::new(mc, Some(identity_code), 0, Value::VOID).expect("alloc")));
    mc.set_root(0, ragwort_bytecode_vm::Machine::make_coroutine(mc, count).expect("alloc"));
    let mut machine = Machine::empty(mc, SEGMENT).expect("machine");
    machine.set_hosts(&HOSTS);
    machine
}

fn main() {
    let variant = std::env::args().nth(1).unwrap_or_default();
    let body: Vec<Op> = match variant.as_str() {
        "none" => vec![],
        "core" => vec![Op::Intrinsic2 { dst: 6, a: 1, b: 1, intrinsic: Eq.to_u16() }],
        "type-of" => vec![Op::Intrinsic1 { dst: 6, a: 1, intrinsic: ragwort_bytecode_vm::Intrinsic::TypeOf.to_u16() }],
        "void?" => vec![Op::Intrinsic1 { dst: 6, a: 1, intrinsic: ragwort_bytecode_vm::Intrinsic::IsVoid.to_u16() }],
        "host" => vec![Op::Move { dst: 6, src: 1 }, Op::CallHost { base: 6, args: 1, host: Bench::Same as u16 }, Op::LoadAcc { dst: 6 }],
        "host-reply" => vec![Op::LoadSlot { dst: 6, slot: 1 }, Op::Move { dst: 7, src: 1 }, Op::CallHost { base: 6, args: 2, host: Bench::CallWith as u16 }, Op::LoadAcc { dst: 6 }],
        "wait" | "wait-step" => vec![Op::Move { dst: 6, src: 1 }, Op::CallHost { base: 6, args: 1, host: Bench::Wait as u16 }, Op::LoadAcc { dst: 6 }],
        _ => {
            eprintln!("usage: intrinsic_bench none|core|type-of|void?|host|host-reply|wait|wait-step");
            std::process::exit(2);
        }
    };
    let mut arena = Arena::new(1 << 28, 1);
    let mut machine = arena.mutate(|mc| start(mc, countdown(&body)));
    let same_step = variant == "wait";
    let mut entered = false;
    let mut waiting = false;
    let mut pauses = 0u64;
    let started = std::time::Instant::now();
    while !arena
        .step(|mc| {
            let mut outcome = if !entered {
                entered = true;
                machine.resume_coroutine(mc, mc.root(0), &[fix(ROUNDS)]).expect("enter")
            } else if waiting {
                machine.resume_coroutine(mc, mc.root(0), &[Value::TRUE]).expect("resume")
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
                    _ => panic!("the countdown stopped"),
                }
            }
        })
        .expect("room")
    {}
    if std::env::var_os("SLICES").is_some() {
        let elapsed = started.elapsed();
        eprintln!("{pauses} pauses in {elapsed:?}: {:.1} microseconds for each", elapsed.as_secs_f64() * 1e6 / pauses.max(1) as f64);
    }
}
