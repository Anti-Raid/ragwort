//! Compares the cost of one call of a core intrinsic, a value intrinsic and a reply intrinsic. Each does `(eq? n n)` on the counter of a
//! countdown loop of 10 million rounds. Run one variant per process and count its instructions:
//!
//! ```text
//! cargo build --release --example intrinsic_bench
//! /usr/bin/time -l target/release/examples/intrinsic_bench value
//! ```
//!
//! The variants are `none` (the loop alone), `core`, `value` and `reply`.

use ragwort_types::gc::{Arena, Mutation, Value};
use ragwort_types::vector::Vectors;
use ragwort_vm::CoreIntrinsic::{Add, Eq};
use ragwort_vm::objects::{Bytecode, Closure, ModuleFields};
use ragwort_vm::{IntrinsicOp, IntrinsicTable, Fault, Group, HostArgs, HostContext, Machine, Op, Operands, Outcome, Reply, SEGMENT, Traits, module};

/// The rounds of the loop.
const ROUNDS: i64 = 10_000_000;

/// A group with two operations that are `eq?` of two values: `same?`, a value operation, and `reply-same?`, a reply operation.
struct Same;

impl Group for Same {
    const TABLE: &'static IntrinsicTable = &IntrinsicTable { name: "same", ops: &[IntrinsicOp::value("same?", 2, Traits::FOLD.union(Traits::DISCARD)), IntrinsicOp::reply("reply-same?", 2, Traits::empty())] };

    #[inline]
    fn call<'gc>(_: u16, _: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        Ok(same(args.get(0), args.get(1)))
    }

    fn reply<'s, 'gc>(_: u16, _: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
        Ok(Reply::Value(same(args.get(0).unwrap_or(Value::VOID), args.get(1).unwrap_or(Value::VOID))))
    }
}

type Groups = ragwort_vm::intrinsics!(Same);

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
        Op::CallCore { base: 3, args: 2, intrinsic: Eq },
        Op::LoadAcc { dst: 5 },
        Op::JumpIfFalse { test: 5, offset: 1 },
        Op::Return { src: 3 },
    ];
    ops.extend_from_slice(body);
    ops.extend([
        Op::LoadConst { dst: 4, index: 1 },
        Op::Move { dst: 3, src: 1 },
        Op::CallCore { base: 3, args: 2, intrinsic: Add },
        Op::LoadAcc { dst: 7 },
        Op::LoadSlot { dst: 6, slot: 0 },
        Op::TailCall { base: 6, args: 1 },
    ]);
    ops
}

fn fix<'gc>(number: i64) -> Value<'gc> {
    Value::fixnum(number).expect("fixnum")
}

/// Makes the countdown of `ops` and a machine that runs it.
fn start<'gc>(mc: &Mutation<'gc>, ops: Vec<Op>) -> Machine {
    let owner = module::new(mc, Value::FALSE, &[fix(0)]).expect("alloc");
    let constants = Vectors::new(mc).immutable_from_slice(&[fix(0), fix(-1)]).expect("alloc").value(mc);
    let captures = mc.frozen(Box::from([])).expect("alloc");
    let code = Bytecode::new(mc, mc.frozen(Box::from(ops)).expect("alloc"), constants, captures, 1, Some(owner), Value::FALSE, Value::FALSE, 0, Value::FALSE, 0, 0, None, None, None).expect("alloc");
    let count = Value::object(mc, Closure::new(mc, Some(code), 0, Value::VOID).expect("alloc"));
    owner.items(mc).set(mc, 0, count);
    Machine::start(mc, ragwort_vm::Groups::of::<Groups>(), SEGMENT, count, &[fix(ROUNDS)]).expect("start")
}

fn main() {
    let variant = std::env::args().nth(1).unwrap_or_default();
    let body: Vec<Op> = match variant.as_str() {
        "none" => vec![],
        "core" => vec![Op::CallCore2 { dst: 6, a: 1, b: 1, intrinsic: Eq }],
        "value" => vec![Op::Intrinsic2 { dst: 6, a: 1, b: 1, group: 0, operation: 0 }],
        "reply" => vec![Op::Move { dst: 6, src: 1 }, Op::Move { dst: 7, src: 1 }, Op::CallIntrinsic { base: 6, args: 2, group: 0, operation: 1 }, Op::LoadAcc { dst: 6 }],
        _ => {
            eprintln!("usage: intrinsic_bench none|core|value|reply");
            std::process::exit(2);
        }
    };
    let mut arena = Arena::new(1 << 28, 0);
    let mut machine = arena.mutate(|mc| start(mc, countdown(&body)));
    while !arena
        .step(|mc| match machine.run(mc).expect("run") {
            Outcome::Done(_) => true,
            Outcome::Paused => false,
            _ => panic!("the countdown stopped"),
        })
        .expect("room")
    {}
}
