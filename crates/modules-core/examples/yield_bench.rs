//! Compares a yield of a host function with `co/yield`. A loop of a million rounds resumes a coroutine, and the coroutine yields once
//! for each resume. Run one variant per process and count its instructions:
//!
//! ```text
//! cargo build --release -p ragwort-modules-core --example yield_bench
//! /usr/bin/time -l target/release/examples/yield_bench host
//! ```
//!
//! The variants:
//! - `loop`: the loop alone, with a value intrinsic call in place of the resume.
//! - `co`: the coroutine yields with `(co/yield 1)`.
//! - `host`: the coroutine yields with `(host-yield 1)`, a reply intrinsic that replies with a yield.
//! - `host-value`: the coroutine calls `(host-value 1)`, a reply intrinsic that replies with its value, and then `co/yield`s. The
//!   difference to `co` is the cost of a reply call.
//! - `hosted`: no loop in the program. The host resumes the coroutine with `Machine::resume_coroutine`, and the coroutine yields to
//!   the host with `(host-yield 1)`.
//! - `restart`: the same, but the host restarts the machine on a procedure that calls `co/resume`.
//! - `waited`: as `hosted`, but the coroutine yields with `(host-wait 1)`, a reply intrinsic that replies with a host yield.
//! - `waited-nested`: the same, but the call is made in a coroutine that the entered one resumed. The host enters the two as a chain.
//! - `ring` and `ring-nested`: as `waited` and `waited-nested`, with several coroutines that the host resumes in turn. So all but one
//!   wait at any time. A third argument sets their number, and a fourth the number of idle coroutines that keep their stack segment
//!   (`Machine::set_idle_coroutines`).
//!
//! A second argument sets the number of rounds. The cost of a round is the difference between two runs, divided by the difference of
//! their rounds: that leaves out the time to compile the libraries.

use ragwort_common_front::Callable;
use ragwort_modules_core::{Source, load, scheme};
use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_common_types::vector::Vector;
use ragwort_bytecode_vm::host::{HostCx, HostLibrary, Reply, host_call};
use ragwort_bytecode_vm::{Fault, HostLib, MIN_SEGMENT, Machine, Outcome};

/// The rounds of the loop, unless the second argument gives another number.
const ROUNDS: usize = 1_000_000;

/// The operations of the benchmark: `zero` returns 0, `host-yield` yields its argument and `host-value` returns it.
/// `host-wait` yields its argument to the host.
#[derive(HostLibrary)]
#[host_library(crate = ragwort_bytecode_vm::host)]
enum Yields {
    Zero,
    HostYield,
    HostValue,
    HostWait,
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "zero")]
fn zero() -> i64 {
    0
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "host-yield")]
fn host_yield<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::Yield(cx.list(&[value])?))
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "host-value")]
fn host_value<'gc, C: HostCx<'gc>>(_cx: &mut C, value: C::Value) -> C::Value {
    value
}

#[host_call(crate = ragwort_bytecode_vm::host, name = "host-wait")]
fn host_wait<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value) -> Result<Reply<C::Value>, Fault> {
    Ok(Reply::HostYield(cx.list(&[value])?))
}

/// The libraries of the machines that run the benchmark.
static HOSTS: [HostLib; 1] = [HostLib::of::<Yields>()];

/// Runs `thunk` to its end inside one step.
fn run_now<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) {
    let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).expect("machine");
    machine.set_hosts(&HOSTS);
    loop {
        match machine.run(mc).expect("run") {
            Outcome::Paused => {}
            Outcome::Done(_) => return,
            outcome => panic!("{outcome:?}"),
        }
    }
}

/// Loads Scheme's libraries and runs them, then loads `text` and runs its forms. The last form runs one collector step after another,
/// and its value is stored in root 0. Returns the machine that ran it.
fn bench(arena: &mut Arena, text: &str) -> Machine {
    let mut machine = arena.mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("the symbol table");
        let built = scheme(mc, symbols).expect("the libraries of Scheme");
        for &thunk in &built.thunks {
            run_now(mc, thunk);
        }
        let session = SyntaxSession::new(mc, text).expect("session");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::new(&[Yields::DEFS]), printer: None, files: &files, implicit: &[built.all()] };
        let loaded = load(mc, symbols, &source, &mut ragwort_common_front::module::NoModules).expect("load");
        let (last, first) = loaded.thunks.split_last().expect("a form");
        for &thunk in first {
            run_now(mc, thunk);
        }
        let mut machine = Machine::start(mc, MIN_SEGMENT, *last, &[]).expect("machine");
        machine.set_hosts(&HOSTS);
        machine
    });
    while !arena
        .step(|mc| match machine.run(mc).expect("run") {
            Outcome::Paused => false,
            Outcome::Done(value) => {
                mc.set_root(0, value);
                true
            }
            outcome => panic!("{outcome:?}"),
        })
        .expect("room")
    {}
    machine
}

/// Enters the coroutine or the procedure in root 0 from the host, `rounds` times. A vector in root 0 holds coroutines, which are
/// resumed in turn. With `restart`, root 0 holds a procedure, and the
/// machine restarts on it for each round. Otherwise it holds a coroutine, which the machine resumes.
fn host_rounds(arena: &mut Arena, machine: &mut Machine, rounds: usize, restart: bool) {
    let mut left = rounds;
    let mut running = false;
    while left > 0 {
        arena
            .step(|mc| {
                while left > 0 {
                    let outcome = if running {
                        machine.run(mc)
                    } else if restart {
                        machine.restart(mc, mc.root(0), &[]).and_then(|()| machine.run(mc))
                    } else {
                        let entered = match Vector::of(mc.root(0)) {
                            Some(ring) => {
                                let items = ring.items(mc);
                                items.get((rounds - left) % items.len())
                            }
                            None => mc.root(0),
                        };
                        machine.resume_coroutine(mc, entered, &[])
                    };
                    match outcome.expect("run") {
                        Outcome::Paused => {
                            running = true;
                            return;
                        }
                        Outcome::Yielded(_) | Outcome::Done(_) => {
                            running = false;
                            left -= 1;
                        }
                        outcome => panic!("{outcome:?}"),
                    }
                }
            })
            .expect("room");
    }
}

fn main() {
    let variant = std::env::args().nth(1).unwrap_or_default();
    let rounds = match std::env::args().nth(2) {
        Some(rounds) => rounds.parse().expect("a number of rounds"),
        None => ROUNDS,
    };
    let coroutine = "(make-coroutine (lambda () (let loop () (rg/intr host-yield 1) (loop))))";
    let text = match variant.as_str() {
        "loop" => format!("(let loop ((i 0)) (if (< i {rounds}) (begin (rg/intr zero) (loop (+ i 1))) 'done))"),
        "co" | "host" | "host-value" => {
            let yields = match variant.as_str() {
                "host" => "(rg/intr host-yield 1)",
                "host-value" => "(begin (rg/intr host-value 1) (co/yield 1))",
                _ => "(co/yield 1)",
            };
            format!(
                "(define co (make-coroutine (lambda () (let loop () {yields} (loop)))))
                 (let loop ((i 0)) (if (< i {rounds}) (begin (co/resume co) (loop (+ i 1))) 'done))"
            )
        }
        "hosted" => coroutine.to_string(),
        "waited" => "(make-coroutine (lambda () (let loop () (rg/intr host-wait 1) (loop))))".to_string(),
        "waited-nested" => "(make-coroutine (lambda () (co/resume (make-coroutine (lambda () (let loop () (rg/intr host-wait 1) (loop)))))))".to_string(),
        "restart" => format!("(define co {coroutine}) (lambda () (co/resume co))"),
        "ring" | "ring-nested" => {
            let tasks: usize = std::env::args().nth(3).map_or(8, |tasks| tasks.parse().expect("a number of coroutines"));
            let waits = "(make-coroutine (lambda () (let loop () (rg/intr host-wait 1) (loop))))";
            let made = if variant == "ring" {
                waits.to_string()
            } else {
                format!("(make-coroutine (lambda () (co/resume {waits})))")
            };
            format!("(let loop ((i 0) (made '())) (if (< i {tasks}) (loop (+ i 1) (cons {made} made)) (list->vector made)))")
        }
        _ => {
            eprintln!("usage: yield_bench loop|co|host|host-value|hosted|restart|waited|waited-nested|ring|ring-nested [rounds] [coroutines] [idle]");
            std::process::exit(2);
        }
    };
    let mut arena = Arena::new(256 << 20, 1);
    let mut machine = bench(&mut arena, &text);
    if let Some(idle) = std::env::args().nth(4) {
        let idle: usize = idle.parse().expect("a number of idle coroutines");
        arena.mutate(|mc| Machine::set_idle_coroutines(mc, Some(idle)).expect("the idle list"));
    }
    if matches!(variant.as_str(), "hosted" | "restart" | "waited" | "waited-nested" | "ring" | "ring-nested") {
        host_rounds(&mut arena, &mut machine, rounds, variant == "restart");
    }
}
