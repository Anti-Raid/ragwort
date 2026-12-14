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
//! - `each`: no coroutine. `(host-each f n)` calls the procedure `f` once for each round and goes on after each call, with
//!   `Reply::CallThen`.
//!
//! A second argument sets the number of rounds. The cost of a round is the difference between two runs, divided by the difference of
//! their rounds: that leaves out the time to compile the libraries.

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_front::Callable;
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_modules_core::{Source, load, scheme};
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_types::gc::{Arena, Mutation, Value};
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_types::pair::Pairs;
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_types::symbol::Symbols;
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_types::syntax::SyntaxSession;
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_types::vector::Vector;
// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
use ragwort_vm::{Fault, Group, Groups, HostArgs, HostContext, MIN_SEGMENT, Machine, Operands, Outcome, Reply};

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// The rounds of the loop, unless the second argument gives another number.
const ROUNDS: usize = 1_000_000;

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// The operations of the benchmark: `zero` returns 0, `host-yield` yields its argument and `host-value` returns it.
/// `host-wait` yields its argument to the host.
/// `(host-each f n)` calls `f` with each number from `n` down to 1, and goes on in `host-each-next` after each call.
#[derive(ragwort_vm::Group)]
#[group(crate = ragwort_vm, name = "yields", number = 262, calls = call, replies = reply)]
enum Yields {
    #[op("zero", 0)] Zero,
    #[reply("host-yield", 1)] HostYield,
    #[reply("host-value", 1)] HostValue,
    #[reply("host-each", 2)] HostEach,
    #[reply("host-each-next", 2)] HostEachNext,
    #[reply("host-wait", 1)] HostWait,
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
fn call<'gc>(_: Yields, _: &mut HostContext<'_, 'gc>, _: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    Ok(Value::fixnum(0).expect("a small number"))
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
fn reply<'s, 'gc>(op: Yields, cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    let value = args.get(0).unwrap_or(Value::VOID);
    match op {
        Yields::HostYield => Ok(Reply::Yield(Pairs::new(cx.mc()).list(&[value])?)),
        Yields::HostWait => Ok(Reply::HostYield(Pairs::new(cx.mc()).list(&[value])?)),
        Yields::HostEach => each(cx, value, args.get(1).and_then(Value::as_fixnum).ok_or(Fault::WrongType)?),
        // The state is the pair of the procedure and the number of calls that are left.
        Yields::HostEachNext => {
            let state = ragwort_types::pair::Pair::of(value).ok_or(Fault::Malformed)?;
            each(cx, state.head(cx.mc()), state.tail(cx.mc()).as_fixnum().ok_or(Fault::Malformed)?)
        }
        Yields::Zero | Yields::HostValue => Ok(Reply::Value(value)),
    }
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Calls `procedure` with `left` and goes on in `host-each-next`, or replies with 0 when no call is left.
fn each<'gc>(cx: &mut HostContext<'_, 'gc>, procedure: Value<'gc>, left: i64) -> Result<Reply<'gc>, Fault> {
    let pairs = Pairs::new(cx.mc());
    let number = Value::fixnum(left).ok_or(Fault::OutOfRange)?;
    if left <= 0 {
        return Ok(Reply::Value(number));
    }
    let state = pairs.cons(procedure, Value::fixnum(left - 1).ok_or(Fault::OutOfRange)?)?.value(cx.mc());
    Ok(Reply::CallThen { procedure, args: pairs.list(&[number])?, then: Yields::HostEachNext as u16, state })
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// The groups of the machines that run the benchmark.
type BenchGroups = ragwort_vm::Standard<ragwort_vm::intrinsics!(Yields)>;

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
/// Runs `thunk` to its end inside one step.
fn run_now<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) {
    let mut machine = Machine::start(mc, Groups::of::<BenchGroups>(), MIN_SEGMENT, thunk, &[]).expect("machine");
    loop {
        match machine.run(mc).expect("run") {
            Outcome::Paused => {}
            Outcome::Done(_) => return,
            outcome => panic!("{outcome:?}"),
        }
    }
}

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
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
        let callable = Callable::new(Groups::of::<BenchGroups>(), &[Yields::TABLE]);
        let source = Source { name: "main", callable, printer: None, files: &files, implicit: &[built.all()] };
        let loaded = load(mc, symbols, &source, &mut ragwort_front::module::NoModules).expect("load");
        let (last, first) = loaded.thunks.split_last().expect("a form");
        for &thunk in first {
            run_now(mc, thunk);
        }
        Machine::start(mc, Groups::of::<BenchGroups>(), MIN_SEGMENT, *last, &[]).expect("machine")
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

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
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

// Disabled until host calls replace intrinsic groups.
#[cfg(any())]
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
        "each" => format!("(rg/intr host-each (lambda (i) i) {rounds})"),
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
            eprintln!("usage: yield_bench loop|co|host|host-value|each|hosted|restart|waited|waited-nested|ring|ring-nested [rounds] [coroutines] [idle]");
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

// Disabled until host calls replace intrinsic groups.
fn main() {}
