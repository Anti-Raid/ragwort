use ragwort_front::Callable;
use ragwort_front::bundle::BundleError;
use ragwort_vm::{Group, Groups, HostArgs, Operands, Reply};

use super::*;

/// A group for the tests: `calc-twice` doubles a fixnum, `calc-call` calls a procedure with a value, `calc-raise` raises its
/// argument, `calc-wait` yields its arguments to the host and `calc-yield` yields its arguments from the running coroutine.
///
/// Two operations call a procedure and go on. `(calc-each f n)` calls `f` with each number below `n` and adds up the results.
/// `(calc-then f mode)` calls `f` with no arguments, and `mode` chooses the reply that it goes on with. See [`then_next`].
/// `calc-outside` is a host call between steps, which the host answers. `(calc-try f mode)` calls `f` with no arguments and
/// catches what it raises. See [`try_next`] and [`try_caught`]. `calc-nest` runs a procedure in a second machine. See [`nested`].
#[derive(ragwort_vm::Group)]
#[group(crate = ragwort_vm, name = "calc", number = 266, calls = calc, replies = calc_reply)]
enum Calc {
    #[op("calc-twice", 1, FOLD | DISCARD)] Twice,
    #[reply("calc-call", 2)] Call,
    #[reply("calc-raise", 1)] Raise,
    #[reply("calc-wait", -1)] Wait,
    #[reply("calc-yield", -1)] Yield,
    #[reply("calc-each", 2)] Each,
    #[reply("calc-each-next", 2)] EachNext,
    #[reply("calc-then", 2)] Then,
    #[reply("calc-then-next", -2)] ThenNext,
    #[op("calc-for", -2, FOR_FIRST)] For,
    #[reply("calc-for-reply", -2, FOR_FIRST)] ForReply,
    #[op("calc-text", 2)] Text,
    #[reply("calc-outside", -1)] Outside,
    #[reply("calc-try", 2)] Try,
    #[reply("calc-try-next", -2)] TryNext,
    #[reply("calc-try-caught", 2)] TryCaught,
    #[reply("calc-nest", -2)] Nest,
}

fn calc<'gc>(op: Calc, cx: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    if op == Calc::For {
        let rest: Vec<Value<'gc>> = args.from(1).collect();
        return sum_for(&rest);
    }
    if op == Calc::Text {
        // Its second argument must be a string.
        return match ragwort_types::string::Strings::new(cx.mc()).string(args.get(1)) {
            Some(_) => Ok(args.get(1)),
            None => Err(ragwort_vm::Argument::new(1, ragwort_vm::Expected::String).wrong_type()),
        };
    }
    let number = args.get(0).as_fixnum().ok_or(Fault::WrongType)?;
    Value::fixnum(number * 2).ok_or(Fault::OutOfRange)
}

/// Adds up the fixnums `rest`, for `calc-for` and `calc-for-reply`. They run for their first argument, which they ignore. No
/// number at all is a wrong number of arguments.
fn sum_for<'gc>(rest: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
    if rest.is_empty() {
        return Err(Fault::Arity);
    }
    let mut sum = 0;
    for value in rest {
        sum += value.as_fixnum().ok_or(Fault::WrongType)?;
    }
    Value::fixnum(sum).ok_or(Fault::OutOfRange)
}

fn calc_reply<'s, 'gc>(op: Calc, cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    let first = args.get(0).unwrap_or(Value::VOID);
    match op {
        Calc::Call => Ok(Reply::Call(first, ragwort_types::pair::Pairs::new(cx.mc()).list(&[args.get(1).unwrap_or(Value::VOID)])?)),
        Calc::Raise => Ok(Reply::Raise(first)),
        Calc::Wait | Calc::Yield => {
            let values: Vec<Value<'gc>> = args.iter().collect();
            let list = ragwort_types::pair::Pairs::new(cx.mc()).list(&values)?;
            if op == Calc::Wait {
                Ok(Reply::HostYield(list))
            } else {
                Ok(Reply::Yield(list))
            }
        }
        Calc::Each => each(cx, first, args.get(1).unwrap_or(Value::VOID), 0, 0),
        Calc::EachNext => {
            // The state is the list `(f count next sum)`.
            let state: Vec<Value<'gc>> = ragwort_types::pair::Pairs::new(cx.mc()).elements(first).collect();
            let [procedure, count, next, sum] = state[..] else { return Err(Fault::Malformed) };
            let result = args.get(1).and_then(Value::as_fixnum).ok_or(Fault::WrongType)?;
            each(cx, procedure, count, next.as_fixnum().ok_or(Fault::Malformed)?, sum.as_fixnum().ok_or(Fault::Malformed)? + result)
        }
        Calc::Then => Ok(Reply::CallThen { procedure: first, args: Value::NULL, then: Calc::ThenNext as u16, state: args.get(1).unwrap_or(Value::VOID) }),
        Calc::ThenNext => then_next(cx, first, args.after(1)),
        Calc::ForReply => {
            let rest: Vec<Value<'gc>> = args.after(1).iter().collect();
            Ok(Reply::Value(sum_for(&rest)?))
        }
        Calc::Outside => Ok(Reply::HostCall),
        Calc::Try => {
            let mode = args.get(1).unwrap_or(Value::VOID);
            Ok(Reply::TryCallThen { procedure: first, args: Value::NULL, then: Calc::TryNext as u16, catch: Calc::TryCaught as u16, state: mode })
        }
        Calc::TryNext => try_next(cx, first, args.after(1)),
        Calc::TryCaught => try_caught(cx, first, args.get(1).unwrap_or(Value::VOID)),
        Calc::Nest => nested::call(cx, first, args.after(1)),
        Calc::Twice | Calc::For | Calc::Text => Err(Fault::Malformed),
    }
}

/// Calls `procedure` with `next` and goes on in `calc-each-next`, or replies with `sum` once `next` has reached `count`.
fn each<'gc>(cx: &mut HostContext<'_, 'gc>, procedure: Value<'gc>, count: Value<'gc>, next: i64, sum: i64) -> Result<Reply<'gc>, Fault> {
    let pairs = ragwort_types::pair::Pairs::new(cx.mc());
    let number = Value::fixnum(next).ok_or(Fault::OutOfRange)?;
    if next >= count.as_fixnum().ok_or(Fault::WrongType)? {
        return Ok(Reply::Value(Value::fixnum(sum).ok_or(Fault::OutOfRange)?));
    }
    let state = pairs.list(&[procedure, count, Value::fixnum(next + 1).ok_or(Fault::OutOfRange)?, Value::fixnum(sum).ok_or(Fault::OutOfRange)?])?;
    Ok(Reply::CallThen { procedure, args: pairs.list(&[number])?, then: Calc::EachNext as u16, state })
}

/// Goes on after the procedure of `calc-then` returned `results`. `mode` chooses the reply: 0 returns the list of the results, 1
/// raises the first, 2 yields them, 3 calls the first as a procedure, 4 waits for the host, and 5 names an operation that the
/// group does not have.
fn then_next<'s, 'gc>(cx: &mut HostContext<'s, 'gc>, mode: Value<'gc>, results: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    let values: Vec<Value<'gc>> = results.iter().collect();
    let list = ragwort_types::pair::Pairs::new(cx.mc()).list(&values)?;
    let first = results.get(0).unwrap_or(Value::VOID);
    Ok(match mode.as_fixnum() {
        Some(0) => Reply::Value(list),
        Some(1) => Reply::Raise(first),
        Some(2) => Reply::Yield(list),
        Some(3) => Reply::Call(first, Value::NULL),
        Some(4) => Reply::HostYield(Value::NULL),
        Some(5) => Reply::CallThen { procedure: first, args: Value::NULL, then: 999, state: Value::VOID },
        _ => return Err(Fault::WrongType),
    })
}

/// Goes on after the procedure of `calc-try` returned `results`. Mode 3 raises the first result, and every other mode returns
/// `(0 result ...)`.
fn try_next<'s, 'gc>(cx: &mut HostContext<'s, 'gc>, mode: Value<'gc>, results: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    if mode.as_fixnum() == Some(3) {
        return Ok(Reply::Raise(results.get(0).unwrap_or(Value::VOID)));
    }
    let mut values = vec![fix(0)];
    values.extend(results.iter());
    Ok(Reply::Value(ragwort_types::pair::Pairs::new(cx.mc()).list(&values)?))
}

/// Catches `raised` for `calc-try`. Mode 0 returns `(1 raised)`, 1 raises it again, and 2 makes a host call.
fn try_caught<'gc>(cx: &mut HostContext<'_, 'gc>, mode: Value<'gc>, raised: Value<'gc>) -> Result<Reply<'gc>, Fault> {
    Ok(match mode.as_fixnum() {
        Some(1) => Reply::Raise(raised),
        Some(2) => Reply::HostCall,
        _ => Reply::Value(ragwort_types::pair::Pairs::new(cx.mc()).list(&[fix(1), raised])?),
    })
}

/// Another group, which a machine can have after `calc`.
#[derive(ragwort_vm::Group)]
#[group(crate = ragwort_vm, name = "other", number = 265, calls = other)]
enum Other {
    #[op("other-zero", 0)] Zero,
}

fn other<'gc>(_: Other, _: &mut HostContext<'_, 'gc>, _: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    Value::fixnum(0).ok_or(Fault::OutOfRange)
}

type CalcOnly = ragwort_vm::Standard<ragwort_vm::intrinsics!(Calc)>;
type CalcAndOther = ragwort_vm::Standard<ragwort_vm::intrinsics!(Calc, Other)>;

/// A library whose procedures call the operations of `calc`.
static CALC: PrebuiltModule = PrebuiltModule {
    name: "lib/calc",
    implicit: &[],
    files: &[ModuleFile::scheme(
        "calc.rg",
        "(provide twice call-with raise-it wait wait1 wait3 doubled yield0 yield1 yield3 yield1-then each then outside try-call nest nest1)
         (define (nest f) (rg/intr calc-nest f))
         (define (nest1 f x) (rg/intr calc-nest f x))
         (define (outside x) (rg/intr calc-outside x))
         (define (try-call f mode) (rg/intr calc-try f mode))
         (define (each f n) (rg/intr calc-each f n))
         (define (then f mode) (rg/intr calc-then f mode))
         (define (twice n) (rg/intr calc-twice n))
         (define (call-with f x) (rg/intr calc-call f x))
         (define (raise-it x) (rg/intr calc-raise x))
         (define (wait) (rg/intr calc-wait))
         (define (wait1 x) (rg/intr calc-wait x))
         (define (wait3 a b c) (rg/intr calc-wait a b c))
         (define doubled (twice 21))
         (define (yield0) (rg/intr calc-yield))
         (define (yield1 x) (rg/intr calc-yield x))
         (define (yield3 a b c) (rg/intr calc-yield a b c))
         (define (yield1-then x) (let ([got (rg/intr calc-yield x)]) (rg/intr cons 'got (rg/intr cons got '()))))",
    )],
    intrinsics: &[Calc::TABLE],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
};

/// The libraries of the tests, built for machines with the groups `groups`.
fn calc_libraries(groups: Groups) -> Result<Bundle, BundleError<crate::Located>> {
    let libraries = [
        &CALC,
        scheme::module("scheme/number"),
        scheme::module("scheme/list"),
        scheme::module("scheme/coro"),
        scheme::module("scheme/error"),
        scheme::module("scheme/core"),
        scheme::module("scheme/vector"),
        scheme::module("scheme/dynamic-wind"),
        scheme::module("scheme/cont"),
    ];
    Bundle::build_with(&SchemeLoader, &libraries, 64 << 20, groups, ragwort_vm::MachineRunner::boxed)
}

/// What a program ended with: the written form of its value, or a raised value.
#[derive(Debug, PartialEq, Eq)]
enum Ended {
    Done(String),
    Raised(String),
}

/// Compiles `text` as a module and runs it in a machine with the groups `B`. Its code names the operations of `calc` too.
fn run_calc<B: ragwort_vm::Intrinsics>(libraries: &Bundle, text: &str) -> Ended {
    run_calc_in::<B>(libraries, text, ragwort_printer_scheme::Mode::Write)
}

/// Works like [`run_calc`], and writes or displays the value that the program ended with, as `mode` says.
fn run_calc_in<B: ragwort_vm::Intrinsics>(libraries: &Bundle, text: &str, mode: ragwort_printer_scheme::Mode) -> Ended {
    let arena = started(libraries);
    nested::forget();
    arena.mutate(|mc| {
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, text).unwrap();
        let files = [&session];
        let mut resolver = libraries.resolver(shelf);
        let callable = Callable::new(Groups::of::<B>(), &[Calc::TABLE]);
        let source = Source { name: "main", callable, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[] };
        let loaded = load(mc, shelf.symbols(mc), &source, &mut resolver).unwrap();
        let mut last = Ended::Done(String::new());
        for thunk in loaded.thunks {
            let mut machine = Machine::start(mc, ragwort_vm::Groups::of::<B>(), MIN_SEGMENT, thunk, &[]).unwrap();
            last = loop {
                match machine.run(mc).unwrap() {
                    Outcome::Paused => {}
                    Outcome::Done(value) => break Ended::Done(ragwort_printer_scheme::to_string(mc, value, mode, usize::MAX).unwrap()),
                    Outcome::Raised(raised) => break Ended::Raised(ragwort_printer_scheme::to_string(mc, raised, mode, usize::MAX).unwrap()),
                    Outcome::Yielded(_) | Outcome::HostCall => panic!("the machine's first task yielded"),
                }
            };
        }
        last
    })
}

fn written<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> String {
    ragwort_printer_scheme::to_string(mc, value, ragwort_printer_scheme::Mode::Write, usize::MAX).unwrap()
}

#[test]
fn a_library_calls_the_operations_of_its_groups() {
    let libraries = calc_libraries(Groups::of::<CalcOnly>()).unwrap();
    let text = "(require lib/calc scheme/number scheme/list)
                (list doubled (twice 5) (call-with (lambda (x) (+ x 1)) 41) (rg/intr calc-twice 4))";
    assert_eq!(run_calc::<CalcOnly>(&libraries, text), Ended::Done("(42 10 42 8)".into()));
    assert_eq!(run_calc::<CalcOnly>(&libraries, "(require lib/calc) (raise-it 'oops)"), Ended::Raised("oops".into()));
    // A program's top level runs in the machine's first task, where nothing waits for the host.
    assert_eq!(run_calc::<CalcOnly>(&libraries, "(require lib/calc) (wait)"), Ended::Raised("#<error calc-wait: yield outside a coroutine>".into()));
    // A machine with more groups after `calc` runs the same images.
    assert_eq!(run_calc::<CalcAndOther>(&libraries, "(require lib/calc) (twice 7)"), Ended::Done("14".into()));
}

#[test]
fn a_reply_yields_from_the_running_coroutine() {
    // One value, no value and three values go to the resumer. The values of each resume are the values of the call.
    let values = "(define co (make-coroutine (lambda ()
                    (let* ([a (yield1-then 1)] [b (call-with-values (lambda () (yield0)) list)])
                      (yield3 'x 'y 'z)
                      (list a b)))))
                  (list (co/resume co)
                        (call-with-values (lambda () (co/resume co 10)) list)
                        (call-with-values (lambda () (co/resume co 20 30)) list)
                        (co/resume co))";
    assert_eq!(run_main(values), Ended::Done("(1 () (x y z) ((got 10) (20 30)))".into()));
    // A yield in tail position: the value of the resume is the value that the coroutine returns.
    assert_eq!(run_main("(define co (make-coroutine (lambda () (yield1 5)))) (list (co/resume co) (co/resume co 6))"), Ended::Done("(5 6)".into()));
    // A value raised into the coroutine is raised at the call.
    let raised = "(define co (make-coroutine (lambda () (guard (e (#t (list 'caught e))) (yield0) 'not-raised))))
                  (co/resume co)
                  (co/resume-error co 'boom)";
    assert_eq!(run_main(raised), Ended::Done("(caught boom)".into()));
    // Deep below the call, the frames do not fit a parked switch. The yield goes through the outer loop.
    let deep = "(define (deep n) (if (= n 0) (yield1-then 'bottom) (car (list (deep (- n 1))))))
                (define co (make-coroutine (lambda () (deep 200))))
                (list (co/resume co) (co/resume co 'up))";
    assert_eq!(run_main(deep), Ended::Done("(bottom (got up))".into()));
    // Outside a coroutine, the call fails.
    let outside = "(guard (e (#t (error-object-kind e))) (yield1 1))";
    assert_eq!(run_main(outside), Ended::Done("no-coroutine".into()));
}

/// What the host does with a machine in one step of [`hosted`]. A number names an element of the list that the program ended with.
#[derive(Clone, Copy)]
enum Host {
    /// Resumes the coroutine with fixnums.
    Resume(usize, &'static [i64]),
    /// Raises a fixnum in the coroutine.
    Raise(usize, i64),
    Close(usize),
    /// Kills the coroutine, with this much fuel for its exits.
    Kill(usize, u64),
    /// Calls the procedure with no arguments, as a machine's own procedure.
    Call(usize),
    /// Resumes the coroutine with the empty list as its one value.
    ResumeNull(usize),
    Fuel(u64),
    /// Ends the tasks of a run that ran out of fuel or was cancelled, with this much fuel.
    Unwind(u64),
    /// Sets the length of a slice.
    Slice(u64),
    /// Cancels the machine after this many more pauses of a run.
    CancelAfter(usize),
    /// Cancels the machine from another thread, after this many milliseconds.
    CancelFromThread(u64),
    /// Clears the cancel flag.
    Reset,
    /// Reports the number of pauses since the last report.
    Pauses,
    /// Reports whether the last run ended with a host function's yield.
    Asked,
    /// Makes ending tasks from the host charge fuel for walking their winders.
    ChargeCleanup,
    /// Reports the fuel that is left.
    Left,
    /// Answers the host call that waits with a fixnum.
    Answer(i64),
    /// Answers the host call that waits by raising a fixnum.
    AnswerRaise(i64),
    /// Runs the machine on from where it stopped.
    Run,
}

/// What [`hosted`] keeps between its steps.
struct Harness {
    token: ragwort_vm::CancelToken,
    cancel_after: Option<usize>,
    pauses: usize,
}

const HEAD: &str = "(require lib/calc scheme/number scheme/list scheme/coro scheme/error scheme/core scheme/vector scheme/dynamic-wind scheme/cont) ";

/// Runs `text` after [`HEAD`] in a new machine for each form, and returns what the last form ended with.
fn run_main(text: &str) -> Ended {
    run_calc::<CalcOnly>(&calc_libraries(Groups::of::<CalcOnly>()).unwrap(), &format!("{HEAD}{text}"))
}

/// Runs the forms of `text` on one machine. The last form gives a list. Then takes `steps` on that machine, each in a step of the
/// arena, and returns what each one ended with. With `collect`, a full collection runs before each step.
fn hosted(text: &str, steps: &[Host], collect: bool) -> Vec<String> {
    let libraries = calc_libraries(Groups::of::<CalcOnly>()).unwrap();
    let text = format!("{HEAD}{text}");
    let mut arena = Arena::new(1 << 24, 2);
    let token = ragwort_vm::CancelToken::new();
    let mut machine = arena.mutate(|mc| {
        mc.set_root(0, libraries.start(mc).unwrap().value(mc));
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, &text).unwrap();
        let files = [&session];
        let mut resolver = libraries.resolver(shelf);
        let callable = Callable::new(Groups::of::<CalcOnly>(), &[Calc::TABLE]);
        let source = Source { name: "main", callable, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[] };
        let loaded = load(mc, shelf.symbols(mc), &source, &mut resolver).unwrap();
        let mut machine = Machine::empty(mc, Groups::of::<CalcOnly>(), MIN_SEGMENT).unwrap();
        machine.set_cancel_token(token.clone());
        nested::TOKEN.set(Some(token.clone()));
        nested::forget();
        assert_eq!(machine.run(mc), Err(Fault::Finished));
        for thunk in loaded.thunks {
            machine.restart(mc, thunk, &[]).unwrap();
            let mut outcome = machine.run(mc).unwrap();
            while outcome == Outcome::Paused {
                outcome = machine.run(mc).unwrap();
            }
            let Outcome::Done(value) = outcome else { panic!("a form did not finish: {outcome:?}") };
            mc.set_root(1, value);
        }
        machine
    });
    let mut harness = Harness { token, cancel_after: None, pauses: 0 };
    let mut seen = Vec::new();
    for &step in steps {
        if collect {
            arena.collect();
        }
        seen.push(arena.mutate(|mc| host_step(mc, &mut machine, step, &mut harness)));
    }
    nested::forget();
    seen
}

fn fix<'gc>(number: i64) -> Value<'gc> {
    Value::fixnum(number).unwrap()
}

/// Returns element `index` of the list in root 1.
fn element<'gc>(mc: &Mutation<'gc>, index: usize) -> Value<'gc> {
    ragwort_types::pair::Pairs::new(mc).elements(mc.root(1)).nth(index).unwrap()
}

fn host_step<'gc>(mc: &Mutation<'gc>, machine: &mut Machine, step: Host, harness: &mut Harness) -> String {
    let mut outcome = match step {
        Host::Resume(index, args) => {
            let args: Vec<Value<'gc>> = args.iter().map(|&number| fix(number)).collect();
            machine.resume_coroutine(mc, element(mc, index), &args)
        }
        Host::Raise(index, raised) => machine.raise_in_coroutine(mc, element(mc, index), fix(raised)),
        Host::Close(index) => machine.close_coroutine(mc, element(mc, index)),
        Host::Kill(index, fuel) => machine.kill_coroutine(mc, element(mc, index), fuel),
        Host::Call(index) => machine.restart(mc, element(mc, index), &[]).and_then(|()| machine.run(mc)),
        Host::ResumeNull(index) => machine.resume_coroutine(mc, element(mc, index), &[Value::NULL]),
        Host::Unwind(fuel) => machine.unwind(mc, fuel),
        Host::Fuel(fuel) => {
            machine.set_fuel(fuel);
            return "fuel".to_string();
        }
        Host::Slice(units) => {
            machine.set_slice(units);
            return "slice".to_string();
        }
        Host::CancelAfter(pauses) => {
            harness.cancel_after = Some(pauses);
            return "cancel".to_string();
        }
        Host::CancelFromThread(milliseconds) => {
            let token = harness.token.clone();
            std::thread::spawn(move || {
                std::thread::sleep(std::time::Duration::from_millis(milliseconds));
                token.cancel();
            });
            return "cancel".to_string();
        }
        Host::Reset => {
            harness.token.reset();
            return "reset".to_string();
        }
        Host::Pauses => return format!("pauses {}", std::mem::take(&mut harness.pauses)),
        Host::Asked => return format!("host yielded: {}", machine.host_yielded()),
        Host::ChargeCleanup => {
            machine.set_charge_cleanup(true);
            return "charge".to_string();
        }
        Host::Left => return machine.fuel().to_string(),
        Host::Answer(value) => machine.answer(mc, Reply::Value(fix(value))),
        Host::AnswerRaise(value) => machine.answer(mc, Reply::Raise(fix(value))),
        Host::Run => machine.run(mc),
    };
    while outcome == Ok(Outcome::Paused) {
        harness.pauses += 1;
        match harness.cancel_after {
            Some(0) => {
                harness.token.cancel();
                harness.cancel_after = None;
            }
            Some(left) => harness.cancel_after = Some(left - 1),
            None => {}
        }
        outcome = machine.run(mc);
    }
    match outcome {
        Ok(Outcome::Yielded(list)) => format!("yielded {}", written(mc, list)),
        Ok(Outcome::Done(_)) => format!("done {}", written(mc, machine.returned(mc).unwrap())),
        Ok(Outcome::Raised(raised)) => format!("raised {}", written(mc, raised)),
        Ok(Outcome::Paused) => "paused".to_string(),
        Ok(Outcome::HostCall) => {
            let args: Vec<Value<'gc>> = machine.pending_call(mc).unwrap().args.iter().collect();
            format!("host call {}", written(mc, ragwort_types::pair::Pairs::new(mc).list(&args).unwrap()))
        }
        Err(fault) => format!("fault {fault:?}"),
    }
}

#[test]
fn the_host_resumes_a_coroutine() {
    use Host::*;
    // Yields of a host function and of `co/yield` go to the host. The values of each resume are the values of the yield.
    let text = "(list (make-coroutine (lambda (a) (let* ([b (yield1 (+ a 1))] [c (co/yield 'x 'y)]) (yield0) (yield3 a b c) (values a b c))))
                      5)";
    let steps = [Resume(0, &[1]), Resume(0, &[10]), Resume(0, &[20]), Resume(0, &[]), Resume(0, &[]), Resume(0, &[]), Resume(1, &[]), Close(1)];
    let seen = ["yielded (2)", "yielded (x y)", "yielded ()", "yielded (1 10 20)", "done (1 10 20)", "fault NotPending", "fault WrongType", "fault WrongType"];
    assert_eq!(hosted(text, &steps, false), seen);
    assert_eq!(hosted(text, &steps, true), seen);
}

#[test]
fn the_host_raises_in_a_coroutine() {
    use Host::*;
    let text = "(list (make-coroutine (lambda () (let ([got (guard (e (#t (list 'caught e))) (yield0))]) (yield1 got) (yield0) 'end)))
                      (make-coroutine (lambda () 'second))
                      (make-coroutine (lambda () 'never)))";
    // A raise that nothing catches fails the coroutine. The machine takes the next coroutine. A coroutine that has not started fails
    // without running.
    let steps = [Resume(0, &[]), Raise(0, 7), Resume(0, &[]), Raise(0, 8), Resume(0, &[]), Resume(1, &[]), Raise(2, 9), Resume(2, &[])];
    let seen = ["yielded ()", "yielded ((caught 7))", "yielded ()", "raised 8", "fault NotPending", "done (second)", "raised 9", "fault NotPending"];
    assert_eq!(hosted(text, &steps, false), seen);
}

#[test]
fn the_host_resumes_a_coroutine_that_another_coroutine_suspended() {
    use Host::*;
    // The inner coroutine's yield goes to the outer one, which resumed it. Later the host resumes the inner one itself, as a scheduler does.
    let text = "(define inner (make-coroutine (lambda () (let ([v (yield1 'waiting)]) (list 'inner-got v)))))
                (define outer (make-coroutine (lambda () (let ([first (co/resume inner)]) (yield1 (list 'outer-saw first)) 'outer-done))))
                (list outer inner (lambda () (co/resume (make-coroutine (lambda () (+ 1 (yield1 1)))))))";
    // A procedure of the machine's own runs between two coroutines. Its yield from a host function goes to the procedure.
    let steps = [Resume(0, &[]), Call(2), Resume(1, &[5]), Resume(0, &[])];
    assert_eq!(hosted(text, &steps, true), ["yielded ((outer-saw waiting))", "done (1)", "done ((inner-got 5))", "done (outer-done)"]);
}

#[test]
fn a_host_yield_passes_the_coroutines_that_wait_for_it() {
    use Host::*;
    // The call of the inner coroutine waits for the host. The outer one resumed it, and it does not see the yield: the host resumes
    // the outer one, and the call returns in the inner one.
    let text = "(define inner (make-coroutine (lambda () (let ([v (wait1 'waiting)]) (co/yield (list 'inner-got v)) 'inner-done))))
                (define outer (make-coroutine (lambda () (let ([first (co/resume inner)]) (list 'outer-saw first (co/status inner))))))
                (define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
                (list outer inner
                      (lambda () (list (co/status outer) (co/status inner)
                                       (kind (lambda () (co/resume inner 1))) (kind (lambda () (co/resume outer 1)))
                                       (kind (lambda () (co/close inner))) (kind (lambda () (co/reset outer (lambda () 1)))))))";
    // While the two wait, the machine runs other code. That code cannot enter either of them, and the host enters only the outer one.
    let steps = [Resume(0, &[]), Call(2), Resume(1, &[5]), Raise(1, 5), Close(1), Resume(0, &[5]), Resume(1, &[])];
    let waiting = "done ((waiting waiting not-pending not-pending not-pending not-pending))";
    let refused = "fault NotPending";
    let seen = ["yielded (waiting)", waiting, refused, refused, refused, "done ((outer-saw (inner-got 5) pending))", "done (inner-done)"];
    assert_eq!(hosted(text, &steps, false), seen);
    assert_eq!(hosted(text, &steps, true), seen);
    // A coroutine that the host entered waits by itself. Other code cannot resume it either.
    let text = "(define co (make-coroutine (lambda () (list 'got (wait)))))
                (list co (lambda () (list (co/status co) (guard (e (#t (error-object-kind e))) (co/resume co 'forged)))))";
    assert_eq!(hosted(text, &[Resume(0, &[]), Call(1), Resume(0, &[7])], true), ["yielded ()", "done ((waiting not-pending))", "done ((got 7))"]);
    // Three coroutines deep, below a `co/try-resume`. The host raises a value at the call, and a guard of the innermost one catches it.
    let text = "(define c (make-coroutine (lambda () (guard (e (#t (list 'c-caught e))) (wait3 1 2 3)))))
                (define b (make-coroutine (lambda () (call-with-values (lambda () (co/try-resume c)) list))))
                (list (make-coroutine (lambda () (list 'a (co/resume b)))))";
    assert_eq!(hosted(text, &[Resume(0, &[]), Raise(0, 9)], true), ["yielded (1 2 3)", "done ((a (#t (c-caught 9))))"]);
    // Nothing catches the value: the innermost coroutine fails, and the value is raised in the one that resumed it.
    let text = "(define c (make-coroutine (lambda () (wait) 'not-raised)))
                (define b (make-coroutine (lambda () (call-with-values (lambda () (co/try-resume c)) list))))
                (list (make-coroutine (lambda () (list 'a (co/resume b) (co/status c)))))";
    assert_eq!(hosted(text, &[Resume(0, &[]), Raise(0, 9)], true), ["yielded ()", "done ((a (#f 9) error))"]);
    // More coroutines wait than keep their stack segment. Each chain goes on where it waited.
    let text = "(define (task n) (make-coroutine (lambda () (+ n (co/resume (make-coroutine (lambda () (* 2 (wait1 n)))))))))
                (list (task 0) (task 1) (task 2) (task 3) (task 4) (task 5) (task 6))";
    let steps = [
        Resume(0, &[]), Resume(1, &[]), Resume(2, &[]), Resume(3, &[]), Resume(4, &[]), Resume(5, &[]), Resume(6, &[]),
        Resume(0, &[10]), Resume(6, &[10]), Resume(3, &[10]), Resume(1, &[10]), Resume(5, &[10]), Resume(2, &[10]), Resume(4, &[10]),
    ];
    let seen = [
        "yielded (0)", "yielded (1)", "yielded (2)", "yielded (3)", "yielded (4)", "yielded (5)", "yielded (6)",
        "done (20)", "done (26)", "done (23)", "done (21)", "done (25)", "done (22)", "done (24)",
    ];
    assert_eq!(hosted(text, &steps, true), seen);
}

#[test]
fn an_exit_of_a_coroutine_that_is_closed_waits_for_the_host() {
    use Host::*;
    let void = "done (#<void>)";
    let head = "(define seen '())
                (define (note! what) (set! seen (cons what seen)))
                (define (exits name thunk) (dynamic-wind (lambda () #f) thunk (lambda () (note! (list name (wait1 name))) (note! name))))";
    // The host closes a suspended coroutine, and its exit calls a host function that waits. The close ends with the yield. The
    // host resumes the coroutine, the exit goes on, and the close is done.
    let text = format!("{head} (list (make-coroutine (lambda () (exits 'a (lambda () (co/yield))))) (lambda () seen))");
    let steps = [Resume(0, &[]), Close(0), Call(1), Resume(0, &[7]), Call(1), Close(0), Resume(0, &[])];
    let seen = ["yielded ()", "yielded (a)", "done (())", void, "done ((a (a 7)))", void, "fault NotPending"];
    assert_eq!(hosted(&text, &steps, true), seen);
    // A second close while the exit waits ends the coroutine without the rest of that exit. Its other exits still run.
    let text = format!(
        "{head}
         (list (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (exits 'inner (lambda () (co/yield)))) (lambda () (note! 'outer)))))
               (lambda () seen))"
    );
    assert_eq!(hosted(&text, &[Resume(0, &[]), Close(0), Close(0), Call(1), Close(0)], true), ["yielded ()", "yielded (inner)", void, "done ((outer))", void]);
    // A coroutine closes another one, whose exit waits. The two wait as a chain, and the close goes on when the host resumes it.
    let text = format!(
        "{head}
         (define inner (make-coroutine (lambda () (exits 'inner (lambda () (co/yield 'in))))))
         (list (make-coroutine (lambda () (co/resume inner) (co/close inner) (list 'closed (co/status inner) seen))))"
    );
    assert_eq!(hosted(&text, &[Resume(0, &[]), Resume(0, &[3])], true), ["yielded (inner)", "done ((closed dead (inner (inner 3))))"]);
    // The host closes a chain that waits, and an exit of its innermost coroutine waits again. The host resumes the chain, and the
    // rest of the close runs.
    let text = format!(
        "{head}
         (define c (make-coroutine (lambda () (exits 'c (lambda () (wait))))))
         (define b (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (co/resume c)) (lambda () (note! 'b))))))
         (list (make-coroutine (lambda () (co/resume b))) (lambda () (list seen (co/status b) (co/status c))))"
    );
    let steps = [Resume(0, &[]), Close(0), Call(1), Resume(0, &[5]), Call(1)];
    let seen = ["yielded ()", "yielded (c)", "done ((() waiting waiting))", void, "done (((b c (c 5)) dead dead))"];
    assert_eq!(hosted(&text, &steps, true), seen);
    // The cleanup of a run that was stopped does not wait: the call fails in the exit.
    let text = "(define seen #f)
                (define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
                (list (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (set! seen (kind wait))))))
                      (lambda () seen))";
    let steps = [Fuel(10_000), Resume(0, &[]), Unwind(10_000), Fuel(u64::MAX), Call(1)];
    assert_eq!(hosted(text, &steps, true), ["fuel", "fault OutOfFuel", "raised #<error out of fuel>", "fuel", "done (not-pending)"]);
}

#[test]
fn the_host_closes_coroutines_that_wait_for_it() {
    use Host::*;
    let void = "done (#<void>)";
    let refused = "fault NotPending";
    // One coroutine that waits is closed as a suspended one is.
    let text = "(define state (vector 'open))
                (list (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (wait)) (lambda () (vector-set! state 0 'closed)))))
                      (make-coroutine (lambda () (vector-ref state 0)))
                      (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (wait)) (lambda () (raise 'exit-failed))))))";
    let steps = [Resume(0, &[]), Close(0), Resume(1, &[]), Close(0), Resume(0, &[]), Resume(2, &[]), Close(2)];
    assert_eq!(hosted(text, &steps, true), ["yielded ()", void, "done (closed)", void, refused, "yielded ()", "raised exit-failed"]);
    // Coroutines that wait for a call of the innermost one are closed with it, innermost first. No guard sees the close. A value
    // that an exit raises is dropped, so the others still end.
    let text = "(define seen '())
                (define (note! what) (set! seen (cons what seen)))
                (define (guarded name thunk) (dynamic-wind (lambda () #f) thunk (lambda () (note! name))))
                (define c (make-coroutine (lambda () (guarded 'c (lambda () (guard (e (#t (note! 'caught))) (wait)) (note! 'c-went-on))))))
                (define b (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (co/try-resume c) (note! 'b-went-on)) (lambda () (note! 'b) (raise 'b-exit))))))
                (define a (make-coroutine (lambda () (guarded 'a (lambda () (co/resume b) (note! 'a-went-on))))))
                (list a (make-coroutine (lambda () (list seen (co/status a) (co/status b) (co/status c)))) b c)";
    let steps = [Resume(0, &[]), Close(2), Close(3), Close(0), Resume(1, &[]), Resume(0, &[]), Close(0)];
    assert_eq!(hosted(text, &steps, true), ["yielded ()", refused, refused, void, "done (((a b c) dead dead dead))", refused, void]);
}

#[test]
fn the_host_closes_a_coroutine() {
    use Host::*;
    let text = "(define state (vector 'open))
                (list (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (yield0)) (lambda () (vector-set! state 0 'closed)))))
                      (make-coroutine (lambda () (vector-ref state 0)))
                      (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (yield0)) (lambda () (raise 'exit-failed))))))";
    let steps = [Resume(0, &[]), Close(0), Resume(1, &[]), Close(0), Resume(0, &[]), Resume(2, &[]), Close(2), Close(1)];
    let seen = hosted(text, &steps, false);
    let void = "done (#<void>)";
    assert_eq!(seen, ["yielded ()", void, "done (closed)", void, "fault NotPending", "yielded ()", "raised exit-failed", void]);
}

#[test]
fn a_call_that_waits_for_the_host_is_answered() {
    use Host::*;
    // The host entered the coroutine. While its call waits, the machine takes other coroutines.
    let text = "(list (make-coroutine (lambda () (let ([v (wait)]) (yield1 (list 'answered v)) (guard (e (#t (list 'failed e))) (wait)))))
                      (make-coroutine (lambda () 'other)))";
    let steps = [Resume(0, &[]), Resume(1, &[]), Resume(0, &[5]), Resume(0, &[]), Raise(0, 9)];
    assert_eq!(hosted(text, &steps, true), ["yielded ()", "done (other)", "yielded ((answered 5))", "yielded ()", "done ((failed 9))"]);
    // A coroutine that another coroutine resumed waits. Its frames stay in place while it waits, also across a collection.
    let text = "(define inner (make-coroutine (lambda () (let ([v (wait)]) (co/yield (list 'inner v)) (guard (e (#t (list 'inner-caught e))) (wait))))))
                (list (make-coroutine (lambda () (let* ([first (co/resume inner)] [second (co/resume inner)]) (list first second)))))";
    let steps = [Resume(0, &[]), Resume(0, &[1]), Raise(0, 2)];
    assert_eq!(hosted(text, &steps, true), ["yielded ()", "yielded ()", "done (((inner 1) (inner-caught 2)))"]);
    // A call in tail position, and a call below more frames than a parked task keeps on its stack. In a run of the machine's first
    // task the call fails, at any depth: no coroutine that the host entered can wait. The machine goes on.
    let text = "(define (deep n) (if (= n 0) (wait) (car (list (deep (- n 1))))))
                (list (make-coroutine (lambda () (wait))) (make-coroutine (lambda () (deep 300)))
                      (lambda () (guard (e (#t (error-object-kind e))) (+ 1 (deep 300)))) (lambda () (wait)))";
    let steps = [Resume(0, &[]), Resume(0, &[3]), Resume(1, &[]), Resume(1, &[4]), Resume(1, &[]), Call(2), Call(3), Call(2)];
    let failed = "raised #<error calc-wait: yield outside a coroutine>";
    let seen = ["yielded ()", "done (3)", "yielded ()", "done (4)", "fault NotPending", "done (no-coroutine)", failed, "done (no-coroutine)"];
    assert_eq!(hosted(text, &steps, true), seen);
}

#[test]
fn the_host_kills_coroutines() {
    use Host::*;
    let killed = "raised #<error the program was cancelled>";
    // Three coroutines wait as a chain. The kill ends them innermost first. Their exits run, and they cannot wait. No guard
    // sees the stop.
    let text = "(define seen '())
                (define (note! what) (set! seen (cons what seen)))
                (define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
                (define (exits name thunk) (dynamic-wind (lambda () #f) thunk (lambda () (note! (list name (kind wait))))))
                (define c (make-coroutine (lambda () (exits 'c (lambda () (guard (e (#t (note! 'caught))) (wait)))))))
                (define b (make-coroutine (lambda () (exits 'b (lambda () (co/resume c))))))
                (define a (make-coroutine (lambda () (exits 'a (lambda () (co/resume b))))))
                (list a
                      (lambda () (list seen (co/status a) (co/status b) (co/status c)))
                      (make-coroutine (lambda () (exits 'd (lambda () (co/yield)))))
                      (make-coroutine (lambda () 'never))
                      (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (wait)) (lambda () (let loop () (loop)))))))";
    let steps = [Resume(0, &[]), Kill(0, 100_000), Fuel(u64::MAX), Call(1), Kill(0, 100_000), Resume(0, &[])];
    let ended = "done ((((a not-pending) (b not-pending) (c not-pending)) error error error))";
    assert_eq!(hosted(text, &steps, true), ["yielded ()", killed, "fuel", ended, "done (#<void>)", "fault NotPending"]);
    // A coroutine that is suspended at its own yield, and one that has not started.
    let steps = [Resume(2, &[]), Kill(2, 100_000), Kill(3, 100_000), Fuel(u64::MAX), Call(1), Resume(3, &[])];
    let seen = ["yielded ()", killed, killed, "fuel", "done ((((d not-pending)) pending pending pending))", "fault NotPending"];
    assert_eq!(hosted(text, &steps, true), seen);
    // An exit that never ends uses the fuel of the kill up. `unwind` goes on with the exits that have not started.
    let steps = [Resume(4, &[]), Kill(4, 10_000), Unwind(10_000), Fuel(u64::MAX), Resume(4, &[])];
    assert_eq!(hosted(text, &steps, true), ["yielded ()", "fault OutOfFuel", "raised #<error out of fuel>", "fuel", "fault NotPending"]);
}

/// The exits that a kill or an unwind runs can make host calls. The cleanup goes on after each answer, also across collections,
/// and a raised answer is dropped as any value that an exit raises is.
#[test]
fn exits_make_host_calls_while_tasks_end() {
    use Host::*;
    let killed = "raised #<error the program was cancelled>";
    let text = "(define seen '())
                (define (note! what) (set! seen (cons what seen)))
                (list (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (wait)) (lambda () (note! (outside 1)) (note! (outside 2))))))
                      (lambda () seen)
                      (lambda () (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (note! (outside 3))))))";
    let steps = [Resume(0, &[]), Kill(0, 100_000), Answer(10), AnswerRaise(5), Fuel(u64::MAX), Call(1)];
    let seen = ["yielded ()", "host call (1)", "host call (2)", killed, "fuel", "done ((10))"];
    assert_eq!(hosted(text, &steps, true), seen);
    let steps = [Fuel(10_000), Call(2), Unwind(10_000), Answer(30), Fuel(u64::MAX), Call(1)];
    let seen = ["fuel", "fault OutOfFuel", "host call (3)", "raised #<error out of fuel>", "fuel", "done ((30))"];
    assert_eq!(hosted(text, &steps, true), seen);
}

/// `calc-try` catches what its procedure raises, after the `dynamic-wind` exits in between, and only while the procedure runs.
#[test]
fn a_try_call_catches_what_its_procedure_raises() {
    let cases = [
        ("(try-call (lambda () 5) 0)", "(0 5)"),
        ("(try-call (lambda () (values 1 2)) 0)", "(0 1 2)"),
        ("(try-call (lambda () (raise 7)) 0)", "(1 7)"),
        // A fault of the procedure is raised as a condition, and caught.
        ("(error-object-kind (cadr (try-call (lambda () (car 5)) 0)))", "wrong-type"),
        // A guard inside the procedure catches first. One outside sees nothing.
        ("(try-call (lambda () (guard (e (#t (list 'inner e))) (raise 3))) 0)", "(0 (inner 3))"),
        ("(guard (e (#t (list 'outer e))) (try-call (lambda () (raise 4)) 0))", "(1 4)"),
        // A raise of the operation that catches, or of the one that goes on, goes past the call.
        ("(guard (e (#t (list 'outer e))) (try-call (lambda () (raise 4)) 1))", "(outer 4)"),
        ("(guard (e (#t (list 'outer e))) (try-call (lambda () 9) 3))", "(outer 9)"),
        // The exits between the raise and the call run first.
        ("(define seen '())
          (define (note! x) (set! seen (cons x seen)))
          (let ([r (try-call (lambda () (dynamic-wind (lambda () (note! 'in)) (lambda () (raise 'boom)) (lambda () (note! 'out)))) 0)])
            (list r seen))", "((1 boom) (out in))"),
        // An exit of a `dynamic-wind` inside the procedure that raises is caught too.
        ("(try-call (lambda () (dynamic-wind (lambda () #f) (lambda () 1) (lambda () (raise 'in-after)))) 0)", "(1 in-after)"),
        // An escape leaves a `dynamic-wind` around the call. A raise in its exit goes past the call, which the task is leaving.
        ("(guard (e (#t (list 'outer e)))
            (call/ec (lambda (k)
              (dynamic-wind (lambda () #f) (lambda () (try-call (lambda () (k 'escaped)) 0)) (lambda () (raise 'from-after))))))",
         "(outer from-after)"),
    ];
    for (text, seen) in cases {
        assert_eq!(run_main(text), Ended::Done(seen.into()), "{text}");
    }
}

/// The operation that catches can make a host call. Its arguments are the state and the raised value.
#[test]
fn a_try_call_catches_into_a_host_call() {
    use Host::*;
    let text = "(list (lambda () (try-call (lambda () (raise 7)) 2)))";
    assert_eq!(hosted(text, &[Call(0), Answer(5)], true), ["host call (2 7)", "done (5)"]);
}

/// Returns the live bytes of an arena where `count` coroutines wait for the host. `maker` is the source of a procedure that makes
/// one of them. The host resumes each one once, and each must then wait.
fn waiting_bytes(maker: &str, count: usize) -> usize {
    let libraries = calc_libraries(Groups::of::<CalcOnly>()).unwrap();
    let text = format!("{HEAD}(define make {maker}) (let loop ((i 0) (made '())) (if (= i {count}) made (loop (+ i 1) (cons (make) made))))");
    let mut arena = Arena::new(1 << 24, 2);
    let mut machine = arena.mutate(|mc| {
        mc.set_root(0, libraries.start(mc).unwrap().value(mc));
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, &text).unwrap();
        let files = [&session];
        let mut resolver = libraries.resolver(shelf);
        let callable = Callable::new(Groups::of::<CalcOnly>(), &[Calc::TABLE]);
        let source = Source { name: "main", callable, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[] };
        let loaded = load(mc, shelf.symbols(mc), &source, &mut resolver).unwrap();
        let mut machine = Machine::empty(mc, Groups::of::<CalcOnly>(), MIN_SEGMENT).unwrap();
        for thunk in loaded.thunks {
            machine.restart(mc, thunk, &[]).unwrap();
            let mut outcome = machine.run(mc).unwrap();
            while outcome == Outcome::Paused {
                outcome = machine.run(mc).unwrap();
            }
            let Outcome::Done(value) = outcome else { panic!("a form did not finish: {outcome:?}") };
            mc.set_root(1, value);
        }
        machine
    });
    arena.mutate(|mc| {
        for index in 0..count {
            let mut outcome = machine.resume_coroutine(mc, element(mc, index), &[]).unwrap();
            while outcome == Outcome::Paused {
                outcome = machine.run(mc).unwrap();
            }
            assert!(matches!(outcome, Outcome::Yielded(_)), "coroutine {index} does not wait: {outcome:?}");
        }
        // Otherwise the coroutines keep their stack segments until they have gone two major collections without running.
        machine.compact_idle(mc).unwrap();
    });
    arena.collect();
    arena.collect();
    arena.live_bytes()
}

/// A coroutine that waits for the host below other coroutines costs each of them little memory: every coroutine of the chain is
/// compacted, not only the one that made the call.
#[test]
fn coroutines_that_wait_in_a_chain_keep_little_memory() {
    let count = 200;
    let alone = waiting_bytes("(lambda () (make-coroutine (lambda () (wait))))", count);
    let nested = waiting_bytes("(lambda () (make-coroutine (lambda () (co/resume (make-coroutine (lambda () (wait)))))))", count);
    let deeper = "(lambda () (make-coroutine (lambda () (co/resume (make-coroutine (lambda () (co/resume (make-coroutine (lambda () (wait))))))))))";
    let deeper = waiting_bytes(deeper, count);
    // The objects are counted, not the pages. One more coroutine in a chain is one more task and its frames, far below the
    // 1 KB of a stack segment.
    let (second, third) = ((nested - alone) / count, (deeper - nested) / count);
    assert!(second < 512 && third < 512, "{second} and {third} bytes for a coroutine that waits for another");
}

/// A run that a host function's yield ended says so. A coroutine's own yield ends a run with the same outcome.
#[test]
fn the_machine_tells_a_yield_of_a_host_function_from_a_coroutines_own() {
    use Host::*;
    let text = "(list (make-coroutine (lambda () (wait) (co/yield) (yield0) (co/resume (make-coroutine (lambda () (wait1 'inner)))) 'end)))";
    let steps = [Resume(0, &[]), Asked, Resume(0, &[]), Asked, Resume(0, &[]), Asked, Resume(0, &[]), Asked, Resume(0, &[]), Asked];
    let (asked, not) = ("host yielded: true", "host yielded: false");
    let seen = ["yielded ()", asked, "yielded ()", not, "yielded ()", not, "yielded (inner)", asked, "done (end)", not];
    assert_eq!(hosted(text, &steps, true), seen);
}

fn done(written: &str) -> Ended {
    Ended::Done(written.into())
}

#[test]
fn a_reply_calls_a_procedure_and_goes_on() {
    // In tail position, in the middle of a frame, with no call at all, and inside the procedure of another such call.
    assert_eq!(run_main("(define (sum n) (each (lambda (i) (* i 10)) n)) (list (sum 4) (+ 1 (sum 3)) (sum 0))"), done("(60 31 0)"));
    assert_eq!(run_main("(each (lambda (i) (each (lambda (j) (+ i j)) 3)) 3)"), done("18"));
    // The procedure raises. A guard around the first call catches the value.
    assert_eq!(run_main("(guard (e (#t (list 'caught e))) (each (lambda (i) (if (= i 2) (raise 'stop) i)) 5))"), done("(caught stop)"));
    // The second operation refuses the values that the procedure returned: their number, and then their kind.
    // The error names the operation that the program called, and lists the values.
    let report = "(guard (e (#t (list (error-object-kind e) (error-object-who e) (error-object-irritants e))))";
    assert_eq!(run_main(&format!("{report} (each (lambda (i) (values 1 2)) 2))")), done("(value-count calc-each (1 2))"));
    assert_eq!(run_main(&format!("{report} (each (lambda (i) (if (= i 1) 'x i)) 2))")), done("(wrong-type calc-each (x))"));
    assert_eq!(run_main("(guard (e (#t (error-object-kind e))) (each 5 2))"), done("not-procedure"));
    // A continuation that is entered again runs the second operation again, with the state of that call.
    let again = "(define k #f)
                 (define n 0)
                 (let ([r (each (lambda (i) (call/cc (lambda (c) (if (= i 1) (set! k c) #f) i))) 3)])
                   (set! n (+ n 1))
                   (if (< n 3) (k 10) (list r n)))";
    assert_eq!(run_main(again), done("(12 3)"));
    // The replies of the second operation: values, a raise, and a call in its place.
    assert_eq!(run_main("(list (then (lambda () (values 1 2)) 0) (then (lambda () 7) 0) (then (lambda () (values)) 0))"), done("((1 2) (7) ())"));
    assert_eq!(run_main("(guard (e (#t (list 'caught e))) (then (lambda () 'thrown) 1))"), done("(caught thrown)"));
    assert_eq!(run_main("(list (then (lambda () (lambda () 'called)) 3))"), done("(called)"));
    // A yield outside a coroutine fails at the call.
    assert_eq!(run_main("(guard (e (#t (error-object-kind e))) (then (lambda () 1) 2))"), done("no-coroutine"));
}

#[test]
fn a_reply_goes_on_after_a_procedure_that_waits() {
    use Host::*;
    let text = "(list (make-coroutine (lambda () (each (lambda (i) (+ i (yield1 i))) 3)))
                      (make-coroutine (lambda () (list 'after (then (lambda () 'v) 2))))
                      (make-coroutine (lambda () (list 'answer (then (lambda () 1) 4))))
                      (make-coroutine (lambda () (each (lambda (i) (wait)) 2)))
                      (lambda () (guard (e (#t (error-object-kind e))) (then (lambda () 1) 4)))
                      (lambda () (then (lambda () (lambda () 1)) 5)))";
    // The procedure yields from a host function, and the host resumes it.
    let steps = [Resume(0, &[]), Resume(0, &[5]), Resume(0, &[6]), Resume(0, &[7])];
    assert_eq!(hosted(text, &steps, true), ["yielded (0)", "yielded (1)", "yielded (2)", "done (21)"]);
    // The second operation yields, and it waits for the host. The answer is the value of the first call. In a run of the machine's
    // first task the wait fails.
    let steps = [Resume(1, &[]), Resume(1, &[9]), Resume(2, &[]), Resume(2, &[8]), Call(4)];
    assert_eq!(hosted(text, &steps, true), ["yielded (v)", "done ((after 9))", "yielded ()", "done ((answer 8))", "done (no-coroutine)"]);
    // The procedure waits for the host in each call.
    let steps = [Resume(3, &[]), Resume(3, &[1]), Resume(3, &[2])];
    assert_eq!(hosted(text, &steps, true), ["yielded ()", "yielded ()", "done (3)"]);
    // The host's answer is a value that the second operation refuses. The fault is raised in the program, where a guard catches it.
    // The answer returns straight to the record of `each`, because the inner call is in tail position.
    let caught = "(define (report e) (list 'caught (error-object-kind e) (error-object-who e)))
                  (list (make-coroutine (lambda () (guard (e (#t (report e))) (each (lambda (i) (then (lambda () 1) 4)) 2))))
                        (make-coroutine (lambda () (guard (e (#t (report e))) (each (lambda (i) (yield0)) 2)))))";
    let steps = [Resume(0, &[]), ResumeNull(0), Resume(1, &[]), Resume(1, &[]), Raise(1, 5)];
    let seen = ["yielded ()", "done ((caught wrong-type calc-each))", "yielded ()", "done ((caught value-count calc-each))", "fault NotPending"];
    assert_eq!(hosted(caught, &steps, true), seen);
    // An operation that names an operation outside its group is a fault of the host's code.
    assert_eq!(hosted(text, &[Call(5)], false), ["fault Malformed"]);
}

#[test]
fn a_machine_goes_on_after_a_coroutine_ran_out_of_fuel() {
    use Host::*;
    let text = "(define inner (make-coroutine (lambda () (let loop () (loop)))))
                (list (make-coroutine (lambda () (co/resume inner))) (make-coroutine (lambda () (yield1 'ok) 'end)) inner)";
    // The two coroutines that ran when the fuel ended never end. The machine runs others.
    let steps = [Fuel(10_000), Resume(0, &[]), Fuel(u64::MAX), Resume(1, &[]), Resume(0, &[]), Resume(2, &[]), Resume(1, &[])];
    let seen = ["fuel", "fault OutOfFuel", "fuel", "yielded (ok)", "fault NotPending", "fault NotPending", "done (end)"];
    assert_eq!(hosted(text, &steps, true), seen);
}

#[test]
fn a_machine_out_of_fuel_runs_the_exits_of_its_tasks() {
    use Host::*;
    let out = "raised #<error out of fuel>";
    let seen = "(define seen (vector 0 0 0 0))
                (define (note! at what) (vector-set! seen at what))
                (define (show) (list (vector-ref seen 0) (vector-ref seen 1) (vector-ref seen 2) (vector-ref seen 3)))";
    // The inner coroutine runs out of fuel. Its exit runs, then the exits of the coroutine that resumed it. No guard catches anything,
    // and no code after the loop runs.
    let text = format!(
        "{seen}
         (define inner (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (note! 0 'inner-out))))))
         (define (outer)
           (guard (e (#t (note! 3 'caught)))
             (dynamic-wind (lambda () #f)
                           (lambda () (dynamic-wind (lambda () #f) (lambda () (co/resume inner) (note! 3 'went-on)) (lambda () (note! 1 'first-out))))
                           (lambda () (note! 2 'second-out)))))
         (list (make-coroutine outer) (make-coroutine show) inner)"
    );
    let steps = [Unwind(1000), Fuel(10_000), Resume(0, &[]), Unwind(100_000), Unwind(1000), Fuel(u64::MAX), Resume(1, &[]), Resume(0, &[]), Resume(2, &[]), Close(0)];
    let expected = ["fault NotPending", "fuel", "fault OutOfFuel", out, "fault NotPending", "fuel", "done ((inner-out first-out second-out 0))", "fault NotPending", "fault NotPending", "done (#<void>)"];
    assert_eq!(hosted(&text, &steps, true), expected);
    // An exit that never ends spends the cleanup fuel. The next call drops it and runs the others. An exit that raises stops, and
    // an exit with a guard of its own goes on after it.
    let text = format!(
        "{seen}
         (define (task)
           (dynamic-wind (lambda () #f)
             (lambda ()
               (dynamic-wind (lambda () #f)
                 (lambda ()
                   (dynamic-wind (lambda () #f)
                     (lambda () (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (note! 0 'stuck) (let loop () (loop)))))
                     (lambda () (note! 1 'raises) (raise 'failed) (note! 1 'went-on))))
                 (lambda () (note! 2 (guard (e (#t (list 'handled e))) (raise 'inside))))))
             (lambda () (note! 3 'last))))
         (list (make-coroutine task) (make-coroutine show) task)"
    );
    let steps = [Fuel(10_000), Resume(0, &[]), Unwind(5000), Fuel(u64::MAX), Resume(1, &[])];
    assert_eq!(hosted(&text, &steps, false), ["fuel", "fault OutOfFuel", "fault OutOfFuel", "fuel", "done ((stuck 0 0 0))"]);
    let steps = [Fuel(10_000), Resume(0, &[]), Unwind(5000), Unwind(100_000), Fuel(u64::MAX), Resume(1, &[])];
    assert_eq!(hosted(&text, &steps, true), ["fuel", "fault OutOfFuel", "fault OutOfFuel", out, "fuel", "done ((stuck raises (handled inside) last))"]);
    // The machine's own procedure is ended the same way.
    let steps = [Fuel(10_000), Call(2), Unwind(5000), Unwind(100_000), Fuel(u64::MAX), Resume(1, &[])];
    assert_eq!(hosted(&text, &steps, true), ["fuel", "fault OutOfFuel", "fault OutOfFuel", out, "fuel", "done ((stuck raises (handled inside) last))"]);
}

/// With the setting on, ending a task from the host costs one unit for the task and one for each of its winders.
#[test]
fn the_host_can_charge_for_ending_a_task() {
    use Host::*;
    let out = "raised #<error out of fuel>";
    let text = "(define (winds k) (if (= k 0) (let loop () (loop)) (dynamic-wind (lambda () #f) (lambda () (winds (- k 1))) (lambda () #f))))
                (list (lambda () (winds 1000)))";
    let steps = [Fuel(100_000), Call(0), Unwind(1_000_000), Left];
    let free = hosted(text, &steps, false);
    assert_eq!(free[..3], ["fuel", "fault OutOfFuel", out]);
    // A walk that runs out of fuel changes nothing, and the next call starts it again.
    let steps = [ChargeCleanup, Fuel(100_000), Call(0), Unwind(500), Unwind(1_000_000), Left];
    let charged = hosted(text, &steps, false);
    assert_eq!(charged[..5], ["charge", "fuel", "fault OutOfFuel", "fault OutOfFuel", out]);
    let free_left: u64 = free[3].parse().unwrap();
    let charged_left: u64 = charged[5].parse().unwrap();
    assert_eq!(free_left - charged_left, 1001);
}

/// A raise costs fuel for the frames that its search for a guard looks at. An `after` thunk that raises makes the next search
/// look at the same frames again, so the calls that made the frames do not pay for the searches.
#[test]
fn a_raise_pays_for_the_frames_it_searches() {
    use Host::*;
    // A guard, 2000 frames, then 100 winders. With `loud`, each `after` thunk raises, which is 100 searches of 2000 frames.
    // The outermost thunk raises last, so its value is the one caught.
    let text = "(define (dig n thunk) (if (= n 0) (thunk) (car (list (dig (- n 1) thunk)))))
                (define (winds k loud)
                  (if (= k 0)
                      (raise 'first)
                      (dynamic-wind (lambda () #f) (lambda () (winds (- k 1) loud)) (lambda () (if loud (raise k) #f)))))
                (define (run loud) (guard (e (#t e)) (dig 2000 (lambda () (winds 100 loud)))))
                (list (lambda () (run #f)) (lambda () (run #t)))";
    let steps = [Fuel(100_000), Call(0), Fuel(u64::MAX), Call(1), Fuel(100_000), Call(1)];
    assert_eq!(hosted(text, &steps, false), ["fuel", "done (first)", "fuel", "done (100)", "fuel", "fault OutOfFuel"]);
}

/// Runs `text` after [`HEAD`] and returns the value that it raised, as an error message shows it.
fn displayed(text: &str) -> String {
    let report = "(guard (e (#t (raise (list (error-object-message e) (error-object-who e) (error-object-irritants e)))))";
    let Ended::Raised(parts) = run_main(&format!("{report} {text})")) else { panic!("nothing was raised") };
    parts
}

const DEFINED: &str = "(define (double x) (* x 2)) (define (spread first . others) others) ";

/// Runs `text` after [`HEAD`] and [`DEFINED`], and returns the message of the error that it raised.
fn shown(text: &str) -> String {
    let libraries = calc_libraries(Groups::of::<CalcOnly>()).unwrap();
    let Ended::Raised(message) = run_calc_in::<CalcOnly>(&libraries, &format!("{HEAD}{DEFINED}{text}"), ragwort_printer_scheme::Mode::Display) else { panic!("nothing was raised") };
    message
}

#[test]
fn an_error_names_the_argument_that_was_wrong() {
    assert_eq!(shown("(rg/intr calc-text 1 2)"), "calc-text: wrong type of argument 2 (expected a string): 1 2");
    assert_eq!(displayed("(rg/intr calc-text 1 2)"), "(\"wrong type of argument 2 (expected a string)\" calc-text (1 2))");
    // The kind is the one of any value of the wrong type.
    assert_eq!(run_main("(guard (e (#t (error-object-kind e))) (rg/intr calc-text 1 2))"), Ended::Done("wrong-type".into()));
}

#[test]
fn an_error_names_what_an_operation_ran_for() {
    let defined = DEFINED;
    // A named procedure, a symbol, and a procedure without a name. The first argument is not listed.
    assert_eq!(displayed(&format!("{defined}(rg/intr calc-for double \"hi\" 2)")), "(\"wrong type of argument\" double (\"hi\" 2))");
    assert_eq!(displayed("(rg/intr calc-for 'send-message 'x)"), "(\"wrong type of argument\" send-message (x))");
    // A pair of a name and what the host keeps with it, such as the number of a function.
    assert_eq!(displayed("(rg/intr calc-for '(send-message . 17) 'x)"), "(\"wrong type of argument\" send-message (x))");
    assert_eq!(displayed("(rg/intr calc-for '(17 . send-message) 'x)"), "(\"wrong type of argument\" calc-for ((17 . send-message) x))");
    assert_eq!(displayed("(rg/intr calc-for (lambda (x) x) 'x)"), "(\"wrong type of argument\" #f (x))");
    // A reply operation with the flag.
    assert_eq!(displayed(&format!("{defined}(rg/intr calc-for-reply double 'x)")), "(\"wrong type of argument\" double (x))");
    // A first argument that names nothing: the error names the operation, and lists every argument.
    assert_eq!(displayed("(rg/intr calc-for 5 'x)"), "(\"wrong type of argument\" calc-for (5 x))");
    // The whole message, as a host shows it. A wrong number of arguments is reported as for a call of the procedure.
    assert_eq!(shown("(rg/intr calc-for double \"hi\")"), "double: wrong type of argument: \"hi\"");
    assert_eq!(shown("(rg/intr calc-for (lambda (x) x) \"hi\")"), "wrong type of argument: \"hi\"");
    assert_eq!(shown("(rg/intr calc-for double)"), "double: wrong number of arguments (expected 1, got 0)");
    assert_eq!(shown("(rg/intr calc-for spread)"), "spread: wrong number of arguments (expected at least 1, got 0)");
    assert_eq!(shown("(rg/intr calc-for 'send-message)"), "send-message: wrong number of arguments (got 0)");
    assert_eq!(shown("(rg/intr calc-for '(send-message . 17))"), "send-message: wrong number of arguments (got 0)");
    assert_eq!(shown("(rg/intr calc-for '(send-message . 17) \"hi\")"), "send-message: wrong type of argument: \"hi\"");
    assert_eq!(shown("(rg/intr calc-twice 'a)"), "calc-twice: wrong type of argument: a");
}

#[test]
fn a_run_ends_after_a_slice_and_a_cancel_stops_the_machine() {
    use Host::*;
    let out = "raised #<error the program was cancelled>";
    let text = "(define seen (vector 0))
                (define (work) (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (vector-set! seen 0 'out))))
                (list (make-coroutine work)
                      (make-coroutine (lambda () (vector-ref seen 0)))
                      (make-coroutine (lambda () (let loop ((i 0)) (if (< i 10000) (loop (+ i 1)) 'counted))))
                      (make-coroutine work))";
    // A loop of 10,000 rounds takes about ten slices of 1,000 units, with a pause between two of them.
    let seen = hosted(text, &[Slice(1000), Resume(2, &[]), Pauses], false);
    assert_eq!(seen[..2], ["slice", "done (counted)"]);
    let pauses: usize = seen[2].strip_prefix("pauses ").unwrap().parse().unwrap();
    assert!((9..20).contains(&pauses), "{pauses} pauses");
    // The flag is set while an endless loop runs. The next run fails, and nothing more of the program runs: not its exit, and no
    // other coroutine, until the flag is cleared.
    let steps = [Slice(1000), CancelAfter(3), Resume(0, &[]), Pauses, Resume(1, &[]), Reset, Resume(1, &[]), Resume(0, &[])];
    assert_eq!(hosted(text, &steps, true), ["slice", "cancel", "fault Cancelled", "pauses 4", "fault Cancelled", "reset", "done (0)", "fault NotPending"]);
    // The host asks for the exits of the cancelled tasks to run, while the flag is still set.
    let steps = [Slice(1000), CancelAfter(3), Resume(0, &[]), Unwind(100_000), Unwind(1000), Resume(1, &[]), Reset, Resume(1, &[])];
    assert_eq!(hosted(text, &steps, true), ["slice", "cancel", "fault Cancelled", out, "fault NotPending", "fault Cancelled", "reset", "done (out)"]);
    // A flag that is set before a coroutine is entered: the coroutine does not start, and it can be resumed later.
    let steps = [CancelAfter(0), Resume(2, &[]), Reset, Resume(2, &[]), Reset, Resume(2, &[])];
    let seen = hosted(text, &steps, false);
    assert_eq!(seen[..3], ["cancel", "done (counted)", "reset"]);
    // Another thread sets the flag, with slices of the default length.
    let steps = [CancelFromThread(20), Resume(3, &[]), Unwind(100_000), Reset, Resume(1, &[])];
    assert_eq!(hosted(text, &steps, false), ["cancel", "fault Cancelled", out, "reset", "done (out)"]);
}

#[test]
fn a_library_that_names_a_group_of_no_machine_does_not_build() {
    let Err(BundleError::Load { module: "lib/calc", error }) = calc_libraries(Groups::NONE) else { panic!("built") };
    let crate::Error::Expand(error) = error.error else { panic!("not an expansion error: {error:?}") };
    assert_eq!(error.kind, ragwort_scheme::ExpandErrorKind::MissingGroup { group: "calc" });
}

/// An image of code that calls `calc` loads for a machine whose first group is `calc`, and for no other.
#[test]
fn an_image_loads_where_its_groups_come_first() {
    let arena = Arena::new(1 << 24, 0);
    let bytes = arena.mutate(|mc| {
        let symbols = ragwort_types::symbol::Symbols::of_arena(mc).unwrap();
        let session = SyntaxSession::new(mc, "(define (twice n) (rg/intr calc-twice n))").unwrap();
        let files = [&session];
        let callable = Callable::new(Groups::of::<CalcOnly>(), &[Calc::TABLE]);
        let source = Source { name: "main", callable, printer: None, files: &files, implicit: &[] };
        let loaded = load(mc, symbols, &source, &mut ragwort_front::module::NoModules).unwrap();
        crate::image::save_with(mc, Groups::of::<CalcOnly>(), &[Value::object(mc, loaded.module)]).unwrap()
    });
    assert!(loads(&bytes, Groups::of::<CalcOnly>()));
    assert!(loads(&bytes, Groups::of::<CalcAndOther>()));
    assert!(!loads(&bytes, Groups::NONE));
    assert!(!loads(&bytes, Groups::of::<ragwort_vm::Standard<ragwort_vm::intrinsics!(Other, Calc)>>()));
    // Instructions name an operation by its position in its group. A group of the same name and operations in another order would
    // run other operations, so it does not load the image either.
    assert!(!loads(&bytes, Groups::of::<ragwort_vm::Standard<ragwort_vm::intrinsics!(Reordered)>>()));
}

/// `calc` with its first two operations swapped. The image test never runs them.
#[derive(ragwort_vm::Group)]
#[group(crate = ragwort_vm, name = "calc", number = 264, calls = refuse, replies = refuse_reply)]
enum Reordered {
    #[reply("calc-call", 2)] Call,
    #[op("calc-twice", 1, FOLD | DISCARD)] Twice,
    #[reply("calc-raise", 1)] Raise,
    #[reply("calc-wait", -1)] Wait,
}

fn refuse<'gc>(_: Reordered, _: &mut HostContext<'_, 'gc>, _: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    Err(Fault::Malformed)
}

fn refuse_reply<'s, 'gc>(_: Reordered, _: &mut HostContext<'s, 'gc>, _: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    Err(Fault::Malformed)
}

/// Returns whether the image in `bytes` loads into a new arena for a machine with the groups `groups`.
fn loads(bytes: &[u8], groups: Groups) -> bool {
    Arena::new(1 << 24, 0).mutate(|mc| crate::image::load_with(mc, groups, bytes, []).is_ok())
}

#[path = "nested.rs"]
mod nested;
