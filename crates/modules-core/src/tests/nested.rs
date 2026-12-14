//! Runs a procedure in a second machine on the same arena, inside the step of the machine that made the call. `calc-nest` is that
//! host function. These tests check what two machines on one arena do to each other's continuations, coroutines and cleanup.

use super::*;

/// Implements `(calc-nest procedure arg ...)` with [`HostCx::call`]. A machine of the call's own, which enters coroutines as
/// the host does, is tested in the VM crate (`crates/bytecode/vm/src/tests/nested.rs`).
pub(super) struct CalcNest;

impl HostCall for CalcNest {
    const DEF: HostDef = HostDef { name: "calc-nest", arity: ExpectedArity::AtLeast(1), flags: HostFlags::empty() };

    fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
        let procedure = host::arg(cx, 0)?;
        let mut args = Vec::with_capacity(cx.len());
        for position in 1..cx.len() {
            args.push(host::arg(cx, position)?);
        }
        Ok(cx.call(procedure, &args)?.into())
    }
}

/// A nested run returns and raises as a call does. A continuation of the run around it, called inside, runs the rest of that
/// run inside the nested one. A one-shot or escape continuation of the other run is refused or used up. Coroutines are resumed
/// from both runs, and a task that is running in the run around is refused.
#[test]
fn a_nested_run_shares_continuations_and_coroutines_with_the_run_around_it() {
    let programs = [
        ("plain", "(list (nest (lambda () 42)) (nest1 (lambda (x) (* x 2)) 21))",
         Ended::Done("(42 42)".into())),
        ("raise", "(guard (e (#t (list 'caught e))) (nest (lambda () (raise 'boom))))",
         Ended::Done("(caught boom)".into())),
        ("error kind", "(guard (e (#t (error-object-kind e))) (nest (lambda () (car 5))))",
         Ended::Done("wrong-type".into())),
        ("depth", "(define (deep n) (nest1 deep (+ n 1))) (guard (e (#t (error-object-kind e))) (deep 0))",
         Ended::Done("out-of-range".into())),
        ("wind inside raise", "(define seen '()) (define (note x) (set! seen (cons x seen)))
            (list (guard (e (#t e)) (nest (lambda () (dynamic-wind (lambda () (note 'in)) (lambda () (raise 'boom)) (lambda () (note 'out)))))) seen)",
         Ended::Done("(boom (out in))".into())),
        ("call/cc outer k inside", "(define seen '()) (define (note x) (set! seen (cons x seen)))
            (define r (+ 1 (call/cc (lambda (k) (nest (lambda () (k 10))) 100))))
            (note r) (list r seen)",
         Ended::Done("(101 (101))".into())),
        ("call/ec outer k inside", "(guard (e (#t (list 'caught (error-object-kind e)))) (+ 1 (call/ec (lambda (k) (nest (lambda () (k 10))) 100))))",
         Ended::Done("(caught continuation-used)".into())),
        ("call/1cc outer k inside", "(guard (e (#t (list 'caught (error-object-kind e)))) (+ 1 (call/1cc (lambda (k) (nest (lambda () (k 10))) 100))))",
         Ended::Raised("#<error continuation already used>".into())),
        ("call/1cc outer k inside, then use", "(define saved #f) (define r (guard (e (#t (list 'caught (error-object-kind e)))) (+ 1 (call/1cc (lambda (k) (set! saved k) (nest (lambda () (k 10))) 100))))) (list r (guard (e (#t (error-object-kind e))) (saved 5)))",
         Ended::Done("(11 continuation-used)".into())),
        ("inner k called outside", "(define count 0) (define k (nest (lambda () (call/cc (lambda (k) k)))))
            (set! count (+ count 1)) (if (procedure? k) (k 5) (list k count))",
         Ended::Done("5".into())),
        ("inner 1cc called outside", "(define k (nest (lambda () (call/1cc (lambda (k) k))))) (guard (e (#t (error-object-kind e))) (if (procedure? k) (k 5) k))",
         Ended::Done("5".into())),
        ("inner ec called outside", "(define k (nest (lambda () (call/ec (lambda (k) k))))) (guard (e (#t (error-object-kind e))) (if (procedure? k) (k 5) k))",
         Ended::Done("continuation-used".into())),
        ("wind + outer k inside", "(define seen '()) (define (note x) (set! seen (cons x seen)))
            (define r (call/cc (lambda (k) (dynamic-wind (lambda () (note 'in)) (lambda () (nest (lambda () (dynamic-wind (lambda () (note 'in2)) (lambda () (k 10)) (lambda () (note 'out2)))))) (lambda () (note 'out))))))
            (list r seen)",
         Ended::Done("(#<void> (out out2 in2 in))".into())),
        ("co suspended outside, resumed inside", "(define co (make-coroutine (lambda () (let loop ((i 0)) (co/yield i) (loop (+ i 1))))))
            (list (co/resume co) (nest (lambda () (co/resume co))) (co/resume co) (nest (lambda () (list (co/resume co) (co/resume co)))) (co/resume co))",
         Ended::Done("(0 1 2 (3 4) 5)".into())),
        ("co running outside resumed inside", "(define co #f) (set! co (make-coroutine (lambda () (nest (lambda () (guard (e (#t (error-object-kind e))) (co/resume co)))))))
            (co/resume co)",
         Ended::Done("not-pending".into())),
        ("main yields inside", "(define co (make-coroutine (lambda () (nest (lambda () (guard (e (#t (error-object-kind e))) (co/yield 1)))))))
            (list (co/resume co) (co/status co))",
         Ended::Done("(no-coroutine dead)".into())),
        ("host yield inside", "(define co (make-coroutine (lambda () (nest (lambda () (guard (e (#t (error-object-kind e))) (wait1 1)))))))
            (list (co/resume co) (co/status co))",
         Ended::Done("(no-coroutine dead)".into())),
        ("co made inside, resumed outside", "(define co (nest (lambda () (let ((co (make-coroutine (lambda () (let loop ((i 0)) (co/yield i) (loop (+ i 1))))))) (co/resume co) co))))
            (list (co/resume co) (co/resume co) (nest (lambda () (co/resume co))))",
         Ended::Done("(1 2 3)".into())),
        ("co made inside that nests", "(define co (make-coroutine (lambda () (co/yield (nest (lambda () (let ((inner (make-coroutine (lambda () (co/yield 1) 2)))) (list (co/resume inner) (co/resume inner)))))) 'end)))
            (list (co/resume co) (co/resume co))",
         Ended::Done("((1 2) end)".into())),
        ("close a co running outside from inside", "(define co #f) (set! co (make-coroutine (lambda () (nest (lambda () (guard (e (#t (error-object-kind e))) (co/close co)))))))
            (list (co/resume co) (co/status co))",
         Ended::Done("(not-pending dead)".into())),
        ("close main-suspended co inside", "(define seen '()) (define co (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (co/yield 1)) (lambda () (set! seen (cons 'closed seen)))))))
            (co/resume co) (nest (lambda () (co/close co))) (list (co/status co) seen)",
         Ended::Done("(dead (closed))".into())),
        ("resumer chain across", "(define a (make-coroutine (lambda () (co/yield 'a1) 'a2)))
            (define b (make-coroutine (lambda () (co/yield (nest (lambda () (co/resume a)))) (co/yield (co/resume a)) 'b3)))
            (list (co/resume b) (co/resume b) (co/resume b) (co/status a) (co/status b))",
         Ended::Done("(a1 a2 b3 dead dead)".into())),
    ];
    for (name, program, expected) in programs {
        assert_eq!(run_main(program), expected, "{name}");
    }
}

const NOTES: &str = "(define seen '()) (define (note x) (set! seen (cons x seen))) (define (spin) (spin)) ";

/// Nested runs under a host that stops, cancels and kills the run around them, with and without collections between the steps.
/// A nested run that is stopped runs its `dynamic-wind` exits before the run around it does.
#[test]
fn a_nested_run_is_stopped_and_cleaned_up_with_the_run_around_it() {
    use Host::*;
    let cases: Vec<(&str, &str, Vec<Host>, &[&str])> = vec![
        ("fuel + winds", "(list (lambda () (dynamic-wind (lambda () (note 'in)) (lambda () (nest (lambda () (dynamic-wind (lambda () (note 'in2)) spin (lambda () (note 'out2)))))) (lambda () (note 'out)))) (lambda () seen))",
         vec![Fuel(50_000), Call(0), Left, Unwind(1_000), Fuel(10_000), Call(1)],
         &["fuel", "fault OutOfFuel", "0", "raised #<error out of fuel>", "fuel", "done ((out out2 in2 in))"]),
        ("cancel", "(list (lambda () (dynamic-wind (lambda () (note 'in)) (lambda () (nest (lambda () (dynamic-wind (lambda () (note 'in2)) spin (lambda () (note 'out2)))))) (lambda () (note 'out)))) (lambda () seen))",
         vec![CancelFromThread(30), Call(0), Unwind(1_000), Run, Unwind(1_000), Reset, Call(1)],
         &["cancel", "fault Cancelled", "fault NotPending", "fault Cancelled", "raised #<error the program was cancelled>", "reset", "done ((out out2 in2 in))"]),
        ("kill, nest in exit", "(list (make-coroutine (lambda () (dynamic-wind (lambda () #f) (lambda () (wait)) (lambda () (nest (lambda () (note 'exit))))))) (lambda () seen))",
         vec![Resume(0, &[]), Kill(0, 1_000), Call(1)],
         &["yielded ()", "raised #<error the program was cancelled>", "done ((exit))"]),
        ("unwind, nest spins in exit", "(list (lambda () (dynamic-wind (lambda () #f) spin (lambda () (note 'exit) (nest spin) (note 'not-here)))) (lambda () seen))",
         vec![Fuel(10_000), Call(0), Unwind(500), Unwind(500), Fuel(10_000), Call(1)],
         &["fuel", "fault OutOfFuel", "fault OutOfFuel", "raised #<error out of fuel>", "fuel", "done ((exit))"]),
        ("co made inside, collections", "(define co (nest (lambda () (let ((co (make-coroutine (lambda () (let loop ((i 0)) (co/yield i) (loop (+ i 1))))))) (co/resume co) co))))
          (list (lambda () (co/resume co)) (lambda () (nest (lambda () (co/resume co)))) co)",
         vec![Call(0), Call(1), Call(0), Resume(2, &[]), Call(1), Call(0), Resume(2, &[])],
         &["done (1)", "done (2)", "done (3)", "yielded (4)", "done (5)", "done (6)", "yielded (7)"]),
        ("outer k inside, collections", "(define saved #f) (define count 0)
          (list (lambda () (let ((v (call/cc (lambda (k) (set! saved k) 0)))) (set! count (+ count 1)) (list v count)))
                (lambda () (nest (lambda () (saved 7))))
                (lambda () (saved 9)))",
         vec![Call(0), Call(1), Call(2), Call(1), Call(1)],
         &["done ((0 1))", "done ((7 2))", "done ((9 3))", "done ((7 4))", "done ((7 5))"]),
        ("inner k outside, collections", "(define kept #f) (define n 0)
          (list (lambda () (nest (lambda () (let ((v (call/cc (lambda (k) (set! kept k) 0)))) (set! n (+ n 1)) (list 'inner v n)))))
                (lambda () (kept 5))
                (lambda () (nest (lambda () (kept 6)))))",
         vec![Call(0), Call(1), Call(2), Call(1), Call(2)],
         &["done ((inner 0 1))", "done ((inner 5 2))", "done ((inner 6 3))", "done ((inner 5 4))", "done ((inner 6 5))"]),
        ("host-waiting co resumed inside", "(define co (make-coroutine (lambda () (list 'got (wait1 1)))))
          (list co (lambda () (nest (lambda () (guard (e (#t (error-object-kind e))) (co/resume co 5))))) (lambda () (guard (e (#t (error-object-kind e))) (co/resume co 5))))",
         vec![Resume(0, &[]), Call(1), Call(2), Resume(0, &[8]), Call(1)],
         &["yielded (1)", "done (not-pending)", "done (not-pending)", "done ((got 8))", "done (not-pending)"]),
        ("nest in a host coroutine", "(list (make-coroutine (lambda () (let ((inner (nest (lambda () (let ((c (make-coroutine (lambda () (co/yield 'a) (co/yield 'b) 'c)))) (co/resume c) c))))) (wait1 (co/resume inner)) (wait1 (nest (lambda () (co/resume inner)))) 'end))))",
         vec![Resume(0, &[]), Resume(0, &[]), Resume(0, &[]), Resume(0, &[])],
         &["yielded (b)", "yielded (c)", "done (end)", "fault NotPending"]),
        ("out of memory inside", "(list (lambda () (nest (lambda () (let loop ((acc '())) (loop (cons (make-vector 1000 0) acc)))))) (lambda () 1))",
         vec![Call(0), Call(1), Unwind(100), Call(1)],
         &["fault OutOfMemory", "fault NotPending", "fault NotPending", "fault NotPending"]),
        ("deep inside", "(define (deep n) (if (= n 0) 0 (+ 1 (deep (- n 1)))))
          (list (lambda () (nest (lambda () (deep 100000)))) (lambda () (nest (lambda () (+ 1 (call/cc (lambda (k) (deep 50000))))))))",
         vec![Call(0), Call(1), Call(0)],
         &["done (100000)", "done (50001)", "done (100000)"]),
        ("inner runs out inside an outer co", "(define co (make-coroutine (lambda () (dynamic-wind (lambda () (note 'co-in)) (lambda () (co/yield 1) (spin)) (lambda () (note 'co-out))))))
          (list (lambda () (co/resume co) (nest (lambda () (co/resume co)))) (lambda () (list seen (co/status co))) (lambda () (guard (e (#t (error-object-kind e))) (co/resume co))))",
         vec![Fuel(50_000), Call(0), Unwind(1_000), Fuel(10_000), Call(1), Call(2)],
         &["fuel", "fault OutOfFuel", "raised #<error out of fuel>", "fuel", "done (((co-out co-in) error))", "done (not-pending)"]),
        ("many coroutines both sides", "(define (counter) (make-coroutine (lambda () (let loop ((i 0)) (co/yield i) (loop (+ i 1))))))
          (define all (list (counter) (counter) (counter) (counter) (counter) (counter) (counter) (counter) (counter) (counter) (counter) (counter)))
          (define (sum-all) (let loop ((rest all) (sum 0)) (if (null? rest) sum (loop (cdr rest) (+ sum (co/resume (car rest)))))))
          (define (sum-odd) (let loop ((rest all) (sum 0) (odd #f)) (if (null? rest) sum (loop (cdr rest) (if odd (+ sum (co/resume (car rest))) sum) (not odd)))))
          (list (lambda () (sum-all)) (lambda () (nest sum-all)) (lambda () (nest sum-odd)) (lambda () (list (nest sum-odd) (sum-all) (nest sum-all))) (lambda () (for-each co/close all) (map co/status all)) (lambda () (nest (lambda () (for-each co/close all) (map co/status all)))))",
         vec![Call(0), Call(1), Call(2), Call(0), Call(3), Call(2), Call(1), Call(0), Call(5), Call(4)],
         &["done (0)", "done (12)", "done (12)", "done (30)", "done ((24 48 60))", "done (42)", "done (78)", "done (90)", "done ((dead dead dead dead dead dead dead dead dead dead dead dead))", "done ((dead dead dead dead dead dead dead dead dead dead dead dead))"]),
    ];
    for (name, program, steps, expected) in cases {
        for collect in [false, true] {
            assert_eq!(hosted(&format!("{NOTES}{program}"), &steps, collect), expected, "{name}, collect {collect}");
        }
    }
}

/// A small random number generator, so that a failing program can be made again from its seed.
struct Random(u64);

impl Random {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (mixed ^ (mixed >> 31)) % bound
    }

    /// Writes a random expression that nests at most `depth` more levels.
    fn expression(&mut self, depth: usize, out: &mut String) {
        if depth == 0 {
            out.push_str(["1", "saved", "c0", "seen", "'x"][self.below(5) as usize]);
            return;
        }
        let coroutine = ["c0", "c1", "c2"][self.below(3) as usize];
        let saved = ["saved", "saved1", "savede", "savedc"][self.below(4) as usize];
        match self.below(24) {
            0..=3 => self.wrapped("(nest (lambda () ", "))", depth, out),
            4 => self.wrapped("(call/cc (lambda (k) (set! saved k) ", "))", depth, out),
            5 => self.wrapped("(call/1cc (lambda (k) (set! saved1 k) ", "))", depth, out),
            6 => self.wrapped("(call/ec (lambda (k) (set! savede k) ", "))", depth, out),
            7 => self.wrapped("(call-with-composable-continuation (lambda (k) (set! savedc k) ", ") tag)", depth, out),
            8 | 9 => self.wrapped(&format!("(if (procedure? {saved}) ({saved} "), ") 0)", depth, out),
            10 => {
                self.wrapped("(dynamic-wind (lambda () (note 'in)) (lambda () ", ")", depth, out);
                self.wrapped(" (lambda () (note 'out) ", "))", depth.min(2), out);
            }
            11 => {
                self.wrapped("(guard (e (#t ", "))", depth, out);
                self.wrapped(" ", ")", depth, out);
            }
            12 => self.wrapped("(raise ", ")", depth, out),
            13 | 14 => self.wrapped(&format!("(if (coroutine? {coroutine}) (co/resume {coroutine} "), ") 0)", depth, out),
            15 => self.wrapped("(co/yield ", ")", depth, out),
            16 | 17 => self.wrapped(&format!("(begin (set! {coroutine} (make-coroutine (lambda (x) "), "))) 0)", depth, out),
            18 => out.push_str(&format!("(if (coroutine? {coroutine}) (co/close {coroutine}) 0)")),
            19 => self.wrapped("(wait1 ", ")", depth, out),
            20 => self.wrapped("(call-with (lambda (i) ", " i) 2)", depth, out),
            21 => self.wrapped("(yield1 ", ")", depth, out),
            22 => self.wrapped("(call-with-continuation-prompt (lambda () ", ") tag (lambda (v) v))", depth, out),
            _ => {
                self.wrapped("(begin ", "", depth, out);
                self.wrapped(" ", ")", depth, out);
            }
        }
    }

    fn wrapped(&mut self, before: &str, after: &str, depth: usize, out: &mut String) {
        out.push_str(before);
        self.expression(depth - 1, out);
        out.push_str(after);
    }
}

/// Runs random programs that mix nested runs with continuations, coroutines, prompts and `dynamic-wind`, and fails if one
/// panics or ends with a malformed fault. `NESTED_SEED` and `NESTED_CASES` choose the programs, and `NESTED_SHOW` prints what
/// each ended with.
#[test]
fn random_programs_with_nested_runs_do_not_break_the_machine() {
    use Host::*;
    let first: u64 = std::env::var("NESTED_SEED").ok().and_then(|text| text.parse().ok()).unwrap_or(1);
    let cases: u64 = std::env::var("NESTED_CASES").ok().and_then(|text| text.parse().ok()).unwrap_or(100);
    let steps = [Fuel(100_000), Call(0), Unwind(2_000), Fuel(100_000), Call(1), Unwind(2_000), Fuel(100_000), Resume(2, &[1]), Unwind(2_000), Fuel(100_000), Kill(2, 2_000), Fuel(100_000), Resume(2, &[2]), Unwind(2_000), Fuel(100_000), Call(0), Unwind(2_000), Fuel(100_000), Call(1)];
    let mut bad = 0;
    for seed in first..first + cases {
        let mut random = Random(seed);
        let mut text = format!("{NOTES}(define saved #f) (define saved1 #f) (define savede #f) (define savedc #f) (define c0 #f) (define c1 #f) (define c2 #f) (define tag (make-continuation-prompt-tag)) (list (lambda () ");
        random.expression(6, &mut text);
        text.push_str(") (lambda () ");
        random.expression(6, &mut text);
        text.push_str(") (make-coroutine (lambda (x) ");
        random.expression(6, &mut text);
        text.push_str(")))");
        let ended = std::panic::catch_unwind(|| hosted(&text, &steps, true));
        let wrong = match &ended {
            Ok(seen) => seen.iter().any(|step| step.contains("Malformed")),
            Err(_) => true,
        };
        if std::env::var("NESTED_SHOW").is_ok() {
            println!("seed {seed}: {ended:?}");
        }
        if wrong {
            bad += 1;
            println!("BAD seed {seed}: {ended:?}\n{text}\n");
        }
    }
    println!("random programs: {cases}, bad: {bad}");
    assert_eq!(bad, 0);
}

/// The tasks of the run around a nested one cannot be entered from inside by a script. Entries as the host does, and machines
/// dropped before their run ended, are tested in the VM crate (`crates/bytecode/vm/src/tests/nested.rs`).
#[test]
fn a_nested_run_cannot_enter_the_tasks_of_the_run_around_it() {
    use Host::*;
    let kind = "(define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk))) ";
    let cases: Vec<(&str, String, Vec<Host>, &[&str])> = vec![
        ("parent of the running coroutine, from scripts", format!("{kind}(define p #f) (define a #f)
          (set! a (make-coroutine (lambda () (nest (lambda () (list (kind (lambda () (co/resume p))) (kind (lambda () (co/close p))) (kind (lambda () (co/reset p (lambda () 1)))) (kind (lambda () (co/resume-error p 1))) (kind (lambda () (co/reset a (lambda () 1)))) (co/status p) (co/status a)))))))
          (set! p (make-coroutine (lambda () (co/resume a))))
          (list (lambda () (co/resume p)) (lambda () (list (co/status p) (co/status a))))"),
         vec![Call(0), Call(1)],
         &["done ((not-pending not-pending not-pending not-pending not-pending running running))", "done ((dead dead))"]),
    ];
    for (name, program, steps, expected) in cases {
        for collect in [false, true] {
            assert_eq!(hosted(&format!("{NOTES}{program}"), &steps, collect), expected, "{name}, collect {collect}");
        }
    }
}

/// Prints what a nested run costs: time for each run, and how many fit in the test arena when nothing is collected.
#[test]
#[ignore = "a measurement"]
fn the_cost_of_a_nested_run() {
    for count in [1_000, 2_000, 4_000, 8_000, 16_000, 32_000] {
        let nested = format!("(let loop ((n 0)) (if (= n {count}) n (begin (nest (lambda () 1)) (loop (+ n 1)))))");
        let plain = format!("(let loop ((n 0)) (if (= n {count}) n (begin (call-with (lambda (x) 1) 1) (loop (+ n 1)))))");
        for (name, program) in [("nested", nested), ("plain", plain)] {
            let started = std::time::Instant::now();
            let ended = std::panic::catch_unwind(|| run_main(&program));
            let each = started.elapsed().as_nanos() / count;
            match ended {
                Ok(ended) => println!("{name} {count}: {ended:?}, {each} ns each (with the compile)"),
                Err(_) => println!("{name} {count}: PANIC (the harness unwraps a fault)"),
            }
        }
    }
}
