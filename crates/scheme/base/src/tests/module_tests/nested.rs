//! Runs a procedure in a nested run, inside the host call that made the call. `calc-nest` is that host function. These tests
//! check what a nested run and the run around it do to each other's continuations, coroutines and cleanup.

use super::*;

/// Implements `(calc-nest procedure arg ...)` with [`HostCx::call`].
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
         Ended::Done("(caught continuation-used)".into())),
        ("call/1cc outer k inside, then use", "(define saved #f) (define r (guard (e (#t (list 'caught (error-object-kind e)))) (+ 1 (call/1cc (lambda (k) (set! saved k) (nest (lambda () (k 10))) 100))))) (list r (guard (e (#t (error-object-kind e))) (saved 5)))",
         Ended::Done("((caught continuation-used) continuation-used)".into())),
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

/// A nested run is like the runtime's first task, which never yields: a coroutine's yield inside it fails.
#[test]
#[ignore = "wasm: a yield inside a host call's callback yields the coroutine around the host call"]
fn a_nested_run_does_not_yield() {
    let program = "(define co (make-coroutine (lambda () (nest (lambda () (guard (e (#t (error-object-kind e))) (co/yield 1)))))))
                   (list (co/resume co) (co/status co))";
    assert_eq!(run_main(program), Ended::Done("(no-coroutine dead)".into()));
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
