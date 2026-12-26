//! Host functions, yields and runs of the lite tier. Most programs run on both tiers, which must agree.

use crate::host::CompilerOptions;

use super::nested::nested;
use super::yields::{Waits, unwound};
use super::*;

const LITE: CompilerOptions = CompilerOptions { lite: true, ..CompilerOptions::DEFAULT };

const KIND: &str = "(define (kind thunk) (guard (e (#t (if (error-object? e) (list (error-object-kind e) (error-object-message e) (error-object-irritants e)) (list 'raised e)))) (thunk)))";

fn lite(heap: u32) -> Loader {
    let mut loader = Loader::over(start(heap, &[all, more, nested]).expect("the runtime starts"));
    loader.options = LITE;
    loader.add_scheme();
    loader
}

/// Checks that each program, after the definition of `kind`, has the same last value on both tiers.
fn agree(programs: &[&str]) {
    let mut full = Loader::over(start(HEAP, &[all, more, nested]).expect("the runtime starts"));
    full.add_scheme();
    let mut lite = lite(HEAP);
    for program in programs {
        let source = format!("{KIND} {program}");
        let expected = full.shows(&source);
        assert_eq!(lite.shows(&source), expected, "{program}");
    }
}

#[test]
fn a_call_gives_the_same_on_both_tiers() {
    agree(&[
        "(list (rg/host list0) (rg/host list1 'a) (rg/host list3 1 \"two\" 3.5) (rg/host list8 1 2 3 4 5 6 7 8) (rg/host list9 1 2 3 4 5 6 7 8 9))",
        "(list (rg/host some 1) (rg/host some 1 2) (rg/host some 1 2 3) (rg/host car) (rg/host car '(1)))",
        "(define (f a b) (cons a (cons (rg/host list1 b) (rg/host some b a)))) (map f '(1 2) '(3 4))",
        "(define (tail x) (rg/host list1 x)) (list (tail 1) (tail 2))",
        "(map (lambda (index) (list (rg/host immediate index) (rg/host immediate/any index 'more))) '(0 1 2 3 4 5 6 7 8 9))",
        // The number of arguments of a list is known only when the call runs.
        "(define (f . xs) (rg/host/apply some xs)) (list (f 1) (f 1 2 3) (kind (lambda () (f))) (kind (lambda () (f 1 2 3 4))))",
        "(list (rg/host/apply list3 1 '(2 3)) (kind (lambda () (rg/host/apply list3 1 '(2)))) (kind (lambda () (rg/host/apply car 1 5))))",
        "(length (rg/host/apply car (vector->list (make-vector 1000 1))))",
        // A function can leave more on the stack than its result, and make the segment grow.
        "(define (f x) (list x (rg/host messy x) (rg/host messy/any x 1))) (list (f 1) (f 2))",
        "(define (deep n) (if (= n 0) (rg/host messy '(end)) (cons n (deep (- n 1))))) (length (deep 300))",
        "(define (f kept) (list kept (rg/host collecting kept) (rg/host collecting/any kept 1))) (f (list 1 \"kept\"))",
    ]);
}

#[test]
fn failures_of_a_function_are_raised_at_its_call() {
    agree(&[
        "(list (kind (lambda () (rg/host refuse 5))) (kind (lambda () (rg/host throw 'x))) (kind (lambda () (list (rg/host throw/any \"y\" 1)))))",
        "(define (f) (rg/host throw 1)) (guard (e (#t (list 'caught e))) (+ 1 (f)))",
        "(kind (lambda () (rg/host past-the-end)))",
        "(define (again n) (if (= n 0) 'end (begin (kind (lambda () (rg/host refuse n))) (again (- n 1))))) (again 1000)",
    ]);
}

#[test]
fn a_function_can_end_with_a_call() {
    agree(&[
        "(rg/host call (lambda (x) (list 'got x)) 5)",
        "(list 1 (rg/host call/any + 1 2 3) (rg/host call/any (lambda all all)) (rg/host call car '(a b)))",
        "(define (f x) (rg/host call (lambda (y) (list x y)) x)) (list (f 1) (f 2))",
        "(call-with-values (lambda () (rg/host call/any values 1 2 3)) list)",
        "(car (kind (lambda () (rg/host call (lambda () 1) 5))))",
        "(kind (lambda () (rg/host call 7 5)))",
        "(kind (lambda () (rg/host call (lambda (x) (raise x)) 'inside)))",
        // The procedure takes the place of the frame that made the call, so this runs in constant space.
        "(define (loop n) (if (= n 0) 'done (rg/host call loop (- n 1)))) (loop 600000)",
    ]);
}

#[test]
fn a_function_can_run_code_and_load_it() {
    agree(&[
        "(list (rg/host run-new (lambda () (values 1 2))) (rg/host run-new list 'a 'b) (rg/host run-new/0 (lambda () (raise 'x))))",
        "(define co (make-coroutine (lambda (x) (co/yield (list 'first x)) 'end))) (list (rg/host resume co 1) (rg/host resume co) (co/status co))",
        "(define co (make-coroutine (lambda () (guard (e (#t (list 'caught e))) (co/yield 1))))) (list (co/resume co) (rg/host resume-error co 'late))",
        "(define co (make-coroutine void)) (list (rg/host run-in co (lambda (x) (co/yield x) 'then) 5) (rg/host resume co) (rg/host load co \"(rg/intr + 1 2)\"))",
        "(define co (make-coroutine (lambda () (co/yield 1)))) (co/resume co) (rg/host reset co) (list (co/status co) (rg/host run-in co (lambda () 'free)))",
        "(define (tries co) (list (rg/host run-in co (lambda () 1)) (rg/host resume co) (rg/host resume-error co 1) (rg/host reset co) (rg/host load co \"1\")))
         (define main (co/running)) (define co (make-coroutine (lambda () (tries main)))) (list (tries main) (co/resume co))",
        // The run that the host function started is not one that this finalizer can yield from, although it runs in a coroutine.
        "(define inner (make-coroutine (lambda () (co/yield 1)))) (co/resume inner) (co/finally inner (lambda got (co/yield 'out)))
         (define outer (make-coroutine (lambda () (map (lambda (part) (if (error-object? part) (error-object-kind part) part)) (rg/host reset inner))))) (list (co/resume outer) (co/status outer))",
        "(define (deep n) (rg/host run-new (lambda () (if (= n 0) 'bottom (deep (- n 1)))))) (list (deep 3) (deep 40))",
        "(define co (make-coroutine void)) (define seen '())
         (define (waits after) (rg/host run-in co (lambda () (dynamic-wind void co/yield after))))
         (waits (lambda () (set! seen (cons 'out seen)))) (define reset (rg/host reset co)) (waits (lambda () (raise 'x))) (define raised (rg/host reset co))
         (list seen reset raised (rg/host run-in co (lambda () 'again)))",
        "(define (f kept) (let ((ran (rg/host run-new (lambda () (rg/host collecting \"inner\"))))) (list kept ran))) (f (list 1 2))",
    ]);
}

/// Both tiers go through each exchange between a coroutine and the host.
#[test]
fn yields_give_the_same_on_both_tiers() {
    enum Then {
        Value(&'static str),
        Error(&'static str),
    }
    use Then::{Error, Value};
    let exchanges: [(&str, &[Then]); 11] = [
        ("(define got (call-with-values (lambda () (rg/host ask)) list)) (list 'kept got)", &[Value("(values 1 '(2) 3)")]),
        ("(define got (call-with-values (lambda () (rg/host give/3 'a \"b\" 3)) list)) (list 'kept got)", &[Value("(values)")]),
        ("(rg/host ask-args 1 2 3)", &[Value("5")]),
        ("(list 'kept (rg/host/apply ask-args/3 1 '(2 3)))", &[Value("5")]),
        ("(+ 1 (rg/host ask/1 1))", &[Value("(values 1 2)")]),
        ("(define (user id) (rg/host ask/1 id))
          (define users (make-coroutine (lambda (own) (co/yield (list own (user 1))) (co/yield (list own (user 2))) 'end)))
          (define middle (make-coroutine (lambda () (let ((a (co/resume users \"own\"))) (co/yield a) (co/resume users)))))
          (let* ((first (co/resume middle)) (second (co/resume middle))) (list first second (co/resume users)))", &[Value("\"Ann\""), Value("\"Bo\"")]),
        ("(guard (e (#t (list 'caught e))) (rg/host ask/1 1))", &[Error("'late")]),
        ("(define co (make-coroutine (lambda () (rg/host ask/1 1)))) (guard (e (#t (list 'outer e))) (co/resume co))", &[Error("'late")]),
        ("(rg/host ask/1 1)", &[Error("'late")]),
        ("(define co (make-coroutine void)) (define (deep) (co/resume (make-coroutine (lambda () (list 'got (rg/host ask 'inner))))))
          (list (rg/host run-in co deep) (rg/host ask 'outer) (rg/host resume co 'x))", &[Value("'answer")]),
        ("(guard (e (#t (error-object-kind e))) (rg/host too-many))", &[]),
    ];
    let (mut full, mut lite) = (Waits::with(CompilerOptions::DEFAULT), Waits::with(LITE));
    for (program, steps) in &exchanges {
        assert_eq!(lite.load(program), full.load(program), "{program}");
        for step in *steps {
            let (got, expected) = match step {
                Value(values) => (lite.resume(values), full.resume(values)),
                Error(error) => (lite.resume_error(error), full.resume_error(error)),
            };
            assert_eq!(got, expected, "{program}");
        }
    }
}

#[test]
fn a_reset_ends_every_coroutine_that_waits() {
    let mut waits = Waits::with(LITE);
    let source = "(provide note! seen) (define all '()) (define (note! x) (set! all (cons x all))) (define (seen) (reverse all))";
    waits.loader.add("log", &format!("(require scheme) {source}"));
    let source = "(require log) (define inner (make-coroutine (lambda () (rg/host ask 1))))
        (co/finally inner (lambda (how . values) (note! (list 'inner how)))) (co/resume inner)";
    assert_eq!(waits.load(source), "asked (1)");
    waits.reset();
    assert_eq!(waits.loader.shows("(require log) (seen)"), "((inner cancelled))");
    assert_eq!(waits.load("'free"), "ran free");
}

/// A coroutine that ends while it waits runs the `after`s of its own `dynamic-wind`s. The host functions that they call cannot yield.
#[test]
fn the_afters_of_a_waiting_coroutine_run_on_both_tiers() {
    let mut seen = Vec::new();
    for options in [CompilerOptions::DEFAULT, LITE] {
        let mut waits = Waits::with(options);
        let source = "(provide note! seen) (define all '()) (define (note! x) (set! all (cons x all))) (define (seen) (reverse all))";
        waits.loader.add("log", &format!("(require scheme) {source}"));
        let source = format!(
            "(require log) {KIND} (define (wound name thunk) (dynamic-wind void thunk (lambda () (note! name) (note! (rg/host messy name)))))
             (define inner (make-coroutine (lambda () (wound 'within (lambda () (rg/host ask 1))))))
             (co/finally inner (lambda (how . values) (note! (list 'inner how))))
             (wound 'outer (lambda () (dynamic-wind void (lambda () (wound 'innermost (lambda () (co/resume inner))))
               (lambda () (note! (kind (lambda () (rg/host ask 1)))) (note! (kind (lambda () (rg/host give 1))))
                 (note! (rg/host run-in (make-coroutine void) (lambda () (wound 'nested (lambda () 5)))))))))"
        );
        assert_eq!(waits.load(&source), "asked (1)");
        waits.reset();
        seen.push(waits.loader.shows("(require log) (seen)"));
        assert_eq!(waits.load("(length (rg/intr winders))"), "ran 0");
    }
    assert_eq!(seen[0], seen[1]);
    assert!(seen[0].starts_with("(within within (inner cancelled) innermost innermost (not-pending ") && seen[0].ends_with(" outer outer)"), "{}", seen[0]);
}

/// Every coroutine of a chain ends, the innermost one first, and a raise ends the ones around it.
#[test]
fn a_reset_unwinds_a_chain_alike_on_both_tiers() {
    for afters in [
        "void void void",
        "void void (lambda () (raise 'x))",
        "void (lambda () (raise 'y)) void",
        "(lambda () (raise 'z)) (lambda () (raise 'y)) (lambda () (raise 'x))",
        "void (lambda () (note! (kind (lambda () (rg/host ask 1))))) (lambda () (note! (kind co/yield)) (note! (kind (lambda () (rg/host ask 1)))))",
        "void (lambda () (note! (rg/host run-in (make-coroutine void) (lambda () (map list '(1 2)))))) (lambda () (car 5))",
    ] {
        assert_eq!(unwound(Waits::with(LITE), afters), unwound(Waits::with(CompilerOptions::DEFAULT), afters), "{afters}");
    }
}

/// The coroutine is dead after that, and what is left of its `after`s does not run.
#[test]
fn an_after_that_runs_out_of_fuel_ends_the_run() {
    for options in [CompilerOptions::DEFAULT, LITE] {
        let mut loader = Loader::over(start(HEAP, &[all]).expect("the runtime starts"));
        loader.options = options;
        loader.add_scheme();
        loader.add("shared", "(require scheme) (provide co ran) (define ran (box 0)) (define co (make-coroutine (lambda ()
            (dynamic-wind void (lambda () (dynamic-wind void co/yield (lambda () (let loop () (loop))))) (lambda () (set-box! ran 1))))))");
        loader.shows("(require shared) (co/resume co)");
        let source = "(require scheme shared) (dynamic-wind void (lambda () (guard (e (#t 'caught)) (co/close co))) void)";
        assert_eq!(loader.load_with("main", &[("main", source)], &[], 1 << 20).err(), Some(Fault::OutOfFuel));
        assert_eq!(loader.shows("(require shared) (list (co/status co) (unbox ran) (rg/intr winders))"), "(dead 0 ())");
        assert_eq!(loader.shows("(require shared) (co/reset co (lambda (x) (dynamic-wind void (lambda () (co/yield x)) void))) (list (co/resume co 5) (co/close co))"), "(5 #<void>)");
    }
}

/// Only the coroutine that the host resumed goes on. One inside it cannot be taken out of the chain.
#[test]
fn a_coroutine_inside_the_chain_is_not_free() {
    let mut seen = Vec::new();
    for options in [CompilerOptions::DEFAULT, LITE] {
        let mut waits = Waits::with(options);
        waits.loader.add("shared", "(require scheme) (provide inner) (define inner (make-coroutine (lambda (own) (list own (rg/host ask 1)))))");
        assert_eq!(waits.load("(require shared) (list 'outer (co/resume inner \"own\"))"), "asked (1)");
        let tries = format!(
            "(require shared) {KIND} (define (shape ran) (list (car ran) (error-object-kind (cadr ran))))
             (list (kind (lambda () (co/resume inner 5))) (kind (lambda () (co/resume-error inner 5))) (kind (lambda () (co/close inner)))
                   (kind (lambda () (co/reset inner void))) (shape (rg/host resume inner 5)) (shape (rg/host resume-error inner 5)) (shape (rg/host reset inner)))"
        );
        seen.push(waits.loader.shows(&tries));
        assert_eq!(waits.resume("'late"), "returned ((outer (\"own\" late)))");
    }
    assert_eq!(seen[0], seen[1]);
}

#[test]
fn a_run_that_ended_for_good_leaves_the_runtime_usable() {
    let mut loader = lite(HEAP);
    for (body, fault) in [
        ("(let loop ((i 0)) (loop (+ i 1)))", Fault::OutOfFuel),
        ("(let loop () (rg/host list1 1) (loop))", Fault::OutOfFuel),
        ("(let loop () (rg/host call void 1) (loop))", Fault::OutOfFuel),
        ("(define co (make-coroutine (lambda () (let loop () (loop))))) (guard (e (#t 'caught)) (co/resume co))", Fault::OutOfFuel),
        ("(guard (e (#t 'caught)) (rg/host work 1000000000000000))", Fault::OutOfFuel),
        ("(guard (e (#t 'caught)) (rg/host end-run 0))", Fault::OutOfMemory),
        ("(guard (e (#t 'caught)) (rg/host end-run/any 1 2))", Fault::OutOfFuel),
        ("(let loop ((all '())) (loop (cons (make-vector 100 0) all)))", Fault::OutOfMemory),
    ] {
        // Enough to fill the heap, and to finish loading.
        let fuel = if fault == Fault::OutOfMemory { FUEL } else { 1 << 20 };
        let source = format!("(require scheme) {body}");
        assert_eq!(loader.load_with("main", &[("main", &source)], &[], fuel).err(), Some(fault), "{body}");
        assert_eq!(loader.shows("(define co (make-coroutine (lambda (x) (+ x 1)))) (co/resume co 1)"), "2", "{body}");
    }
}

/// Each script has constants, a procedure that the next one replaces, and table reads with cells outside the arena.
#[test]
fn scripts_that_nothing_uses_are_freed() {
    let mut loader = lite(4 << 20);
    loader.add("handlers", "(require scheme) (provide handler handle!) (define kept #f) (define (handler) kept) (define (handle! f) (set! kept f))");
    let mut sizes = Vec::new();
    for round in 0..1500 {
        let list: Vec<String> = (0..60).map(|item| format!("\"text {round} {item}\"")).collect();
        let reads: Vec<String> = (0..20).map(|field| format!("(table-ref t 'field{field} 0)")).collect();
        let body = format!("(require handlers) (define words '({})) (handle! (lambda (t) (+ (length words) {})))", list.join(" "), reads.join(" "));
        loader.shows(&format!("{body} ((handler) {{'field3 2}})"));
        if round % 250 == 249 {
            loader.runtime.collect().expect("a collection");
            sizes.push(loader.used());
        }
    }
    assert!(sizes[5] < sizes[0] + (64 << 10), "{sizes:?}");
    assert_eq!(loader.shows("(require handlers) ((handler) {'field3 2 'field4 5})"), "67");
}

/// The lite tier keeps no code outside the arena, so there is nothing to give back. Everything goes on.
#[test]
fn a_compaction_changes_nothing() {
    let mut loader = lite(HEAP);
    loader.add("shared", "(require scheme) (provide co add) (define (add x) (rg/host list1 x)) (define co (make-coroutine (lambda (x) (list x (co/yield 1) (add 2)))))");
    assert_eq!(loader.shows("(require shared) (co/resume co 'kept)"), "1");
    for _ in 0..3 {
        loader.shows("(define (gone x) (list x x)) (gone 1)");
        assert_eq!(loader.runtime.compact().expect("room for a copy").modules, 0);
        assert_eq!(loader.shows("(require shared) (add 5)"), "(5)");
    }
    assert_eq!(loader.shows("(require shared) (co/resume co 'back)"), "(kept back (2))");
}

impl Loader {
    /// Returns how many bytes of the heap are in use.
    fn used(&mut self) -> i32 {
        let instance = self.runtime.instance();
        let used = instance.linker.borrow().get(&mut instance.store, "gc", "gc_used_bytes").expect("the export");
        let used = used.into_func().expect("a function").typed::<(), i32>(&instance.store).expect("its type");
        used.call(&mut instance.store, ()).expect("the call")
    }
}
