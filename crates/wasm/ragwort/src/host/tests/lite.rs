//! Host functions, yields and runs of the lite tier. Most programs run on both tiers, which must agree.

use crate::host::{CompilerOptions, Root, RunResult};

use super::nested::nested;
use super::yields::{Waits, unwound};
use super::*;

const LITE: CompilerOptions = CompilerOptions { tier: crate::host::Tier::Bytecode, ..CompilerOptions::DEFAULT };

const KIND: &str = "(define (kind thunk) (guard (e (#t (if (error-object? e) (list (error-object-kind e) (error-object-message e) (error-object-irritants e)) (list 'raised e)))) (thunk)))";

/// `(churn count)`: makes and drops `count` strings of 100 KB, whose text is outside the arena. Returns the number of bytes.
fn churn(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let count = host.read_integer(args.at(0)?)?;
    let text = "x".repeat(100_000);
    for _ in 0..count {
        let made = host.push_string(&text)?;
        host.base_mut().pop_to(made)?;
    }
    Ok(Reply::Value(host.push_integer(count * text.len() as i64)?))
}

/// `(work-left)`: returns the units of work that the program has left.
fn work_left(host: &mut Host<'_>, _args: Args) -> Result<Reply, Failure> {
    let left = host.base().work_left()?;
    Ok(Reply::Value(host.push_integer(left as i64)?))
}

/// `(collect kept)`: asks for a full collection, which is refused while a program runs, and makes garbage until one that moves nothing has
/// run. Returns whether `kept` is still at the same address.
fn collect(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let address = host.base_mut().slot(args.at(0)?)?.word();
    assert!(host.base_mut().call_status(Export::Collect, &[]).is_err());
    let nothing = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL)])?;
    for _ in 0..200_000 {
        let garbage = host.push_cons(nothing, nothing)?;
        host.base_mut().pop_to(garbage)?;
    }
    host.base_mut().call_status(Export::MaybeCollect, &[])?;
    let same = host.base_mut().slot(args.at(0)?)?.word() == address;
    Ok(Reply::Immediate(same.into()))
}

fn own(functions: &mut HostFunctions) {
    functions.define("collect", Arity::Exactly(1), stack(collect));
    functions.define("churn", Arity::Exactly(1), stack(churn));
    functions.define("work-left", Arity::Exactly(0), stack(work_left));
}

fn lite(heap: u32) -> Loader {
    let mut loader = Loader::over(start(heap, &[all, more, nested, own]).expect("the runtime starts"));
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

/// Each program calls functions from a loop, and needs what it had before the call.
#[test]
fn a_loop_goes_on_after_each_call() {
    agree(&[
        "(define (go n sum) (if (= n 0) sum (go (- n 1) (+ sum (car (rg/host list1 n)))))) (go 3000 0)",
        "(define (go n kept) (if (= n 0) (length kept) (begin (rg/host list1 n) (go (- n 1) (cons (rg/host list3 n kept 1) '()))))) (go 1000 '())",
        // The function makes the segment grow while the frames of `go` wait, and the next calls run on the new one.
        "(define (go n) (if (= n 0) (list (rg/host messy 'deep)) (let ((x (rg/host messy n))) (append (go (- n 1)) (rg/host list1 x))))) (go 100)",
        "(define (go n) (if (= n 0) '() (cons (rg/host collecting n) (go (- n 1))))) (go 20)",
        // The function runs code that needs a larger segment, and code that calls the function again.
        "(define (deep n) (if (= n 0) 0 (+ 1 (deep (- n 1))))) (define (go n) (if (= n 0) '() (cons (list n (rg/host run-new deep 5000)) (go (- n 1))))) (go 10)",
        "(define (again n) (if (= n 0) 'end (list n (rg/host run-new again (- n 1)) n))) (again 6)",
        // The value of the call is one of several, all that there is, or not used.
        "(define (f x) (rg/host list1 x)) (call-with-values (lambda () (f 1)) list)",
        "(list (kind (lambda () (rg/host refuse 1))) (rg/host list1 2) (kind (lambda () (rg/host throw 3))) (rg/host list1 4))",
    ]);
}

/// The function has more registers than an operation can name, so a call and its result are in a window that has moved.
#[test]
fn a_function_with_many_variables_calls_the_host() {
    let (mut bindings, mut names, mut numbers) = (String::new(), String::new(), String::new());
    for index in 0..300 {
        bindings.push_str(&format!("(v{index} (step {index})) "));
        names.push_str(&format!("v{index} "));
        numbers.push_str(&format!("(step {index}) "));
    }
    let start = "(define step #f) (set! step (lambda (n) (+ n 1)))";
    for body in [
        "(list (rg/host list1 v299) (rg/host list1 v0) (kind (lambda () (rg/host throw v298))))",
        "(let loop ((n 0) (kept '())) (if (< n 5) (loop (+ n 1) (rg/host list3 n kept v299)) kept))",
        "(list (rg/host run-new step v299) (rg/host collecting v299) (rg/host list1 v299))",
    ] {
        agree(&[&format!("{start} (define (f) (let ({bindings}) (let ((result {body})) (list result (+ {names}))))) (f)")]);
    }
    // More arguments than an operation can count.
    agree(&[&format!("{start} (define (f) (let ((all (rg/host car {numbers}))) (list all (step 1)))) (f)"), &format!("{start} (define (f) (rg/host car {numbers})) (f)")]);
}

/// Returns how many bytes of memory the runtime has.
fn memory(loader: &mut Loader) -> usize {
    let instance = loader.runtime.instance();
    let memory = instance.linker.borrow().get(&mut instance.store, "gc", "memory").expect("the export");
    memory.into_memory().expect("a memory").data_size(&instance.store)
}

/// 400 MB of text dies during one call each. A collection has to run then, and to free the text at once.
#[test]
fn what_dies_during_a_call_is_freed_during_it() {
    let mut loader = lite(HEAP);
    assert_eq!(loader.shows("(rg/host churn 100)"), "10000000");
    let before = memory(&mut loader);
    assert_eq!(loader.shows("(rg/host churn 4000)"), "400000000");
    let churn = "(let loop ((i 0)) (if (< i 4000) (begin (string-append big \"y\") (loop (+ i 1))) 'done))";
    assert_eq!(loader.shows(&format!("(define big (make-string 100000 #\\x)) (rg/host run-new (lambda () {churn}))")), "(\"returned\" done)");
    let grown = memory(&mut loader) - before;
    assert!(grown < 64 << 20, "{grown}");
}

/// The function neither runs code nor makes the segment grow. The loop goes on with its frame, its procedure and its variables.
#[test]
fn a_collection_during_a_call_moves_nothing() {
    let mut loader = lite(4 << 20);
    let program = "(define (make tag) (let ((kept (list tag \"text\")))
          (lambda (n) (let loop ((n n) (all '())) (if (= n 0) (list kept all) (loop (- n 1) (cons (rg/host collect kept) all)))))))
        ((make 'a) 6)";
    assert_eq!(loader.shows(program), "((a \"text\") (#t #t #t #t #t #t))");
}

#[test]
fn a_function_sees_the_work_that_the_program_did() {
    let mut loader = lite(HEAP);
    let program = "(define (rounds n) (if (= n 0) 0 (rounds (- n 1))))
        (define before (rg/host work-left)) (rounds 100) (define after (rg/host work-left)) (- before after)";
    let spent: i64 = loader.shows(program).parse().expect("a number");
    // One call or loop round costs 1,024 units.
    assert!((100 << 10..110 << 10).contains(&spent), "{spent}");
}

/// Each operation reads or makes 100,000 characters or items, and pays at least a unit of work for each.
#[test]
fn an_intrinsic_pays_for_the_text_and_the_items_that_it_reads() {
    let mut lite = lite(HEAP);
    for operation in ["(string=? long same)", "(table-ref {'a 1} long #f)", "(vector->list many)", "(list->vector items)", "(append items items)", "(string-append long same)", "(string<? long same)"] {
        let program = format!(
            "(define long (make-string 100000 #\\x)) (define same (string-append (make-string 99999 #\\x) \"x\"))
             (define many (make-vector 100000 1)) (define items (vector->list many)) (define before (rg/host work-left)) (define result {operation}) (- before (rg/host work-left))"
        );
        let spent: i64 = lite.shows(&program).parse().expect("a number");
        assert!((95_000..1_000_000).contains(&spent), "{operation}: {spent}");
    }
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
    // The memory grows to a level that the first readings need not have reached. One script takes about 4 KB, so a leak adds megabytes.
    let level = sizes[..3].iter().max().expect("three readings");
    assert!(sizes[5] < level + (64 << 10), "{sizes:?}");
    assert_eq!(loader.shows("(require handlers) ((handler) {'field3 2 'field4 5})"), "67");
}

/// The lite tier keeps no code outside the arena, so there is nothing to give back. Everything goes on.
/// The collections free the shape that the site remembers, and leave the heap as it was. So the next shape gets the same address, but it has
/// the key elsewhere.
#[test]
fn a_site_forgets_its_shape_when_the_collector_frees_it() {
    let mut loader = lite(HEAP);
    let tables = [
        ("second", "(table-set! t (fresh!) 'wrong) (table-set! t 'value 'right) (read t) (read t)"),
        ("first", "(table-set! t 'value 'right) (table-set! t (fresh!) 'wrong) (read t)"),
        ("absent", "(table-set! t (fresh!) 'wrong) (table-set! t (fresh!) 'wrong) (if (eq? (read t) 'none) 'right (read t))"),
    ];
    let clauses: String = tables.iter().map(|(name, body)| format!("((eq? which '{name}) {body}) ")).collect();
    let run = loader.last(&format!(
        "(require scheme)
         (define number 1000)
         (define (fresh!) (set! number (+ number 1)) (string->symbol (number->string number)))
         (define (read t) (table-ref t 'value 'none))
         (lambda (which) (let ((t (make-table))) (cond {clauses})))"
    ));
    let names: Vec<Root> = tables.iter().map(|(name, _)| loader.last(&format!("'{name}"))).collect();
    let co = loader.runtime.host().expect("memory").main_coroutine().expect("the coroutine");
    for (before, after) in [(0, 1), (1, 0), (2, 0), (2, 1), (0, 2), (1, 2)] {
        for _ in 0..10 {
            for which in [before, after] {
                loader.runtime.collect().expect("a collection");
                let mut host = loader.runtime.host().expect("memory");
                host.set_fuel(FUEL).expect("a running runtime");
                let RunResult::Returned(values) = host.call(&co, &run, &[&names[which]]).expect("the call runs") else { panic!("it returns") };
                assert_eq!(host.print(values.first(), PrintMode::Display).as_deref(), Ok("right"), "{} after {}", tables[which].0, tables[before].0);
                host.base_mut().pop_to(values.first()).expect("the value");
            }
        }
    }
}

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
    pub fn used(&mut self) -> i32 {
        let instance = self.runtime.instance();
        let used = instance.linker.borrow().get(&mut instance.store, "gc", "gch_used_bytes").expect("the export");
        let used = used.into_func().expect("a function").typed::<(), i32>(&instance.store).expect("its type");
        used.call(&mut instance.store, ()).expect("the call")
    }
}
