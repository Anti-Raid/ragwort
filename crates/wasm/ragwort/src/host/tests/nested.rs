//! Host functions that load and run code on other coroutines.

use ragwort_wasm_engine::layout::VALUE_VOID;

use crate::host::support::Outcome;
use crate::host::{MAX_NESTED_RUNS, Root};

use super::*;

/// Returns a list of how a run ended and its values. A fault that does not end the outer run gives a list of its message.
fn told(host: &mut Host<'_>, ran: Result<Ended, Fault>) -> Result<Reply, Failure> {
    let (how, values) = match ran {
        Ok(Ended::Returned(values)) => ("returned", host.push_root(&values)?),
        Ok(Ended::Yielded(values)) => ("yielded", host.push_root(&values)?),
        Ok(Ended::HostYielded(values)) => ("host-yielded", host.push_root(&values)?),
        Ok(Ended::Raised(raised)) => {
            let raised = host.push_root(&raised.value)?;
            let end = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL)])?;
            ("raised", host.push_cons(raised, end)?)
        }
        Err(fault) if fault.ends_run() => return Err(fault.into()),
        Err(fault) => {
            let message = host.push_string(&fault.to_string())?;
            let end = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL)])?;
            return Ok(Reply::Value(host.push_cons(message, end)?));
        }
    };
    let how = host.push_string(how)?;
    Ok(Reply::Value(host.push_cons(how, values)?))
}

/// Returns the arguments from `first` on.
fn rest(args: Args, first: u32) -> Result<Vec<Slot>, Fault> {
    let mut slots = Vec::new();
    for index in first..args.len() {
        slots.push(args.at(index)?);
    }
    Ok(slots)
}

/// `(run-new f arg ...)`: calls `f` on a new coroutine.
fn run_new(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let co = host.new_coroutine()?;
    let ran = Ended::call(host, &co, args.at(0)?, &rest(args, 1)?);
    told(host, ran)
}

/// `(run-in co f arg ...)`: calls `f` on the coroutine `co`.
fn run_in(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let co = host.root_slot(args.at(0)?)?;
    let ran = Ended::call(host, &co, args.at(1)?, &rest(args, 2)?);
    told(host, ran)
}

/// `(run-often co f count)`: calls `f` on the coroutine `co` `count` times.
fn run_often(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let co = host.root_slot(args.at(0)?)?;
    let count = host.read_integer(args.at(2)?)?;
    for _ in 0..count {
        let procedure = host.base_mut().push_slot(args.at(1)?)?;
        host.run_in_coroutine(&co, 0)?;
        host.base_mut().pop_to(procedure)?;
    }
    Ok(Reply::Value(args.at(2)?))
}

/// `(resume co value ...)`
fn resume(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let co = host.root_slot(args.at(0)?)?;
    let mut values = Vec::new();
    for slot in rest(args, 1)? {
        values.push(host.root_slot(slot)?);
    }
    let values: Vec<&Root> = values.iter().collect();
    let ran = Ended::resume(host, &co, &values);
    told(host, ran)
}

/// `(resume-error co error)`
fn resume_error(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let co = host.root_slot(args.at(0)?)?;
    let error = host.root_slot(args.at(1)?)?;
    let ran = Ended::raise(host, &co, &error);
    told(host, ran)
}

/// `(reset co)`
fn reset(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let co = host.root_slot(args.at(0)?)?;
    match host.reset(&co) {
        Ok(None) => Ok(Reply::Value(host.push_void()?)),
        Ok(Some(raised)) => told(host, Ok(Ended::Raised(raised))),
        Err(fault) => told(host, Err(fault)),
    }
}

/// `(load co text)`: loads a module that has no library, runs it on `co`, and returns its last value.
fn load(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let co = host.root_slot(args.at(0)?)?;
    let text = host.read_string(args.at(1)?)?;
    let libraries = host.push_table()?;
    match Outcome::of(host, "inner", &[("inner", &text)], libraries, &[], &co) {
        Ok(Outcome::Ran { last, .. }) => Ok(Reply::Value(host.push_root(&last)?)),
        Ok(Outcome::Yielded(values)) => told(host, Ok(Ended::Yielded(values))),
        Ok(Outcome::HostYielded(values)) => told(host, Ok(Ended::HostYielded(values))),
        Ok(Outcome::Raised(raised)) => told(host, Ok(Ended::Raised(raised))),
        Ok(Outcome::Failed(error)) => {
            let error = host.push_root(&error)?;
            let problem = host.load_problem(error)?.message;
            Ok(Reply::Value(host.push_string(&problem)?))
        }
        Err(fault) => told(host, Err(fault)),
    }
}

/// `(refuel fuel)`: sets the fuel that is left.
fn refuel(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let fuel = host.read_integer(args.at(0)?)?;
    host.set_fuel(fuel as u64)?;
    Ok(Reply::Value(host.push_void()?))
}

/// `(swallow f)`: runs `f` and hides every failure.
fn swallow(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let co = host.new_coroutine()?;
    let _ran = Ended::call(host, &co, args.at(0)?, &[]);
    Ok(Reply::Value(host.base_mut().push_args(&[Word::from_bits(VALUE_VOID)])?))
}

pub fn nested(functions: &mut HostFunctions) {
    functions.define("run-new", Arity::AtLeast(1), stack(run_new));
    // The same through a typed import.
    functions.define("run-new/0", Arity::Exactly(1), stack(run_new));
    functions.define("run-in", Arity::AtLeast(2), stack(run_in));
    functions.define("run-often", Arity::Exactly(3), stack(run_often));
    functions.define("resume", Arity::AtLeast(1), stack(resume));
    functions.define("resume-error", Arity::Exactly(2), stack(resume_error));
    functions.define("reset", Arity::Exactly(1), stack(reset));
    functions.define("load", Arity::Exactly(2), stack(load));
    functions.define("refuel", Arity::Exactly(1), stack(refuel));
    functions.define("swallow", Arity::Exactly(1), stack(swallow));
}

fn loader() -> Loader {
    let mut loader = Loader::over(start(HEAP, &[nested, more]).expect("the runtime starts"));
    loader.add_scheme();
    loader
}

/// Code that a host function runs starts without marks, also without the inherited ones of the script that called the function.
#[test]
fn code_that_a_function_runs_starts_without_marks() {
    let mut loader = loader();
    let source = "(define key (make-inherited-mark-key 'key))
        (define (seen) (mark-value key 'none))
        (define (inner) (with-continuation-mark key 2 (co/resume (make-coroutine seen))))
        (with-continuation-mark key 1
          (car (list (list (seen) (rg/host run-new seen) (rg/host run-in (make-coroutine void) seen) (rg/host run-new inner) (seen)))))";
    assert_eq!(loader.shows(source), "(1 (\"returned\" none) (\"returned\" none) (\"returned\" 2) 1)");
}

#[test]
fn a_function_gets_how_a_run_ended() {
    let mut loader = loader();
    assert_eq!(loader.shows("(rg/host run-new + 1 2)"), "(\"returned\" 3)");
    assert_eq!(loader.shows("(rg/host run-new/0 (lambda () 'x))"), "(\"returned\" x)");
    assert_eq!(loader.shows("(rg/host run-new values)"), "(\"returned\")");
    assert_eq!(loader.shows("(rg/host run-new values 1 2 3)"), "(\"returned\" 1 2 3)");
    assert_eq!(loader.shows("(rg/host run-new raise 'boom)"), "(\"raised\" boom)");
    assert_eq!(loader.shows("(rg/host run-new co/yield 1 2)"), "(\"yielded\" 1 2)");
    assert_eq!(loader.shows("(car (rg/host run-new (lambda (a) a)))"), "\"raised\"");
    assert_eq!(loader.shows("(rg/host run-new 5)"), "(\"wrong type\")");
    // A guard of the caller does not see what the other coroutine raises.
    let source = "(guard (e (#t 'caught)) (rg/host run-new (lambda () (guard (e ((number? e) 'number)) (raise 'x)))))";
    assert_eq!(loader.shows(source), "(\"raised\" x)");
}

#[test]
fn a_coroutine_that_yielded_goes_on_in_a_later_call() {
    let mut loader = loader();
    let source = "(define co (make-coroutine void))
        (define (f a) (let* ((b (co/yield (list a))) (c (co/yield b)) (d (co/yield c))) (list a b c d)))
        (define first (rg/host run-in co f 1))
        (define second (rg/host resume co 2))
        ; The script and the host can take turns.
        (define third (co/resume co 3))
        (list first second third (rg/host resume co 4))";
    assert_eq!(loader.shows(source), "((\"yielded\" (1)) (\"yielded\" 2) 3 (\"returned\" (1 2 3 4)))");
    let source = "(define co (make-coroutine void))
        (define (f) (guard (e (#t (list 'caught e))) (co/yield 1)))
        (define first (rg/host run-in co f))
        (list first (rg/host resume-error co 'late))";
    assert_eq!(loader.shows(source), "((\"yielded\" 1) (\"returned\" (caught late)))");
    // A reset runs the exits of what the coroutine was doing.
    let source = "(define co (make-coroutine void)) (define seen '())
        (rg/host run-in co (lambda () (dynamic-wind void co/yield (lambda () (set! seen (cons 'out seen))))))
        (rg/host reset co)
        (list seen (rg/host run-in co (lambda () 'again)))";
    assert_eq!(loader.shows(source), "((out) (\"returned\" again))");
}

/// The coroutine that calls the function can yield itself before and after that.
#[test]
fn the_calling_coroutine_goes_on() {
    let mut loader = loader();
    let source = "(define outer (make-coroutine (lambda (kept)
            (co/yield 'start)
            (let ((inner (rg/host run-new (lambda () (co/yield 'inner)))))
              (let ((sent (co/yield (list kept inner))))
                (list kept sent (rg/host run-new list sent) (rg/host run-new raise 'x)))))))
        (define a (co/resume outer \"kept\")) (define b (co/resume outer)) (define c (co/resume outer 5))
        (list a b c)";
    assert_eq!(loader.shows(source), "(start (\"kept\" (\"yielded\" inner)) (\"kept\" 5 (\"returned\" (5)) (\"raised\" x)))");
}

#[test]
fn a_running_coroutine_is_refused() {
    let mut loader = loader();
    let calls = "(define (tries co) (list (rg/host run-in co (lambda () 1) 2) (rg/host resume co 1 2) (rg/host resume-error co 1) (rg/host reset co)
            (rg/host load co \"1\")))
        (define refused '((\"the coroutine is running\") (\"the coroutine is running\") (\"the coroutine is running\")
                          (\"the coroutine is running\") (\"the coroutine is running\")))";
    // The main one, from itself and from another one.
    assert_eq!(loader.shows(&format!("{calls} (equal? (tries (co/running)) refused)")), "#t");
    let source = "(define main (co/running)) (define co (make-coroutine (lambda () (tries main)))) (equal? (co/resume co) refused)";
    assert_eq!(loader.shows(&format!("{calls} {source}")), "#t");
    // Another one, from itself and from one that it waits for. It goes on after that.
    let source = "(define co #f)
        (set! co (make-coroutine (lambda (kept)
          (let* ((own (tries co)) (inner (rg/host run-new (lambda () (list (tries co) (guard (e (#t (error-object-kind e))) (co/resume co)))))))
            (list kept (equal? own refused) (equal? (caadr inner) refused) (cadr (cadr inner)) (co/yield 'alive))))))
        (define alive (co/resume co 'kept))
        (list alive (co/resume co 'end))";
    assert_eq!(loader.shows(&format!("{calls} {source}")), "(alive (kept #t #t not-pending end))");
    // One that is closing runs too.
    let source = "(define seen #f) (define co #f)
        (set! co (make-coroutine (lambda () (dynamic-wind void co/yield (lambda () (set! seen (tries co)))))))
        (co/resume co) (co/close co) (equal? seen refused)";
    assert_eq!(loader.shows(&format!("{calls} {source}")), "#t");
}

/// Each run gives the coroutine new stack memory. Nothing else in the loop allocates, so the runs themselves must bring the collections.
#[test]
fn a_function_can_use_one_coroutine_for_any_number_of_runs() {
    let mut loader = Loader::over(start(2 << 20, &[nested, more]).expect("the runtime starts"));
    assert_eq!(loader.number("(rg/host run-often (rg/intr make-coroutine (lambda () 1)) (lambda () 2) 20000)"), 20_000);
}

#[test]
fn runs_nest_up_to_a_limit() {
    let mut loader = loader();
    let deep = "(define (deep name n) (let ((ran (rg/host run-new (lambda () (if (= n 0) 'bottom (deep name (- n 1)))))))
            (if (string=? (car ran) \"returned\") (cadr ran) (car ran))))";
    let most = MAX_NESTED_RUNS - 1;
    assert_eq!(loader.shows(&format!("{deep} (deep 'a {most})")), "bottom");
    let refused = "\"too many host functions run code inside each other\"";
    assert_eq!(loader.shows(&format!("{deep} (deep 'a {})", most + 1)), refused);
    assert_eq!(loader.shows(&format!("{deep} (list (deep 'a 1000) (deep 'a {most}))")), format!("({refused} bottom)"));
}

/// The deepest run loads a module with a macro, which takes the most of the thread's stack.
#[test]
fn the_deepest_run_can_load() {
    let mut loader = loader();
    let inner = "(define-syntax made (lambda (stx) (rg/intr datum->syntax stx (rg/intr cons 'quote (rg/intr cons '(1 2) '()))))) (made)";
    let nested = "(".repeat(2_000) + &")".repeat(2_000);
    let source = format!(
        "(define (deep n) (if (= n 0) (list (rg/host load (make-coroutine void) {inner:?}) (string? (rg/host load (make-coroutine void) {nested:?})))
             (cadr (rg/host run-new (lambda () (deep (- n 1)))))))
         (deep {})",
        MAX_NESTED_RUNS - 1
    );
    assert_eq!(loader.shows(&source), "((1 2) #t)");
}

#[test]
fn a_function_that_can_run_no_code_can_load_none() {
    let mut loader = loader();
    let source = format!(
        "(define (deep n) (cadr (rg/host run-new (lambda () (if (= n 0) (list (rg/host load (make-coroutine void) \"(nowhere)\")) (deep (- n 1)))))))
         (deep {})",
        MAX_NESTED_RUNS - 1
    );
    assert_eq!(loader.shows(&source), "((\"too many host functions run code inside each other\"))");
}

#[test]
fn a_function_loads_a_module() {
    let mut loader = loader();
    let shown = loader.shows("(rg/host load (make-coroutine void) \"(define (f x) (rg/intr + x 1)) (f 41)\")");
    assert_eq!(shown, "42");
    assert_eq!(loader.shows("(rg/host load (make-coroutine void) \"(f 41)\")"), "\"undefined identifier\"");
    let source = "(define co (make-coroutine void)) (define first (rg/host load co \"(rg/intr co/yield 7) 8\")) (list first (rg/host load co \"1\")
        (rg/host resume co))";
    assert_eq!(loader.shows(source), "((\"yielded\" 7) (\"the coroutine is suspended: resume or reset it\") (\"returned\" 8))");
    // Also from a macro, while the outer module is still loading.
    let source = "(define-syntax made (lambda (stx) (datum->syntax stx (list 'quote
            (list (rg/host load (make-coroutine void) \"(rg/intr + 1 2)\") (rg/host run-new (lambda () (list 'a \"b\"))))))))
        (list (made) (made))";
    assert_eq!(loader.shows(source), "((3 (\"returned\" (a \"b\"))) (3 (\"returned\" (a \"b\"))))");
}

/// Marks, winders and continuations of the caller are its own, as with `co/resume`.
#[test]
fn the_control_state_of_the_caller_is_kept() {
    let mut loader = loader();
    let source = "(define seen '()) (define (note x) (set! seen (cons x seen)))
        (define (f kept)
          (call-with-mark 'key 'outer (lambda ()
            (dynamic-wind (lambda () (note 'in))
              (lambda ()
                (let ((inner (rg/host run-new (lambda () (call-with-mark 'key 'inner (lambda ()
                        (dynamic-wind (lambda () (note 'inner-in)) (lambda () (mark-value 'key 'none)) (lambda () (note 'inner-out)))))))))
                  (note 'between)
                  (list kept inner (mark-value 'key 'none) (call/cc (lambda (k) (+ 1 (k 'escaped)))))))
              (lambda () (note 'out))))))
        (define shown (f \"kept\"))
        (list shown (reverse seen))";
    let shown = "((\"kept\" (\"returned\" inner) outer escaped) (in inner-in inner-out between out))";
    assert_eq!(loader.shows(source), shown);
    for capture in ["call/ec", "call/cc"] {
        let shape = "(define (shape x) (if (error-object? x) (error-object-kind x) x))";
        let by_script = format!(
            "{shape} (guard (e (#t (shape e))) ({capture} (lambda (k) (call-with-values (lambda () (co/try-resume (make-coroutine (lambda () (k 5))))) (lambda (ok x) (list ok (shape x)))))))"
        );
        let by_host = format!(
            "{shape} (guard (e (#t (shape e))) ({capture} (lambda (k) (let ((ran (rg/host run-new (lambda () (k 5))))) (list (string=? (car ran) \"returned\") (shape (cadr ran)))))))"
        );
        let shown = loader.shows(&by_script);
        assert_eq!(loader.shows(&by_host), shown, "{capture}");
    }
}

/// Each side makes several times what the heap holds, while the other one keeps values.
#[test]
fn both_runs_collect() {
    let mut loader = loader();
    let source = "(define (churn n) (if (= n 0) 'done (begin (make-vector 1000 n) (churn (- n 1)))))
        (define (f n) (let* ((kept (list n (number->string n)))
                             (ran (rg/host run-new (lambda (x) (let ((own (list x \"own\"))) (churn 3000) (co/yield own) own)) n)))
            (churn 3000)
            (list kept ran)))
        (list (f 1) (f 2))";
    assert_eq!(loader.shows(source), "(((1 \"1\") (\"yielded\" (1 \"own\"))) ((2 \"2\") (\"yielded\" (2 \"own\"))))");
}

#[test]
fn a_run_goes_on_after_the_pauses_of_a_run_inside_it() {
    let mut loader = loader();
    let count = "(define (count n) (if (= n 0) 'done (count (- n 1))))";
    // Each run takes more than one slice of work, before and after the other one.
    let source = format!(
        "{count} (define (both n) (let* ((kept (list n)) (before (count 100000)) (ran (rg/host run-new count 100000)) (after (count 100000)))
            (list kept before ran after)))
        (rg/host run-new both 7)"
    );
    assert_eq!(loader.shows(&source), "(\"returned\" ((7) done (\"returned\" done) done))");
}

/// All runs spend the same fuel, so what a host function sets counts for the runs around it too.
#[test]
fn a_run_goes_on_with_the_fuel_that_a_function_sets() {
    let mut loader = loader();
    let count = "(define (count n) (if (= n 0) 'done (count (- n 1))))";
    let again = "(define (again n) (if (= n 0) 'done (begin (rg/host refuel 150000) (count 100000) (again (- n 1)))))";
    // Ten rounds take ten times the fuel that is ever there at once.
    assert_eq!(loader.shows(&format!("{count} {again} (list (again 10) (rg/host run-new again 10))")), "(done (\"returned\" done))");
    let source = format!("(require scheme) {count} (rg/host run-new (lambda () (rg/host refuel 50000))) (count 100000)");
    assert_eq!(loader.load_with("main", &[("main", &source)], &[], 1 << 28).err(), Some(Fault::OutOfFuel));
}

/// The outer run ends too, whatever guards there are.
#[test]
fn runs_share_the_limits() {
    let mut loader = loader();
    let endless = "(let loop () (loop))";
    let growing = "(let loop ((all '())) (loop (cons (make-vector 100 1) all)))";
    for (body, fault) in [(endless, Fault::OutOfFuel), (growing, Fault::OutOfMemory)] {
        let source = format!("(require scheme) (guard (e (#t 'caught)) (rg/host run-new (lambda () (guard (e (#t 'inner)) {body}))))");
        assert_eq!(loader.load_with("main", &[("main", &source)], &[], 1 << 28).err(), Some(fault), "{body}");
        assert_eq!(loader.shows("(rg/host run-new list 1)"), "(\"returned\" (1))");
    }
    // A function that hides it gains nothing.
    let source = format!("(require scheme) (let again () (rg/host swallow (lambda () {endless})) (again))");
    assert_eq!(loader.load_with("main", &[("main", &source)], &[], 1 << 28).err(), Some(Fault::OutOfFuel));
    let little = loader.work_after("(define (count n) (if (= n 0) 'done (count (- n 1)))) (rg/host run-new count 1)");
    let much = loader.work_after("(define (count n) (if (= n 0) 'done (count (- n 1)))) (rg/host run-new count 1000001)");
    assert!(little - much >= 1_000_000, "{little} {much}");
}

/// The run inside stops with thousands of calls under way. The outer one gets its stack back as it was, and the memory.
#[test]
fn a_run_goes_on_after_one_inside_it_ran_out_of_memory() {
    let mut loader = loader();
    let source = "(define (count n) (if (= n 0) 'done (count (- n 1))))
        (define (deep n) (cons (make-vector 100 n) (deep (+ n 1))))
        (define (outer n) (let ((kept (list n))) (rg/host swallow (lambda () (deep 0))) (list kept (count 100000))))
        (list (outer 1) (outer 2))";
    assert_eq!(loader.shows(source), "(((1) done) ((2) done))");
}

/// Runs of other coroutines leave nothing on the stack of the caller.
#[test]
fn many_runs_do_not_grow_the_stack() {
    let mut loader = loader();
    let source = "(define co (make-coroutine void))
        (define (go n) (if (= n 0) (rg/host depth 0) (begin (rg/host run-in co list n) (rg/host run-new co/yield n) (go (- n 1)))))
        (define short (go 10)) (define long (go 1000)) (- long short)";
    assert_eq!(loader.shows(source), "0");
}

#[test]
fn a_panic_in_a_nested_run_reaches_the_host() {
    let mut loader = loader();
    let source = "(require scheme) (rg/host swallow (lambda () (rg/host panics)))";
    let ran = catch_unwind(AssertUnwindSafe(|| loader.load("main", source)));
    let panic = ran.expect_err("the panic goes on");
    assert_eq!(panic.downcast_ref::<&str>(), Some(&"a bug of the host"));
    assert!(loader.runtime.host().is_err());
}

/// Compile-time code of a load runs on the stack of the script that called the function, but it is no part of that script.
#[test]
fn compile_time_code_sees_no_marks_and_winders_of_the_script_outside() {
    let mut loader = loader();
    let source = "(define co (make-coroutine void))
        (define inner \"(define-syntax seen
          (let ((marked (rg/intr mark-value 'key 'none)) (wound (rg/intr null? (rg/intr winders))))
            (lambda (stx) (if (rg/intr eq? marked 'none) (if wound (syntax 'nothing) (syntax 'winders)) (syntax 'marks)))))
          (seen)\")
        (call-with-mark 'key 'outer (lambda ()
          (let ((loaded (dynamic-wind void (lambda () (rg/host load co inner)) void)))
            (list loaded (mark-value 'key 'none)))))";
    assert_eq!(loader.shows(source), "(nothing outer)");
}

/// Compile-time code and finalizers run on the stack of the coroutine that called the function, so a yield there would leave the
/// function behind.
#[test]
fn code_that_runs_below_a_function_cannot_yield() {
    let mut loader = loader();
    let kind = "(define (kind ran) (list (car ran) (error-object-kind (cadr ran))))";
    let source = "(define inner (make-coroutine co/yield)) (co/resume inner)
        (co/finally inner (lambda how (co/yield 'finalizer)))
        (define outer (make-coroutine (lambda () (list 'kept (kind (rg/host reset inner))))))
        (co/resume outer)";
    assert_eq!(loader.shows(&format!("{kind} {source}")), "(kept (\"raised\" no-coroutine))");
    let inner = "(define-syntax made (begin (rg/intr co/yield 'compiling) (lambda (stx) stx)))";
    let source = format!("(define outer (make-coroutine (lambda () (list 'kept (rg/host load (make-coroutine void) {inner:?}))))) (co/resume outer)");
    assert_eq!(loader.shows(&source), "(kept \"macro transformer failed\")");
}
