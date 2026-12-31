//! Scripts that nothing can run any more: the runtime frees them, and the host reuses their function numbers.

use ragwort_wasm_engine::{Access, Engine};
use ragwort_wasm_wasmtime::{EngineOptions, Pooling, Wasmtime};

use super::support::{self, Ended, FUEL, Loader, Outcome};
use crate::host::linked::FreeSlots;
use crate::host::{Arity, CompilerOptions, DeadCode, Fault, HostFunctions, Immediate, PrintMode, Reply, Runtime};

#[path = "hot.rs"]
mod hot;

const HEAP: u32 = 48 << 20;
/// The heap of the tests that fill it.
const SMALL_HEAP: u32 = 6 << 20;

/// A module that keeps the handler that a script gave it last.
const HANDLERS: &str = "(require scheme)
(provide handle! handler churn)
(define current #f)
(define (churn n) (if (> n 0) (begin (list n n n) (churn (- n 1))) (void)))
(define (handle! f) (set! current f))
(define (handler) current)";

/// A runtime with the module `handlers`, whose scripts come and go.
struct Scripts {
    loader: Loader,
    /// How many modules were linked before the first script.
    before: usize,
}

impl Scripts {
    fn new(heap: u32) -> Self {
        Self::over(Loader::scheme(heap))
    }

    /// Adds `handlers` to `loader`, which has the Scheme libraries.
    fn over(mut loader: Loader) -> Self {
        loader.add("handlers", HANDLERS);
        let mut scripts = Self { loader, before: 0 };
        scripts.before = scripts.left();
        scripts
    }

    /// Loads `body` as a script, runs it and returns its last value as text.
    fn run(&mut self, body: &str) -> String {
        let last = self.loader.last(&format!("(require scheme handlers)\n{body}"));
        self.loader.print(&last, PrintMode::Write)
    }

    /// Collects, and returns how many scripts are linked, without those that nothing can run any more.
    fn left(&mut self) -> usize {
        self.loader.runtime.collect().expect("a collection");
        // The host looks for dead modules when it links the next one, which it counts.
        self.run("0");
        self.loader.runtime.modules() - 1 - self.before
    }

    /// Returns the report of the error that `body` raises.
    fn report(&mut self, body: &str) -> String {
        match self.loader.load("main", &format!("(require scheme handlers)\n{body}")) {
            Outcome::Raised(raised) => self.loader.report(&raised),
            other => panic!("{other:?}"),
        }
    }

    fn dead_code(&mut self) -> DeadCode {
        self.loader.runtime.host().expect("memory").dead_code().expect("the root slots")
    }

    /// Collects, and returns how many bytes of the heap are in use and how many slots the function table has.
    fn size(&mut self) -> (i32, u64) {
        self.left();
        self.loader.runtime.collect().expect("a collection");
        let instance = self.loader.runtime.instance();
        let used = instance.linker.borrow().get(&mut instance.store, "gc", "gch_used_bytes").expect("the export");
        let used = used.into_func().expect("a function").typed::<(), i32>(&instance.store).expect("its type");
        (used.call(&mut instance.store, ()).expect("the call"), instance.table.size(&instance.store))
    }
}

#[test]
fn a_script_is_freed_once_nothing_can_run_it() {
    let mut scripts = Scripts::new(HEAP);
    assert_eq!(scripts.left(), 0);
    scripts.run("(handle! (lambda (x) (list 'first x)))");
    assert_eq!(scripts.left(), 1);
    assert_eq!(scripts.run("((handler) 1)"), "(first 1)");
    scripts.run("(handle! (lambda (x) (list 'second x)))");
    assert_eq!(scripts.left(), 1);
    assert_eq!(scripts.run("((handler) 2)"), "(second 2)");
    scripts.run("(handle! #f)");
    assert_eq!(scripts.left(), 0);
}

#[test]
fn every_kind_of_procedure_keeps_its_script() {
    let mut scripts = Scripts::new(HEAP);
    for (body, call, result) in [
        ("(handle! (case-lambda ((a) (list 'one a)) ((a b) (list 'two b a))))", "((handler) 1 2)", "(two 2 1)"),
        // The clauses of the second form count from its own first function.
        ("(define (f x) x) (define (g) 5) (handle! (case-lambda ((a) (f a)) ((a . rest) (list (g) rest))))", "((handler) 1 2)", "(5 (2))"),
        ("(define (make n) (lambda () (set! n (+ n 1)) n)) (handle! (make 5))", "(begin ((handler)) ((handler)))", "7"),
        ("(define (even n) (if (= n 0) 'even (odd (- n 1)))) (define (odd n) (if (= n 0) 'odd (even (- n 1)))) (handle! even)", "((handler) 7)", "odd"),
        ("(define names '(\"a constant of the script\")) (handle! (lambda () (car names)))", "((handler))", "\"a constant of the script\""),
        ("(define seen (make-table)) (handle! (lambda (k) (table-set! seen 'k k) (table-ref seen 'k)))", "((handler) 3)", "3"),
    ] {
        scripts.run(body);
        assert_eq!(scripts.left(), 1, "{body}");
        // Other code takes every free function number.
        scripts.run("(define (a x) (list x x)) (define (b x) (a (a x))) (b 1)");
        assert_eq!(scripts.run(call), result, "{body}");
        scripts.run("(handle! #f)");
        assert_eq!(scripts.left(), 0, "{body}");
    }
}

#[test]
fn a_paused_coroutine_keeps_the_scripts_that_it_returns_into() {
    let mut scripts = Scripts::new(HEAP);
    // The coroutine is the only thing left of the script, and its records are what names the functions.
    scripts.run(
        "(define (inner x) (let ((got (co/yield x))) (list 'inner got x)))
         (define (outer x) (let ((got (inner (+ x 1)))) (cons 'outer got)))
         (let ((co (make-coroutine (lambda () (let ((got (outer 1))) (cons 'body got))))))
           (co/resume co)
           (handle! co))",
    );
    assert_eq!(scripts.left(), 1);
    assert_eq!(scripts.run("(co/resume (handler) 'back)"), "(body outer inner back 2)");
    // The coroutine is still there, but it has ended.
    assert_eq!(scripts.left(), 0);
}

#[test]
fn a_paused_coroutine_keeps_every_script_on_its_stack() {
    let mut scripts = Scripts::new(HEAP);
    // Each script finds the next one in a table, so that no procedure holds another. The coroutine's first record holds its body, and the last
    // one returns into the first script. Only the record between them names the second script.
    scripts.run(
        "(let ((steps (make-table)))
           (table-set! steps 'inner (lambda (x) (let ((got (co/yield x))) (list 'inner got x))))
           (handle! steps))",
    );
    scripts.run("(table-set! (handler) 'middle (lambda (x) (let ((got ((table-ref (handler) 'inner) x))) (cons 'middle got))))");
    scripts.run(
        "(let ((co (make-coroutine (lambda () (let ((got ((table-ref (handler) 'middle) 1))) (cons 'outer got))))))
           (co/resume co)
           (handle! co))",
    );
    assert_eq!(scripts.left(), 3);
    assert_eq!(scripts.run("(co/resume (handler) 'back)"), "(outer middle inner back 1)");
    assert_eq!(scripts.left(), 0);
}

#[test]
fn a_continuation_keeps_the_scripts_that_it_returns_into() {
    let mut scripts = Scripts::new(HEAP);
    scripts.run(
        "(define count 0)
         (define (inner x) (let ((got (call/cc (lambda (k) (handle! k) 0)))) (set! count (+ count 1)) (list 'inner got x count)))
         (define (outer x) (let ((got (inner (+ x 1)))) (cons 'outer got)))
         (outer 1)",
    );
    assert_eq!(scripts.left(), 1);
    for (count, value) in [(2, 10), (3, 20)] {
        let returned = scripts.run(&format!("((handler) {value})"));
        assert_eq!(returned, format!("(outer inner {value} 2 {count})"));
        assert_eq!(scripts.left(), 1);
    }
    scripts.run("(handle! #f)");
    assert_eq!(scripts.left(), 0);
}

#[test]
fn a_coroutine_that_the_host_holds_keeps_its_script() {
    let mut scripts = Scripts::new(HEAP);
    let co = {
        scripts.loader.runtime.host().expect("memory").new_coroutine().expect("room")
    };
    let source = "(require scheme) (define (ask x) (let ((got (co/yield x))) (list got x))) (define last (ask 7)) (list last (ask 8))";
    let loaded = scripts.loader.load_on("main", &[("main", source)], &[], &co, FUEL).expect("the load runs");
    assert!(matches!(loaded, Outcome::Yielded(_)));
    assert_eq!(scripts.left(), 1);
    for expected in ["yielded (8)", "returned (((7 7) (8 8)))"] {
        let resumed = {
            let mut host = scripts.loader.runtime.host().expect("memory");
            let given = if expected.starts_with("yielded") {
                7
            } else {
                8
            };
            let slot = host.push_integer(given).expect("room");
            let given = host.root_slot(slot).expect("room");
            Ended::resume(&mut host, &co, &[&given]).expect("the coroutine runs")
        };
        let (how, values) = match resumed {
            Ended::Returned(values) => ("returned", values),
            Ended::Yielded(values) => ("yielded", values),
            _ => panic!("the script goes on"),
        };
        assert_eq!(format!("{how} {}", scripts.loader.print(&values, PrintMode::Write)), expected);
        let left = scripts.left();
        assert_eq!(left, usize::from(how == "yielded"));
    }
}

#[test]
fn a_chunk_that_has_not_run_is_kept() {
    let mut scripts = Scripts::new(HEAP);
    let procedure = scripts.loader.procedure("later", "(require scheme) (define (f x) (* x 2)) (define y (f 21)) y");
    assert_eq!(scripts.left(), 1);
    let (returned, value) = scripts.loader.call(&procedure, &[], FUEL).expect("the call");
    assert!(returned);
    assert_eq!(scripts.loader.word(&value).as_fixnum(), Some(42));
    drop(procedure);
    scripts.loader.runtime.host().expect("memory").clear_roots().expect("memory");
    assert_eq!(scripts.left(), 0);
}

#[test]
fn a_script_that_replaces_its_own_handler_runs_on() {
    let mut scripts = Scripts::new(SMALL_HEAP);
    // Only the frames of the running handler name its functions once it has replaced itself. Each `churn` fills the heap several times.
    scripts.run(
        "(define (finish x) (churn 300000) (list 'finished x))
         (handle! (lambda (x) (handle! #f) (churn 300000) (let ((got (finish x))) (churn 300000) (cons 'old got))))",
    );
    assert_eq!(scripts.run("((handler) 3)"), "(old finished 3)");
    assert_eq!(scripts.left(), 0);
}

#[test]
fn reused_function_numbers_run_the_new_script() {
    let mut scripts = Scripts::new(HEAP);
    for round in 0..20 {
        // Each script reads tables, has a guard and raises, so the hint cells and the guards of dead ones are in the way if they stay.
        let body = format!(
            "(define (field t) (table-ref t 'field{round}))
             (define (checked t) (guard (e (#t (list e {round}))) (if (= (field t) {round}) (raise 'found) 'wrong)))
             (handle! (lambda () (checked {{'field{round} {round}}})))
             ((handler))"
        );
        assert_eq!(scripts.run(&body), format!("(found {round})"));
        assert_eq!(scripts.left(), 1);
        assert_eq!(scripts.run("((handler))"), format!("(found {round})"));
    }
}

#[test]
fn macros_and_compile_time_code_are_freed_too() {
    let mut scripts = Scripts::new(HEAP);
    let source = "(define-for-syntax (twice x) (list x x))
         (define-syntax pair-up
           (lambda (stx) (syntax-case stx () ((_ x) (datum->syntax stx (cons 'list (twice (syntax->datum #'x))))))))
         (pair-up 4)";
    let mut left = Vec::new();
    for _ in 0..4 {
        assert_eq!(scripts.run(source), "(4 4)");
        left.push(scripts.left());
    }
    assert_eq!(left, [0; 4]);
}

#[test]
fn a_module_that_others_require_is_kept_with_its_macros() {
    let mut scripts = Scripts::new(HEAP);
    scripts.loader.add("shapes", "(require scheme)
(provide area swap)
 (define (area w h) (* w h)) (define-syntax swap (syntax-rules () ((_ a b) (list b a))))");
    let left = scripts.left();
    assert!(left > 0);
    for _ in 0..2 {
        let last = scripts.loader.last("(require scheme shapes) (swap (area 2 3) 1)");
        assert_eq!(scripts.loader.print(&last, PrintMode::Write), "(1 6)");
        assert_eq!(scripts.left(), left);
    }
}

#[test]
fn edited_loads_do_not_fill_the_heap() {
    let mut scripts = Scripts::new(SMALL_HEAP);
    // Without freeing scripts, this heap was full after about 600 loads of this size.
    for round in 0..1500 {
        let list: Vec<String> = (0..60).map(|item| format!("\"text {round} {item}\"")).collect();
        let body = format!("(define words '({})) (handle! (lambda () (length words)))", list.join(" "));
        scripts.run(&body);
    }
    assert_eq!(scripts.run("((handler))"), "60");
    assert_eq!(scripts.left(), 1);
}

#[test]
fn loads_give_back_their_hint_cells_and_function_numbers() {
    let mut scripts = Scripts::new(HEAP);
    let reads: Vec<String> = (0..200).map(|field| format!("(table-ref t 'field{field} 0)")).collect();
    let mut sizes = Vec::new();
    for round in 0..12 {
        // The number makes each load another module. It has 200 cells of 24 bytes.
        scripts.run(&format!("(define (total t) (+ {round} {})) (handle! total)", reads.join(" ")));
        sizes.push(scripts.size());
    }
    let (used, slots) = sizes[2];
    let (last_used, last_slots) = sizes[11];
    // The cells of nine loads would take 43,200 bytes.
    assert!(last_used - used < 24_000, "{sizes:?}");
    assert_eq!(last_slots, slots, "{sizes:?}");
}

#[test]
fn an_error_that_the_host_keeps_shows_the_calls_of_a_freed_script() {
    let mut scripts = Scripts::new(HEAP);
    let raised = match scripts.loader.load("main", "(require scheme) (define (broken x) (+ 1 (car x))) (list (broken 5))") {
        Outcome::Raised(raised) => raised,
        other => panic!("{other:?}"),
    };
    let report = scripts.loader.report(&raised);
    assert!(report.contains("broken"), "{report}");
    assert_eq!(scripts.left(), 0);
    assert_eq!(scripts.loader.report(&raised), report);
}

#[test]
fn free_slots_are_joined_and_taken_first() {
    let mut slots = FreeSlots::default();
    // The slots start where the table ends.
    assert_eq!(slots.take(5, 10), Ok(10));
    assert_eq!(slots.take(5, 25), Ok(25));
    slots.give_back(20, 5);
    slots.give_back(10, 5);
    // Neither range is long enough.
    assert_eq!(slots.take(6, 30), Ok(30));
    slots.give_back(15, 5);
    assert_eq!(slots.take(12, 36), Ok(10));
    assert_eq!(slots.take(3, 36), Ok(22));
    assert_eq!(slots.take(1, 36), Ok(36));
    assert!(slots.take(u32::MAX, 36).is_err());
    slots.give_back(40, 0);
    assert_eq!(slots.take(1, 50), Ok(50));
}

/// A script of `reads` table reads, so that its code has some size. `round` makes each one another module.
fn sized(round: usize, reads: usize) -> String {
    let reads: Vec<String> = (0..reads).map(|field| format!("(table-ref t 'field{field} 0)")).collect();
    format!("(define (total t) (+ {round} {})) (handle! total)", reads.join(" "))
}

#[test]
fn compacting_frees_the_code_of_dead_scripts() {
    let mut scripts = Scripts::new(HEAP);
    scripts.left();
    let none = scripts.loader.runtime.compact().expect("room for a copy");
    // The scripts of `left` itself.
    assert!(none.modules > 0, "{none:?}");
    assert_eq!(scripts.loader.runtime.compact(), Ok(DeadCode::default()));
    let before = scripts.dead_code();
    assert_eq!(before, DeadCode::default());
    for round in 0..5 {
        scripts.run(&sized(round, 50));
    }
    scripts.loader.runtime.collect().expect("a collection");
    let dead = scripts.dead_code();
    assert_eq!(dead.modules, 4);
    assert!(dead.bytes > 4 * 50 * 20, "{dead:?}");
    assert_eq!(scripts.loader.runtime.compact(), Ok(dead));
    assert_eq!(scripts.dead_code(), DeadCode::default());
    assert_eq!(scripts.run("((handler) {'field3 30})"), "34");
}

/// Returns the memory of `runtime` in bytes, and how many of them it says that it never used. Those are all 0.
fn unused(runtime: &mut Runtime<Wasmtime>) -> (usize, usize) {
    let mut host = runtime.host().expect("a host");
    let parts = host.base_mut().unused_memory().expect("the record");
    let instance = runtime.instance();
    let memory = instance.memory().expect("the memory");
    let mut bytes = 0;
    for part in &parts {
        let part = &memory[part.start as usize..part.end as usize];
        assert!(part.iter().all(|byte| *byte == 0));
        bytes += part.len();
    }
    assert!(parts[0].end <= parts[1].start, "{parts:?}");
    (memory.len(), bytes)
}

#[test]
fn a_runtime_with_too_many_modules_works_again_after_a_compaction() {
    let mut scripts = Scripts::new(HEAP);
    scripts.run("(handle! (lambda (x) (+ x 1)))");
    // The smallest module stands for those of scripts that are gone.
    let empty = support::shared().0.load(b"\0asm\x01\0\0\0").expect("a module");
    while scripts.loader.runtime.instance().link(&empty).is_ok() {}
    for _ in 0..2 {
        let refused = scripts.loader.load_with("main", &[("main", "(require scheme handlers) ((handler) 1)")], &[], FUEL);
        assert_eq!(refused.err(), Some(Fault::TooManyModules));
        assert_eq!(scripts.loader.runtime.collect(), Ok(()));
    }
    scripts.loader.runtime.compact().expect("room for a copy");
    assert_eq!(scripts.run("((handler) 1)"), "2");
}

#[test]
fn a_compaction_leaves_out_the_memory_that_was_never_used() {
    let mut scripts = Scripts::new(HEAP);
    let (memory, before) = unused(&mut scripts.loader.runtime);
    // The libraries take a few MB of the 128 that the arena reserves.
    assert!(memory - before < 8 << 20, "{before} of {memory} bytes unused");
    scripts.run("(define kept (vector->list (make-vector 200000 1))) (handle! (lambda () (length kept)))");
    let (memory, after) = unused(&mut scripts.loader.runtime);
    assert!(after + (4 << 20) < before, "{after} of {memory} bytes unused, {before} before");
    scripts.left();
    let left = unused(&mut scripts.loader.runtime);
    assert!(scripts.loader.runtime.compact().expect("room for a copy").modules > 0);
    // The copy goes on with the same record, and takes new pages from where the runtime was.
    let copied = unused(&mut scripts.loader.runtime);
    assert!(copied.0 == left.0 && copied.1 <= left.1, "{left:?} before, {copied:?} after");
    assert_eq!(scripts.run("((handler))"), "200000");
    scripts.run("(churn 400000)");
    unused(&mut scripts.loader.runtime);
}

#[test]
fn everything_goes_on_after_a_compaction() {
    let mut scripts = Scripts::new(HEAP);
    let paused = "(define (inner x) (let ((got (co/yield x))) (list 'inner got x)))
         (define kept (make-table))
         (table-set! kept 'case (case-lambda ((a) (list 'one a)) ((a b) (list 'two b a))))
         (table-set! kept 'guarded (lambda (t) (guard (e (#t (list e (table-ref t 'field)))) (raise 'found))))
         (table-set! kept 'broken (lambda (x) (+ 1 (car x))))
         (table-set! kept 'again (call/cc (lambda (k) k)))
         (let ((co (make-coroutine (lambda () (let ((got (inner 1))) (cons 'body got))))))
           (co/resume co)
           (table-set! kept 'co co))
         (handle! kept)";
    scripts.run(paused);
    let report = scripts.report("((table-ref (handler) 'broken) 5)");
    let (string, external) = {
        let mut host = scripts.loader.runtime.host().expect("memory");
        let string = host.push_string("a string that the host keeps").expect("room");
        let external = host.push_external(17u32).expect("room");
        (host.root_slot(string).expect("room"), host.root_slot(external).expect("room"))
    };
    for _ in 0..3 {
        scripts.run("(define (gone x) (list x x)) (gone 1)");
        assert!(scripts.loader.runtime.compact().expect("room for a copy").modules > 0);
        assert_eq!(scripts.run("((table-ref (handler) 'case) 1 2)"), "(two 2 1)");
        assert_eq!(scripts.run("((table-ref (handler) 'guarded) {'field 8})"), "(found 8)");
        assert_eq!(scripts.report("((table-ref (handler) 'broken) 5)"), report);
        assert_eq!(scripts.loader.print(&string, PrintMode::Display), "a string that the host keeps");
        let mut host = scripts.loader.runtime.host().expect("memory");
        let slot = host.push_root(&external).expect("room");
        assert_eq!(host.read_external::<u32>(slot), Ok(17));
    }
    assert_eq!(scripts.run("(co/resume (table-ref (handler) 'co) 'back)"), "(body inner back 1)");
    // The throw runs the rest of a form of a script that was linked again three times.
    scripts.run("((table-ref (handler) 'again) 'thrown)");
    assert_eq!(scripts.run("(table-ref (handler) 'again)"), "thrown");
}

#[test]
fn a_loaded_module_and_its_macros_work_after_a_compaction() {
    let mut scripts = Scripts::new(HEAP);
    scripts.loader.add("shapes", "(require scheme)
(provide area swap count!)
 (define (area w h) (* w h)) (define count 0) (define (count!) (set! count (+ count 1)) count)
 (define-syntax swap (syntax-rules () ((_ a b) (list b a))))");
    let source = "(require scheme shapes) (swap (area 2 3) (count!))";
    let last = scripts.loader.last(source);
    assert_eq!(scripts.loader.print(&last, PrintMode::Write), "(1 6)");
    scripts.loader.runtime.compact().expect("room for a copy");
    let last = scripts.loader.last(source);
    assert_eq!(scripts.loader.print(&last, PrintMode::Write), "(2 6)");
}

#[test]
fn a_chunk_that_has_not_run_can_run_after_a_compaction() {
    let mut scripts = Scripts::new(HEAP);
    scripts.run("(define (gone x) (list x x)) (gone 1)");
    let procedure = scripts.loader.procedure("later", "(require scheme) (define (f x) (* x 2)) (define y (f 21)) y");
    assert!(scripts.loader.runtime.compact().expect("room for a copy").modules > 0);
    let (returned, value) = scripts.loader.call(&procedure, &[], FUEL).expect("the call");
    assert!(returned);
    assert_eq!(scripts.loader.word(&value).as_fixnum(), Some(42));
}

#[test]
fn host_functions_can_be_called_after_a_compaction() {
    let mut functions = HostFunctions::new();
    functions.define("double", Arity::Exactly(1), |mut call| {
        let number = call.values()?.at(0)?.word().as_fixnum().ok_or(Fault::WrongType)?;
        Ok(Reply::Immediate(Immediate::integer(number * 2).ok_or(Fault::OutOfRange)?))
    });
    let engine = Wasmtime::new().expect("an engine");
    let module = engine.load(&support::asset()).expect("the asset");
    let runtime = Runtime::start(&engine, &module, HEAP, &functions).expect("the runtime");
    let mut loader = Loader::over(runtime);
    loader.add_scheme();
    let mut scripts = Scripts::over(loader);
    scripts.run("(handle! (lambda (x) (rg/host double x)))");
    scripts.run("0");
    assert!(scripts.loader.runtime.compact().expect("room for a copy").modules > 0);
    // One call from code that was linked again, and one from new code.
    assert_eq!(scripts.run("(list ((handler) 4) (rg/host double 21))"), "(8 42)");
}

#[test]
fn compacting_gives_back_hint_cells_and_table_slots() {
    let mut scripts = Scripts::new(HEAP);
    scripts.run(&sized(0, 200));
    let mut sizes = Vec::new();
    for _ in 0..6 {
        scripts.run("0");
        scripts.loader.runtime.compact().expect("room for a copy");
        sizes.push(scripts.size());
    }
    // The cells of the script that stays take 4,800 bytes each time that it is linked.
    assert!(sizes[5].0 - sizes[1].0 < 9_600, "{sizes:?}");
    assert_eq!(sizes[5].1, sizes[1].1, "{sizes:?}");
}

#[test]
fn a_compaction_that_fails_leaves_the_runtime_as_it_was() {
    // The pool has room for one runtime, so there is none for a copy.
    let pooling = Some(Pooling { runtimes: 1 });
    let engine = Wasmtime::with_options(EngineOptions { pooling, ..EngineOptions::DEFAULT }).expect("an engine");
    let module = engine.load(&support::asset()).expect("the asset");
    let mut runtime = Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("the runtime");
    // Nothing is dead yet, so no copy is made.
    assert_eq!(runtime.compact(), Ok(DeadCode::default()));
    let mut loader = Loader::over(runtime);
    loader.add_scheme();
    let mut scripts = Scripts::over(loader);
    scripts.run("(handle! (lambda (x) (list 'kept x)))");
    scripts.run("0");
    scripts.loader.runtime.collect().expect("a collection");
    let dead = scripts.dead_code();
    assert!(dead.modules > 0);
    assert_eq!(scripts.loader.runtime.compact(), Err(Fault::OutOfMemory));
    assert_eq!(scripts.dead_code(), dead);
    assert_eq!(scripts.run("((handler) 1)"), "(kept 1)");
}

const LITE: CompilerOptions = CompilerOptions { tier: crate::host::Tier::Bytecode, ..CompilerOptions::DEFAULT };

#[test]
fn bytecode_functions_keep_their_slots_through_a_compaction() {
    let mut scripts = Scripts::new(HEAP);
    scripts.loader.options = LITE;
    scripts.loader.add("both", "(require scheme)
(provide each paused either)
(define (each f . items) (map f items))
(define either (case-lambda ((a) (list 1 a)) ((a b) (list 2 a b))))
(define paused (make-coroutine (lambda (x) (let ((y (co/yield (list 'first x)))) (each (lambda (item) (+ item y)) 1 2)))))");
    assert_eq!(scripts.run("(require both) (co/resume paused 1)"), "(first 1)");
    scripts.loader.options = CompilerOptions::DEFAULT;
    for round in 0..3 {
        scripts.run(&sized(round, 50));
        scripts.run("0");
        assert!(scripts.loader.runtime.compact().expect("room for a copy").modules > 0);
        // Compiled code calls the bytecode functions through their slots, and new ones get slots that nothing has.
        assert_eq!(scripts.run("(require both) (each either 1 2)"), "((1 1) (1 2))");
        scripts.loader.options = LITE;
        assert_eq!(scripts.run("(require both) (define (f x) (either x (handler))) (car (cdr (f 5)))"), "5");
        scripts.loader.options = CompilerOptions::DEFAULT;
    }
    assert_eq!(scripts.run("(require both) (co/resume paused 10)"), "(11 12)");
}

#[test]
fn the_table_stays_small_while_scripts_of_both_tiers_come_and_go() {
    let mut scripts = Scripts::new(HEAP);
    let mut sizes = Vec::new();
    for round in 0..40 {
        for options in [LITE, CompilerOptions::DEFAULT] {
            scripts.loader.options = options;
            let answer = scripts.run(&format!("(define (f x) (lambda (y) (+ x y {round}))) (define g (case-lambda ((a) a) ((a b) (f a)))) ((g 1 2) 3)"));
            assert_eq!(answer, (round + 4).to_string());
        }
        sizes.push(scripts.size().1);
    }
    assert!(sizes[39] <= sizes[9], "{sizes:?}");
}
