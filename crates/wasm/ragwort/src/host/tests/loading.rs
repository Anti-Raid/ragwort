//! Loading source inside the runtime (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20): a failed load leaves the
//! runtime as it was, untrusted source of any size fails with a status and never traps, and a load collects while it runs.

use ragwort_wasm_engine::Engine;
use ragwort_wasm_wasmtime::{EngineOptions, Pooling, Wasmtime};

use super::support::{FUEL, Loader, Outcome, asset};
use crate::host::{HostFunctions, Fault, Runtime};

/// The heap of the runtimes of these tests.
const HEAP: u32 = 48 << 20;
/// The heap of the tests that fill it or make several times its size of garbage. A stress run collects so often that its time
/// grows with this.
const SMALL_HEAP: u32 = 12 << 20;

/// A module that builds a list too long for the arena.
const TOO_LONG: &str = "(require scheme)
(define (build n acc) (if (= n 0) acc (build (- n 1) (cons n acc))))
(length (build 100000000 (quote ())))";

/// A small module with a definition, and one that requires it.
const PRINTER: &str = "(require scheme)
(provide show)
(define (show v) (if (number? v) (number->string v) \"?\"))";
const USER: &str = "(require scheme printer)
(string-length (show (+ 1 2)))";

#[test]
fn a_failed_load_leaves_later_loads_working() {
    let mut loader = Loader::scheme(SMALL_HEAP);
    let failed = loader.load_with("long", &[("long", TOO_LONG)], &[], FUEL);
    assert_eq!(failed.err(), Some(Fault::OutOfMemory));
    loader.add("printer", PRINTER);
    assert_eq!(loader.number(USER), 1);
}

/// Returns a source of `functions` definitions in the style of the corpus file `compile-speed/big.rg`.
fn big_source(functions: usize) -> String {
    let mut text = String::from("(require scheme)\n");
    for index in 0..functions {
        text.push_str(&format!(
            "(define (sum{index} v n)\n  (let loop ([i 0] [acc 0])\n    (if (< i n)\n        (loop (+ i 1) (if (even? i) (+ acc (* {index} (vector-ref v i))) (- acc i)))\n        (if (> acc 100) (string-append \"big\" (number->string acc)) \"small\"))))\n(define (pick{index} xs)\n  (map (lambda (x) (+ x {index})) (filter odd? xs)))\n(define (name{index} event)\n  (cond [(equal? event \"join\") 1] [(equal? event \"leave\") 2] [(equal? event \"ban\") 3] [else 0]))\n"
        ));
    }
    text
}

#[test]
fn a_huge_source_fails_with_a_status() {
    let mut loader = Loader::scheme(HEAP);
    let failed = loader.load_with("big", &[("big", &big_source(12_000))], &[], FUEL);
    assert_eq!(failed.err(), Some(Fault::OutOfMemory));
    // A small module loads after the failure.
    loader.add("printer", PRINTER);
}

/// Returns the next number of a linear congruential generator, so the random sources are the same on every run.
fn next_random(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *state >> 33
}

/// Returns about `bytes` bytes of random tokens: brackets, symbols, numbers, strings, quotes and comments.
fn random_source(seed: u64, bytes: usize) -> String {
    let mut state = seed;
    let mut text = String::from("(require scheme)\n");
    let tokens = ["(", ")", "[", "]", "'", "`", ",", ",@", "#(", "x", "define", "lambda", "let", "if", "123", "-4.5", "\"s\"", "#t", "#\\a", ";c\n", "#;", ".", "#u8(", "|", "#|", "|#", "1/2", "#e1.5"];
    while text.len() < bytes {
        let token = tokens[next_random(&mut state) as usize % tokens.len()];
        text.push_str(token);
        text.push(' ');
    }
    text
}

#[test]
fn large_and_random_sources_never_trap() {
    let mut sources = Vec::new();
    let mut list = String::from("(define x '(");
    for index in 0..700_000 {
        list.push_str(&format!("{} ", index % 1000));
    }
    list.push_str("))");
    sources.push(("long-list", list));
    sources.push(("long-string", format!("(define s \"{}\")", "a".repeat(4 << 20))));
    sources.push(("long-symbol", format!("(define {} 1)", "s".repeat(2 << 20))));
    sources.push(("deep-quote", format!("(define x '{}{})", "(".repeat(200_000), ")".repeat(200_000))));
    sources.push(("deep-call", format!("(require scheme)\n(define x {}0{})", "(+ 1 ".repeat(100_000), ")".repeat(100_000))));
    let mut symbols = String::from("(define x '(");
    for index in 0..300_000 {
        symbols.push_str(&format!("s{index} "));
    }
    symbols.push_str("))");
    sources.push(("many-symbols", symbols));
    for seed in 1..4 {
        sources.push(("random", random_source(seed, 2 << 20)));
    }
    let mut loader = Loader::scheme(HEAP);
    for (name, source) in &sources {
        // Any result will do. No load works after a trap.
        let ended = loader.load_with(name, &[(name, source)], &[], FUEL);
        assert_ne!(ended.err(), Some(Fault::Malformed), "{name}");
        loader.add("printer", PRINTER);
    }
}

/// A module whose forms make far more garbage than the arena holds, and keep one list in a variable across it.
const CHURN: &str = "(require scheme)
(define (build n acc) (if (= n 0) acc (build (- n 1) (cons n acc))))
(define kept (build 1000 (quote ())))
(define (churn n) (if (= n 0) (quote done) (begin (build 100000 (quote ())) (churn (- n 1)))))
(churn 75)
(define also (vector kept (string-append \"a\" \"b\")))
(churn 75)
(+ (length kept) (length (vector-ref also 0)) (string-length (vector-ref also 1)))";

#[test]
fn a_load_collects_while_its_forms_run() {
    assert_eq!(Loader::scheme(SMALL_HEAP).number(CHURN), 2002);
}

#[test]
fn tracebacks_and_blame_match_the_bytecode_back_end() {
    // The bytecode back end gives these lists for the same source named `main` (as in the corpus files `cmp/tb`, `zd/g1` and
    // `tableopt/has`). Each check that holds adds its bit to the result.
    let source = r#"(require scheme)
(define (inner x) (vector-ref x 9))
(define (middle x) (+ 1 (inner x)))
(define (outer x) (+ 1 (middle x)))
(define (car-of x) (car x))
(define call #f)
(set! call (lambda (f . a) (let ((r (apply f a))) r)))
(define (tail f x) (f x))
(+ (if (equal? (guard (e (#t (error-object-traceback e))) (outer (vector 1)))
               '((inner "main" 2) (middle "main" 3) (outer "main" 4) (#f "main" 9))) 1 0)
   (if (equal? (guard (e (#t (error-object-traceback e))) (call tail car-of 5))
               '((car-of "main" 5) (#f "(...tail calls...)" #f) (call "main" 7) (#f "main" 11))) 2 0)
   (if (equal? (guard (e (#t (list (error-object-kind e) (error-object-who e) (error-object-irritants e)))) (table-has? 5 'x))
               '(wrong-type table-has? (5 x))) 4 0))"#;
    assert_eq!(Loader::scheme(HEAP).number(source), 7);
}

#[test]
fn debug_info_and_traceback_walk_the_records() {
    // Level 0 is the request; level 1 is the frame that made it; a tail call leaves a gap. (`lines` and `wrapper` are called
    // through vectors, so that neither is inlined.)
    let source = r#"(require scheme)
(define (named) (let ((r (debug/info 1 "n"))) r))
(define (lines) (let ((r (debug/traceback))) r))
(define (wrapper) ((vector-ref (vector lines) 0)))
(+ (if (equal? (call-with-values (lambda () (debug/info 0 "sln")) list) '("[native]" -1 "info")) 1 0)
   (if (equal? (named) "named") 2 0)
   (if (equal? (let ((r ((vector-ref (vector wrapper) 0)))) r) "main:3 function lines\n(...tail calls...)\nmain:7\n") 4 0)
   (if (equal? (call-with-values (lambda () (debug/info named "na")) list) '("named" 0 #f)) 8 0))"#;
    assert_eq!(Loader::scheme(HEAP).number(source), 15);
}

#[test]
fn a_macro_runs_in_the_load_that_defines_it() {
    // The compile-time code runs as soon as it is compiled, so each finishes the module that it is in; the runtime forms
    // after it still share one.
    let source = "(require scheme)
(define-for-syntax triple (lambda (n) (* 3 n)))
(define-syntax tripled (lambda (stx) (datum->syntax stx (triple 4))))
(define a (tripled))
(define-syntax twice (syntax-rules () ((_ e) (+ e e))))
(+ a (twice 5))";
    assert_eq!(Loader::scheme(HEAP).number(source), 22);
}

#[test]
fn load_errors_say_what_and_where() {
    let cases = [
        ("(require scheme)\n(define x (car '(1 2))", "main:2:1: unclosed list, string, or comment", "("),
        ("(require scheme)\n(+ 1 (frobnicate 1))", "main:2:7: undefined identifier", "frobnicate"),
        ("(require scheme)\n(define y 1)\n  (let 5)", "main:3:8: bad syntax", "5"),
    ];
    let mut loader = Loader::scheme(HEAP);
    for (source, problem, wrong) in cases {
        let Outcome::Failed(error) = loader.load("main", source) else { panic!("{source} loads") };
        let found = loader.problem(&error);
        assert_eq!(found.to_string(), problem, "{source}");
        let place = found.place.expect("a place");
        assert_eq!(&source[place.start as usize..place.end as usize], wrong, "{source}");
    }
}

/// A source of `count` definitions, each its own top-level form, and a last form that adds a few of them up.
fn many_forms(count: usize) -> String {
    let mut source = String::from("(require scheme)\n");
    for index in 0..count {
        source.push_str(&format!("(define (f{index} x) (+ x {index}))\n"));
    }
    source.push_str("(+ (f0 1) (f1 1) (f2 1))\n");
    source
}

#[test]
fn the_forms_of_a_load_share_a_few_modules() {
    let mut loader = Loader::scheme(HEAP);
    let before = loader.runtime.modules();
    assert_eq!(loader.number(&many_forms(200)), 6);
    // The 201 forms run no code while they compile, so they share modules, which the host links once each. Their code fits
    // the open module's cap of 256 KiB, so it fills one module, not 201.
    assert_eq!(loader.runtime.modules() - before, 1);
}

/// The layout JSON next to the runtime asset, which names every intrinsic.
const LAYOUT_JSON: &str = include_str!("../../../../../../assets/ragwort_wasm_gc.layout.json");

#[test]
fn a_load_that_calls_more_intrinsics_than_a_module_has_room_for_takes_a_second_module() {
    let mut source = String::from("(require scheme)\n");
    let mut count = 0;
    for line in LAYOUT_JSON.lines() {
        let Some((name, value)) = line.trim().strip_prefix("\"intrinsic.").and_then(|fact| fact.split_once(".args_min\": ")) else { continue };
        if !["string", "char", "bit", "bytevector", "ephemeron", "symbol", "keyword"].iter().any(|word| name.starts_with(word)) {
            continue;
        }
        let least: usize = value.trim_end_matches([' ', '}', ',']).rsplit(' ').next().expect("a value").parse().expect("a number");
        let parameters: Vec<String> = (0..least).map(|index| format!("a{index}")).collect();
        let parameters = parameters.join(" ");
        source.push_str(&format!("(define (call-{name} {parameters}) (rg/intr {name} {parameters}))\n"));
        count += 1;
    }
    assert!(count > 96, "only {count} intrinsics: name more of them here");
    // Calls into both modules reach the right intrinsics.
    source.push_str(
        "(+ (string-length (call-string-append)) (* 10 (call-string-length \"abcd\")) (* 100 (call-bit-count 7)) (* 1000 (call-bytevector-length (make-bytevector 5))))\n",
    );
    let mut loader = Loader::scheme(HEAP);
    let before = loader.runtime.modules();
    assert_eq!(loader.number(&source), 5_340);
    assert_eq!(loader.runtime.modules() - before, 2);
}

/// A library with a counter that later loads can see.
const COUNTER: &str = "(require scheme)
(provide bump! seen)
(define count 0)
(define (bump!) (set! count (+ count 1)))
(define (seen) count)";

#[test]
fn a_raise_part_way_keeps_what_the_forms_before_it_did() {
    let mut loader = Loader::scheme(HEAP);
    loader.add("counter", COUNTER);
    // The forms run in order: the first counts, the second raises, and the third never runs.
    let loaded = loader.load("main", "(require scheme counter) (bump!) (raise 7) (bump!)");
    let Outcome::Raised(raised) = loaded else { panic!("{loaded:?}") };
    assert_eq!(loader.word(&raised.value).as_fixnum(), Some(7));
    assert_eq!(loader.number("(require scheme counter) (seen)"), 1);
}

#[test]
fn a_program_reads_an_assigned_library_variable_as_it_is_now() {
    let mut loader = Loader::scheme(HEAP);
    // `total` is not the first variable, so a read of the wrong slot shows.
    loader.add("tally", "(require scheme) (provide add! total) (define other 1) (set! other 2) (define total 10) (define (add! n) (set! total (+ total n)))");
    let program = "(require scheme tally) (define (read) total) (define before (read)) (add! 5) (+ (* 100 before) (read))";
    assert_eq!(loader.number(program), 1015);
}

#[test]
fn case_lambda_clauses_and_inner_closures_read_what_they_captured() {
    // The vector keeps the procedures unknown to the compiler, so each call runs a closure and reads its upvalues.
    let program = "(require scheme)
(define (make a b c) (case-lambda [() c] [(x) (+ a x)] [(x y) (lambda (z) (+ (* 1000 a) (* 100 b) (* 10 c) x y z))]))
(define made (vector (make 1 2 3) (make 4 5 6)))
(define (pick i) (vector-ref made i))
(+ (* 1000000 ((pick 0))) (* 100000 ((pick 1) 2)) (((pick 1) 1 1) 1))";
    assert_eq!(Loader::scheme(HEAP).number(program), 3_000_000 + 600_000 + 4_563);
}

/// A second runtime of an engine that loads the same source as the first gets the modules that the first compiled: the
/// engine's memo grows only once.
#[test]
fn a_second_runtime_reuses_the_modules_that_the_first_compiled() {
    let engine = Wasmtime::new().expect("an engine");
    let module = engine.load(&asset()).expect("the runtime compiles");
    let mut first = Loader::over(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("a runtime"));
    first.add_scheme();
    let compiled = engine.compiled_modules();
    assert!(compiled > 0, "the prelude's modules are kept");
    let mut second = Loader::over(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("a runtime"));
    second.add_scheme();
    assert_eq!(engine.compiled_modules(), compiled, "the second runtime compiled nothing new");
}

/// A pool of one runtime holds every module that the runtime loads, refuses a second runtime, and gives the memory of a dropped
/// one to the next with nothing left in it.
#[test]
fn a_pool_bounds_the_runtimes_and_reuses_their_memory() {
    let pooling = Some(Pooling { runtimes: 1 });
    let options = EngineOptions { inlining: false, parallel_compilation: false, pooling, ..EngineOptions::DEFAULT };
    let engine = Wasmtime::with_options(options).expect("the engine starts");
    let module = engine.load(&asset()).expect("the runtime compiles");
    for _ in 0..2 {
        let mut loader = Loader::over(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).expect("the pool has room"));
        for number in 1..4 {
            assert_eq!(loader.number(&format!("(define v (rg/intr make-vector 1000 {number})) (rg/intr vector-ref v 999)")), number);
        }
        assert!(Runtime::start(&engine, &module, HEAP, &HostFunctions::new()).is_err(), "the pool holds one runtime");
    }
}

#[test]
fn a_module_of_several_files_loads_in_order() {
    let mut loader = Loader::bare(HEAP);
    let files = [("a.rg", "(define x 40)"), ("b.rg", "(define y 2) (rg/intr + x y)")];
    let loaded = loader.load_with("two", &files, &[], FUEL).expect("the load runs");
    let (_, last) = loader.ran(loaded);
    assert_eq!(loader.word(&last).as_fixnum(), Some(42));
    // An error in the second file is placed in that file.
    let files = [("a.rg", "(define x 40)"), ("c.rg", "(rg/intr + x\n  nowhere)")];
    let loaded = loader.load_with("bad", &files, &[], FUEL).expect("the load runs");
    let Outcome::Failed(error) = loaded else { panic!("{loaded:?}") };
    assert_eq!(loader.problem(&error).to_string(), "c.rg:2:3: undefined identifier");
}

#[test]
fn an_error_of_a_form_compiled_late_is_placed_in_its_own_file() {
    let mut loader = Loader::bare(HEAP);
    // `f` reads `g`, so it compiles after the last file is lowered. Its compile error still names its own file.
    let late = [("a.rg", "(define (g) 1)"), ("b.rg", "(define (f) (rg/loop l () (rg/intr + (g) (rg/break l 2))))"), ("c.rg", "(define (h) 2)")];
    let loaded = loader.load_with("late", &late, &[], FUEL).expect("the load runs");
    // A compile error has no position.
    let Outcome::Failed(error) = loaded else { panic!("{loaded:?}") };
    let problem = loader.problem(&error);
    assert_eq!((problem.file.as_str(), problem.place), ("b.rg", None), "{problem}");
    assert_eq!(problem.to_string(), format!("b.rg: {}", problem.message));
}

#[test]
fn a_module_sees_its_implicit_modules() {
    let mut loader = Loader::bare(HEAP);
    let loaded = loader.load("lib", "(provide helper) (define (helper x) (rg/intr * x 2))");
    let (lib, _) = loader.ran(loaded);
    let main = [("main", "(helper 21)")];
    let loaded = loader.load_with("main", &main, &[&lib], FUEL).expect("the load runs");
    let (_, last) = loader.ran(loaded);
    assert_eq!(loader.word(&last).as_fixnum(), Some(42));
    // Without it, the name is unknown.
    assert!(matches!(loader.load("alone", "(helper 21)"), Outcome::Failed(_)));
}

#[test]
fn a_load_returns_the_warnings_of_its_compile() {
    let mut loader = Loader::scheme(HEAP);
    let loaded = loader.load("main", "(require scheme)\n(define (f x) (case (type-of x) [(strng) 1] [else 2]))\n(f 1)");
    let Outcome::Ran { last, warnings, .. } = loaded else { panic!("{loaded:?}") };
    assert_eq!(loader.word(&last).as_fixnum(), Some(2));
    assert_eq!(loader.strings(&warnings), ["main:2:35: warning: unknown type-of kind: this datum will never match"]);
}
