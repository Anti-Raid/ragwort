//! What stops a load, and that the runtime goes on afterwards: fuel, memory, and the limit on inlining. Also the messages of
//! errors in calls that the compiler expanded.

use ragwort::host::CompilerOptions;

use super::*;

impl Runtime {
    /// Loads `text` as the module `main`, compiled with `options`.
    fn load(&mut self, text: &str, fuel: u64, options: &CompilerOptions) -> Result<Outcome, Fault> {
        self.runtime.load_source_with("main", &[("main", text)], &self.libraries, &[&self.scheme], fuel, options)
    }

    /// Returns the report of what `text` raises.
    fn report(&mut self, text: &str, options: &CompilerOptions) -> String {
        match self.load(text, LOAD_FUEL, options).expect("a load") {
            Outcome::Raised(raised) => self.runtime.report(&raised),
            Outcome::Ran { .. } => panic!("{text} raised nothing"),
            Outcome::Failed(error) => panic!("{text} did not load: {}", self.runtime.problem(&error)),
        }
    }
}

#[test]
fn a_run_out_of_fuel_does_not_run_its_exits() {
    let mut arena = arena();
    let flag = "(provide flag spin) (define flag (box #f))
        (define (spin) (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (set-box! flag #t))))";
    module_in(&mut arena, "flag", &[flag]).expect("the module compiles").expect("the module runs");
    assert_eq!(arena.load_with_fuel("(require flag) (spin)", 1_000_000), Ok(Err(Fault::OutOfFuel)));
    assert_eq!(arena.load_with_fuel("(require flag) (unbox flag)", LOAD_FUEL), Ok(Ok("#f".to_string())));
}

/// A compile and the run share the fuel of a load, so a compile that uses it up ends as a run does.
#[test]
fn a_compile_stops_when_its_fuel_is_used_up() {
    let mut arena = arena();
    let endless = "(define-syntax spin (lambda (stx) (let loop () (loop)))) (spin)";
    assert_eq!(arena.load_with_fuel(endless, 1_000_000), Ok(Err(Fault::OutOfFuel)));
    assert_eq!(arena.load_with_fuel(&"(require scheme) ".repeat(5_000), 100_000), Ok(Err(Fault::OutOfFuel)));
    assert_eq!(arena.load_with_fuel("(+ 1 2)", LOAD_FUEL), Ok(Ok("3".to_string())));
}

/// Each use of a macro takes the work of its transformer from the fuel of the load, also when every use ends.
#[test]
fn the_uses_of_a_macro_add_up_in_the_fuel_of_a_load() {
    let mut arena = arena();
    let macro_text = "(define-syntax slow (lambda (stx) (let loop ((n 20000)) (if (= n 0) #'1 (loop (- n 1)))))) ";
    assert_eq!(arena.load_with_fuel(&format!("{macro_text}(slow)"), 1_000_000), Ok(Ok("1".to_string())));
    assert_eq!(arena.load_with_fuel(&format!("{macro_text}{}", "(slow) ".repeat(100)), 1_000_000), Ok(Err(Fault::OutOfFuel)));
}

#[test]
fn code_too_large_for_the_heap_does_not_compile() {
    let mut arena = arena_of(8 << 20);
    // Each branch result stays live until the call, so the sets of live values grow with the square of the count.
    let text = format!("(define (f x) (vector {}))", "(or x 1) ".repeat(3_000));
    match arena.load(&text, LOAD_FUEL, &CompilerOptions::DEFAULT) {
        Err(Fault::OutOfMemory) => {}
        Ok(Outcome::Failed(error)) => {
            let problem = arena.runtime.problem(&error);
            assert!(problem.message.contains("code too large"), "{problem}");
        }
        Ok(Outcome::Raised(raised)) => panic!("a form raised: {}", arena.runtime.report(&raised)),
        Ok(Outcome::Ran { .. }) => panic!("the code fits"),
        Err(fault) => panic!("{fault:?}"),
    }
    assert_eq!(arena.load_with_fuel("(+ 1 2)", LOAD_FUEL), Ok(Ok("3".to_string())));
}

/// A procedure that builds a list too long for the room left collects first, so the garbage of the last load does not make the
/// next one fail.
#[test]
fn a_long_reverse_collects_the_garbage_of_the_last_load() {
    let mut arena = arena();
    let text = "(define (build i acc) (if (= i 0) acc (build (- i 1) (cons i acc)))) (length (reverse (build 125000 '())))";
    for round in 0..3 {
        assert_eq!(arena.load_with_fuel(text, LOAD_FUEL), Ok(Ok("125000".to_string())), "round {round}");
    }
}

/// Two procedures call helpers that are defined after them, and the last line raises in `outer{which}`. It is called through a
/// vector, so only the helper can be inlined. Returns whether it was, as the report says.
fn helper_inlined(arena: &mut Runtime, which: u32, limit: Option<u32>) -> bool {
    let text = format!(
        "(define (outer1 x) (+ 1 (h1 x)))\n(define (outer2 x) (+ 1 (h2 x)))\n(define (h1 y) (car y))\n(define (h2 y) (car y))\n((vector-ref (vector outer{which}) 0) 5)"
    );
    let message = arena.report(&text, &CompilerOptions { own_inline_limit: limit, ..CompilerOptions::DEFAULT });
    let inlined = message.contains(&format!("in h{which} [inlined] (main:"));
    assert!(inlined || message.contains(&format!("in h{which} (main:")), "{message}");
    inlined
}

#[test]
fn a_load_inlines_its_own_procedures_up_to_the_limit() {
    let mut arena = arena();
    assert!(helper_inlined(&mut arena, 2, None));
    assert!(!helper_inlined(&mut arena, 2, Some(0)));
    // Each helper's template has two nodes, so a limit of two inlines the first call only.
    assert!(helper_inlined(&mut arena, 1, Some(2)));
    assert!(!helper_inlined(&mut arena, 2, Some(2)));
    // The options of one load do not reach the next.
    assert!(helper_inlined(&mut arena, 2, None));
}

/// A library procedure whose `else` cp0 moved into a join keeps its inlined frame and the caller's line when that `else`
/// raises: the join runs in the frame of the code around it.
#[test]
fn a_raise_in_an_inlined_branch_join_keeps_its_frames() {
    let message = arena().report("\n(max 1 2 'a)", &CompilerOptions::DEFAULT);
    assert!(message.contains("\n  in max [inlined] (scheme/number:") && message.ends_with("\n  at main:2"), "{message}");
}

#[test]
fn errors_of_spread_calls_name_the_procedure_and_its_arguments() {
    let mut arena = arena();
    let errors = [
        ("(apply + 1 '(2 . 3))", "error: argument list is not a proper list"),
        ("(apply + 1 'x)", "error: argument list is not a proper list"),
        ("(apply + 1 '(2 a))", "error: +: wrong type of argument: 1 2 a"),
        ("(rg/intr/apply string-append \"a\" '(1))", "error: string-append: wrong type of argument: \"a\" 1"),
    ];
    for (text, expected) in errors {
        let message = arena.report(text, &CompilerOptions::DEFAULT);
        assert_eq!(message.lines().next(), Some(expected), "{text}");
    }
}

/// A raise costs fuel for the frames that its search for a guard looks at. An `after` thunk that raises makes the next search
/// look at the same frames again, so the calls that made the frames do not pay for the searches.
#[test]
#[ignore = "wasm: a raise does not charge fuel for the frames it searches"]
fn a_raise_pays_for_the_frames_it_searches() {
    // A guard, 2000 frames, then 100 winders. With `loud`, each `after` thunk raises, which is 100 searches of 2000 frames.
    // The outermost thunk raises last, so its value is the one caught.
    let text = "(define (dig n thunk) (if (= n 0) (thunk) (car (list (dig (- n 1) thunk)))))
                (define (winds k loud)
                  (if (= k 0)
                      (raise 'first)
                      (dynamic-wind (lambda () #f) (lambda () (winds (- k 1) loud)) (lambda () (if loud (raise k) #f)))))
                (define (run loud) (guard (e (#t e)) (dig 2000 (lambda () (winds 100 loud)))))
                (provide run)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "raises", &[text]), Ok(Ok("#<void>".into())));
    let call = arena.fuel_to_load("(require raises) 0");
    assert_eq!(arena.load_with_fuel("(require raises) (run #f)", call + 100_000), Ok(Ok("first".into())));
    assert_eq!(arena.load_with_fuel("(require raises) (run #t)", LOAD_FUEL), Ok(Ok("100".into())));
    assert_eq!(arena.load_with_fuel("(require raises) (run #t)", call + 100_000), Ok(Err(Fault::OutOfFuel)));
}
