//! Loads on coroutines: forms that yield, and resuming and resetting the coroutine that they run on.

use super::support::{Ended, FUEL, Loader, Outcome};
use crate::host::base::objects::{Pair, WasmCoroutine};
use crate::host::{Fault, Loaded, PrintMode, Root, RunResult};

const HEAP: u32 = 48 << 20;
/// The heap of the tests that fill it.
const SMALL_HEAP: u32 = 12 << 20;

/// A module that keeps a list of what the programs of a test did.
const LOG: &str = "(require scheme)
(provide note! notes)
(define seen '())
(define (note! what) (set! seen (cons what seen)))
(define (notes) (reverse seen))";

/// A program that yields inside two `dynamic-wind`s.
const WOUND: &str = "(require scheme log)
(dynamic-wind (lambda () (note! 'in)) (lambda ()
  (dynamic-wind void (lambda () (co/yield 1) (note! 'resumed)) (lambda () (note! 'inner))))
  (lambda () (note! 'out)))";

/// A runtime with a coroutine to load on.
struct Chunks {
    loader: Loader,
    co: Root,
}

impl Chunks {
    fn new(heap: u32) -> Self {
        let mut loader = Loader::scheme(heap);
        loader.add("log", LOG);
        let co = {
            loader.runtime.host().expect("memory").new_coroutine().expect("room")
        };
        Self { loader, co }
    }

    /// Loads `source` as the module `main` on the coroutine.
    fn load(&mut self, source: &str) -> Outcome {
        self.try_load(source, FUEL).expect("the load runs")
    }

    fn try_load(&mut self, source: &str, fuel: u64) -> Result<Outcome, Fault> {
        self.loader.load_on("main", &[("main", source)], &[], &self.co, fuel)
    }

    /// Loads `source`, which must yield, and returns what it yielded as text.
    fn yielded(&mut self, source: &str) -> String {
        let loaded = self.load(source);
        let Outcome::Yielded(values) = loaded else { panic!("{}", self.ended(&loaded)) };
        self.text(&values)
    }

    /// Loads `source`, whose forms must all run, and returns the last value as text.
    fn last(&mut self, source: &str) -> String {
        let loaded = self.load(source);
        let Outcome::Ran { last, .. } = loaded else { panic!("{}", self.ended(&loaded)) };
        self.text(&last)
    }

    fn resume(&mut self, values: &[&Root]) -> Result<Ended, Fault> {
        let mut host = self.loader.runtime.host()?;
        host.set_fuel(FUEL)?;
        Ended::resume(&mut host, &self.co, values)
    }

    /// Resumes the coroutine with `values`, and returns how that ended as text.
    fn resumed(&mut self, values: &[&Root]) -> String {
        match self.resume(values).expect("the coroutine runs") {
            Ended::Returned(values) => format!("returned {}", self.text(&values)),
            Ended::Yielded(values) => format!("yielded {}", self.text(&values)),
            Ended::HostYielded(values) => format!("host-yielded {}", self.text(&values)),
            Ended::Raised(raised) => format!("raised {}", self.loader.report(&raised)),
        }
    }

    /// Raises `error` in the coroutine, and returns how that ended as text.
    fn resumed_error(&mut self, error: &Root) -> String {
        let ended = {
            let mut host = self.loader.runtime.host().expect("memory");
            host.set_fuel(FUEL).expect("a running runtime");
            Ended::raise(&mut host, &self.co, error).expect("the coroutine runs")
        };
        match ended {
            Ended::Returned(values) => format!("returned {}", self.text(&values)),
            Ended::Yielded(values) => format!("yielded {}", self.text(&values)),
            Ended::HostYielded(values) => format!("host-yielded {}", self.text(&values)),
            Ended::Raised(raised) => format!("raised {}", self.text(&raised.value)),
        }
    }

    /// Resets the coroutine, and returns the value that an exit raised as text.
    fn reset(&mut self) -> Option<String> {
        let raised = {
            let mut host = self.loader.runtime.host().expect("memory");
            host.set_fuel(FUEL).expect("a running runtime");
            host.reset(&self.co).expect("the coroutine resets")
        };
        raised.map(|raised| self.text(&raised.value))
    }

    fn suspended(&mut self) -> bool {
        let host = self.loader.runtime.host().expect("memory");
        host.is_suspended(&self.co).expect("a coroutine")
    }

    /// Returns the value of `source`, which runs on the main coroutine.
    fn value(&mut self, source: &str) -> Root {
        self.loader.last(source)
    }

    /// Returns what the programs noted.
    fn notes(&mut self) -> String {
        let notes = self.value("(require scheme log) (notes)");
        self.text(&notes)
    }

    fn text(&mut self, value: &Root) -> String {
        self.loader.print(value, PrintMode::Write)
    }

    fn ended(&mut self, loaded: &Outcome) -> String {
        match loaded {
            Outcome::Ran { last, .. } => format!("ran: {}", self.text(last)),
            Outcome::Yielded(values) => format!("yielded: {}", self.text(values)),
            Outcome::HostYielded(values) => format!("host-yielded: {}", self.text(values)),
            Outcome::Raised(raised) => format!("raised: {}", self.loader.report(raised)),
            Outcome::Failed(error) => format!("failed: {}", self.loader.problem(error)),
        }
    }
}

#[test]
fn a_form_yields_and_the_load_goes_on() {
    let mut chunks = Chunks::new(HEAP);
    let source = "(require scheme)
(define a (co/yield 1 \"two\"))
(define b (call-with-values (lambda () (co/yield)) list))
(co/yield a b)
(values (list a b) 'more)";
    assert_eq!(chunks.yielded(source), "(1 \"two\")");
    let ten = chunks.value("10");
    let text = chunks.value("(require scheme) (list 1 2)");
    assert_eq!(chunks.resumed(&[&ten]), "yielded ()");
    assert_eq!(chunks.resumed(&[&text, &ten, &ten]), "yielded (10 ((1 2) 10 10))");
    assert_eq!(chunks.resumed(&[]), "returned ((10 ((1 2) 10 10)) more)");
    // The coroutine is dead, so there is nothing to go on with.
    assert!(chunks.resumed(&[]).starts_with("raised "));
}

#[test]
fn a_load_that_does_not_yield_gives_the_same_on_any_coroutine() {
    let mut chunks = Chunks::new(HEAP);
    for source in ["", "(require scheme)", "(require scheme) (values)", "(require scheme) (values 4 5)", "(require scheme) (define x 1) (+ x 1)", "7 8"] {
        let on_main = chunks.value(source);
        let on_main = chunks.text(&on_main);
        assert_eq!(chunks.last(source), on_main, "{source}");
    }
    assert_eq!(chunks.last("(require scheme) (values 4 5)"), "4");
}

#[test]
fn the_values_of_a_run_are_a_list_that_the_host_can_split() {
    let mut chunks = Chunks::new(HEAP);
    let Outcome::Yielded(values) = chunks.load("(require scheme) (co/yield 1 2 3)") else { panic!("it yields") };
    let mut host = chunks.loader.runtime.host().expect("memory");
    let list = host.push_root(&values).expect("room");
    let mut items = Vec::new();
    for item in host.read_list(list).expect("a list") {
        items.push(host.read_root(&item).expect("the root").word().as_fixnum());
    }
    assert_eq!(items, [Some(1), Some(2), Some(3)]);
}

#[test]
fn a_run_ends_with_thousands_of_values() {
    let mut chunks = Chunks::new(HEAP);
    // More than the first stack of a coroutine holds.
    assert_eq!(chunks.last("(require scheme) (define (build n l) (if (= n 0) l (build (- n 1) (cons n l)))) (apply values (build 9000 '()))"), "1");
    let source = "(require scheme) (define (build n l) (if (= n 0) l (build (- n 1) (cons n l)))) (length (call-with-values (lambda () (apply co/yield (build 9000 '()))) list))";
    let Outcome::Yielded(values) = chunks.load(source) else { panic!("it yields") };
    assert!(chunks.text(&values).ends_with(" 8999 9000)"));
    let one = chunks.value("1");
    assert_eq!(chunks.resumed(&vec![&one; 5000]), "returned (5000)");
}

#[test]
fn forms_on_the_main_coroutine_cannot_yield() {
    let mut chunks = Chunks::new(HEAP);
    let loaded = chunks.loader.load("main", "(require scheme) (co/yield 1)");
    let Outcome::Raised(raised) = loaded else { panic!("{}", chunks.ended(&loaded)) };
    assert_eq!(chunks.loader.error_kind(&raised.value), "no-coroutine");
}

#[test]
fn a_suspended_load_survives_collections_and_other_loads() {
    let mut chunks = Chunks::new(SMALL_HEAP);
    let source = "(require scheme)
(define kept (list 1 (string-append \"a\" \"b\")))
(define got (co/yield kept))
(define (churn n) (if (= n 0) 0 (begin (make-vector 1000 n) (churn (- n 1)))))
(churn 5000)
(list kept got)";
    assert_eq!(chunks.yielded(source), "((1 \"ab\"))");
    for _ in 0..3 {
        chunks.value("(require scheme) (define (churn n) (if (= n 0) 0 (begin (make-vector 1000 n) (churn (- n 1))))) (churn 5000)");
        chunks.loader.runtime.collect().expect("a collection");
    }
    let text = chunks.value("(require scheme) (string-append \"c\" \"d\")");
    assert_eq!(chunks.resumed(&[&text]), "returned (((1 \"ab\") \"cd\"))");
}

#[test]
fn an_error_that_the_host_raises_reaches_the_guards_of_a_load() {
    let mut chunks = Chunks::new(HEAP);
    let error = chunks.value("(require scheme) (list 'timeout \"kv\")");
    // A guard catches it, and the load goes on: it can yield again, and ends as usual.
    let source = "(require scheme)
(define caught (guard (e (#t (list 'caught e))) (co/yield 1)))
(define again (co/yield caught))
(list caught again)";
    assert_eq!(chunks.yielded(source), "(1)");
    assert_eq!(chunks.resumed_error(&error), "yielded ((caught (timeout \"kv\")))");
    let five = chunks.value("5");
    assert_eq!(chunks.resumed(&[&five]), "returned (((caught (timeout \"kv\")) 5))");
}

#[test]
fn an_error_that_no_guard_catches_ends_the_load() {
    let mut chunks = Chunks::new(HEAP);
    let error = chunks.value("(require scheme) (list 'timeout \"kv\")");
    // The exits run, the form does not go on, and no later form runs.
    chunks.yielded(&format!("{WOUND} (note! 'later)"));
    assert_eq!(chunks.resumed_error(&error), "raised (timeout \"kv\")");
    assert_eq!(chunks.notes(), "(in inner out)");
    assert!(!chunks.suspended());
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
}

#[test]
fn an_error_needs_a_coroutine_that_can_go_on() {
    let mut chunks = Chunks::new(HEAP);
    let error = chunks.value("(require scheme) 'mine");
    // A new coroutine takes the error, and is free for a load after it.
    assert_eq!(chunks.resumed_error(&error), "raised mine");
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
    // One that ended refuses it, and so does the main one.
    let mut host = chunks.loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let main = host.main_coroutine().expect("room");
    let mut refused = Vec::new();
    for co in [&chunks.co, &main] {
        let Ok(Ended::Raised(raised)) = Ended::raise(&mut host, co, &error) else { panic!("it is refused") };
        refused.push(raised);
    }
    assert_eq!(Ended::raise(&mut host, &error, &error).err(), Some(Fault::WrongType));
    for raised in refused {
        assert_eq!(chunks.loader.error_kind(&raised.value), "not-pending");
    }
}

#[test]
fn a_reset_makes_a_coroutine_ready_for_the_next_load() {
    let mut chunks = Chunks::new(HEAP);
    // Before any load, twice in a row, after a yield, after a raise, and after a load that ended.
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.yielded("(require scheme) (co/yield 1)"), "(1)");
    assert_eq!(chunks.reset(), None);
    assert!(chunks.resumed(&[]).starts_with("raised "), "a reset coroutine has nothing to go on with");
    assert_eq!(chunks.last("(require scheme) (+ 1 2)"), "3");
    let loaded = chunks.load("(require scheme) (vector-ref (vector 1) 5)");
    assert!(matches!(loaded, Outcome::Raised(_)), "{}", chunks.ended(&loaded));
    // A load takes a coroutine that ended as it is.
    assert_eq!(chunks.last("(require scheme) (+ 1 3)"), "4");
}

#[test]
fn a_reset_runs_the_exits_of_a_suspended_load() {
    let mut chunks = Chunks::new(HEAP);
    chunks.yielded(WOUND);
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.notes(), "(in inner out)");
    // Nothing is left to exit.
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.notes(), "(in inner out)");
}

/// A program that adds a finalizer to the coroutine that it runs on, which notes what it gets.
const WATCHED: &str = "(require scheme log) (co/finally (co/running) (lambda got (note! got)))";

#[test]
fn finalizers_run_before_the_host_gets_the_outcome() {
    let mut chunks = Chunks::new(HEAP);
    // The program returns, raises, is resumed with an error, and is reset.
    assert_eq!(chunks.yielded(&format!("{WATCHED} (co/yield 1)")), "(1)");
    assert_eq!(chunks.notes(), "()");
    assert_eq!(chunks.resumed(&[]), "returned ()");
    assert_eq!(chunks.yielded(&format!("{WATCHED} (co/yield 2) (raise 'boom)")), "(2)");
    let Ended::Raised(raised) = chunks.resume(&[]).expect("the coroutine runs") else { panic!("nothing was raised") };
    assert_eq!(chunks.text(&raised.value), "boom");
    assert_eq!(chunks.yielded(&format!("{WATCHED} (co/yield 3)")), "(3)");
    let error = chunks.value("'stop");
    assert_eq!(chunks.resumed_error(&error), "raised stop");
    assert_eq!(chunks.yielded(&format!("{WATCHED} (co/yield 4)")), "(4)");
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.notes(), "((finished) (error boom) (error stop) (cancelled))");
    // The next program on the coroutine does not see them.
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
    assert_eq!(chunks.notes(), "((finished) (error boom) (error stop) (cancelled))");
}

/// The finalizer allocates enough to pause and collect, and the coroutine runs the new procedure after that, with its arguments.
#[test]
fn a_call_in_a_coroutine_with_finalizers_runs_them_first() {
    let mut chunks = Chunks::new(SMALL_HEAP);
    let pair = chunks.value("(require scheme log)
(define (churn n) (if (= n 0) 'churned (begin (make-vector 1000 n) (churn (- n 1)))))
(define co (make-coroutine void))
(co/finally co (lambda how (note! (list how (churn 20000)))))
(cons co (lambda (a b) (note! 'called) (co/yield b) a))");
    let failing = chunks.value("(require scheme) (define co (make-coroutine void)) (co/finally co (lambda how (raise 'refused))) (cons co (lambda () 1))");
    let mut runs = Vec::new();
    for (pair, args) in [(&pair, 2), (&failing, 0)] {
        let mut host = chunks.loader.runtime.host().expect("memory");
        host.set_fuel(FUEL).expect("a running runtime");
        let kept = host.push_string("a text that the run leaves alone").expect("room");
        let slot = host.push_root(pair).expect("room");
        let (co, procedure) = {
            let pair = host.base().view_cells::<Pair>(slot).expect("memory").expect("a pair");
            (pair.head().word(), pair.tail().word())
        };
        let co = host.root_word(co).expect("room");
        host.base_mut().pop_to(slot).expect("the top");
        host.base_mut().push_args(&[procedure]).expect("room");
        for number in 0..args {
            host.push_string(&format!("argument {number} of the call")).expect("room");
        }
        let ended = host.run_in_coroutine(&co, args).expect("the call runs");
        if let RunResult::Yielded(values) = &ended {
            assert_eq!((values.first(), values.len()), (slot, 1));
            assert_eq!(host.read_string(slot).expect("the value"), "argument 1 of the call");
            host.base_mut().pop_to(slot).expect("the top");
            let RunResult::Returned(values) = host.resume(&co, 0).expect("the coroutine runs") else { panic!("it returns") };
            assert_eq!(host.read_string(values.at(0).expect("a value")).expect("the value"), "argument 0 of the call");
            host.base_mut().pop_to(slot).expect("the top");
        }
        assert_eq!(host.base().stack_top(), Ok(slot), "nothing else is left");
        assert_eq!(host.read_string(kept).expect("the text"), "a text that the run leaves alone");
        runs.push(ended);
    }
    let RunResult::Raised(raised) = runs.pop().expect("two runs") else { panic!("the finalizer raises") };
    assert_eq!(chunks.text(&raised.value), "refused");
    assert_eq!(chunks.notes(), "(((cancelled) churned) called)");
}

/// The runs that the host refuses itself take their values off the stack too.
#[test]
fn a_refused_run_leaves_nothing_on_the_stack() {
    let mut chunks = Chunks::new(HEAP);
    let note = chunks.value("(require scheme log) (lambda args (note! 'other))");
    chunks.yielded(WOUND);
    let mut host = chunks.loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let top = host.push_root(&note).expect("room");
    host.push_root(&note).expect("room");
    assert_eq!(host.run_in_coroutine(&chunks.co, 1).err(), Some(Fault::Suspended));
    assert_eq!(host.base().stack_top(), Ok(top));
    host.push_root(&note).expect("room");
    assert_eq!(host.resume(&note, 1).err(), Some(Fault::WrongType));
    assert_eq!(host.base().stack_top(), Ok(top));
}

#[test]
fn a_call_pushes_the_procedure_and_its_arguments() {
    let mut chunks = Chunks::new(HEAP);
    let listed = chunks.value("(require scheme) (lambda args (cons (length args) (if (< (length args) 9) args '())))");
    let one = chunks.value("1");
    let two = chunks.value("(require scheme) (string-append \"tw\" \"o\")");
    let foreign = Chunks::new(HEAP).value("3");
    let mut host = chunks.loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let co = host.new_coroutine().expect("room");
    let main = host.main_coroutine().expect("room");
    let top = host.base().stack_top().expect("a stack");
    // The main segment has 2,048 slots, so the last call makes it grow.
    let many = vec![&one; 3_000];
    for (args, shown) in [(&[][..], "(0)"), (&[&one, &two], "(2 1 two)"), (&many, "(3000)")] {
        for co in [&main, &co] {
            let RunResult::Returned(values) = host.call(co, &listed, args).expect("a run") else { panic!("it returns") };
            assert_eq!((values.first(), values.len()), (top, 1));
            assert_eq!(host.print(values.first(), PrintMode::Display).as_deref(), Ok(shown));
            host.base_mut().pop_to(top).expect("the values");
        }
    }
    // A call that is refused leaves nothing on the stack.
    assert_eq!(host.call(&co, &listed, &[&one, &foreign]).err(), Some(Fault::WrongType));
    assert_eq!(host.call(&co, &one, &[&one]).err(), Some(Fault::WrongType));
    assert_eq!(host.call(&one, &listed, &[&one]).err(), Some(Fault::WrongType));
    assert_eq!(host.base().stack_top(), Ok(top));
}

#[test]
fn a_finalizer_that_the_host_waits_for_cannot_yield() {
    let mut chunks = Chunks::new(HEAP);
    let source = "(require scheme log) (co/finally (co/running) (lambda got (co/yield 'late))) (co/yield 1)";
    chunks.yielded(source);
    let ended = chunks.resumed(&[]);
    assert!(ended.contains("yield outside a coroutine"), "{ended}");
    // A reset reports what the finalizer raised, and the coroutine is ready all the same.
    chunks.yielded(source);
    assert!(chunks.reset().is_some());
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
}

#[test]
fn no_finalizer_runs_after_the_fuel_ran_out() {
    let mut chunks = Chunks::new(HEAP);
    let source = format!("{WATCHED} (define (spin n) (spin (+ n 1))) (spin 0)");
    assert_eq!(chunks.try_load(&source, 1 << 20).err(), Some(Fault::OutOfFuel));
    assert_eq!(chunks.notes(), "()");
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.notes(), "()");
}

#[test]
fn a_load_leaves_a_suspended_coroutine_as_it_is() {
    let mut chunks = Chunks::new(HEAP);
    chunks.yielded(WOUND);
    assert_eq!(chunks.try_load("(require scheme log) (note! 'ran)", FUEL).err(), Some(Fault::Suspended));
    assert!(matches!(chunks.load("(require scheme) (nowhere)"), Outcome::Failed(_)));
    assert_eq!(chunks.notes(), "(in)");
    assert!(chunks.resumed(&[]).starts_with("returned"));
    assert_eq!(chunks.notes(), "(in resumed inner out)");
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
    // A reset makes it free too.
    chunks.yielded(WOUND);
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.last("(require scheme log) (length (notes))"), "7");
}

#[test]
fn a_load_runs_no_form() {
    let mut chunks = Chunks::new(HEAP);
    let libraries = chunks.loader.libraries.clone();
    let source = "(require scheme log) (define-syntax made (lambda (stx) (syntax 7))) (note! 'ran) (define kept (made)) kept";
    let procedure = {
        let mut host = chunks.loader.runtime.host().expect("memory");
        host.set_fuel(FUEL).expect("a running runtime");
        let libraries = host.push_root(&libraries).expect("room");
        let top = host.base().stack_top().expect("the top");
        // A load that fails leaves nothing on the stack, and one that does not leaves the procedure.
        let failed = host.load("main", &[("main", "(require scheme) (nowhere)")], libraries, &[]).expect("the load runs");
        assert!(matches!(failed, Loaded::Failed(_)));
        assert_eq!(host.base().stack_top(), Ok(top));
        let loaded = host.load("main", &[("main", source)], libraries, &[]).expect("the load runs");
        let Loaded::Compiled(chunk) = loaded else { panic!("{loaded:?}") };
        assert_eq!((chunk.procedure, host.base().stack_top()), (top, Ok(top.above(1))));
        host.root_slot(chunk.procedure).expect("room")
    };
    assert_eq!(chunks.notes(), "()");
    // The procedure can run later, after a collection.
    chunks.loader.runtime.collect().expect("a collection");
    let values = {
        let mut host = chunks.loader.runtime.host().expect("memory");
        host.set_fuel(FUEL).expect("a running runtime");
        let procedure = host.push_root(&procedure).expect("room");
        let Ended::Returned(values) = Ended::call(&mut host, &chunks.co, procedure, &[]).expect("the forms run") else { panic!("they return") };
        values
    };
    assert_eq!(chunks.text(&values), "(7)");
    assert_eq!(chunks.notes(), "(ran)");
}

#[test]
fn a_suspended_coroutine_runs_no_other_procedure() {
    let mut chunks = Chunks::new(HEAP);
    let note = chunks.value("(require scheme log) (lambda () (note! 'other))");
    chunks.yielded(WOUND);
    {
        let mut host = chunks.loader.runtime.host().expect("memory");
        host.set_fuel(FUEL).expect("a running runtime");
        let note = host.push_root(&note).expect("room");
        let top = host.base().stack_top();
        assert_eq!(Ended::call(&mut host, &chunks.co, note, &[]).err(), Some(Fault::Suspended));
        assert_eq!(host.base().stack_top(), top);
    }
    assert_eq!(chunks.notes(), "(in)");
    assert!(chunks.resumed(&[]).starts_with("returned"));
    assert_eq!(chunks.notes(), "(in resumed inner out)");
}

#[test]
fn a_coroutine_is_suspended_only_between_a_yield_and_its_end() {
    let mut chunks = Chunks::new(HEAP);
    assert!(!chunks.suspended());
    chunks.yielded("(require scheme) (co/yield 1) (co/yield 2)");
    assert!(chunks.suspended());
    assert_eq!(chunks.resumed(&[]), "yielded (2)");
    assert!(chunks.suspended());
    assert!(chunks.resumed(&[]).starts_with("returned"));
    assert!(!chunks.suspended());
    chunks.yielded("(require scheme) (co/yield 1)");
    assert_eq!(chunks.reset(), None);
    assert!(!chunks.suspended());
    let main = {
        chunks.loader.runtime.host().expect("memory").main_coroutine().expect("room")
    };
    chunks.co = main;
    assert!(!chunks.suspended());
}

#[test]
fn an_exit_that_raises_is_reported_and_the_coroutine_is_reset() {
    let mut chunks = Chunks::new(HEAP);
    let source = "(require scheme log)
(dynamic-wind void (lambda () (dynamic-wind void (lambda () (co/yield 1)) (lambda () (raise 'exit)))) (lambda () (note! 'out)))";
    chunks.yielded(source);
    assert_eq!(chunks.reset().as_deref(), Some("exit"));
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
    assert_eq!(chunks.notes(), "(out)");
}

#[test]
fn a_coroutine_that_a_limit_stopped_can_be_reset() {
    let mut chunks = Chunks::new(SMALL_HEAP);
    let spin = "(require scheme) (define (spin n) (spin (+ n 1))) (spin 0)";
    let fill = "(require scheme) (define (build n l) (if (= n 0) l (build (- n 1) (cons n l)))) (length (build 100000000 '()))";
    let cases = [(spin, 1 << 20, Fault::OutOfFuel), (fill, FUEL, Fault::OutOfMemory)];
    for (index, (source, fuel, fault)) in cases.into_iter().cycle().take(4).enumerate() {
        if index >= 2 {
            chunks.loader.options.tier = crate::host::Tier::Bytecode;
        }
        assert_eq!(chunks.try_load(source, fuel).err(), Some(fault));
        assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2", "{source}");
        assert_eq!(chunks.try_load(source, fuel).err(), Some(fault));
        assert_eq!(chunks.reset(), None);
        assert_eq!(chunks.yielded("(require scheme) (co/yield 1)"), "(1)", "{source}");
        assert_eq!(chunks.resumed(&[]), "returned ()", "{source}");
    }
}

#[test]
fn an_exit_that_runs_out_of_fuel_stops_the_reset() {
    let mut chunks = Chunks::new(HEAP);
    chunks.yielded("(require scheme) (define (spin n) (spin (+ n 1))) (dynamic-wind void (lambda () (co/yield 1)) (lambda () (spin 0)))");
    let stopped = {
        let mut host = chunks.loader.runtime.host().expect("memory");
        host.set_fuel(1 << 16).expect("a running runtime");
        host.reset(&chunks.co).err()
    };
    assert_eq!(stopped, Some(Fault::OutOfFuel));
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
}

#[test]
fn only_a_coroutine_that_does_not_run_resets() {
    let mut chunks = Chunks::new(HEAP);
    let number = chunks.value("5");
    let mut host = chunks.loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let main = host.main_coroutine().expect("room");
    assert_eq!(host.reset(&main).err(), Some(Fault::WrongType));
    assert_eq!(host.reset(&number).err(), Some(Fault::WrongType));
    assert_eq!(Ended::resume(&mut host, &number, &[]).err(), Some(Fault::WrongType));
    assert!(matches!(Ended::resume(&mut host, &main, &[]), Ok(Ended::Raised(_))));
    let libraries = host.push_table().expect("room");
    assert_eq!(Ended::call(&mut host, &number, libraries, &[]).err(), Some(Fault::WrongType));
    // The main coroutine is the same object each time.
    let again = host.main_coroutine().expect("room");
    assert_eq!(host.read_root(&main).expect("the root").word(), host.read_root(&again).expect("the root").word());
}

#[test]
fn each_form_bounds_the_continuations_that_it_captures() {
    // `k` holds the rest of the second form only. The third form calls it, and the load then goes on after the third form.
    let source = "(require scheme log)
(define k #f)
(note! (+ 1 (call/cc (lambda (c) (set! k c) 1))))
(define n (length (notes)))
(if (< n 3) (k (* 10 n)) (note! 'done))
(note! 'last)
(notes)";
    let mut chunks = Chunks::new(HEAP);
    let on_main = chunks.value(source);
    assert_eq!(chunks.text(&on_main), "(2 11 last)");
    let mut chunks = Chunks::new(HEAP);
    assert_eq!(chunks.last(source), "(2 11 last)");
}

#[test]
fn marks_and_winders_of_a_form_end_with_it() {
    let source = "(require scheme)
(define (id x) x)
(call-with-mark 'key 1 (lambda () (id 2)))
(define after (mark-value 'key 'none))
(define inside (call-with-mark 'key 1 (lambda () (mark-value 'key 'none))))
(co/yield after inside)
(mark-value 'key 'none)";
    let mut chunks = Chunks::new(HEAP);
    assert_eq!(chunks.yielded(source), "(none 1)");
    assert_eq!(chunks.resumed(&[]), "returned (none)");
}

#[test]
fn winders_that_a_form_left_installed_end_with_it() {
    let mut chunks = Chunks::new(HEAP);
    let source = "(require scheme log)
(rg/intr set-winders! (rg/intr cons (rg/intr make-winder void (lambda () (note! 'left))) (rg/intr winders)))
(co/yield 1)";
    assert_eq!(chunks.yielded(source), "(1)");
    assert_eq!(chunks.reset(), None);
    assert_eq!(chunks.notes(), "()");
}

#[test]
fn any_number_of_forms_runs_in_constant_stack() {
    let mut chunks = Chunks::new(HEAP);
    let mut used = Vec::new();
    for count in [2, 500] {
        chunks.yielded(&format!("(require scheme) {} (co/yield 1)", "(void) (values 1 2)".repeat(count)));
        let host = chunks.loader.runtime.host().expect("memory");
        let co = host.read_root(&chunks.co).expect("the root");
        used.push(co.view_cells::<WasmCoroutine>().expect("memory").expect("a coroutine").top());
        assert_eq!(chunks.reset(), None);
    }
    assert_eq!(used[0], used[1]);
}

#[test]
fn a_program_can_call_the_procedure_of_a_load() {
    let mut chunks = Chunks::new(HEAP);
    let caller = "(require scheme)
(define (call-it run) (+ 1 (run)))
(call-with-mark 'key 7 (lambda () (call-it (co/yield))))";
    // Each form sees the marks of the caller, as any procedure does.
    let run = chunks.loader.procedure("inner", "(require scheme) (define seen (mark-value 'key 0)) (+ seen (mark-value 'key 0))");
    chunks.yielded(caller);
    assert_eq!(chunks.resumed(&[&run]), "returned (15)");
    // The calls below the forms are in the traceback.
    let run = chunks.loader.procedure("inner", "(require scheme) (define before 1) (+ 1 (vector-ref (vector 1) 5))");
    chunks.yielded(caller);
    let report = chunks.resumed(&[&run]);
    assert!(report.starts_with("raised") && report.contains("inner:1") && report.contains("call-it"), "{report}");
}

#[test]
fn a_raise_on_a_coroutine_has_the_traceback_that_it_has_on_the_main_one() {
    let source = "(require scheme)
(define (inner x) (vector-ref x 9))
(define (outer x) (+ 1 (inner x)))
(define before 1)
(outer (vector 1))
(define later 2)";
    let mut chunks = Chunks::new(HEAP);
    let Outcome::Raised(on_main) = chunks.loader.load("main", source) else { panic!("it raises") };
    let on_main = chunks.loader.report(&on_main);
    let Outcome::Raised(raised) = chunks.load(source) else { panic!("it raises") };
    assert_eq!(chunks.loader.report(&raised), on_main);
    assert!(on_main.contains("main:3") && on_main.contains("main:5"), "{on_main}");
}

#[test]
fn a_program_can_start_coroutines_from_a_form_that_yields() {
    let source = "(require scheme)
(define inner (make-coroutine (lambda (x) (co/yield (* x 2)) 'end)))
(define first (co/resume inner 21))
(define given (co/yield first))
(list first given (co/resume inner) (eq? (co/running) inner))";
    let mut chunks = Chunks::new(HEAP);
    assert_eq!(chunks.yielded(source), "(42)");
    let seven = chunks.value("7");
    assert_eq!(chunks.resumed(&[&seven]), "returned ((42 7 end #f))");
}

#[test]
fn two_loads_take_turns() {
    let mut chunks = Chunks::new(HEAP);
    let source = "(require scheme log) (note! 'start) (co/yield) (note! 'end)";
    assert_eq!(chunks.yielded(source), "()");
    let other = {
        chunks.loader.runtime.host().expect("memory").new_coroutine().expect("room")
    };
    let first = std::mem::replace(&mut chunks.co, other);
    assert_eq!(chunks.yielded("(require scheme log) (note! 'other) (co/yield) (note! 'other-end)"), "()");
    let other = std::mem::replace(&mut chunks.co, first);
    assert!(chunks.resumed(&[]).starts_with("returned"));
    chunks.co = other;
    assert!(chunks.resumed(&[]).starts_with("returned"));
    assert_eq!(chunks.notes(), "(start other end other-end)");
}

/// A built-in operation spends the last of the fuel, so nothing is left to unwind the run with.
#[test]
fn a_run_that_ends_inside_a_built_in_operation_leaves_its_coroutine_usable() {
    let mut chunks = Chunks::new(HEAP);
    let list = "(vector->list (make-vector 5000 0))";
    let compares = format!("(require scheme) (define a {list}) (define b {list}) (define (spin) (equal? a b) (spin)) (spin)");
    assert_eq!(chunks.try_load(&compares, 1 << 20).err(), Some(Fault::OutOfFuel));
    assert_eq!(chunks.last("(require scheme) (+ 1 1)"), "2");
}
