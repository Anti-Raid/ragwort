//! Host functions that yield, to whoever resumed the coroutine or to the host.

use crate::host::{CompilerOptions, Root};
use crate::host::support::Outcome;

use super::nested::nested;
use super::*;

/// Pushes the arguments again, above something that is not yielded.
fn again(host: &mut Host<'_>, args: Args) -> Result<u32, Fault> {
    host.push_string("not yielded")?;
    for index in 0..args.len() {
        host.base_mut().push_slot(args.at(index)?)?;
    }
    Ok(args.len())
}

/// `(ask value ...)`: yields the values to the host.
fn ask(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    Ok(Reply::HostYield { nargs: again(host, args)? })
}

/// `(give value ...)`: yields the values as `co/yield` does.
fn give(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    Ok(Reply::Yield { nargs: again(host, args)? })
}

/// `(ask-args value ...)`: yields the slots of the arguments themselves.
fn ask_args(_host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    Ok(Reply::HostYield { nargs: args.len() })
}

fn too_many(_host: &mut Host<'_>, _args: Args) -> Result<Reply, Failure> {
    Ok(Reply::HostYield { nargs: 1 << 20 })
}

fn yields(functions: &mut HostFunctions) {
    functions.define("ask", Arity::AtLeast(0), stack(ask));
    functions.define("ask/0", Arity::Exactly(0), stack(ask));
    functions.define("ask/1", Arity::Exactly(1), stack(ask));
    functions.define("ask/3", Arity::Exactly(3), stack(ask));
    functions.define("give", Arity::AtLeast(0), stack(give));
    functions.define("give/0", Arity::Exactly(0), stack(give));
    functions.define("give/1", Arity::Exactly(1), stack(give));
    functions.define("give/3", Arity::Exactly(3), stack(give));
    functions.define("ask-args", Arity::AtLeast(0), stack(ask_args));
    functions.define("ask-args/3", Arity::Exactly(3), stack(ask_args));
    functions.define("too-many", Arity::Exactly(0), stack(too_many));
}

/// A runtime with a coroutine that the host runs programs on, each call with a `Host` of its own.
pub struct Waits {
    pub loader: Loader,
    co: Root,
}

impl Waits {
    fn new() -> Self {
        Self::with(CompilerOptions::DEFAULT)
    }

    /// Returns a runtime whose libraries and programs are compiled with `options`.
    pub fn with(options: CompilerOptions) -> Self {
        let mut loader = Loader::over(start(HEAP, &[yields, nested, more]).expect("the runtime starts"));
        loader.options = options;
        loader.add_scheme();
        let co = {
            loader.runtime.host().unwrap().new_coroutine().unwrap()
        };
        Self { loader, co }
    }

    /// Loads `body` with Scheme's libraries on the coroutine, and returns how that ended.
    pub fn load(&mut self, body: &str) -> String {
        let source = format!("(require scheme) {body}");
        let ended = match self.loader.load_on("main", &[("main", &source)], &[], &self.co, FUEL).expect("the load runs") {
            Outcome::Ran { last, .. } => ("ran", last),
            Outcome::Yielded(values) => ("yielded", values),
            Outcome::HostYielded(values) => ("asked", values),
            Outcome::Raised(raised) => ("raised", raised.value),
            Outcome::Failed(error) => panic!("{}", self.loader.problem(&error)),
        };
        self.told(ended)
    }

    /// Goes on with the coroutine, whose call returns the values that `values` returns.
    pub fn resume(&mut self, values: &str) -> String {
        let list = self.loader.last(&format!("(require scheme) (call-with-values (lambda () {values}) list)"));
        let resumed = {
            let mut host = self.loader.runtime.host().unwrap();
            host.set_fuel(FUEL).unwrap();
            let list = host.push_root(&list).unwrap();
            let values = host.read_list(list).unwrap();
            let values: Vec<&Root> = values.iter().collect();
            Ended::resume(&mut host, &self.co, &values).expect("the coroutine runs")
        };
        self.resumed(resumed)
    }

    /// Goes on with the coroutine by raising the value of `error`.
    pub fn resume_error(&mut self, error: &str) -> String {
        let error = self.loader.last(&format!("(require scheme) {error}"));
        let resumed = {
            let mut host = self.loader.runtime.host().unwrap();
            host.set_fuel(FUEL).unwrap();
            Ended::raise(&mut host, &self.co, &error).expect("the coroutine runs")
        };
        self.resumed(resumed)
    }

    fn resumed(&mut self, resumed: Ended) -> String {
        let ended = match resumed {
            Ended::Returned(values) => ("returned", values),
            Ended::Yielded(values) => ("yielded", values),
            Ended::HostYielded(values) => ("asked", values),
            Ended::Raised(raised) => ("raised", raised.value),
        };
        self.told(ended)
    }

    fn told(&mut self, (how, value): (&str, Root)) -> String {
        format!("{how} {}", self.loader.print(&value, PrintMode::Write))
    }

    pub fn reset(&mut self) {
        assert!(!self.reset_raises());
    }

    /// Resets the coroutine, and returns whether something that ran because of it raised.
    fn reset_raises(&mut self) -> bool {
        let mut host = self.loader.runtime.host().unwrap();
        host.set_fuel(FUEL).unwrap();
        host.reset(&self.co).unwrap().is_some()
    }
}

const KIND: &str = "(define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))";

/// Through typed imports and through `host_call`, with every number of values both ways.
#[test]
fn values_go_to_the_host_and_back() {
    let mut waits = Waits::new();
    for name in ["ask", "give"] {
        let how = if name == "ask" { "asked" } else { "yielded" };
        for (call, shown) in [("", "()"), (" 'a", "(a)"), (" 'a \"b\" 3", "(a \"b\" 3)")] {
            let count = shown.split_whitespace().filter(|part| *part != "()").count();
            for callee in [name.to_string(), format!("{name}/{count}")] {
                let source = format!("(define kept \"kept\") (define got (call-with-values (lambda () (rg/host {callee}{call})) list)) (list kept got)");
                for (sent, got) in [("(values)", "()"), ("'x", "(x)"), ("(values 1 '(2) 3)", "(1 (2) 3)")] {
                    assert_eq!(waits.load(&source), format!("{how} {shown}"), "{callee}");
                    assert_eq!(waits.resume(sent), format!("returned ((\"kept\" {got}))"), "{callee}");
                }
            }
        }
    }
    for callee in ["ask-args", "ask-args/3"] {
        assert_eq!(waits.load(&format!("(rg/host {callee} 1 2 3)")), "asked (1 2 3)");
        assert_eq!(waits.resume("5"), "returned (5)");
        assert_eq!(waits.load(&format!("(define kept \"kept\") (list kept (rg/host/apply {callee} 1 '(2 3)))")), "asked (1 2 3)");
        assert_eq!(waits.resume("5"), "returned ((\"kept\" 5))");
    }
}

/// The script that resumed the inner coroutine sees nothing of the wait.
#[test]
fn a_host_yield_passes_the_scripts_between() {
    let mut waits = Waits::new();
    let source = "(define (user id) (rg/host ask/1 id))
        (define users (make-coroutine (lambda (own)
          (co/yield (list own (user 1)))
          (co/yield (list own (user 2)))
          'end)))
        (define middle (make-coroutine (lambda () (let ((a (co/resume users \"own\"))) (co/yield a) (co/resume users)))))
        (let* ((first (co/resume middle)) (second (co/resume middle))) (list first second (co/resume users)))";
    assert_eq!(waits.load(source), "asked (1)");
    assert_eq!(waits.resume("\"Ann\""), "asked (2)");
    assert_eq!(waits.resume("\"Bo\""), "returned (((\"own\" \"Ann\") (\"own\" \"Bo\") end))");
    // The other yield goes to the script.
    let source = "(define lines (make-coroutine (lambda () (list 'sent (rg/host give 1 \"one\") (rg/host give/1 2)))))
        (let*-values (((left line) (co/resume lines)) ((last) (co/resume lines 'a))) (list left line last (co/resume lines 'b)))";
    assert_eq!(waits.load(source), "ran (1 \"one\" 2 (sent a b))");
}

#[test]
fn an_error_is_raised_at_the_call() {
    let mut waits = Waits::new();
    for (body, shown) in [
        ("(guard (e (#t (list 'caught e))) (rg/host ask/1 1))", "returned ((caught late))"),
        ("(guard (e (#t (list 'caught e))) (rg/host ask 1))", "returned ((caught late))"),
        ("(guard (e (#t (list 'caught e))) (list (rg/host ask/1 1)))", "returned ((caught late))"),
        ("(define (f) (rg/host ask/1 1)) (guard (e (#t (list 'caught e))) (f))", "returned ((caught late))"),
        ("(define co (make-coroutine (lambda () (rg/host ask/1 1)))) (guard (e (#t (list 'outer e))) (co/resume co))", "returned ((outer late))"),
        ("(rg/host ask/1 1)", "raised late"),
    ] {
        assert_eq!(waits.load(body), "asked (1)");
        assert_eq!(waits.resume_error("'late"), shown, "{body}");
    }
    assert_eq!(waits.load("(guard (e (#t (list 'caught e))) (rg/host give/1 1))"), "yielded (1)");
    assert_eq!(waits.resume_error("'late"), "returned ((caught late))");
}

#[test]
fn a_yield_that_nothing_can_take_raises() {
    let mut waits = Waits::new();
    for name in ["ask", "ask/1", "give", "give/1"] {
        // On the main coroutine.
        assert_eq!(waits.loader.shows(&format!("{KIND} (kind (lambda () (rg/host {name} 1)))")), "no-coroutine", "{name}");
        let closing = format!(
            "{KIND} (define seen #f) (define co (make-coroutine (lambda () (dynamic-wind void co/yield (lambda () (set! seen (kind (lambda () (rg/host {name} 1)))))))))
             (co/resume co) (co/close co) seen"
        );
        assert_eq!(waits.load(&closing), "ran not-pending", "{name}");
        // The one that is closing waits for the one that asks.
        let between = format!(
            "{KIND} (define seen #f) (define (go) (co/resume (make-coroutine (lambda () (kind (lambda () (rg/host {name} 1)))))))
             (define co (make-coroutine (lambda () (dynamic-wind void co/yield (lambda () (set! seen (go)))))))
             (co/resume co) (co/close co) seen"
        );
        let shown = if name.starts_with("ask") { "ran not-pending" } else { "ran 1" };
        assert_eq!(waits.load(&between), shown, "{name}");
    }
    // A coroutine that the main one resumed can yield to it, and has no host to ask.
    let source = format!("{KIND} (define co (make-coroutine (lambda () (rg/host give 'given) (kind (lambda () (rg/host ask 1)))))) (list (co/resume co) (co/resume co))");
    assert_eq!(waits.loader.shows(&source), "(given no-coroutine)");
    assert_eq!(waits.load(&format!("{KIND} (kind (lambda () (rg/host too-many)))")), "ran out-of-range");
}

/// A host function that runs code gets what that code asks the host, and its own coroutine goes on.
#[test]
fn a_host_yield_stops_at_the_innermost_host() {
    let mut waits = Waits::new();
    let source = "(define (deep) (co/resume (make-coroutine (lambda () (list 'got (rg/host ask 'inner))))))
        (define co (make-coroutine void))
        (define outer (make-coroutine (lambda (kept)
          (let* ((first (rg/host run-in co deep)) (own (rg/host ask 'outer)))
            (list kept first own (rg/host resume co own))))))
        (co/resume outer \"kept\")";
    assert_eq!(waits.load(source), "asked (outer)");
    assert_eq!(waits.resume("'answer"), "returned ((\"kept\" (\"host-yielded\" inner) answer (\"returned\" (got answer))))");
    // Also on the main coroutine, where the outer code could not ask.
    let source = "(define (deep) (co/resume (make-coroutine (lambda () (list (rg/host ask 1 2) (rg/host give 3))))))
        (define co (make-coroutine void))
        (define a (rg/host run-in co deep)) (define b (rg/host resume co 'x)) (list a b)";
    assert_eq!(waits.loader.shows(source), "((\"host-yielded\" 1 2) (\"returned\" 3))");
    // A later run goes on with what a host function started.
    let source = "(provide co) (define co (make-coroutine void)) (rg/host run-in co (lambda () (list (rg/host ask 'early))))";
    assert_eq!(waits.load(source), "ran (\"host-yielded\" early)");
    let source = "(define co (make-coroutine void)) (rg/host load co \"(list0 (rg/host ask 1))\")";
    assert_eq!(waits.loader.shows(source), "\"undefined identifier\"");
    let source = "(define co (make-coroutine void)) (define first (rg/host load co \"(rg/intr cons 1 (rg/host ask 2))\")) (list first (rg/host resume co 3))";
    assert_eq!(waits.loader.shows(source), "((\"host-yielded\" 2) (\"returned\" (1 . 3)))");
}

#[test]
fn compile_time_code_cannot_yield() {
    let mut waits = Waits::new();
    for name in ["ask", "give"] {
        let transformer = format!("(define-syntax made (lambda (stx) (rg/host {name} 1) stx)) (made)");
        let body = format!("(define-syntax made (begin (rg/host {name} 1) (lambda (stx) stx)))");
        for source in [transformer, body] {
            let source = format!("(require scheme) {source}");
            let loaded = waits.loader.load_on("main", &[("main", &source)], &[], &waits.co, FUEL).expect("the load runs");
            let Outcome::Failed(error) = loaded else { panic!("{source}") };
            assert!(waits.loader.problem(&error).message.contains("macro transformer failed"), "{source}");
        }
        // It can run code that does.
        let source = "(define-syntax made (lambda (stx) (datum->syntax stx (list 'quote (rg/host run-new (lambda () (rg/host ask 1))))))) (made)";
        assert_eq!(waits.load(source), "ran (\"host-yielded\" 1)");
    }
}

/// Everything may move between the runs, at each load of [`Waits::resume`] and at each collection.
#[test]
fn what_a_waiting_coroutine_holds_lives_through_collections() {
    let mut waits = Waits::new();
    let source = "(define (churn n) (if (= n 0) 'done (begin (make-vector 1000 n) (churn (- n 1)))))
        (define inner (make-coroutine (lambda (own) (let ((got (rg/host ask (list own \"asked\")))) (churn 3000) (list own got)))))
        (define (f kept) (let ((got (co/resume inner (string-append \"o\" \"wn\")))) (churn 3000) (list kept got)))
        (f (string-append \"ke\" \"pt\"))";
    assert_eq!(waits.load(source), "asked ((\"own\" \"asked\"))");
    waits.loader.runtime.collect().unwrap();
    waits.loader.shows("(define (churn n) (if (= n 0) 'done (begin (make-vector 1000 n) (churn (- n 1))))) (churn 5000)");
    waits.loader.runtime.collect().unwrap();
    assert_eq!(waits.resume("(list \"the\" \"user\")"), "returned ((\"kept\" (\"own\" (\"the\" \"user\"))))");
}

/// The marks, the winders and the continuations of each coroutine are its own.
#[test]
fn the_control_state_waits_too() {
    let mut waits = Waits::new();
    let source = "(define seen '()) (define (note x) (set! seen (cons x seen)))
        (define (wound name thunk) (call-with-mark 'key name (lambda () (dynamic-wind (lambda () (note (list 'in name))) thunk (lambda () (note (list 'out name)))))))
        (define inner (make-coroutine (lambda () (wound 'inner (lambda ()
          (let ((got (call/cc (lambda (k) (k (rg/host ask 1)))))) (list got (mark-value 'key 'none) (call/ec (lambda (k) (rg/host ask 2) (k 'left))))))))))
        (define shown (wound 'outer (lambda () (let ((got (co/resume inner))) (list got (mark-value 'key 'none))))))
        (list shown (reverse seen))";
    assert_eq!(waits.load(source), "asked (1)");
    assert_eq!(waits.loader.shows("(mark-value 'key 'none)"), "none");
    assert_eq!(waits.resume("'x"), "asked (2)");
    let shown = "returned ((((x inner left) outer) ((in outer) (in inner) (out inner) (out outer))))";
    assert_eq!(waits.resume("'y"), shown);
}

/// A host function gets a host yield inside the marks and the winders of its caller, which are there again after it.
#[test]
fn the_control_state_of_a_function_that_gets_a_host_yield_is_kept() {
    let mut waits = Waits::new();
    let source = "(define seen '()) (define (note x) (set! seen (cons x seen)))
        (define (wound name thunk) (call-with-mark 'key name (lambda () (dynamic-wind void thunk (lambda () (note name))))))
        (define co (make-coroutine void))
        (define (inner) (wound 'inner (lambda () (rg/host ask 1) (mark-value 'key 'none))))
        (define (outer) (wound 'outer (lambda ()
          (let* ((a (rg/host run-in co inner)) (own (mark-value 'key 'none)))
            (note 'between)
            (list a own (call/ec (lambda (k) (wound 'left (lambda () (k (mark-value 'key 'none)))))) (rg/host resume co) (mark-value 'key 'none))))))
        (define shown (co/resume (make-coroutine outer)))
        (list shown (reverse seen))";
    let shown = "(((\"host-yielded\" 1) outer left (\"returned\" inner) outer) (between left inner outer))";
    assert_eq!(waits.loader.shows(source), shown);
}

/// The coroutines of a chain end from the inside out.
#[test]
fn a_reset_ends_the_whole_chain() {
    let mut waits = Waits::new();
    let source = "(provide note! seen) (define all '()) (define (note! x) (set! all (cons x all))) (define (seen) (reverse all))";
    waits.loader.add("log", &format!("(require scheme) {source}"));
    let source = "(require log)
        (define inner (make-coroutine (lambda () (rg/host ask 1))))
        (co/finally inner (lambda (how . values) (note! (list 'inner how))))
        (dynamic-wind void (lambda () (co/resume inner)) (lambda () (note! 'exit)))";
    assert_eq!(waits.load(source), "asked (1)");
    waits.reset();
    assert_eq!(waits.loader.shows("(require log) (seen)"), "((inner cancelled) exit)");
    assert_eq!(waits.load("'free"), "ran free");
}

/// `(chain outer middle inner)` runs three coroutines, one inside the other, and the innermost asks the host. Each has a finalizer and an
/// `after`, which calls the procedure given for it. `states` has their states at the end.
pub const CHAIN: &str = "(require scheme) (provide note! seen kind chain states made)
    (define all '()) (define (note! x) (set! all (cons x all))) (define (seen) (reverse all))
    (define (kind thunk) (guard (e (#t (if (error-object? e) (error-object-kind e) (list 'raised e)))) (thunk)))
    (define made '())
    (define (part name after body)
      (define co (make-coroutine (lambda ()
        (guard (e (#t (note! (list 'caught name)))) (dynamic-wind (lambda () (note! (list 'in name))) body (lambda () (note! (list 'out name)) (after)))))))
      (co/finally co (lambda how (note! (cons name how)))) (set! made (cons co made)) co)
    (define (chain outer middle inner)
      (define third (part 'c inner (lambda () (rg/host ask 1))))
      (define second (part 'b middle (lambda () (co/resume third) (note! 'not-reached))))
      (define first (part 'a outer (lambda () (co/resume second) (note! 'not-reached))))
      (co/resume first))
    (define (states) (map co/status made))";

/// Asks the host inside three coroutines, and resets the one that the host runs. Returns whether that raised, and what the coroutines
/// did after they started.
pub fn unwound(mut waits: Waits, afters: &str) -> (bool, String) {
    waits.loader.add("chained", CHAIN);
    assert_eq!(waits.load(&format!("(require chained) (chain {afters})")), "asked (1)");
    let raised = waits.reset_raises();
    (raised, waits.loader.shows("(require chained) (list (list-tail (seen) 3) (states))"))
}

#[test]
fn a_reset_unwinds_the_chain_from_the_inside() {
    // The `after`s of each coroutine run before its finalizers, and all of that before the next one out ends.
    let all = "(((out c) (c cancelled) (out b) (b cancelled) (out a) (a cancelled)) (dead dead dead))";
    assert_eq!(unwound(Waits::new(), "void void void"), (false, all.to_string()));
    // An `after` that raises fails its coroutine, and the raise ends the ones around it.
    let failed = "(((out c) (c error x) (out b) (b error x) (out a) (a error x)) (error error error))";
    assert_eq!(unwound(Waits::new(), "void void (lambda () (raise 'x))"), (true, failed.to_string()));
    let later = "(((out c) (c cancelled) (out b) (b error y) (out a) (a error y)) (error error dead))";
    assert_eq!(unwound(Waits::new(), "void (lambda () (raise 'y)) void"), (true, later.to_string()));
    // Nothing on the way can wait or yield.
    let refused = "(((out c) (kind not-pending) (kind not-pending) (c cancelled) (out b) (kind not-pending) (b cancelled) (out a) (a cancelled)) (dead dead dead))";
    let afters = "void (lambda () (note! (list 'kind (kind (lambda () (rg/host ask 1)))))) (lambda () (note! (list 'kind (kind co/yield))) (note! (list 'kind (kind (lambda () (rg/host ask 1))))))";
    assert_eq!(unwound(Waits::new(), afters), (false, refused.to_string()));
}

/// A program can close a chain that waits too, and gets what an `after` raised.
#[test]
fn a_program_closes_a_chain() {
    let mut waits = Waits::new();
    waits.loader.add("chained", CHAIN);
    let source = "(require chained) (define co (make-coroutine void)) (rg/host run-in co (lambda () (chain void void (lambda () (raise 'x)))))
        (list (kind (lambda () (co/close co))) (co/status co) (states) (length (rg/intr winders)))";
    assert_eq!(waits.loader.shows(source), "((raised x) error (error error error) 0)");
    // A reset gives only the outer coroutine its new body, also when it raises.
    for (inner, raised) in [("void", "#t"), ("(lambda () (raise 'x))", "(raised x)")] {
        waits.loader.add("chained", CHAIN);
        let source = format!(
            "(require chained) (define co (make-coroutine void)) (rg/host run-in co (lambda () (chain void void {inner})))
            (define reset (kind (lambda () (eq? co (co/reset co (lambda () 'new))))))
            (list reset (co/status co) (co/resume co) (map (lambda (state) (eq? state 'pending)) (states)))"
        );
        assert_eq!(waits.loader.shows(&source), format!("({raised} pending new (#f #f #f))"));
    }
}

/// Only the coroutine that the host resumed goes on. One inside it cannot be taken out of the chain.
#[test]
fn a_coroutine_inside_the_chain_is_not_free() {
    let mut waits = Waits::new();
    waits.loader.add("shared", "(require scheme) (provide inner) (define inner (make-coroutine (lambda (own) (list own (rg/host ask 1)))))");
    assert_eq!(waits.load("(require shared) (list 'outer (co/resume inner \"own\"))"), "asked (1)");
    let tries = format!(
        "(require shared) {KIND}
         (define (shape ran) (list (car ran) (error-object-kind (cadr ran))))
         (list (kind (lambda () (co/resume inner 5))) (kind (lambda () (co/resume-error inner 5))) (kind (lambda () (co/close inner)))
               (kind (lambda () (co/reset inner void))) (shape (rg/host resume inner 5)) (shape (rg/host resume-error inner 5)) (shape (rg/host reset inner))
               (rg/host run-in inner void))"
    );
    let raised = "(\"raised\" not-pending)";
    let shown = format!("(not-pending not-pending not-pending not-pending {raised} {raised} {raised} (\"the coroutine is suspended: resume or reset it\"))");
    assert_eq!(waits.loader.shows(&tries), shown);
    assert_eq!(waits.resume("'late"), "returned ((outer (\"own\" late)))");
}

#[test]
fn yields_in_a_loop_do_not_grow_the_stack() {
    let mut loader = Waits::new().loader;
    for name in ["ask", "ask/1", "give", "give/1"] {
        let source = format!(
            "(define (tail n) (if (= n 0) (rg/host depth 0) (begin (rg/host {name} n) (tail (- n 1)))))
             (define (last n) (rg/host {name} n))
             (define (body n) (if (= n 0) (rg/host depth 0) (begin (last n) (body (- n 1)))))
             (define (drive f n) (let ((co (make-coroutine void))) (let loop ((ran (rg/host run-in co f n))) (if (string=? (car ran) \"returned\") (cadr ran) (loop (rg/host resume co))))))
             (list (- (drive tail 500) (drive tail 5)) (- (drive body 500) (drive body 5)))"
        );
        assert_eq!(loader.shows(&source), "(0 0)", "{name}");
    }
}

/// Running out of fuel ends the coroutines of the chain, and a reset frees the one of the host.
#[test]
fn a_limit_ends_a_chain_that_goes_on() {
    let mut waits = Waits::new();
    let source = "(define inner (make-coroutine (lambda () (rg/host ask 1) (let loop () (loop))))) (co/resume inner)";
    assert_eq!(waits.load(source), "asked (1)");
    {
        let mut host = waits.loader.runtime.host().unwrap();
        host.set_fuel(10_000).unwrap();
        assert_eq!(Ended::resume(&mut host, &waits.co, &[]).err(), Some(Fault::OutOfFuel));
    }
    assert_eq!(waits.load("(rg/host ask 'again)"), "asked (again)");
    assert_eq!(waits.resume("7"), "returned (7)");
}

const EFFECTS: &str = "(require scheme/effect) (define Ask (make-effect)) (define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))";

/// The host sees the coroutine that it resumed, and nothing of the one that `handle` makes for its body.
#[test]
fn yields_pass_a_handler_to_the_host() {
    let mut waits = Waits::new();
    for (name, how) in [("ask", "asked"), ("give", "yielded")] {
        let source = format!("{EFFECTS} (handle (let ((own (rg/host {name} 1 2))) (list own (perform Ask 3))) ((Ask q k) (k (* q 10))))");
        assert_eq!(waits.load(&source), format!("{how} (1 2)"));
        assert_eq!(waits.resume("'x"), "returned ((x 30))", "{name}");
        assert_eq!(waits.load(&source), format!("{how} (1 2)"));
        assert_eq!(waits.resume_error("'late"), "raised late", "{name}");
        // The arm yields too, while the body waits for its answer.
        let source = format!("{EFFECTS} (handle (list (perform Ask 3)) ((Ask q k) (k (rg/host {name} q))))");
        assert_eq!(waits.load(&source), format!("{how} (3)"));
        assert_eq!(waits.resume("'x"), "returned ((x))", "{name}");
    }
    assert_eq!(waits.load(&format!("{EFFECTS} (handle (list (co/yield 1)) ((Ask q k) (k q)))")), "yielded (1)");
    assert_eq!(waits.resume("'x"), "returned ((x))");
}

#[test]
fn a_reset_ends_a_handled_body() {
    let mut waits = Waits::new();
    let source = "(provide note! seen) (define all '()) (define (note! x) (set! all (cons x all))) (define (seen) (reverse all))";
    waits.loader.add("log", &format!("(require scheme) {source}"));
    for name in ["ask", "give"] {
        let source = format!(
            "{EFFECTS} (require log)
             (dynamic-wind void (lambda () (handle (dynamic-wind void (lambda () (rg/host {name} 1)) (lambda () (note! 'body))) ((Ask q k) (k q)))) (lambda () (note! 'outer)))"
        );
        waits.load(&source);
        waits.reset();
    }
    assert_eq!(waits.loader.shows("(require log) (seen)"), "(body outer body outer)");
}

/// The stack of the host function is between the effect and its handler.
#[test]
fn an_effect_does_not_pass_a_host_function() {
    let mut waits = Waits::new();
    for (body, shown) in [
        ("(handle (rg/host run-new (lambda () (kind (lambda () (perform Ask 1))))) ((Ask q k) (k q)))", "(\"returned\" no-coroutine)"),
        ("(rg/host run-new (lambda () (handle (list (perform Ask 1)) ((Ask q k) (k q)))))", "(\"returned\" (1))"),
        ("(rg/host run-new (lambda () (kind (lambda () (perform Ask 1)))))", "(\"returned\" unhandled-effect)"),
        // The host resumed the coroutine that has the tag, and it cannot answer.
        ("(rg/host resume (make-coroutine (lambda () (kind (lambda () (co/yield-to 'tag 1)))) '(tag)))", "(\"returned\" no-coroutine)"),
    ] {
        assert_eq!(waits.load(&format!("{EFFECTS} {body}")), format!("ran {shown}"), "{body}");
    }
}

/// Only the resumption wakes a coroutine that waits for its handler.
#[test]
fn a_host_cannot_answer_for_a_handler() {
    let mut waits = Waits::new();
    let source = "(define co (make-coroutine (lambda () (list (co/yield-to 'tag 1))) '(tag)))
        (define-values (resumption tag value) (co/resume co))
        (list (rg/host resume co 'x) (rg/host resume-error co 'x) (rg/host resume resumption 'x) (co/resume resumption 'y))";
    let shown = waits.load(source);
    assert!(shown.starts_with("ran (") && shown.ends_with(" (y))") && !shown.contains("returned"), "{shown}");
    // A reset ends it, and the resumption with it.
    let source = format!(
        "{EFFECTS} (define co (make-coroutine (lambda () (list (co/yield-to 'tag 1))) '(tag)))
         (define-values (resumption tag value) (co/resume co))
         (rg/host reset co) (kind (lambda () (co/resume resumption 'y)))"
    );
    assert_eq!(waits.load(&source), "ran continuation-used");
}
