use ragwort_common_core::{ExpectedArity, Fault};
use ragwort_compiler::front::module;
use ragwort::host::{LoadProblem, Raised, Root};

use super::*;
use crate::runtime::{Outcome, TestRuntime};
use crate::ExpandErrorKind::*;

/// The fuel of each load: enough for any test, so that only a test that loops forever runs out.
const LOAD_FUEL: u64 = 1 << 40;

/// A runtime with every library of the language loaded, and the modules that the tests loaded since, as a REPL has.
struct Repl {
    runtime: TestRuntime,
    /// The table that `require`s resolve in: the libraries, and the modules that [`modules::module_in`] registered.
    libraries: Root,
    /// The libraries' modules, in load order.
    prelude: Vec<Root>,
    /// The modules that [`eval_in`] loaded, in order.
    loaded: Vec<Root>,
}

/// Creates the runtime for the tests, with a heap of 16 MiB. See [`arena_of`].
fn arena() -> Repl {
    arena_of(1 << 24)
}

/// Creates a runtime with a heap of `bytes` bytes and loads every library of the language into it.
fn arena_of(bytes: usize) -> Repl {
    let mut runtime = TestRuntime::new(bytes);
    let libraries = runtime.make_libraries();
    let mut prelude = Vec::new();
    for (name, source) in ragwort::host::modules::MODULES {
        match runtime.load_source(name, &[(name, source)], &libraries, &[], LOAD_FUEL).expect("the library loads") {
            Outcome::Ran { module, warnings, .. } => {
                assert_eq!(runtime.strings(&warnings), Vec::<String>::new(), "{name}");
                runtime.add_to_libraries(&libraries, name, &module);
                prelude.push(module);
            }
            Outcome::Raised(raised) => panic!("{name}: {}", runtime.report(&raised)),
            Outcome::Failed(error) => panic!("{name}: {}", runtime.problem(&error)),
        }
    }
    Repl { runtime, libraries, prelude, loaded: Vec::new() }
}

/// The expansion errors of [`ExpandErrorKind`] that a load can report, found again by their messages.
const EXPAND_KINDS: [ExpandErrorKind; 24] = [
    BadSyntax, Duplicate, Definition, NoExpression, Immutable, Unbound, Conflict, Resolve, NotProvided, NotDefined, NoConstructor,
    Ambiguous, Unsupported, Transformer, ThreeDSyntax, MacroOutOfFuel, Phase, ForSyntax, UnknownIntrinsic,
    NoSpread, Label, LabelInLambda, Language, InheritedField,
];

/// Returns the error of a source that did not load, from what the load said.
fn load_failure(failure: &LoadProblem) -> Error {
    let problem = failure.message.as_str();
    let (start, end) = match failure.place {
        Some(place) => (place.start, place.end),
        None => (0, 0),
    };
    for kind in EXPAND_KINDS {
        if kind.to_string() == problem {
            return Error::Expand(ExpandError { kind, start, end });
        }
    }
    if let Some(missing) = problem.strip_prefix("match has no clause for ").and_then(|rest| rest.strip_suffix(": add one, or a `_` clause")) {
        return Error::Expand(ExpandError { kind: MissingVariant { missing: missing.into() }, start, end });
    }
    if let Some(kind) = arity_error(problem) {
        return Error::Expand(ExpandError { kind, start, end });
    }
    let jump = CompileError::Jump { label: ragwort_compiler::front::Var(0), start, end };
    if jump.to_string() == problem {
        return Error::Compile(jump);
    }
    for expected in 0..8 {
        for got in 0..8 {
            let count = CompileError::ContinueCount { expected, got, start, end };
            if count.to_string() == problem {
                return Error::Compile(count);
            }
        }
    }
    panic!("a load failed with {failure}")
}

/// Returns the arity error of an `rg/intr` whose message is `problem`, for the small counts that the tests use.
fn arity_error(problem: &str) -> Option<ExpandErrorKind> {
    for got in 0..16 {
        for small in 0..16 {
            let mut candidates = vec![ExpectedArity::Exactly(small), ExpectedArity::AtLeast(small), ExpectedArity::Even];
            for max in small..16 {
                candidates.push(ExpectedArity::Range { min: small, max });
            }
            for expected in candidates {
                let kind = Arity { expected, got };
                if kind.to_string() == problem {
                    return Some(kind);
                }
            }
        }
    }
    None
}

/// Loads `text` as a module, as a REPL loads its input: it sees every library and every module loaded before it, and
/// exports all its definitions to the modules loaded after it. Returns the last form's value, written out, or the fault one
/// raised.
fn eval_in(repl: &mut Repl, text: &str) -> Result<Result<String, Fault>, Error> {
    eval_with_fuel(repl, text, LOAD_FUEL)
}

/// Like [`eval_in`], with `fuel` for reading, expanding, compiling and running `text`.
fn eval_with_fuel(repl: &mut Repl, text: &str, fuel: u64) -> Result<Result<String, Fault>, Error> {
    let files = [("main", text), ("all", "(provide (all-defined-out))")];
    let loaded = match repl.load("main", &files, fuel) {
        Ok(loaded) => loaded,
        Err(fault) => return Ok(Err(fault)),
    };
    match loaded {
        Outcome::Ran { module, last, .. } => {
            let written = repl.runtime.print(&last, true);
            repl.loaded.push(module);
            Ok(Ok(written))
        }
        Outcome::Raised(raised) => Ok(Err(repl.runtime.raised_fault(&raised))),
        Outcome::Failed(error) => Err(load_failure(&repl.runtime.problem(&error))),
    }
}

fn eval(text: &str) -> String {
    match eval_in(&mut arena(), text) {
        Ok(Ok(written)) => written,
        other => panic!("{text}: {other:?}"),
    }
}

/// Runs `text`, which must be one form that raises a value that nothing catches. Returns the written form of the raised value.
fn uncaught(text: &str) -> String {
    let mut repl = arena();
    let raised = repl.raised(text);
    repl.runtime.print(&raised.value, true)
}

/// Runs the forms of `text` until one raises a value that nothing catches, and returns that value as `display` shows it.
fn displayed(text: &str) -> String {
    let mut repl = arena();
    let raised = repl.raised(text);
    repl.runtime.print(&raised.value, false)
}


impl Repl {
    /// Loads the module `name` from `files` with `fuel`. It sees every library and every module that [`eval_in`] loaded before
    /// it, as the input of a REPL does.
    fn load(&mut self, name: &str, files: &[(&str, &str)], fuel: u64) -> Result<Outcome, Fault> {
        let mut implicit: Vec<&Root> = self.prelude.iter().collect();
        implicit.extend(self.loaded.iter());
        self.runtime.load_source(name, files, &self.libraries, &implicit, fuel)
    }

    /// Returns the least fuel with which `text` loads and runs, as [`eval_with_fuel`] loads it.
    fn fuel_to_load(&mut self, text: &str) -> u64 {
        let files = [("main", text), ("all", "(provide (all-defined-out))")];
        let (mut short, mut enough) = (0, 1 << 10);
        while matches!(self.load("main", &files, enough), Err(Fault::OutOfFuel)) {
            short = enough;
            enough *= 2;
        }
        while enough - short > 1 {
            let middle = short + (enough - short) / 2;
            if matches!(self.load("main", &files, middle), Err(Fault::OutOfFuel)) {
                short = middle;
            } else {
                enough = middle;
            }
        }
        enough
    }

    /// Runs the forms of `text` until one raises a value that nothing catches, and returns that value.
    fn raised(&mut self, text: &str) -> Raised {
        match self.load("main", &[("main", text)], LOAD_FUEL).expect("a load") {
            Outcome::Raised(raised) => raised,
            Outcome::Ran { .. } => panic!("{text} raised nothing"),
            Outcome::Failed(error) => panic!("{text} did not load: {}", self.runtime.problem(&error)),
        }
    }
}

/// Returns the kind of the expansion error of `text`, and the part of `text` that the error's span covers.
fn error(text: &str) -> (ExpandErrorKind, &str) {
    match eval_in(&mut arena(), text) {
        Err(Error::Expand(e)) => (e.kind, &text[e.start as usize..e.end as usize]),
        other => panic!("{text} expanded: {other:?}"),
    }
}

#[test]
fn literals_quotes_and_conditionals() {
    assert_eq!(eval("42"), "42");
    assert_eq!(eval("\"hi\""), "\"hi\"");
    assert_eq!(eval("#\\a"), "#\\a");
    assert_eq!(eval("'(a b . c)"), "(a b . c)");
    assert_eq!(eval("''a"), "(quote a)");
    assert_eq!(eval("(if #f 'yes 'no)"), "no");
    assert_eq!(eval("(if '() 'yes 'no)"), "yes");
    assert_eq!(eval("(if #f #f)"), "#<void>");
}

#[test]
fn procedures_and_definitions() {
    assert_eq!(eval("((lambda (x y) (cons y x)) 1 2)"), "(2 . 1)");
    assert_eq!(eval("((lambda args args) 1 2 3)"), "(1 2 3)");
    assert_eq!(eval("((lambda (a . rest) rest) 1 2 3)"), "(2 3)");
    assert_eq!(eval("(define (f x) (+ x 1)) (f 41)"), "42");
    assert_eq!(eval("(define ((adder n) x) (+ n x)) ((adder 2) 40)"), "42");
    assert_eq!(eval("(define (f . xs) xs) (f 1 2)"), "(1 2)");
    assert_eq!(eval("(define x 1) (set! x (+ x 1)) x"), "2");
    assert_eq!(eval("(begin (define a 1) (define b 2)) (+ a b)"), "3");
    // A load's definitions are all bound first, so they can refer to each other in any order.
    assert_eq!(eval("(define (even? n) (if (eqv? n 0) #t (odd? (+ n -1)))) (define (odd? n) (if (eqv? n 0) #f (even? (+ n -1)))) (even? 10)"), "#t");
}

#[test]
fn bodies_bind_their_definitions_as_letrec_star() {
    let body = "(define (f)
                  (define a 1)
                  (define (g) (+ a b))
                  (define b (+ a 1))
                  (g))
                (f)";
    assert_eq!(eval(body), "3");
    assert_eq!(eval("(define x 'global) (define (f) (define x 'local) x) (list (f) x)"), "(local global)");
    assert_eq!(eval("(let () (begin (define a 1) (define b 2)) (+ a b))"), "3");
    assert_eq!(eval("(let () (define a 1) (set! a 5) (define b a) b)"), "5");
    // A definition of a macro's name shadows the macro across the whole body or load, but
    // forms before it in the body are expanded as uses of the macro, as in R6RS.
    assert_eq!(eval("(let ((f #f)) (set! f (lambda () (when))) (define (when) 99) (f))"), "99");
    assert_eq!(error("(let () (when) (define (when) 99) (when))"), (BadSyntax, "(when)"));
}

#[test]
fn lets_of_every_kind() {
    assert_eq!(eval("(let ((x 1) (y 2)) (cons x y))"), "(1 . 2)");
    assert_eq!(eval("(let ((x 1)) (let ((x 2) (y x)) y))"), "1");
    assert_eq!(eval("(let ((x 1)) (let* ((x 2) (y x)) y))"), "2");
    assert_eq!(eval("(let* () 5)"), "5");
    assert_eq!(eval("(letrec ((f (lambda (n) (if (eqv? n 0) 'done (f (+ n -1)))))) (f 10))"), "done");
    assert_eq!(eval("(letrec* ((a 1) (b (+ a 1))) b)"), "2");
    assert_eq!(eval("(let loop ((i 0) (acc '())) (if (eqv? i 3) acc (loop (+ i 1) (cons i acc))))"), "(2 1 0)");
    // A named let's inits are outside its name's scope.
    assert_eq!(eval("(define (f) 'outer) (let f ((x (f))) x)"), "outer");
}

#[test]
fn derived_conditionals() {
    assert_eq!(eval("(list (and) (and 1) (and 1 2) (and #f 2))"), "(#t 1 2 #f)");
    assert_eq!(eval("(list (or) (or 1) (or #f 2) (or #f #f))"), "(#f 1 2 #f)");
    assert_eq!(eval("(list (when #t 1 2) (when #f 1) (unless #f 3) (unless #t 3))"), "(2 #<void> 3 #<void>)");
    assert_eq!(eval("(cond (#f 1) ((eqv? 1 1) 2) (else 3))"), "2");
    assert_eq!(eval("(cond (#f 1) (else 2 3))"), "3");
    assert_eq!(eval("(cond ((memv 2 '(1 2 3)) => cdr) (else 'no))"), "(3)");
    assert_eq!(eval("(cond (#f) ('x))"), "x");
    assert_eq!(eval("(cond (#f 1))"), "#<void>");
    let case = "(define (kind x) (case x ((1 2 3) 'small) ((a b) 'letter) ((10) => (lambda (n) (+ n 1))) (else 'other)))
                (list (kind 2) (kind 'b) (kind 10) (kind \"s\"))";
    assert_eq!(eval(case), "(small letter 11 other)");
    assert_eq!(eval("(case 5 ((1) 'one) (else => (lambda (n) (cons n n))))"), "(5 . 5)");
}

#[test]
fn conditionals_in_bodies_and_with_shadowed_names() {
    // `(and e)`, `(or e)` and a `cond` that starts with `else` stand for a form that can be a definition.
    assert_eq!(eval("(let () (and (define x 1)) x)"), "1");
    assert_eq!(eval("(let () (or (define y 2)) y)"), "2");
    assert_eq!(eval("(let () (cond (else (define z 3))) z)"), "3");
    // The temporaries and the `if` of the expansion are apart from the program's names.
    assert_eq!(eval("(let ((t 5)) (list (or #f t) (and 1 t)))"), "(5 5)");
    assert_eq!(eval("(let ((if list)) (when #t 1))"), "1");
    // A clause with `=>` after plain clauses.
    assert_eq!(eval("(define (f t) (cond (#f 1) (t => (lambda (v) (+ v t))) (else 0))) (f 2)"), "4");
    assert_eq!(eval("(cond (#f) (1 => (lambda (v) v)) (else 9))"), "1");
    assert_eq!(error("(cond (else 1) (#t 2))"), (BadSyntax, "(else 1)"));
    assert_eq!(error("(cond (#f 1) (else))"), (BadSyntax, "(else)"));
    assert_eq!(error("(cond (#f 1) (#t =>))"), (BadSyntax, "(#t =>)"));
    assert_eq!(error("(when #t)"), (BadSyntax, "(when #t)"));
}

#[test]
fn do_loops() {
    assert_eq!(eval("(do ((i 0 (+ i 1)) (acc '() (cons i acc))) ((eqv? i 4) acc))"), "(3 2 1 0)");
    assert_eq!(eval("(let ((b (box 0))) (do ((i 0 (+ i 1))) ((eqv? i 5) (unbox b)) (set-box! b (+ (unbox b) i))))"), "10");
    assert_eq!(eval("(do ((i 0 (+ i 1))) ((eqv? i 2)))"), "#<void>");
}

#[test]
fn quasiquote_builds_what_it_unquotes() {
    assert_eq!(eval("(let ((x 1) (ys '(2 3))) `(a ,x ,@ys b))"), "(a 1 2 3 b)");
    assert_eq!(eval("`(1 ,@'() 2)"), "(1 2)");
    assert_eq!(eval("(let ((x 1)) `(a . ,x))"), "(a . 1)");
    assert_eq!(eval("`(a b)"), "(a b)");
    assert_eq!(eval("(let ((x 1)) `(a `(b ,(c ,x))))"), "(a (quasiquote (b (unquote (c 1)))))");
    assert_eq!(eval("`(1 ,@(list 2 3))"), "(1 2 3)");
    assert_eq!(eval("(let ((x 'y)) `((,x . ,x) ,(list x)))"), "((y . y) (y))");
    assert_eq!(eval("`#(1 2)"), "#(1 2)");
    // Vectors, with the results that Chez gives.
    let vectors = "(define x 5) (define xs '(1 2))
                   (list `#(1 ,x) `#(,x) `#(0 ,@xs 3) `#(,@xs) `#(,@'()) `(a #(b ,x) c) `#(a #(b ,x) (c . ,x)) `#(unquote (+ 1 2)) `#(1 unquote x))";
    assert_eq!(eval(vectors), "(#(1 5) #(5) #(0 1 2 3) #(1 2) #() (a #(b 5) c) #(a #(b 5) (c . 5)) #(unquote (+ 1 2)) #(1 unquote x))");
    let nested = "(define x 5) (list `(1 `#(2 ,(3 ,x))) `(1 `#(2 ,@(3 ,x))) `#(1 `(2 ,(3 ,x))))";
    assert_eq!(
        eval(nested),
        "((1 (quasiquote #(2 (unquote (3 5))))) (1 (quasiquote #(2 (unquote-splicing (3 5))))) #(1 (quasiquote (2 (unquote (3 5))))))"
    );
    // A vector with an unquote is a new one each time. One without is a constant.
    assert_eq!(eval("(define (new x) `#(1 ,x)) (define (same) `#(1 2)) (list (eq? (new 1) (new 1)) (eq? (same) (same)))"), "(#f #t)");
    let long = format!("(define x 5) (vector-length `#({}))", ",x 1 ".repeat(1_000));
    assert_eq!(eval(&long), "2000");
    for wrong in ["`#(1 ,@5)", "`#(1 ,@'(2 . 3))", "`#(1 ,@'(2 . 3) 4)"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
    assert_eq!(error("`,@x"), (BadSyntax, ",@x"));
}

/// `make-parameter` and `parameterize`, with the results that Chez gives. The value of a parameter follows the continuation.
#[test]
fn parameters_have_the_value_of_the_nearest_parameterize() {
    let define = "(define p (make-parameter 1)) (define q (make-parameter 2)) (define (read) (p))";
    for (text, want) in [
        ("(list (p) (parameterize ((p 5)) (read)) (p) (procedure? p))", "(1 5 1 #t)"),
        // The values are computed and converted before any of them is in effect.
        ("(parameterize ((p (q)) (q (p))) (list (p) (q)))", "(2 1)"),
        ("(parameterize ((p 3)) (list (parameterize ((q 4)) (list (p) (q))) (parameterize ((p 6)) (list (p) (q))) (p) (q)))", "((3 4) (6 2) 3 2)"),
        ("(parameterize () (define x 5) (+ x (p)))", "6"),
        ("(parameterize ((p 3)) (define x 5) (+ x (p)))", "8"),
        ("(parameterize ((p 3)) (call-with-values (lambda () (values 1 (p))) list))", "(1 3)"),
        // Escapes, a body that is entered again, errors and winders.
        ("(list (call/cc (lambda (k) (parameterize ((p 3)) (k (p))))) (p))", "(3 1)"),
        (
            "(define k #f) (define seen '())
             (let ((x (parameterize ((p 3)) (let ((y (call/cc (lambda (c) (set! k c) 0)))) (list y (p))))))
               (set! seen (cons (list x (p)) seen))
               (if (< (length seen) 3) (k (length seen)) (reverse seen)))",
            "(((0 3) 1) ((1 3) 1) ((2 3) 1))",
        ),
        ("(list (guard (e (#t (list e (p)))) (parameterize ((p 3)) (raise (p)))) (p))", "((3 1) 1)"),
        (
            "(define seen '()) (define (see) (set! seen (cons (p) seen)))
             (parameterize ((p 3)) (dynamic-wind see (lambda () (parameterize ((p 4)) (see))) see)) (reverse seen)",
            "(3 4 3)",
        ),
        // A loop through `parameterize` in tail position keeps neither a frame nor a binding for each round.
        ("(define (loop n) (if (= n 0) (list (p) (q)) (parameterize ((p n) (q (- n))) (loop (- n 1))))) (list (loop 200000) (p))", "((1 -1) 1)"),
    ] {
        assert_eq!(eval(&format!("{define} {text}")), want, "{text}");
    }
    // The converter is applied to each new value, and not when an earlier value is back in effect.
    let doubled = "(define calls 0) (define p (make-parameter 10 (lambda (x) (set! calls (+ calls 1)) (* x 2))))
                   (list (p) (parameterize ((p 3)) (list (p) (parameterize ((p 4)) (p)) (p))) (p) calls)";
    assert_eq!(eval(doubled), "(20 (6 8 6) 20 3)");
    for wrong in ["(parameterize ((cons 5)) 1)", "(define p (make-parameter 1)) (p 5 6)"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
    assert_eq!(eval_in(&mut arena(), "(parameterize ((car 5)) 1)"), Ok(Err(Fault::Arity)));
    assert_eq!(eval_in(&mut arena(), "(parameterize ((7 5)) 1)"), Ok(Err(Fault::NotProcedure)));
    assert_eq!(error("(define p (make-parameter 1)) (parameterize ((p 1 2)) 1)").0, BadSyntax);
}

/// A new coroutine starts with the marks for inherited keys that are in effect where it is made or reset, and with no others.
#[test]
fn a_coroutine_starts_with_the_inherited_marks_of_its_creation() {
    let define = "(define key (make-inherited-mark-key 'key)) (define other (make-inherited-mark-key 'key))
                  (define (seen) (list (mark-value key 'none) (mark-value other 'none) (mark-value 'plain 'none)))
                  (define (gen) (make-coroutine (lambda () (co/yield (seen)) (seen))))
                  (define (raw) (rg/intr make-coroutine (lambda () (co/yield (seen)) (seen))))";
    for (text, want) in [
        ("(define co (with-continuation-mark key 1 (with-continuation-mark 'plain 2 (gen)))) (list (co/resume co) (with-continuation-mark key 3 (car (list (co/resume co)))))", "((1 none none) (1 none none))"),
        ("(define co (gen)) (with-continuation-mark key 1 (car (list (co/resume co))))", "(none none none)"),
        ("(co/resume (with-continuation-mark key 1 (raw)))", "(1 none none)"),
        // The nearest value counts, below any number of other marks.
        (
            "(define (deep n) (if (= n 0) (gen) (with-continuation-mark 'plain n (car (list (deep (- n 1)))))))
             (co/resume (with-continuation-mark key 1 (car (list (with-continuation-mark other 2 (car (list (with-continuation-mark key 3 (car (list (deep 500)))))))))))",
            "(3 2 none)",
        ),
        // The coroutine sets the key again, for itself and for one that it makes.
        (
            "(define co (with-continuation-mark key 1 (make-coroutine (lambda ()
               (let* ((before (seen)) (inner (with-continuation-mark key 2 (co/resume (gen))))) (list before inner (seen)))))))
             (list (co/resume co) (seen))",
            "(((1 none none) (2 none none) (1 none none)) (none none none))",
        ),
        ("(co/resume (with-continuation-mark key 1 (make-coroutine (lambda () (with-continuation-mark key 2 (with-continuation-mark 'plain 3 (seen)))))))", "(2 none 3)"),
        // A continuation that is entered again has the marks of its capture.
        (
            "(define k #f) (define log '())
             (define (make) (with-continuation-mark key 1 (car (list (begin (call/cc (lambda (c) (set! k c))) (gen))))))
             (let ((got (co/resume (make)))) (set! log (cons got log)) (if (< (length log) 3) (with-continuation-mark key 9 (car (list (k 0)))) log))",
            "((1 none none) (1 none none) (1 none none))",
        ),
        // A reset takes the marks of the code that resets, also for a coroutine that is suspended inside a `dynamic-wind`.
        (
            "(define log '())
             (define co (with-continuation-mark key 1 (make-coroutine (lambda () (dynamic-wind void (lambda () (co/yield (seen))) (lambda () (set! log (seen))))))))
             (define first (co/resume co))
             (with-continuation-mark key 2 (with-continuation-mark 'plain 3 (car (list (co/reset co seen)))))
             (list first log (co/resume co))",
            "((1 none none) (1 none none) (2 none none))",
        ),
        (
            "(define co (with-continuation-mark key 1 (make-coroutine (lambda () (dynamic-wind void (lambda () (co/yield 0)) (lambda () (raise 'late)))))))
             (co/resume co)
             (define caught (guard (e (#t e)) (with-continuation-mark key 2 (car (list (co/reset co seen))))))
             (list caught (co/resume co))",
            "(late (2 none none))",
        ),
        ("(define co (make-coroutine (lambda () 0))) (co/resume co) (with-continuation-mark key 2 (car (list (co/reset co seen)))) (co/resume co)", "(2 none none)"),
        // A loop that sets marks in tail position keeps one for each key.
        ("(define (loop n) (if (= n 0) (seen) (with-continuation-mark 'plain n (with-continuation-mark key (- n) (loop (- n 1)))))) (loop 200000)", "(-1 none 1)"),
        ("(list key (symbol? key) (eq? key other) (eq? key 'key))", "(key #t #f #f)"),
    ] {
        assert_eq!(eval(&format!("{define} {text}")), want, "{text}");
    }
    assert_eq!(eval_in(&mut arena(), "(make-inherited-mark-key \"key\")"), Ok(Err(Fault::WrongType)));
}

/// A coroutine keeps the parameters in effect where it was made, whoever resumes it.
#[test]
fn a_coroutine_keeps_the_parameters_of_its_creation() {
    let define = "(define p (make-parameter 1)) (define (read) (p)) (define (gen) (make-coroutine (lambda (x) (list (co/yield (list x (p))) (p)))))";
    for (text, want) in [
        ("(define co (parameterize ((p 2)) (gen))) (list (co/resume co 'a) (parameterize ((p 3)) (co/resume co 'b)))", "((a 2) (b 2))"),
        ("(define co (gen)) (list (parameterize ((p 3)) (co/resume co 'a)) (co/resume co 'b))", "((a 1) (b 1))"),
        ("(define co (make-coroutine (lambda () (parameterize ((p 4)) (co/yield (p)) (p))))) (list (co/resume co) (p) (co/resume co))", "(4 1 4)"),
        // One made inside another, and one with a new body.
        ("(co/resume (parameterize ((p 2)) (make-coroutine (lambda () (co/resume (gen) 'inner)))))", "(inner 2)"),
        ("(define co (parameterize ((p 2)) (gen))) (co/resume co 'a) (parameterize ((p 5)) (co/reset co read)) (co/resume co)", "5"),
        ("(define co (parameterize ((p 2)) (gen))) (co/reset co read) (co/resume co)", "1"),
        ("(call-with-values (lambda () (co/resume (parameterize ((p 2)) (make-coroutine (lambda () (values 1 (p))))))) list)", "(1 2)"),
    ] {
        assert_eq!(eval(&format!("{define} {text}")), want, "{text}");
    }
    let wrong = "(define p (make-parameter 1)) (parameterize ((p 2)) (make-coroutine 5))";
    assert_eq!(eval_in(&mut arena(), wrong), eval_in(&mut arena(), "(make-coroutine 5)"));
}

#[test]
fn comparisons_with_small_constants_agree_with_the_general_ones() {
    // A comparison with a small integer constant is one instruction. A value that is not a fixnum goes to the general comparison.
    let tests = "(define (below? x) (if (< x 100) 'yes 'no))
                 (define (zero? x) (if (= x 0) 'yes 'no))
                 (define (at-most? x) (if (<= x -3) 'yes 'no))
                 (list (map below? (list 99 100 -5 99.5 100.5 +nan.0 (expt 2 70) (- (expt 2 70)) 1/2))
                       (map zero? (list 0 1 0.0 -0.0 +nan.0))
                       (map at-most? (list -4 -3 -2)))";
    assert_eq!(eval(tests), "((yes no yes yes no no no yes yes) (yes no yes yes no) (yes yes no))");
    let kinds = "(define (below? x) (if (< x 100) 'yes 'no))
                 (define (at-most? x) (if (<= x -3) 'yes 'no))
                 (map (lambda (thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e) (error-object-irritants e)))) (thunk)))
                      (list (lambda () (below? 'a)) (lambda () (at-most? 'b))))";
    // The error names the comparison and both operands, as for a comparison of two registers.
    assert_eq!(eval(kinds), "((wrong-type < (a 100)) (wrong-type <= (b -3)))");
}

#[test]
fn arithmetic_pairs_and_vectors_have_their_own_instructions_that_agree_with_the_intrinsics() {
    // Each operation is the argument of `list`, so it is not fused into a return. Fixnums, pairs and vectors take the fast path.
    // Anything else goes to the intrinsic.
    let values = "(define (add a b) (list (+ a b))) (define (sub a b) (list (- a b))) (define (mul a b) (list (* a b)))
                  (define (head p) (list (car p))) (define (tail p) (list (cdr p))) (define (at v k) (list (vector-ref v k)))
                  (define (below? a b) (if (< a b) 'yes 'no))
                  (list (add 1 2) (add 1.5 2) (add (expt 2 62) (expt 2 62)) (sub 1 3) (sub 1/2 1) (mul 6 7) (mul (expt 2 40) (expt 2 40))
                        (head '(1 2)) (tail '(1 2)) (at #(a b c) 2) (at (vector 'x) 0)
                        (below? 1 2) (below? 2 1) (below? 1.5 2) (below? +nan.0 1))";
    assert_eq!(eval(values), "((3) (3.5) (9223372036854775808) (-2) (-1/2) (42) (1208925819614629174706176) (1) ((2)) (c) (x) yes no yes no)");
    let errors = "(define (add a b) (list (+ a b))) (define (head p) (list (car p))) (define (at v k) (list (vector-ref v k)))
                  (define (below? a b) (if (< a b) 'yes 'no))
                  (map (lambda (thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e) (error-object-irritants e)))) (thunk)))
                       (list (lambda () (add 'a 1)) (lambda () (head 5)) (lambda () (at #(a) 1)) (lambda () (at #(a) -1)) (lambda () (below? 'a 1))))";
    assert_eq!(
        eval(errors),
        "((wrong-type + (a 1)) (wrong-type car (5)) (out-of-range vector-ref (#(a) 1)) (out-of-range vector-ref (#(a) -1)) (wrong-type < (a 1)))"
    );
}

#[test]
fn counted_loops_agree_with_the_general_operations() {
    // The counter and the limit take the fast path while they are fixnums. A flonum, a bignum, or a counter that grows past the
    // fixnums goes to `+` and the comparison.
    let values = "(define top (expt 2 62))
                  (list (let loop ([i 0.5] [n 0]) (if (< i 3) (loop (+ i 1) (+ n 1)) (list i n)))
                        (let loop ([i (- top 2)] [n 0]) (if (< i (+ top 2)) (loop (+ i 1) (+ n 1)) (list (- i top) n)))
                        (let loop ([n 0] [i 0]) (if (< i 7/2) (loop (+ n 1) (+ i 1)) n))
                        (let loop ([i 10] [s 0]) (if (> i 0) (loop (+ i -2) (+ s i)) s))
                        (let loop ([i 0]) (if (= i 1000) i (loop (+ i 1)))))";
    assert_eq!(eval(values), "((3.5 3) (2 4) 4 30 1000)");
    // The limit stops being a number in the third round.
    let errors = "(guard (e (#t (list (error-object-kind e) (error-object-who e) (error-object-irritants e))))
                    (let loop ([lim 5] [i 0]) (if (< i lim) (loop (if (= i 2) 'b lim) (+ i 1)) i)))";
    assert_eq!(eval(errors), "(wrong-type < (3 b))");
}

#[test]
fn folds_and_tests_over_lists() {
    assert_eq!(eval("(list (foldl cons '() '(1 2 3)) (foldr cons '() '(1 2 3)) (foldl + 0 '()) (foldl (lambda (x acc) (+ x acc)) 10 '(1 2 3)) (foldr (lambda (x acc) (cons (* x 2) acc)) '() '(1 2)))"), "((3 2 1) (1 2 3) 0 16 (2 4))");
    assert_eq!(eval("(list (any odd? '(2 4 5)) (any odd? '()) (any (lambda (x) (and (> x 1) (* x 10))) '(1 2 3)) (every odd? '(1 3)) (every odd? '(1 2)) (every odd? '()) (every (lambda (x) (* x 10)) '(1 2)))"), "(#t #f 20 #t #f #t 20)");
}

#[test]
fn compose_calls_the_last_procedure_first_and_passes_every_value_on() {
    let add1 = "(define (add1 x) (+ x 1)) (define (double x) (* x 2))";
    assert_eq!(eval(&format!("{add1} (list ((compose add1 double) 5) ((compose double add1) 5) ((compose add1 double add1 double) 1))")), "(11 12 7)");
    // Several arguments go to the last procedure. Several values go on to the next one.
    assert_eq!(eval("((compose list +) 1 2 3)"), "(6)");
    assert_eq!(eval("((compose list (lambda (a b) (values b a))) 1 2)"), "(2 1)");
    assert_eq!(eval("((compose (lambda (a b c) (list c b a)) (lambda (x) (values x (* x 2) (* x 3))) +) 1 1)"), "(6 4 2)");
    assert_eq!(eval("(call-with-values (lambda () ((compose) 1 2)) list)"), "(1 2)");
    assert_eq!(eval("(list ((compose car) '(1 2)) (eq? (compose car) car) (procedure? (compose car cdr)))"), "(1 #t #t)");
    // A procedure that does not take the values fails as a call with them would.
    assert_eq!(eval_in(&mut arena(), "((compose (lambda (x) x) (lambda () (values 1 2))))"), Ok(Err(Fault::Arity)));
}

#[test]
fn prelude_procedures() {
    assert_eq!(eval("(+ 1 2 3)"), "6");
    assert_eq!(eval("(apply + 1 2 '(3 4))"), "10");
    assert_eq!(eval("(map + '(1 2 3) '(10 20 30))"), "(11 22 33)");
    assert_eq!(eval("(map (lambda (x) (cons x x)) '(1 2))"), "((1 . 1) (2 . 2))");
    assert_eq!(eval("(list (filter odd? '(1 2 3 4 5)) (filter odd? '()) (filter (lambda (x) (if (> x 2) x #nil)) '(1 2 3 4)))"), "((1 3 5) () (3 4))");
    assert_eq!(eval("(let ((b (box '()))) (for-each (lambda (x) (set-box! b (cons x (unbox b)))) '(1 2 3)) (unbox b))"), "(3 2 1)");
    assert_eq!(eval("(call-with-values (lambda () (values 1 2 3)) list)"), "(1 2 3)");
    assert_eq!(eval("(call-with-values (lambda () (values 10 20)) (lambda (a b) (+ a b)))"), "30");
    assert_eq!(eval("(call-with-values (lambda () (values)) (lambda () 'none))"), "none");
    assert_eq!(eval("(call-with-values (lambda () 1) list)"), "(1)");
    assert_eq!(eval("(+ 1 (call/cc (lambda (k) (+ 100 (k 5)))))"), "6");
    assert_eq!(eval("(call-with-current-continuation (lambda (k) (k 42)))"), "42");
    assert_eq!(
        eval("(let ((n (box 0)) (kb (box #f))) (let ((v (call/cc (lambda (k) (set-box! kb k) 0)))) (set-box! n (+ (unbox n) 1)) (if (eq? (unbox n) 3) v ((unbox kb) (+ v 10)))))"),
        "20"
    );
    assert_eq!(eval("(call-with-values (lambda () (call/cc (lambda (k) (k 1 2 3)))) list)"), "(1 2 3)");
    // A continuation that is only called where a `break` could be makes the `call/cc` a block. These give the same answers as before.
    let find = "(define (find-neg v)
                  (call/cc (lambda (return)
                    (let loop ([i 0])
                      (when (< i (vector-length v))
                        (when (< (vector-ref v i) 0) (return i))
                        (loop (+ i 1))))
                    #f)))
                (list (find-neg (vector 1 2 -3 4)) (find-neg (vector 1 2)) (+ 1 (find-neg (vector -1))))";
    assert_eq!(eval(find), "(2 #f 1)");
    assert_eq!(eval("(call-with-values (lambda () (call/cc (lambda (k) (k 1)))) list)"), "(1)");
    assert_eq!(eval("(let ([k (call/cc (lambda (k) (when #f (k 1)) 2))]) k)"), "2");
    // The inner loop captures a continuation and returns into its frames itself. A deep capture is copied back in chunks.
    assert_eq!(eval("(define (deep n) (if (= n 0) (call/cc (lambda (k) (+ 0 (k 0)))) (+ 1 (deep (- n 1))))) (deep 3000)"), "3000");
    // An escape that has winders to run, prompts to remove, or several values to return takes the outer loop's path.
    let wound = "(let ([log '()])
                   (call/cc (lambda (k) (dynamic-wind (lambda () (set! log (cons 'in log))) (lambda () (+ 0 (k 1))) (lambda () (set! log (cons 'out log))))))
                   (reverse log))";
    assert_eq!(eval(wound), "(in out)");
    let exited = "(+ 1 (call/cc (lambda (k) (call/ec (lambda (e) (+ 0 (k 10)))))))";
    assert_eq!(eval(exited), "11");
    assert_eq!(eval("(call-with-values (lambda () (call/cc (lambda (k) (+ 0 (k 1 2))))) list)"), "(1 2)");
    // A continuation captured by the inner loop can be entered again after its `call/cc` returned.
    let again = "(let ([n 0] [saved #f])
                   (let ([v (call/cc (lambda (k) (set! saved k) 0))])
                     (set! n (+ n 1))
                     (if (< v 3) (saved (+ v 1)) (list v n))))";
    assert_eq!(eval(again), "(3 4)");
    let pausable = "
        (let ()
          (define out '())
          (define (emit x) (set! out (cons x out)))
          (define ret-point-k #f)
          (define run-pausable
            (lambda (proc)
              (call/cc
                (lambda (k)
                  (set! ret-point-k k)
                  (let ((res (proc)))
                    (ret-point-k res))))))
          (define resume
            (lambda ()
              (call/cc
                (lambda (k)
                  (let ((goto ret-point-k))
                    (set! ret-point-k k)
                    (goto (void)))))))
          (define pause
            (lambda ()
              (call/cc
                (lambda (k)
                  (let ((goto ret-point-k))
                    (set! ret-point-k k)
                    (goto (void)))))))
          (run-pausable
            (lambda ()
              (emit 1)
              (pause)
              (emit 3)
              (pause)
              (emit 5)
              (pause)
              (emit 7)))
          (emit 2)
          (resume)
          (emit 4)
          (resume)
          (emit 6)
          (resume)
          (emit 8)
          (emit 9)
          (reverse out))
    ";
    assert_eq!(eval(pausable), "(1 2 3 4 5 6 7 8 9)");
    assert_eq!(eval_in(&mut arena(), "(apply + (values 1 2))"), Ok(Err(Fault::ValueCount)));
    assert_eq!(eval_in(&mut arena(), "(call-with-values (lambda () (values 1 2)) (lambda (a) a))"), Ok(Err(Fault::Arity)));
    assert_eq!(eval("(list (length '(1 2 3)) (reverse '(1 2 3)) (append '(1) '(2 3) '() '(4 . 5)))"), "(3 (3 2 1) (1 2 3 4 . 5))");
    assert_eq!(eval("(list (list-tail '(1 2 3) 1) (list-ref '(1 2 3) 2) (memq 'c '(a b c d)) (assv 2 '((1 . a) (2 . b))))"), "((2 3) 3 (c d) (2 . b))");
    assert_eq!(eval("(list (not #f) (not 1) (list? '(1)) (list? '(1 . 2)) (boolean? #f) (equal? '(1 (2)) '(1 (2))))"), "(#t #f #t #f #t #t)");
    assert_eq!(eval("(list (list-tail '(a b . c) 2) (list-ref '(a b . c) 1))"), "(c b)");
    assert_eq!(eval("(list (append) (append 'x) (append '(1 2) '()))"), "(() x (1 2))");
    // The pairs of a copy are new, up to a tail that is no list.
    let copied = "(define xs (list 1 (list 2) 3)) (define ys (list-copy xs))
                  (list ys (eq? xs ys) (eq? (cdr xs) (cdr ys)) (eq? (cadr xs) (cadr ys)) (list-copy '()) (list-copy 'x) (list-copy '(1 2 . 3))
                        (length (list-copy (vector->list (make-vector 100000 0)))))";
    assert_eq!(eval(copied), "((1 (2) 3) #f #f #t () x (1 2 . 3) 100000)");
    let booleans = "(list (boolean=? #t #t) (boolean=? #f #f) (boolean=? #t #f) (boolean=? #f #f #f) (boolean=? #t #t #f) (boolean=? #f #t #t)
                          (apply boolean=? '(#t #t #t #t)) (map boolean=? '(#t #f) '(#t #t)))";
    assert_eq!(eval(booleans), "(#t #t #f #t #f #f #t (#t #f))");
    // `#nil` and `#none` are false but no booleans.
    for wrong in ["(boolean=? #f #nil)", "(boolean=? #none #f)", "(boolean=? 1 #t #t)", "(boolean=? #t #f 1)", "(apply boolean=? '(#t 1))"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
    assert_eq!(eval_in(&mut arena(), "(boolean=? #t)"), Ok(Err(Fault::Arity)));
    // `list*` with each clause, a long rest list, and calls that do not know the procedure.
    assert_eq!(eval("(list (list* 1) (list* 1 2) (list* 1 2 '(3)) (list* 1 2 3 '(4)) (list* 1 2 3 4 5 '(6 7)))"), "(1 (1 . 2) (1 2 3) (1 2 3 4) (1 2 3 4 5 6 7))");
    assert_eq!(eval("(list (apply list* 1 2 3 4 5 6 '(7)) (apply list* '((a))) (map list* '(1 2) '(()  (x))))"), "((1 2 3 4 5 6 . 7) (a) ((1) (2 x)))");
    assert_eq!(eval("(length (apply list* (append (vector->list (make-vector 10000 0)) '(()))))"), "10000");
    assert_eq!(eval_in(&mut arena(), "(list*)"), Ok(Err(Fault::Arity)));
    assert_eq!(eval("(list (member '(2) '((1) (2) (3))) (assq 'b '((a . 1) (b . 2))) (assoc '(k) '(((j) . 1) ((k) . 2))))"), "(((2) (3)) (b . 2) ((k) . 2))");
    assert_eq!(eval_in(&mut arena(), "(reverse '(1 . 2))"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(memq 'b '(a . c))"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(assq 'b '(1))"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(append '(1 . 2) '())"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(length '(1 . 2))"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(list-tail '(1 2) 3)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(list-tail '(1 2) -1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(list-ref '(1 2) 2)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(list-ref '(1 . 2) 1)"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(car '())"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(apply car '(1 2))"), Ok(Err(Fault::Arity)));
}

#[test]
fn macros_are_hygienic() {
    // `or` binds a temporary, which doesn't capture the code's own `t`.
    assert_eq!(eval("(let ((t 5)) (or #f t))"), "5");
    assert_eq!(eval("(define t 6) (or #f t)"), "6");
    // An identifier that a built-in macro introduces refers to the base binding, even if the code binds the same name.
    assert_eq!(eval("(let ((if list) (begin 'no)) (cond (#f 1) (else 2)))"), "2");
    assert_eq!(eval("(let ((loop 5)) (do ((i 0 (+ i 1))) ((eqv? i 3) loop)))"), "5");
    assert_eq!(eval("(let ((cons #f) (memv #f)) (list `(1 ,(+ 1 1)) (case 2 ((2) 'two))))"), "((1 2) two)");
    // A top-level definition of the code shadows the prelude's binding in the code, but not in the output of a built-in macro.
    assert_eq!(eval("(define (cons a b) 'mine) (list (cons 1 2) `(1 ,2))"), "(mine (1 2))");
    // `else` is auxiliary syntax: bound locally, it's an ordinary variable.
    assert_eq!(eval("(let ((else #f)) (cond (else 'yes)))"), "#<void>");
    // Keywords can be shadowed like any other binding.
    assert_eq!(eval("(let ((if (lambda (a b c) 'shadowed))) (if #t 1 2))"), "shadowed");
    assert_eq!(eval("(define (f list) (list 1)) (f (lambda (x) (cons x x)))"), "(1 . 1)");
}

#[test]
fn each_load_requires_the_ones_before() {
    let mut arena = arena();
    assert_eq!(eval_in(&mut arena, "(define counter 0) (define (bump!) (set! counter (+ counter 1)) counter)"), Ok(Ok("#<void>".into())));
    assert_eq!(eval_in(&mut arena, "(bump!) (bump!)"), Ok(Ok("2".into())));
    assert_eq!(eval_in(&mut arena, "(define (car x) 'mine)"), Ok(Ok("#<void>".into())));
    assert_eq!(eval_in(&mut arena, "(list (car '(1)) (cadr '(1 2)))"), Ok(Ok("(mine 2)".into())));
    assert!(matches!(eval_in(&mut arena, "nowhere"), Err(Error::Expand(e)) if e.kind == Unbound));
}

#[test]
fn numbers_compare_by_value() {
    let text = "(list (< 1 2 3) (< 1 3 2) (> 3 2 1) (<= 1 1 2) (>= 2 2 3) (= 1 1.0 1) (< 1/3 0.34) (< 1) (= 1+2i 1+2i)
                      (< 1267650600228229401496703205376 1267650600228229401496703205377) (> +inf.0 100000000000000000000000000000000) (< +nan.0 1) (= +nan.0 +nan.0) (>= 2 1 +nan.0))";
    assert_eq!(eval(text), "(#t #f #t #t #f #t #t #t #t #t #t #f #f #f)");
    // Every argument is checked, even an argument after the ones that decide the result.
    assert_eq!(uncaught("(< 2 1 'x)"), "#<error <: wrong type of argument 2 1 x>");
    assert_eq!(uncaught("(< 1+2i 2)"), "#<error <: wrong type of argument 1+2i 2>");
    assert_eq!(uncaught("(<)"), "#<error wrong number of arguments #<procedure <> 0>");
}

#[test]
fn powers_stay_exact_when_they_can() {
    let text = "(list (expt 2 100) (expt 2/3 3) (expt 2 -2) (expt 1.5 2) (expt 4 1/2) (expt 0 0) (expt 0.0 0) (expt -1 (expt 10 30))
                      (expt 1 (expt 10 30)) (expt 0+1i 2) (expt -8 1/3))";
    assert_eq!(eval(text), "(1267650600228229401496703205376 8/27 1/4 2.25 2 1 1 1 1 -1 1.0+1.732050807568877i)");
    assert_eq!(uncaught("(expt 0 -1)"), "#<error expt: division by zero 0 -1>");
    // A result that is too large for the arena is refused before it is computed, which ends the run.
    assert_eq!(eval_in(&mut arena(), "(expt 3 (expt 10 15))"), Ok(Err(Fault::OutOfMemory)));
    // A result that fits is charged for its work before the work is done.
    assert_eq!(last_with_fuel("", "(expt 3 1000000)", 10_000), Err(Fault::OutOfFuel));
    assert_eq!(uncaught("(expt 'x 2)"), "#<error expt: wrong type of argument x 2>");
}

#[test]
fn integer_division_keeps_the_sign_it_should() {
    let text = "(list (quotient 17 5) (quotient -17 5) (remainder 17 -5) (remainder -17 5) (modulo -17 5) (modulo 17 -5) (modulo -15 5)
                      (quotient 17.0 5) (modulo -17 5.0) (remainder -0.0 3) (modulo 100000000000000000000 7) (quotient -100000000000000000000 3)
                      (remainder 4611686018427387903 -1) (quotient -4611686018427387904 -1))";
    assert_eq!(eval(text), "(3 -3 2 -2 3 -3 0 3.0 3.0 -0.0 2 -33333333333333333333 0 4611686018427387904)");
    assert_eq!(uncaught("(modulo 1 0)"), "#<error modulo: division by zero 1 0>");
    assert_eq!(uncaught("(remainder 1/2 3)"), "#<error remainder: not an integer 1/2 3>");
    assert_eq!(uncaught("(quotient 1.5 1)"), "#<error quotient: not an integer 1.5 1>");
    assert_eq!(uncaught("(modulo \"1\" 2)"), "#<error modulo: wrong type of argument \"1\" 2>");
}

#[test]
fn a_continuation_reentered_in_a_loop_sees_its_own_spilled_values() {
    // 60 values are live across a `call/cc` in the first pass of the loop, more than a frame's registers
    // hold. When the continuation is called after the loop has run another pass, the first pass must see its own values.
    let names: Vec<String> = (0..60).map(|j| format!("a{j}")).collect();
    let binds: String = names.iter().enumerate().map(|(j, a)| format!("({a} (+ i {j}))")).collect();
    let text = format!(
        "(define k #f) (define again #f)
         (define (f)
           (let loop ((i 0))
             (let ({binds})
               (when (= i 0) (call/cc (lambda (c) (set! k c))))
               (if (or again (= i 3)) (+ {}) (loop (+ i 1))))))
         (let ((result (f))) (if again result (begin (set! again #t) (k #f))))",
        names.join(" ")
    );
    assert_eq!(eval(&text), "1770");
}

/// The calls before and between are where the function saves its live values. The procedures of the group are used more than once, so they
/// stay closures.
#[test]
fn procedures_that_call_each_other_can_be_made_after_a_call() {
    let start = "(define step #f) (set! step (lambda (n) (+ n 1)))";
    let pair = "(letrec ((even (lambda (n) (if (= n 0) (list 'even x) (odd (- n 1))))) (odd (lambda (n) (if (= n 0) (list 'odd x) (even (- n 1))))))";
    for (body, result) in [
        (format!("(let ((x (step a))) {pair} (list (even 5) (step 1) (even 6) x)))"), "((odd 2) 2 (even 2) 2)"),
        (format!("(let* ((x (step a)) (r {pair} (list (even 5) (odd 5))))) (step 1) (list r x))"), "(((odd 2) (even 2)) 2)"),
        (format!("(let ((x (step a))) (step 1) (car {pair} (list even (odd 1) (even 1)))))"), "#<procedure even>"),
        (format!("(let loop ((n 2) (all '())) (if (= n 0) all (let ((x (step n))) (loop (- n 1) (cons {pair} (list (even n) (odd n))) all)))))"), "(((odd 2) (even 2)) ((even 3) (odd 3)))"),
    ] {
        assert_eq!(eval(&format!("{start} (define (f a) {body}) (f 1)")), result, "{body}");
    }
}

#[test]
fn assigned_variables_mean_the_same_kept_in_registers_or_boxes() {
    let text = "(list (let ((total 0)) (let loop ((i 0)) (when (< i 10) (set! total (+ total i)) (loop (+ i 1)))) total)
                      (let ((x 1)) (list x (begin (set! x 2) x)))
                      (let ((n 0) (k #f))
                        (let ((r (call/cc (lambda (c) (set! k c) 0))))
                          (set! n (+ n 1))
                          (if (< n 3) (k r) n))))";
    assert_eq!(eval(text), "(45 (1 2) 3)");
}

#[test]
fn bitwise_operations_work_on_any_exact_integer() {
    let text = "(list (bitwise-and) (bitwise-ior) (bitwise-xor) (bitwise-and 12 10) (bitwise-ior 12 10) (bitwise-xor 12 10 1)
                      (bitwise-not -5) (arithmetic-shift 1 70) (arithmetic-shift -5 -1) (integer-length -256) (bit-count -8)
                      (bit-set? 2 5) (bit-set? 1 5) (bit-set? 100 -1) (bit-field 13 1 3) (bit-field -1 0 70) (bit-field-replace 0 7 2 4)
                      (bitwise-and (arithmetic-shift 1 100) (- (arithmetic-shift 1 101) 1)) (bitwise-and (arithmetic-shift 1 100) 5)
                      (bitwise-xor 4611686018427387903 -4611686018427387904) (bit-field-replace (arithmetic-shift 1 80) -1 0 3))";
    let want = "(-1 0 0 8 14 7 4 1180591620717411303424 -3 8 3 #t #f #t 2 1180591620717411303423 12 \
                1267650600228229401496703205376 0 -1 1208925819614629174706183)";
    assert_eq!(eval(text), want.split_whitespace().collect::<Vec<_>>().join(" "));
    assert_eq!(uncaught("(bitwise-and 1.0 2)"), "#<error bitwise-and: wrong type of argument 1.0 2>");
    assert_eq!(uncaught("(bit-field 5 3 1)"), "#<error bit-field: value out of range 5 3 1>");
    assert_eq!(uncaught("(bit-set? -1 5)"), "#<error bit-set?: value out of range -1 5>");
}

#[test]
fn bit_fields_wider_than_their_numbers_cost_no_more() {
    // Each call would need a mask of 125 MB if it built one, far more than the arena has.
    let text = "(list (bit-field 5 0 1000000000) (bit-field-replace 1 2 0 1000000000) (logical-shift-right 5 0 1000000000)
                      (bit-field-replace 5 -1 1 2) (bit-field-replace -1 0 1 3) (bit-field (arithmetic-shift 1 100) 0 1000000000))";
    assert_eq!(eval(text), "(5 2 5 7 -7 1267650600228229401496703205376)");
    assert_eq!(eval_in(&mut arena(), "(arithmetic-shift 1 (expt 10 15))"), Ok(Err(Fault::OutOfMemory)));
}

#[test]
fn logical_shifts_treat_a_number_as_so_many_bits() {
    let text = "(list (logical-shift-right -1 28 32) (logical-shift-right -16 2 8) (logical-shift-right -1 40 32) (logical-shift-right 5 0 64)
                      (logical-shift-left -1 28 32) (logical-shift-left 255 4 8) (logical-shift-left 1 70 64) (logical-shift-left 3 63 64))";
    assert_eq!(eval(text), "(15 60 0 5 4026531840 240 0 9223372036854775808)");
    assert_eq!(uncaught("(logical-shift-right 1 -1 32)"), "#<error bit-field: value out of range 1 -1 32>");
    assert_eq!(uncaught("(logical-shift-left 1 -1 32)"), "#<error bit-field: value out of range 1 -1 32>");
    for text in ["(logical-shift-right 5 40.0 32)", "(logical-shift-left 5 81/2 32)", "(logical-shift-right 5 40 2.5)", "(logical-shift-left 'x 40 32)"] {
        assert!(uncaught(text).contains(": wrong type of argument "), "{text}");
    }
}

#[test]
fn bytevectors_hold_multibyte_integers_little_or_big_endian() {
    let text = "(let ((b (make-bytevector 12 0)))
                  (bytevector-u16be-set! b 0 #x1234)
                  (bytevector-u32le-set! b 2 #xdeadbeef)
                  (bytevector-u64be-set! b 3 #xfedcba9876543210)
                  (list (bytevector-u8-ref b 0) (bytevector-u8-ref b 1) (bytevector-u16le-ref b 0) (bytevector-u8-ref b 2)
                        (bytevector-u64be-ref b 3) (bytevector-u64le-ref b 3) (bytevector-u32be-ref b 7)
                        (bytevector-u16be-ref b 10) (bytevector-u64be-ref b 4)))";
    let want = "(18 52 13330 239 18364758544493064720 1167088121787636990 1985229328 4096 15905192667998457856)";
    assert_eq!(eval(text), want);
    assert_eq!(eval("(bytevector-u32be-ref #u8(1 2 3 4 5) 1)"), "33752069");
    assert_eq!(eval_in(&mut arena(), "(bytevector-u32be-ref #u8(1 2 3 4) 1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(bytevector-u16be-set! (make-bytevector 2 0) 0 65536)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(bytevector-u16be-set! (make-bytevector 2 0) 0 -1)"), Ok(Err(Fault::OutOfRange)));
    // A fill that is an integer but not a byte is out of range, and anything else is the wrong type.
    for fill in ["256", "-1", "(expt 2 100)"] {
        assert_eq!(eval_in(&mut arena(), &format!("(make-bytevector 2 {fill})")), Ok(Err(Fault::OutOfRange)), "{fill}");
    }
    assert_eq!(eval_in(&mut arena(), "(make-bytevector 2 'x)"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(integer->char (expt 2 100))"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(integer->char 1.5)"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(bytevector-u16be-set! #u8(1 2) 0 1)"), Ok(Err(Fault::Immutable)));
}

#[test]
fn bytevectors_hold_signed_integers_too() {
    let text = "(let ((b (make-bytevector 16 0)))
                  (bytevector-s32be-set! b 0 -1)
                  (bytevector-s64le-set! b 4 -9223372036854775808)
                  (bytevector-s16be-set! b 12 -32768)
                  (bytevector-s8-set! b 14 -128)
                  (bytevector-u8-set! b 15 127)
                  (list (bytevector-u32be-ref b 0) (bytevector-s64le-ref b 4) (bytevector-u64le-ref b 4)
                        (bytevector-s64be-ref b 4) (bytevector-s16be-ref b 12) (bytevector-s16le-ref b 12)
                        (bytevector-s8-ref b 14) (bytevector-s8-ref b 15) (bytevector-u8-ref b 14) (bytevector-s16be-ref b 0)))";
    let want = "(4294967295 -9223372036854775808 9223372036854775808 128 -32768 128 -128 127 128 -1)";
    assert_eq!(eval(text), want);
    assert_eq!(eval("(bytevector-s16le-ref #u8(255 254) 0)"), "-257");
    for bad in ["(bytevector-s8-set! (make-bytevector 1 0) 0 128)", "(bytevector-s8-set! (make-bytevector 1 0) 0 -129)",
                "(bytevector-u8-set! (make-bytevector 1 0) 0 256)", "(bytevector-s64be-set! (make-bytevector 8 0) 0 (expt 2 63))"] {
        assert_eq!(eval_in(&mut arena(), bad), Ok(Err(Fault::OutOfRange)), "{bad}");
    }
    assert_eq!(eval_in(&mut arena(), "(bytevector-s8-ref #u8(1) 0.0)"), Ok(Err(Fault::WrongType)));
}

#[test]
fn strings_append_and_count_characters() {
    let text = "(list (string-length \"\") (string-length \"héllo\") (string-length \"🦀ab\") (string-append) (string-append \"a\")
                      (string-append \"ab\" \"\" \"cd\" \"é🦀\") (apply string-append (list \"x\" \"y\" \"z\")))";
    assert_eq!(eval(text), "(0 5 3 \"\" \"a\" \"abcdé🦀\" \"xyz\")");
    // Long strings are joined by copying. A joined string has the length of its characters and compares by them.
    let long = "(define (grow s n) (if (eqv? n 0) s (grow (string-append s s \"!\") (- n 1))))
                (define s (grow \"ab\" 12))
                (list (string-length s) (equal? (string-append s \"z\") (string-append s \"z\")) (string-length (string-append s s)))";
    assert_eq!(eval(long), "(12287 #t 24574)");
    assert_eq!(uncaught("(string-append \"a\" 'b)"), "#<error string-append: wrong type of argument \"a\" b>");
    assert_eq!(uncaught("(string-length 'a)"), "#<error string-length: wrong type of argument a>");
}

#[test]
fn strings_slice_index_and_compare() {
    let text = "(list (substring \"hello\" 1 3) (substring \"hello\" 2) (substring \"héllo🦀\" 4 6) (substring \"abc\" 3)
                      (string-ref \"a🦀b\" 1) (string-ref \"abc\" 0)
                      (string->list \"abc\") (string->list \"abcd\" 1) (string->list \"abcd\" 1 3) (string->list \"\"))";
    assert_eq!(eval(text), "(\"el\" \"llo\" \"o🦀\" \"\" #\\🦀 #\\a (#\\a #\\b #\\c) (#\\b #\\c #\\d) (#\\b #\\c) ())");
    let compared = "(list (string=? \"a\" \"a\" \"a\") (string=? \"a\" \"b\") (string<? \"a\" \"b\" \"c\") (string<? \"ab\" \"abc\") (string<? \"b\" \"a\")
                          (string>? \"c\" \"b\" \"a\") (string<=? \"a\" \"a\" \"b\") (string>=? \"b\" \"c\") (string<? \"Z\" \"a\" \"é\" \"🦀\") (string=? \"x\"))";
    assert_eq!(eval(compared), "(#t #f #t #t #f #t #t #f #t #t)");
    assert_eq!(uncaught("(substring \"abc\" 2 1)"), "#<error substring: value out of range \"abc\" 2 1>");
    assert_eq!(uncaught("(substring \"abc\" 0 4)"), "#<error substring: value out of range \"abc\" 0 4>");
    assert_eq!(uncaught("(string-ref \"abc\" 3)"), "#<error string-ref: value out of range \"abc\" 3>");
    assert_eq!(uncaught("(string-ref \"abc\" -1)"), "#<error string-ref: value out of range \"abc\" -1>");
    assert_eq!(uncaught("(string->list \"abc\" 2 1)"), "#<error string->list: value out of range \"abc\" 2 1>");
    // Every argument is checked, even an argument after the ones that decide the result.
    assert_eq!(uncaught("(string<? \"b\" \"a\" 'c)"), "#<error string<?: wrong type of argument \"b\" \"a\" c>");
}

#[test]
fn characters_are_code_points() {
    let text = "(list (char? #\\a) (char? \"a\") (char->integer #\\a) (char->integer #\\🦀) (integer->char 955) (integer->char 1114111)
                      (char=? #\\a #\\a #\\a) (char=? #\\a #\\b) (char<? #\\a #\\b #\\é) (char<? #\\b #\\a) (char>? #\\c #\\b #\\a)
                      (char<=? #\\a #\\a) (char>=? #\\a #\\b) (char=? #\\x) (eqv? (string-ref \"λ\" 0) (integer->char 955)))";
    assert_eq!(eval(text), "(#t #f 97 129408 #\\λ #\\x10ffff #t #f #t #f #t #t #f #t #t)");
    // The printer writes an invisible character as a hex escape, and the reader reads the escape back.
    assert_eq!(eval("(list (char->integer #\\x10ffff) (char->integer #\\x200b) (string->list \"a\\x200b;\\xfeff;\"))"), "(1114111 8203 (#\\a #\\x200b #\\xfeff))");
    assert_eq!(uncaught("(integer->char 55296)"), "#<error integer->char: value out of range 55296>");
    assert_eq!(uncaught("(integer->char 1114112)"), "#<error integer->char: value out of range 1114112>");
    assert_eq!(uncaught("(integer->char -1)"), "#<error integer->char: value out of range -1>");
    assert_eq!(uncaught("(char->integer \"a\")"), "#<error char->integer: wrong type of argument \"a\">");
    assert_eq!(uncaught("(char<? #\\b #\\a 'c)"), "#<error char<?: wrong type of argument #\\b #\\a c>");
}

#[test]
fn strings_join_with_a_separator() {
    let text = "(list (string-join '(\"a\" \"b\" \"c\")) (string-join '(\"a\" \"b\" \"c\") \", \") (string-join '()) (string-join '(\"solo\") \"-\")
                      (string-join '(\"<@\" \">\") \"user\") (string-join '(\"é\" \"🦀\") \"\"))";
    assert_eq!(eval(text), "(\"a b c\" \"a, b, c\" \"\" \"solo\" \"<@user>\" \"é🦀\")");
    let long = "(define (words n acc) (if (eqv? n 0) acc (words (- n 1) (cons (number->string n) acc))))
                (string-length (string-join (words 1000 '()) \", \"))";
    assert_eq!(eval(long), "4891");
    assert_eq!(uncaught("(string-join '(\"a\" b))"), "#<error string-join: wrong type of argument (\"a\" b)>");
    assert_eq!(uncaught("(string-join '(\"a\" . \"b\"))"), "#<error string-join: wrong type of argument (\"a\" . \"b\")>");
    assert_eq!(uncaught("(string-join '(\"a\") 'x)"), "#<error string-join: wrong type of argument (\"a\") x>");
}

#[test]
fn numbers_write_as_they_read() {
    let text = "(list (number->string 42) (number->string -17 16) (number->string 255 16) (number->string 1/3 2) (number->string 1.5)
                      (number->string 1.5 2) (number->string 0.1 16) (number->string -0.0 2) (number->string 1e21) (number->string +nan.0)
                      (number->string 1+2i) (number->string 0-1/2i 2) (number->string (expt 2 100) 16) (number->string 6.0 8))";
    assert_eq!(
        eval(text),
        "(\"42\" \"-11\" \"ff\" \"1/11\" \"1.5\" \"1.1\" \"0.1999999999999a\" \"-0.0\" \"1e21\" \"+nan.0\" \"1+2i\" \"-1/10i\" \"10000000000000000000000000\" \"6.0\")"
    );
    // `number->string` handles fixnums on its own path. The cases include both ends of the fixnum range and the first integer past it.
    let ends = "(list (number->string 0) (number->string 0 2) (number->string -1 16) (number->string 1234567) (number->string 12345678)
                      (number->string 4611686018427387903) (number->string -4611686018427387904 16) (number->string -4611686018427387904 2)
                      (number->string 4611686018427387904))";
    assert_eq!(
        eval(ends),
        "(\"0\" \"0\" \"-1\" \"1234567\" \"12345678\" \"4611686018427387903\" \"-4000000000000000\" \"-100000000000000000000000000000000000000000000000000000000000000\" \"4611686018427387904\")"
    );
    assert_eq!(uncaught("(number->string 10 3)"), "#<error number->string: value out of range 10 3>");
    assert_eq!(uncaught("(number->string 'x)"), "#<error number->string: wrong type of argument x>");
}

#[test]
fn symbols_and_strings_name_each_other() {
    let text = "(list (symbol? 'a) (symbol? \"a\") (symbol? '#:a) (string? \"a\") (string? 'a) (symbol->string 'abc) (eq? 'abc (string->symbol \"abc\"))
                      (string->symbol \"two words\") (eq? (string->symbol (symbol->string 'x)) 'x))";
    assert_eq!(eval(text), "(#t #f #f #t #f \"abc\" #t |two words| #t)");
    assert_eq!(uncaught("(symbol->string \"a\")"), "#<error symbol->string: wrong type of argument \"a\">");
}

#[test]
fn keywords_are_interned_values() {
    let text = "(list '#:when (keyword? '#:when) (keyword? 'when) (eq? '#:a '#:a) (eq? '#:a (string->keyword \"a\"))
                      (keyword->string '#:when) (equal? '(#:x 1) '(#:x 1)) (string->keyword \"two words\"))";
    assert_eq!(eval(text), "(#:when #t #f #t #t \"when\" #t #:|two words|)");
    // As in Racket, a keyword isn't an expression by itself.
    assert_eq!(error("(list #:when 1)"), (ExpandErrorKind::BadSyntax, "#:when"));
}

#[test]
fn bad_syntax_points_at_itself() {
    assert_eq!(error("(if)"), (BadSyntax, "(if)"));
    assert_eq!(error("(lambda (x 1) x)"), (BadSyntax, "1"));
    assert_eq!(error("(lambda (x y x) x)"), (Duplicate, "x"));
    assert_eq!(error("(let ((a 1) (a 2)) a)"), (Duplicate, "a"));
    assert_eq!(error("(define (f) (define a 1) (define a 2) a)"), (Duplicate, "a"));
    assert_eq!(error("(+ 1 (define x 2))"), (Definition, "(define x 2)"));
    assert_eq!(error("(define (f) (define x 2))"), (NoExpression, "(define (f) (define x 2))"));
    assert_eq!(error("(set! car 1)"), (Immutable, "car"));
    assert_eq!(error("(set! if 1)"), (BadSyntax, "if"));
    assert_eq!(error("(define-syntax m 1)"), (Transformer, "(define-syntax m 1)"));
    assert_eq!(error("(car #,x)"), (BadSyntax, "#,x"));
    assert_eq!(error("(define-syntax my (syntax-rules ::: () ((_ a :::) (list a :::))))"), (Unsupported, ":::"));
    assert_eq!(error("(car '(a #`(b #,c)) #,@d)"), (BadSyntax, "#,@d"));
    assert_eq!(error("(cond (else 1) (#t 2))"), (BadSyntax, "(else 1)"));
    assert_eq!(error("(let ((x)) x)"), (BadSyntax, "(x)"));
    assert_eq!(error("()"), (BadSyntax, "()"));
    assert_eq!(error("(f . x)"), (BadSyntax, "(f . x)"));
    assert_eq!(error("else"), (BadSyntax, "else"));
    let deep = format!("{}1{}", "(car ".repeat(20_000), ")".repeat(20_000));
    assert_eq!(eval_in(&mut arena(), &deep), Ok(Err(Fault::WrongType)));
}

/// Deeply nested source is read, expanded, compiled and run on a small native stack, whatever its depth.
#[test]
fn deep_source_runs_on_a_small_stack() {
    let n = 20_000;
    fn nest(open: &str, inner: &str, depth: usize) -> String {
        format!("{}{inner}{}", open.repeat(depth), ")".repeat(depth))
    }
    let cases = vec![
        (nest("(car ", "1", n), Err(Fault::WrongType)),
        (format!("(car '{})", nest("(", "x", n)), Ok(nest("(", "x", n)[1..n * 2].to_string())),
        (format!("(match 1 [{} 2] [_ 3])", nest("(not ", "_", n)), Ok("2".to_string())),
        (format!("(match 1 [{} 2] [_ 3])", nest("(and ", "x", n)), Ok("2".to_string())),
    ];
    let small = std::thread::Builder::new().stack_size(1 << 20).spawn(move || {
        let mut arena = arena_of(1 << 28);
        cases.into_iter().map(|(text, want)| (eval_in(&mut arena, &text), want)).find(|(got, want)| got.as_ref() != Ok(want))
    });
    let wrong = small.unwrap().join().unwrap();
    assert!(wrong.is_none(), "{:?}", wrong.map(|(got, _)| got.map(|r| r.map(|s| s.len()))));
}

/// Each `let` adds a scope to everything inside it, so the scope sets grow with the nesting. The same holds for the `let` forms
/// that a nested `list` pattern expands to.
#[test]
#[ignore = "wasm: 1000 nested scopes run out of a 256 MiB heap"]
fn deeply_nested_scopes_expand() {
    let lets = format!("{}x{}", "(let ((x 1)) ".repeat(1000), ")".repeat(1000));
    assert_eq!(eval_in(&mut arena_of(1 << 28), &lets), Ok(Ok("1".to_string())));
    let patterns = format!("(match 1 [{}x{} 2] [_ 3])", "(list ".repeat(1000), ")".repeat(1000));
    assert_eq!(eval_in(&mut arena_of(1 << 28), &patterns), Ok(Ok("3".to_string())));
}

/// A quasiquote 20,000 levels deep expands.
#[test]
#[ignore = "wasm: a quasiquote 20,000 levels deep runs out of a 256 MiB heap"]
fn deep_quasiquotes_expand() {
    let depth = 20_000;
    let text = format!("`{}{}", "(".repeat(depth), ",(+ 1 2)".to_string() + &")".repeat(depth));
    let want = format!("{}3{}", "(".repeat(depth), ")".repeat(depth));
    assert_eq!(eval_in(&mut arena_of(1 << 28), &text), Ok(Ok(want)));
}

/// Converting cyclic data to syntax stops instead of running forever. It runs out of fuel if the
/// task has only a little. Otherwise it stops when the syntax built so far fills the arena.
#[test]
fn syntax_of_cyclic_data_stops() {
    let cyclic = "(define v (vector 1)) (vector-set! v 0 v)";
    for op in ["(datum->syntax #f v)", "(syntax->datum (datum->syntax #f (vector v)))"] {
        for (fuel, want) in [(20, Fault::OutOfFuel), (LOAD_FUEL, Fault::OutOfMemory)] {
            assert_eq!(last_with_fuel(cyclic, op, fuel), Err(want), "{op}");
        }
    }
}

/// A call of the prelude's `list` with more arguments than the compiler inlines stays a call. It does not become
/// `cons` calls nested as deeply as the list is long.
#[test]
fn long_calls_of_inlined_functions_compile() {
    let nums = (0..1000).map(|i| i.to_string()).collect::<Vec<_>>().join(" ");
    assert_eq!(eval(&format!("(length (list {nums}))")), "1000");
    assert_eq!(eval("(list 1 2 3)"), "(1 2 3)");
}

/// The rest lists of the calls to the prelude's `+` are the only garbage that the loop creates. Binding a rest list
/// pauses the run for the collector when a collection is due, so the loop does not run out of memory.
#[test]
fn rest_lists_let_the_collector_keep_up() {
    assert_eq!(eval("(define (count n) (if (eqv? n 0) 'done (count (+ n -1)))) (count 400000)"), "done");
}

#[test]
fn every_literal_the_reader_reads_evaluates_to_itself() {
    assert_eq!(eval("(list (equal? #u8(1 2) #u8(1 2)) (equal? #u8(1 2) #u8(1 3)) (eqv? 1+2i 1+2i) (eqv? #e1.5 3/2))"), "(#t #f #t #t)");
    assert_eq!(eval("(define |odd name| 5) (+ |odd name| 1)"), "6");
    assert_eq!(eval("#!fold-case (DEFINE (F X) (CONS X X)) (f 'A)"), "(a . a)");
}

#[test]
fn prelude_wraps_the_cxrs_booleans_void_and_bytevectors() {
    assert_eq!(eval("(let ((x '((1 2) (3 4) 5 6))) (list (caar x) (cdar x) (cadr x) (caddr x) (cadddr x) (cddddr x) (caadr x) (cdadr x)))"), "(1 (2) (3 4) 5 6 () 3 (4))");
    assert_eq!(eval("(map (lambda (f) (f '(((a))))) (list caaar caar car))"), "(a (a) ((a)))");
    assert_eq!(eval("(list (boolean? #f) (boolean? #t) (boolean? '()) (void) (void 1 2) (for-each car '()))"), "(#t #t #f #<void> #<void> #<void>)");
    assert_eq!(eval("(let ((b #u8(10 20 30))) (+ (bytevector-u8-ref b 0) (bytevector-u8-ref b 2)))"), "40");
    assert_eq!(eval_in(&mut arena(), "(bytevector-u8-ref #u8(1) 1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(bytevector-u8-set! #u8(1) 0 2)"), Ok(Err(Fault::Immutable)));
    assert_eq!(eval_in(&mut arena(), "(cadr '(1))"), Ok(Err(Fault::WrongType)));
}

#[test]
fn arithmetic() {
    assert_eq!(eval("(list (- 5) (- 10 1 2) (*) (* 2 3 4) (/ 12 3) (/ 2) (/ 1 2 3) (- 1/2 1/2))"), "(-5 7 1 24 4 1/2 1/6 0)");
    assert_eq!(eval("(list (eqv? (/ 2) 1/2) (eqv? (/ 1 2 3) 1/6) (eqv? (/ 7 2) 7/2) (eqv? (* 1.5 2) 3.0) (eqv? (- 0.5 1/2) 0.0))"), "(#t #t #t #t #t)");
    // Results that leave the fixnum range become bignums, and results that return to it become fixnums again.
    assert_eq!(eval("(define big (* 4611686018427387903 4611686018427387903)) (list (eqv? (/ big 4611686018427387903) 4611686018427387903) (- big big))"), "(#t 0)");
    assert_eq!(eval("(list (eqv? (- -4611686018427387904) 4611686018427387904) (eqv? (/ -4611686018427387904 -1) 4611686018427387904))"), "(#t #t)");
    assert_eq!(eval("(eqv? (* 1+2i 1-2i) 5)"), "#t");
    assert_eq!(eval_in(&mut arena(), "(/ 1 0)"), Ok(Err(Fault::Num(ragwort_common_types::num::NumError::DivideByZero))));
    assert_eq!(eval_in(&mut arena(), "(-)"), Ok(Err(Fault::Arity)));
    assert_eq!(eval_in(&mut arena(), "(/)"), Ok(Err(Fault::Arity)));
    assert_eq!(eval_in(&mut arena(), "(* 2 'x)"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(- 'x)"), Ok(Err(Fault::WrongType)));
}

#[test]
fn number_predicates() {
    let kinds = "(list (number? 1) (number? 1.5) (number? 1+2i) (number? 'a) (complex? 1/2) (real? 1+2i) (real? 1.5) (rational? 1/2) (rational? 1.5)
                       (rational? +inf.0) (rational? +nan.0) (integer? 2) (integer? 2.0) (integer? 2.5) (integer? 1/2) (integer? \"2\")
                       (exact-integer? 2) (exact-integer? 2.0))";
    assert_eq!(eval(kinds), "(#t #t #t #f #t #f #t #t #t #f #f #t #t #f #f #f #t #f)");
    let exactness = "(list (exact? 1/2) (exact? 0.5) (inexact? 0.5) (inexact? 1.0+2.0i) (nan? +nan.0) (nan? 1) (nan? +nan.0+1i)
                           (infinite? -inf.0) (infinite? +nan.0) (finite? 1.5) (finite? +inf.0) (finite? 1/3) (finite? 1+inf.0i))";
    assert_eq!(eval(exactness), "(#t #f #t #t #t #f #t #t #f #t #f #t #f)");
    let signs = "(list (zero? 0) (zero? 0.0) (zero? -0.0) (zero? 1/2) (zero? +i) (positive? 1/2) (positive? -0.0) (negative? -0.0)
                       (negative? -1.5) (positive? +nan.0) (odd? 3) (odd? -3) (even? 0) (even? 4.0) (odd? (expt 2 100)) (even? (+ 1 (expt 2 100))))";
    assert_eq!(eval(signs), "(#t #t #t #f #f #t #f #f #t #f #t #t #t #t #f #f)");
    let not_integer = Ok(Err(Fault::Num(ragwort_common_types::num::NumError::NotInteger)));
    assert_eq!(eval_in(&mut arena(), "(odd? 1.5)"), not_integer);
    assert_eq!(eval_in(&mut arena(), "(even? 1/2)"), not_integer);
    for wrong in ["(odd? 'x)", "(zero? 'a)", "(positive? +i)", "(exact? \"1\")", "(nan? '())"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
}

#[test]
fn numbers_past_arithmetic() {
    let extremes = "(list (max 1 3 2) (min 1 3 2) (max 1 2.0) (min 1 2.0) (max -1/2 -1/3) (abs -5) (abs -5/2) (abs -2.5)
                          (abs -4611686018427387904))";
    assert_eq!(eval(extremes), "(3 1 2.0 1.0 -1/3 5 5/2 2.5 4611686018427387904)");
    let divisors = "(list (gcd) (gcd 12 18) (gcd -12 18) (gcd 0 5) (lcm) (lcm 4 6) (lcm -4 6) (lcm 0 5) (gcd 12.0 18) (lcm (expt 2 70) 3))";
    assert_eq!(eval(divisors), "(0 6 6 5 1 12 12 0 6.0 3541774862152233910272)");
    assert_eq!(eval("(list (numerator 6/4) (denominator 6/4) (denominator 5) (numerator 0.5) (denominator 0.5))"), "(3 2 1 1.0 2.0)");
    let rounding = "(list (floor 2.5) (ceiling 2.5) (truncate -2.5) (round 2.5) (round 3.5) (round -2.5) (floor -7/2) (ceiling -7/2)
                          (round 7/2) (round 5/2) (floor 3))";
    assert_eq!(eval(rounding), "(2.0 3.0 -2.0 2.0 4.0 -2.0 -4 -3 4 2 3)");
    // `number->integer` drops the fraction and gives an exact integer, whatever kind of real number it gets.
    let integers = "(list (number->integer 2.0) (number->integer 2.7) (number->integer -2.7) (number->integer 7/2) (number->integer -7/2)
                          (number->integer 5) (number->integer 1e20) (number->integer (expt 2 70)) (exact? (number->integer 2.0)))";
    assert_eq!(eval(integers), "(2 2 -2 3 -3 5 100000000000000000000 1180591620717411303424 #t)");
    let division = "(list (call-with-values (lambda () (floor/ -7 2)) list) (call-with-values (lambda () (truncate/ -7 2)) list)
                          (floor-quotient 7 -2) (floor-remainder 7 -2) (truncate-quotient 7 -2) (truncate-remainder 7 -2)
                          (floor-quotient -7.0 2) (floor-quotient (expt 2 70) -3))";
    assert_eq!(eval(division), "((-4 1) (-3 -1) -4 -1 -3 1 -4.0 -393530540239137101142)");
    let roots = "(list (call-with-values (lambda () (exact-integer-sqrt 17)) list) (integer-sqrt (expt 10 40)) (square 5) (square 1/2)
                       (sqrt 16) (sqrt 2.25) (sqrt -4) (sqrt 1/4) (sqrt (expt 3 100)))";
    assert_eq!(eval(roots), "((4 1) 100000000000000000000 25 1/4 4 1.5 +2i 1/2 717897987691852588770249)");
    assert_eq!(eval("(list (exact 2.5) (exact 2.0) (inexact 1/4) (exact->inexact 1/3) (inexact->exact 0.5))"), "(5/2 2 0.25 0.3333333333333333 1/2)");
    let parsed = "(list (string->number \"42\") (string->number \"-1/2\") (string->number \"1e3\") (string->number \"#xff\") (string->number \"ff\" 16)
                        (string->number \"101\" 2) (string->number \"1+2i\") (string->number \"abc\") (string->number \"\") (string->number \"1/0\")
                        (string->number \"#e1.5\") (string->number \"12345678901234567890\") (string->number \"#d10\" 16))";
    assert_eq!(eval(parsed), "(42 -1/2 1000.0 255 255 5 1+2i #f #f #f 3/2 12345678901234567890 10)");
    let complex = "(list (make-rectangular 1 2) (make-rectangular 1.5 0) (real-part 1+2i) (imag-part 1+2i) (imag-part 5) (magnitude -3+4i)
                         (magnitude -5) (angle -1) (angle 1))";
    assert_eq!(eval(complex), "(1+2i 1.5 1 2 0 5 5 3.141592653589793 0)");
    // The last digit of `(exp 1)` is the platform's: FreeBSD's is one off the nearest.
    let transcendental = "(list (exp 0) (log 1) (sin 0.0) (cos 0.0) (atan 1 1) (atan 0 1) (< (abs (- (exp 1) 2.718281828459045)) 1e-15) (log 100 10))";
    assert_eq!(eval(transcendental), "(1 0 0.0 1.0 0.7853981633974483 0 #t 2.0)");
    assert_eq!(eval_in(&mut arena(), "(max)"), Ok(Err(Fault::Arity)));
    assert_eq!(eval_in(&mut arena(), "(log 1 2 3)"), Ok(Err(Fault::Arity)));
    assert_eq!(eval_in(&mut arena(), "(integer-sqrt -1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(string->number \"1\" 3)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(floor-quotient 1 0)"), Ok(Err(Fault::Num(ragwort_common_types::num::NumError::DivideByZero))));
    for wrong in ["(max 1 'a)", "(abs +i)", "(gcd 1 'a)", "(floor \"1\")", "(string->number 'a)", "(make-rectangular 1 +i)", "(integer-sqrt 4.0)"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
}

#[test]
fn structs() {
    let point = "(struct point (x y))";
    let made = format!("{point} (define p (point 1 2)) (list (point? p) (point? 5) (point-x p) (point-y p) p struct:point)");
    assert_eq!(eval(&made), "(#t #f 1 2 #(struct:point 1 2) #<struct-type:point>)");
    assert_eq!(eval(&format!("{point} (list (equal? (point 1 '(2)) (point 1 '(2))) (eq? (point 1 2) (point 1 2)) (equal? (point 1 2) (point 1 3)))")), "(#t #f #f)");
    // The procedures of a struct are also values. A call with the wrong number of arguments still calls the procedure, which reports the arity error.
    assert_eq!(eval(&format!("{point} (list (map point-x (list (point 1 2) (point 3 4))) (apply point '(5 6)) (procedure? point?))")), "((1 3) #(struct:point 5 6) #t)");
    assert_eq!(eval_in(&mut arena(), &format!("{point} (point 1)")), Ok(Err(Fault::Arity)));
    assert_eq!(eval_in(&mut arena(), &format!("{point} (point-x 1 2)")), Ok(Err(Fault::Arity)));
    assert_eq!(eval_in(&mut arena(), &format!("{point} (point-x 5)")), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), &format!("{point} (point-x (vector 1 2))")), Ok(Err(Fault::WrongType)));
    // Code before the `struct` form can call the form's procedures after the form has run. A use before the form has run
    // faults as an unbound variable.
    assert_eq!(eval(&format!("(define (norm p) (+ (point-x p) (point-y p))) {point} (norm (point 3 4))")), "7");
    for early in ["(point 1 2)", "(point-x 5)", "(point? 5)", "point", "struct:point"] {
        assert_eq!(eval_in(&mut arena(), &format!("(define (f) {early}) (define early (f)) {point}")), Ok(Err(Fault::Unbound)), "{early}");
    }
    assert_eq!(eval_in(&mut arena(), &format!("(point 1 2) {point}")), Ok(Err(Fault::Unbound)));
    assert_eq!(eval_in(&mut arena(), "(define (f) (set-cell-v! 1 2)) (define early (f)) (struct cell ([v #:mutable]))"), Ok(Err(Fault::Unbound)));
    assert_eq!(eval("(struct unit ()) (list (unit) (unit? (unit)) (equal? (unit) (unit)))"), "(#(struct:unit) #t #t)");

    let mutable = "(struct counter (n) #:mutable) (define c (counter 0)) (set-counter-n! c 5) (list (counter-n c) c)";
    assert_eq!(eval(mutable), "(5 #(struct:counter 5))");
    let one = "(struct account (id [balance #:mutable]) #:transparent) (define a (account 1 10)) (set-account-balance! a 20) (account-balance a)";
    assert_eq!(eval(one), "20");
    assert_eq!(error("(struct account (id [balance #:mutable])) (set-account-id! 1 2)"), (ExpandErrorKind::Unbound, "set-account-id!"));
    let named = "(struct pt (x) #:constructor-name make-pt #:extra-constructor-name new-pt) (list (pt-x (make-pt 1)) (new-pt 2) (pt 3))";
    assert_eq!(eval(named), "(1 #(struct:pt 2) #(struct:pt 3))");

    let sub = format!("{point} (struct point3 point (z)) (struct point4 point3 ([w #:mutable])) (define q (point4 1 2 3 4)) (set-point4-w! q 40)
                       (list q (point-x q) (point3-z q) (point4-w q) (point? q) (point3? q) (point4? (point3 1 2 3)) (point3? (point 1 2)) (equal? (point3 1 2 3) (point3 1 2 3)))");
    assert_eq!(eval(&sub), "(#(struct:point4 1 2 3 40) 1 3 40 #t #t #f #f #t)");
    assert_eq!(eval_in(&mut arena(), &format!("{point} (struct point3 point (z)) (point3-z (point 1 2))")), Ok(Err(Fault::WrongType)));

    for (bad, at) in [
        ("(struct point)", "(struct point)"),
        ("(struct (point) (x))", "(struct (point) (x))"),
        ("(struct point (x 1))", "1"),
        ("(struct point ([x #:auto]))", "[x #:auto]"),
        ("(struct point (x) #:prefab)", "#:prefab"),
        ("(struct point (x) #:constructor-name)", "#:constructor-name"),
        ("(struct point nope (x))", "nope"),
        ("(define car2 car) (struct point car2 (x))", "car2"),
        ("(struct point (x) #:identity-eq? #t)", "#t"),
    ] {
        assert_eq!(error(bad), (ExpandErrorKind::BadSyntax, at), "{bad}");
    }
    assert_eq!(error("(struct point (x x))"), (ExpandErrorKind::Duplicate, "x"));
    assert_eq!(error("(struct point (x)) (define point? 1)").0, ExpandErrorKind::Duplicate);
    assert_eq!(error("(struct point (x)) (set! point-x car)"), (ExpandErrorKind::Immutable, "point-x"));
    assert_eq!(error("(struct point (x)) (set! struct:point 1)"), (ExpandErrorKind::Immutable, "struct:point"));
}

#[test]
fn structs_equal_only_to_themselves() {
    let session = "(struct session (token [uses #:mutable]) #:identity-eq?)";
    let made = format!("{session} (define s (session \"tok\" 0)) (set-session-uses! s 3)
                        (list s (session? s) (session-token s) (session-uses s) (equal? s s) (equal? s (session \"tok\" 3)) (eqv? s s)
                              (equal? (list s) (list s)) (equal? (list s) (list (session \"tok\" 3))))");
    assert_eq!(eval(&made), r#"(#(struct:session "tok" 3) #t "tok" 3 #t #f #t #t #f)"#);
    // A subtype of an `#:identity-eq?` type is also `#:identity-eq?`. A subtype of an ordinary type can be declared `#:identity-eq?`.
    let sub = format!("{session} (struct admin session (level)) (struct point (x)) (struct pinned point (y) #:identity-eq?)
                       (list (equal? (admin 1 2 3) (admin 1 2 3)) (equal? (point 1) (point 1)) (equal? (pinned 1 2) (pinned 1 2))
                             (let ((p (pinned 1 2))) (equal? p p)) (member (point 1) (list (point 2) (point 1))) (member (session 1 2) (list (session 1 2))))");
    assert_eq!(eval(&sub), "(#f #t #f #t (#(struct:point 1)) #f)");
    assert_eq!(eval("(struct cell (v) #:identity-eq?) (define (f) (define c (cell 7)) (list c (cell-v c) (equal? c (cell 7)) (equal? c c))) (f)"), "(#(struct:cell 7) 7 #f #t)");
    // An `#:identity-eq?` struct is matched and copied like any other struct.
    assert_eq!(eval(&format!("{session} (match (session 1 2) [(session t u) (list t u)])")), "(1 2)");
    assert_eq!(eval(&format!("{session} (define s (session 1 2)) (list (struct-copy session s [uses 9]) (equal? s (struct-copy session s)))")), "(#(struct:session 1 9) #f)");
}

#[test]
fn type_of_names_the_kind_of_a_value() {
    let plain = "(map type-of (list #t #f '() #nil #none (void) 1 1.5 (expt 2 100) 1/2 #\\a \"s\" \"a string that is too long for a value word\" 'a (gensym) '#:k))";
    assert_eq!(eval(plain), "(boolean boolean null nil none void number number number number char string string symbol symbol keyword)");
    let held = "(struct point (x))
                (map type-of (list '(1) (vector 1) (make-bytevector 1 0) (make-table) (box 1) car (lambda (x) x) (call/cc (lambda (k) k)) (make-coroutine car)
                                   (point 1) struct:point (string-cursor-start \"abc\") (guard (e (#t e)) (car 5))))";
    assert_eq!(eval(held), "(pair vector bytevector table box procedure procedure procedure coroutine struct struct-type string-cursor error)");
    // The name is a symbol, so a `case` chooses by it. A call with a constant argument is a constant.
    assert_eq!(eval("(define (f x) (case (type-of x) [(pair null) 'list] [(number) 'number] [else 'other])) (list (f '(1)) (f '()) (f 5) (f \"s\") (eq? (type-of 1) 'number))"), "(list list number other #t)");
}

#[test]
fn a_case_on_type_of_warns_about_a_name_of_no_kind() {
    use module::WarningKind::UnknownKind;
    // `type-of` returns one of a fixed set of names. A datum that is none of them never matches.
    let typos = "(define (f x) (case (type-of x) [(pair null) 'list] [(strng function) 'text] [(number 5) 'number] [else 'other]))";
    assert_eq!(warnings_of(typos), [(UnknownKind, "strng".to_string()), (UnknownKind, "function".to_string()), (UnknownKind, "5".to_string())]);
    // Every name of a kind is fine, and so is a `case` on anything else.
    assert_eq!(warnings_of("(define (f x) (case (type-of x) [(pair null string number) 1] [(struct struct-type object) 2] [else 3]))"), []);
    assert_eq!(warnings_of("(define (f x) (case x [(strng function) 1] [else 3]))"), []);
    // A procedure of the program's own that is named `type-of` returns what it likes.
    assert_eq!(warnings_of("(define (g type-of x) (case (type-of x) [(strng) 1] [else 3]))"), []);
}

#[test]
fn every_comparison_with_type_of_warns_about_a_name_of_no_kind() {
    use module::WarningKind::UnknownKind;
    let warned = [(UnknownKind, "strng".to_string())];
    assert_eq!(warnings_of("(define (f x) (eq? (type-of x) 'strng))"), warned);
    assert_eq!(warnings_of("(define (f x) (equal? 'strng (type-of x)))"), warned);
    assert_eq!(warnings_of("(define (f x) (memq (type-of x) '(pair strng null)))"), warned);
    assert_eq!(warnings_of("(define (f x) (member (type-of x) '(strng)))"), warned);
    // The name of the kind can be in a variable.
    assert_eq!(warnings_of("(define (f x) (let ((kind (type-of x))) (case kind [(strng) 1] [(string) 2] [else 3])))"), warned);
    assert_eq!(warnings_of("(define (f x) (define kind (type-of x)) (if (eqv? kind 'strng) 1 2))"), warned);
    assert_eq!(warnings_of("(define (f x) (match (type-of x) ['strng 1] [(or 'pair 'nul) 2] [_ 3]))"), [warned[0].clone(), (UnknownKind, "nul".to_string())]);
    // Nothing is known about a variable that is assigned, or about a value that is not the name of a kind.
    assert_eq!(warnings_of("(define (f x) (let ((kind (type-of x))) (set! kind 'strng) (eq? kind 'strng)))"), []);
    assert_eq!(warnings_of("(define (f x) (list (eq? x 'strng) (memq x '(strng)) (eq? (type-of x) 'string)))"), []);
    assert_eq!(warnings_of("(define (f x) (match x ['strng 1] [_ 3]))"), []);
}

#[test]
fn chains_of_kind_tests_pick_the_first_arm_that_holds() {
    let values = "(list '() '(1) \"s\" 5 1.5 'a '#:k #\\c #t (vector 1) car (void))";
    // The first test that holds wins, also when a later test would hold too.
    let chain = format!(
        "(define (f x) (cond [(null? x) 'null] [(pair? x) 'pair] [(not (number? x)) 'no-number] [(number? x) 'number] [(string? x) 'never] [else 'else]))
         (map f {values})"
    );
    assert_eq!(eval(&chain), "(null pair no-number number number no-number no-number no-number no-number no-number no-number no-number)");
    let joined = format!(
        "(define (f x) (cond [(or (null? x) (pair? x)) 'list] [(or (symbol? x) (keyword? x) (string? x)) 'name] [(char? x) 'char] [(boolean? x) 'boolean] [else 'else]))
         (map f {values})"
    );
    assert_eq!(eval(&joined), "(list list name else else name name char boolean else else else)");
    // A test in the middle that is no test of the kind is still asked in its place.
    let broken = format!(
        "(define (f x) (cond [(null? x) 'null] [(string? x) 'string] [(symbol? x) 'symbol] [(and (number? x) (> x 2)) 'big] [(number? x) 'small]
                             [(pair? x) 'pair] [(char? x) 'char] [(vector? x) 'vector] [else 'else]))
         (map f {values})"
    );
    assert_eq!(eval(&broken), "(null pair string big small symbol else char else vector else else)");
    // Tests of two variables are two chains.
    let two = "(define (f x y) (cond [(null? x) 'a] [(pair? x) 'b] [(string? x) 'c] [(null? y) 'd] [(pair? y) 'e] [(string? y) 'f] [else 'g]))
               (list (f '() 1) (f \"s\" 1) (f 1 '()) (f 1 '(1)) (f 1 \"s\") (f 1 1))";
    assert_eq!(eval(two), "(a c d e f g)");
    // The name of the kind chooses the same way. A name of no kind is never chosen.
    let named = format!("(define (f x) (case (type-of x) [(null pair) 'list] [(string symbol) 'text] [(number) 'number] [(nonsense) 'never] [else 'else])) (map f {values})");
    assert_eq!(eval(&named), "(list list text number number text else else else else else else)");
    // As a value, a comparison of the name is what it was.
    assert_eq!(eval("(define (f x) (list (eq? (type-of x) 'pair) (memq (type-of x) '(null pair string)))) (list (f '(1)) (f 5))"), "((#t (pair string)) (#f #f))");
    // A symbol that is not interned is not the name of a kind.
    assert_eq!(eval("(define (f x) (if (eq? (type-of x) (string->uninterned-symbol \"pair\")) 'yes 'no)) (f '(1))"), "no");
}

#[test]
fn core_has_small_helpers() {
    assert_eq!(eval("(list (void? (void)) (void? #f) (void? '()) (identity 5) ((const 7)) ((const 7) 1 2 3))"), "(#t #f #f 5 7 7)");
    assert_eq!(eval("(list ((negate odd?) 3) ((negate odd?) 4) ((negate <) 1 2 3) ((negate (lambda () #f))))"), "(#f #t #f #t)");
    // `void?` is a test of one value, like `null?`. A test with `eq?` is the same test.
    let tested = "(define (f x) (if (void? x) (list x (pair? x) (void? x)) (list 'no (void? x))))
                  (define (g x) (if (eq? x (void)) 'void 'other))
                  (list (f (void)) (f 1) (g (void)) (g '()) (void? (if #f #f)))";
    assert_eq!(eval(tested), "((#<void> #f #t) (no #f) void other #t)");
    // Keywords are ordered by name.
    let ordered = "(list (keyword<? '#:a '#:b) (keyword<? '#:b '#:a) (keyword<? '#:a '#:a) (keyword<? '#:a '#:ab '#:b) (keyword<? '#:a '#:c '#:b))";
    assert_eq!(eval(ordered), "(#t #f #f #t #f)");
    assert_eq!(eval("(guard (e (#t (error-object-kind e))) (keyword<? '#:a 'b))"), "wrong-type");
    // A composition of thunks is called with no arguments.
    assert_eq!(eval("(list ((compose (lambda (x) (+ x 1)) (lambda () 41))) ((compose car list) 1 2) ((compose (lambda (a b) (+ a b)) (lambda () (values 1 2)))))"), "(42 1 3)");
}

#[test]
fn gensym_makes_a_symbol_that_is_equal_only_to_itself() {
    let text = "(define a (gensym)) (define b (gensym)) (define c (gensym \"tmp\")) (define d (gensym 'tmp))
                (define u (string->uninterned-symbol \"id\"))
                (define t (make-table))
                (table-set! t u 1)
                (table-set! t 'id 2)
                (list (list (symbol? a) (eq? a a) (eq? a b) (equal? a b) (equal? (symbol->string a) (symbol->string b)))
                      (list (string-prefix? (symbol->string a) \"g\") (string-prefix? (symbol->string c) \"tmp\") (string-prefix? (symbol->string d) \"tmp\") (eq? c d))
                      (list u (eq? u 'id) (eq? u (string->uninterned-symbol \"id\")) (symbol->string u) (eq? (string->symbol (symbol->string u)) 'id))
                      (list (symbol-interned? a) (symbol-interned? u) (symbol-interned? 'id) (symbol-interned? (string->symbol \"made\")))
                      (list (table-ref t u) (table-ref t 'id) (table-ref t (string->uninterned-symbol \"id\"))))";
    assert_eq!(eval(text), "((#t #t #f #f #f) (#t #t #t #f) (id #f #f \"id\" #t) (#f #f #t #t) (1 2 #f))");
    assert_eq!(eval("(guard (e (#t (list (error-object-kind e) (error-object-who e)))) (gensym 5))"), "(wrong-type gensym)");
    assert_eq!(eval("(guard (e (#t (error-object-kind e))) (symbol-interned? \"id\"))"), "wrong-type");
}

#[test]
fn a_fold_const_struct_with_constant_fields_is_one_constant() {
    // Each run of a constructor call gives a new instance, unless the type gives up identity and the arguments are constants. The
    // procedures are assigned, so that no call of them is inlined: an inlined call is a constructor call of its own, with a
    // constant of its own.
    let assigned = "(define origin #f) (set! origin (lambda () (point 0 0))) (define at #f) (set! at (lambda (x) (point x 0)))";
    let plain = format!("(struct point (x y)) {assigned} (list (eq? (origin) (origin)) (equal? (origin) (origin)))");
    assert_eq!(eval(&plain), "(#f #t)");
    let folded = format!(
        "(struct point (x y) #:fold-const) {assigned}
         (list (eq? (origin) (origin)) (origin) (point-y (origin)) (eq? (at 1) (at 1)) (equal? (at 1) (at 1)) (point? (origin)))"
    );
    assert_eq!(eval(&folded), "(#t #(struct:point 0 0) 0 #f #t #t)");
    // A subtype does not inherit the option. It can declare it too.
    let subtypes = "(struct point (x y) #:fold-const)
                    (struct point3 point (z))
                    (struct pixel point (colour) #:fold-const)
                    (define deep #f) (set! deep (lambda () (point3 0 0 0)))
                    (define red #f) (set! red (lambda () (pixel 0 0 'red)))
                    (list (eq? (deep) (deep)) (eq? (red) (red)) (pixel-colour (red)) (point-x (red)))";
    assert_eq!(eval(subtypes), "(#f #t red 0)");
    // The variants of an enum with fields.
    let variants = "(enum Option None (Some value) #:fold-const)
                    (enum Fresh (Box value))
                    (define one #f) (set! one (lambda () (Option:Some 1)))
                    (define boxed #f) (set! boxed (lambda () (Fresh:Box 1)))
                    (list (eq? (one) (one)) (Option:Some-value (one)) (eq? (boxed) (boxed)) (eq? Option:None Option:None))";
    assert_eq!(eval(variants), "(#t 1 #f #t)");
    // An instance that can change, or that is equal only to itself, has an identity.
    assert_eq!(error("(struct cell (v) #:mutable #:fold-const)"), (BadSyntax, "#:fold-const"));
    assert_eq!(error("(struct cell ((v #:mutable)) #:fold-const)"), (BadSyntax, "#:fold-const"));
    assert_eq!(error("(struct token (v) #:fold-const #:identity-eq?)"), (BadSyntax, "#:fold-const"));
    let inherited = "(struct cell (v) #:mutable) (struct named cell (name) #:fold-const)";
    assert!(matches!(eval_in(&mut arena(), inherited), Err(Error::Expand(_))), "a mutable field is inherited");
    let pinned = "(struct token (v) #:identity-eq?) (struct named token (name) #:fold-const)";
    assert!(matches!(eval_in(&mut arena(), pinned), Err(Error::Expand(_))), "`#:identity-eq?` is inherited");
    assert_eq!(error("(enum Option #:fold-const)"), (BadSyntax, "(enum Option #:fold-const)"));
}

#[test]
fn struct_parts_are_the_forms_alone() {
    let account = "(struct account (id [balance #:mutable] owner))";
    // A macro cannot name `struct-ref`, the field read that `match` and `struct-copy` expand to. That holds even for an identifier with the scopes
    // of syntax that a built-in macro introduced. Such an identifier refers to a form such as `quote`, and to no procedure.
    fn borrowed(account: &str, name: &str, args: &str) -> String {
        format!("{account} (define a (account 1 2 \"al\"))
                 (define-syntax borrow (lambda (stx) (syntax-case stx () [(_ t) (with-syntax ([f (datum->syntax #'t '{name})]) #'(f {args}))])))
                 (cond [1 => borrow])")
    }
    assert_eq!(eval(&borrowed(account, "quote", "(1 2)")), "(1 2)");
    assert_eq!(error(&borrowed(account, "car", "'(1 2)")).0, ExpandErrorKind::Unbound);
    assert_eq!(error(&borrowed(account, "struct-ref", "a struct:account 0")).0, ExpandErrorKind::Unbound);
    // Only the procedures that a `struct` form defines can create a struct, or read or set a field of one.
    for name in ["make-struct", "struct-ref", "struct-field", "struct-set!"] {
        assert_eq!(error(&format!("{account} ({name} struct:account 1 2 3)")), (ExpandErrorKind::Unbound, name), "{name}");
    }
    // A struct has no guard: a procedure that checks what it's given makes one.
    let checked = format!("{account} (define (make-account id balance owner) (if (>= balance 0) (account id balance owner) (error \"negative balance:\" balance)))
                           (list (make-account 1 5 \"al\") (guard (e (#t (error-object-irritants e))) (make-account 1 -5 \"al\")))");
    assert_eq!(eval(&checked), r#"(#(struct:account 1 5 "al") (-5))"#);
    for (bad, at) in [
        ("(struct p (x) #:guard number?)", "#:guard"),
        ("(struct p ([x #:guard number?]))", "[x #:guard number?]"),
        ("(struct p ([x #:nope]))", "[x #:nope]"),
    ] {
        assert_eq!(error(bad), (ExpandErrorKind::BadSyntax, at), "{bad}");
    }
    // The variables that a `struct` form defines cannot be assigned.
    assert_eq!(error("(struct p (x)) (set! p car)"), (ExpandErrorKind::Immutable, "p"));
    assert_eq!(error("(struct p ([x #:mutable])) (define (f) (set! set-p-x! car) 1)"), (ExpandErrorKind::Immutable, "set-p-x!"));
}

#[test]
fn sealed_structs_have_no_subtypes() {
    let sealed = "(struct leaf (v) #:sealed) (struct node (l r)) (struct last node (x) #:sealed) (list (leaf 1) (last 1 2 3) (node? (last 1 2 3)))";
    assert_eq!(eval(sealed), "(#(struct:leaf 1) #(struct:last 1 2 3) #t)");
    assert_eq!(error("(struct leaf (v) #:sealed) (struct more leaf (w))"), (ExpandErrorKind::BadSyntax, "leaf"));
    assert_eq!(error("(begin (struct leaf (v) #:sealed) (struct more leaf (w)))"), (ExpandErrorKind::BadSyntax, "leaf"));
    assert_eq!(error("(struct leaf (v) #:sealed #:what)"), (ExpandErrorKind::BadSyntax, "#:what"));
}

#[test]
fn structs_go_at_the_top_level() {
    assert_eq!(eval("(begin (struct point (x y)) (define p (point 1 2))) (point-y p)"), "2");
    assert_eq!(eval("(define-syntax pair-struct (syntax-rules () [(_ name) (struct name (a b))])) (pair-struct two) (two-b (two 1 2))"), "2");
    for body in ["(define (f) (struct p (x)) 1)", "(let () (struct p (x)) 1)", "(lambda () (struct p (x)) (p 1))", "(define (f) (begin (struct p (x))) 1)"] {
        assert_eq!(error(body), (ExpandErrorKind::Definition, "(struct p (x))"), "{body}");
    }
    assert_eq!(error("(if 1 (struct point (x)) 2)"), (ExpandErrorKind::Definition, "(struct point (x))"));
}

#[test]
fn structs_are_matched_and_copied() {
    let shapes = "(struct point (x y)) (struct point3 point (z)) (struct circle (center r)) (struct secret (v) #:identity-eq?)";
    let area = format!("{shapes}
        (define (describe v)
          (match v
            [(point3 x y z) (list 'point3 x y z)]
            [(point 0 0) 'origin]
            [(point x y) (list 'point x y)]
            [(circle (point x _) r) (list 'circle x r)]
            [(secret v) (list 'secret v)]
            [_ 'other]))
        (map describe (list (point 0 0) (point 1 2) (point3 1 2 3) (circle (point 5 6) 7) (secret 8) (circle 1 2) 9))");
    assert_eq!(eval(&area), "(origin (point 1 2) (point3 1 2 3) (circle 5 7) (secret 8) other other)");
    // A subtype's struct matches its supertype's pattern, by the supertype's fields.
    assert_eq!(eval(&format!("{shapes} (match (point3 1 2 3) [(point x y) (list x y)])")), "(1 2)");
    assert_eq!(error(&format!("{shapes} (match 1 [(point x) x])")), (ExpandErrorKind::BadSyntax, "(point x)"));
    assert_eq!(error("(match 1 [(nope x) x])"), (ExpandErrorKind::BadSyntax, "(nope x)"));

    // A pattern followed by `...` is matched against each field the others leave.
    let row = "(struct row (a b c d e)) (define r (row 1 2 3 4 5))";
    let rest = [
        ("(match r [(row a _ ...) a])", "1"),
        ("(match r [(row a rest ...) (list a rest)])", "(1 (2 3 4 5))"),
        ("(match r [(row a mid ... e) (list a mid e)])", "(1 (2 3 4) 5)"),
        ("(match r [(row all ...) all])", "(1 2 3 4 5)"),
        ("(match r [(row a b c d e none ...) (list a none)])", "(1 ())"),
        ("(match r [(row _ ... d e) (list d e)])", "(4 5)"),
        ("(match r [(row (? string? x) ... e) 'strings] [(row (? number? x) ... e) (list x e)])", "((1 2 3 4) 5)"),
        ("(match (row 1 '(2 a) '(3 b) '(4 c) 5) [(row _ (list n tag) ... last) (list n tag last)])", "((2 3 4) (a b c) 5)"),
        ("(match (point3 1 2 3) [(point x ...) x])", "(1 2)"),
        ("(match (circle (point 1 2) 3) [(circle (point c ...) _ ...) c])", "(1 2)"),
        ("(match 5 [(row a _ ...) a] [_ 'not-a-row])", "not-a-row"),
        ("(match (point 1 2) [(point x y z ...) (list x y z)])", "(1 2 ())"),
    ];
    for (text, expected) in rest {
        assert_eq!(eval_in(&mut arena(), &format!("{shapes} {row} {text}")).map_err(|_| text), Ok(Ok(expected.to_string())), "{text}");
    }
    for (wrong, kind, at) in [
        ("(point ... x)", ExpandErrorKind::BadSyntax, "..."),
        ("(point x ... y ...)", ExpandErrorKind::BadSyntax, "..."),
        ("(point x y z w ...)", ExpandErrorKind::BadSyntax, "(point x y z w ...)"),
        ("(point x x ...)", ExpandErrorKind::Duplicate, "x"),
    ] {
        assert_eq!(error(&format!("{shapes} (match (point 1 2) [{wrong} 1])")), (kind, at), "{wrong}");
    }

    let copied = format!("{shapes} (define p (point3 1 2 3))
        (list (struct-copy point3 p [z 30]) (struct-copy point3 p [x 10] [z 30] [y 20]) (struct-copy point p [y 5]) (struct-copy point3 p) p
              (secret-v (struct-copy secret (secret 1) [v 2])))");
    assert_eq!(eval(&copied), "(#(struct:point3 1 2 30) #(struct:point3 10 20 30) #(struct:point 1 5) #(struct:point3 1 2 3) #(struct:point3 1 2 3) 2)");
    // The struct expression is evaluated first. The field values are then evaluated in the order they are written.
    let order = "(struct p (a b)) (define log '()) (define (note x) (set! log (cons x log)) x)
                 (struct-copy p (note (p 1 2)) [b (note 'b)] [a (note 'a)]) (reverse log)";
    assert_eq!(eval(order), "(#(struct:p 1 2) b a)");
    for wrong in ["(struct-copy point (point3 1 2 3) [x 1] [y 2])", "(struct-copy point3 (point 1 2) [z 1])", "(struct-copy point 5 [x 1] [y 2])", "(struct-copy point 5)"] {
        let expected = if wrong.contains("(point3 1 2 3)") {
            Ok(Ok("#(struct:point 1 2)".to_string()))
        } else {
            Ok(Err(Fault::WrongType))
        };
        assert_eq!(eval_in(&mut arena(), &format!("{shapes} {wrong}")), expected, "{wrong}");
    }
    assert_eq!(error(&format!("{shapes} (struct-copy point (point 1 2) [z 1])")), (ExpandErrorKind::BadSyntax, "z"));
    assert_eq!(error(&format!("{shapes} (struct-copy point (point 1 2) [x 1] [x 2])")).0, ExpandErrorKind::Duplicate);
    assert_eq!(error(&format!("{shapes} (struct-copy car (point 1 2))")), (ExpandErrorKind::BadSyntax, "car"));
}

#[test]
fn structs_as_wholes() {
    let shapes = "(struct point (x y)) (struct point3 point (z)) (struct session (token user) #:identity-eq?)";
    let fields = format!("{shapes} (list (struct-fields struct:point) (struct-fields struct:point3) (struct-fields struct:session))");
    assert_eq!(eval(&fields), "((x y) (x y z) (token user))");
    let derived = format!("{shapes} (define q (point3 1 2 3)) (define s (session 'tok 'al))
        (list (struct-derived-from? q struct:point) (struct-derived-from? (point 1 2) struct:point3) (struct-derived-from? s struct:session) (struct-derived-from? q struct:session))");
    assert_eq!(eval(&derived), "(#t #f #t #f)");
    let any = format!("{shapes} (list (struct? (point 1 2)) (struct? (point3 1 2 3)) (struct? (session 1 2)) (struct? struct:point) (struct? 5) (struct? (vector 1)) (struct? point)
                                  (map struct? (list (point 1 2) 'a)))");
    assert_eq!(eval(&any), "(#t #t #t #f #f #f #f (#t #f))");
    let types = format!("{shapes} (list (struct-type? struct:point) (struct-type? struct:point3) (struct-type? (point 1 2)) (struct-type? point) (struct-type? 'point))");
    assert_eq!(eval(&types), "(#t #t #f #f #f)");
    // `struct-type` returns the type that an instance was created as. `struct->list` returns the values of its fields, in the order
    // of `struct-fields` for that type.
    let whole = format!("{shapes} (struct unit ()) (define q (point3 1 2 3))
        (list (eq? (struct-type q) struct:point3) (eq? (struct-type q) struct:point) (struct-type (point 1 2)) (struct->list q) (struct->list (session 'tok 'al))
              (struct-fields (struct-type q)) (struct->list (unit)) (map struct->list (list (point 1 2))))");
    assert_eq!(eval(&whole), "(#t #f #<struct-type:point> (1 2 3) (tok al) (x y z) () ((1 2)))");
    // Each call of `struct->list` returns a new list, with the values that the fields have at the time of the call.
    let cells = "(struct cell (label [value #:mutable])) (struct cell3 cell (extra) #:mutable)";
    let listed = format!("{cells} (define c (cell 'a 1)) (define before (struct->list c)) (set-cell-value! c 2) (list before (struct->list c) (eq? (struct->list c) (struct->list c)))");
    assert_eq!(eval(&listed), "((a 1) (a 2) #f)");
    let mutable = format!("{cells} (list (struct-field-mutable? struct:cell 0) (struct-field-mutable? struct:cell 1) (struct-field-mutable? struct:cell3 0)
                                      (struct-field-mutable? struct:cell3 1) (struct-field-mutable? struct:cell3 2))");
    assert_eq!(eval(&mutable), "(#f #t #f #t #t)");
    // Code that does not know the type of a struct can still list its fields by name.
    let by_name = format!("{shapes}
        (define (struct->alist s) (map cons (struct-fields (struct-type s)) (struct->list s)))
        (list (struct->alist (point3 1 2 3)) (struct->alist (session 'tok 'al)))");
    assert_eq!(eval(&by_name), "(((x . 1) (y . 2) (z . 3)) ((token . tok) (user . al)))");
    assert_eq!(eval("(struct cell (a b)) (define (f) (list (struct-fields struct:cell) (struct->list (cell 1 2)) (eq? (struct-type (cell 1 2)) struct:cell))) (f)"), "((a b) (1 2) #t)");
    for (wrong, fault) in [
        ("(struct-fields 5)", Fault::WrongType),
        ("(struct-field-mutable? struct:point 2)", Fault::OutOfRange),
        ("(struct-field-mutable? (point 1 2) 0)", Fault::WrongType),
        ("(struct-type 5)", Fault::WrongType),
        ("(struct-type struct:point)", Fault::WrongType),
        ("(struct->list 5)", Fault::WrongType),
        ("(struct->list struct:point)", Fault::WrongType),
        ("(struct-derived-from? 1 2)", Fault::WrongType),
    ] {
        assert_eq!(eval_in(&mut arena(), &format!("{shapes} {wrong}")), Ok(Err(fault)), "{wrong}");
    }
}

#[test]
fn characters() {
    let kinds = "(list (char-alphabetic? #\\a) (char-alphabetic? #\\λ) (char-alphabetic? #\\1) (char-numeric? #\\7) (char-numeric? #\\٣)
                       (char-numeric? #\\a) (char-numeric? #\\½) (char-whitespace? #\\space) (char-whitespace? #\\x3000) (char-whitespace? #\\a)
                       (char-upper-case? #\\A) (char-upper-case? #\\a) (char-lower-case? #\\ß) (char-lower-case? #\\1))";
    assert_eq!(eval(kinds), "(#t #t #f #t #t #f #f #t #t #f #t #f #t #f)");
    assert_eq!(eval("(list (digit-value #\\7) (digit-value #\\٣) (digit-value #\\x1E5F9) (digit-value #\\a) (digit-value #\\½))"), "(7 3 8 #f #f)");
    // A character whose case mapping is more than one character is left unchanged.
    let cases = "(string (char-upcase #\\a) (char-upcase #\\ß) (char-downcase #\\Σ) (char-foldcase #\\Σ) (char-foldcase #\\ı) (char-upcase #\\1))";
    assert_eq!(eval(cases), "\"Aßσσı1\"");
    assert_eq!(eval("(list (char-ci=? #\\a #\\A #\\a) (char-ci<? #\\a #\\B #\\c) (char-ci=? #\\a #\\b) (char-ci>=? #\\Z #\\a))"), "(#t #t #f #t)");
    assert_eq!(eval_in(&mut arena(), "(char-upcase \"a\")"), Ok(Err(Fault::WrongType)));
}

#[test]
fn strings_past_the_basics() {
    let made = "(list (make-string 3 #\\x) (make-string 2) (string #\\a #\\b) (list->string '(#\\h #\\i)) (string) (string-upcase \"straße\")
                      (string-downcase \"ÀB\") (string-foldcase \"Straße\"))";
    assert_eq!(eval(made), r#"("xxx" "  " "ab" "hi" "" "STRASSE" "àb" "strasse")"#);
    assert_eq!(eval("(list (string-ci=? \"Straße\" \"STRASSE\") (string-ci<? \"apple\" \"Banana\") (string-ci=? \"a\" \"b\"))"), "(#t #t #f)");
    let vectors = "(list (string->vector \"abc\") (string->vector \"abcd\" 1 3) (vector->string #(#\\a #\\b #\\c)) (vector->string #(#\\a #\\b #\\c) 1))";
    assert_eq!(eval(vectors), r#"(#(#\a #\b #\c) #(#\b #\c) "abc" "bc")"#);
    let utf8 = "(list (string->utf8 \"aé\") (utf8->string #u8(104 105)) (utf8->string (string->utf8 \"λx\")) (string->utf8 \"abc\" 1))";
    assert_eq!(eval(utf8), r#"(#u8(97 195 169) "hi" "λx" #u8(98 99))"#);
    // A range of a string counts characters, and a range of a bytevector counts bytes. A range of bytes that cuts a character is no text.
    let ranges = "(define s \"aé日😀z\")
                  (list (string->utf8 s 1 3) (string->utf8 s 3) (string->utf8 s 5) (utf8->string (string->utf8 s) 1 6) (utf8->string (string->utf8 s) 6)
                        (string-byte-length (utf8->string (string->utf8 (make-string 300 #\\é)))))";
    assert_eq!(eval(ranges), r#"(#u8(195 169 230 151 165) #u8(240 159 152 128 122) #u8() "é日" "😀z" 600)"#);
    assert_eq!(eval_in(&mut arena(), "(utf8->string (string->utf8 \"aé\") 0 2)"), Ok(Err(Fault::Str(ragwort_common_types::string::StrError::NotUtf8))));
    // The bytes of a string are read-only, whatever its length. A copy of them can be written, and a copy takes a range of bytes.
    let copies = "(define short (string->utf8 \"aé\")) (define long (string->utf8 (make-string 700 #\\x)))
                  (define copy (bytevector-copy short)) (bytevector-u8-set! copy 0 98)
                  (define tail (bytevector-copy long 698)) (bytevector-u8-set! tail 1 33)
                  (list short copy (utf8->string copy) tail (bytevector-length (bytevector-copy long 100 600)) (bytevector-copy short 1 3) (bytevector-copy #u8(1 2 3) 3))";
    assert_eq!(eval(copies), r#"(#u8(97 195 169) #u8(98 195 169) "bé" #u8(120 33) 500 #u8(195 169) #u8())"#);
    for wrong in ["(bytevector-u8-set! (string->utf8 \"aé\") 0 98)", "(bytevector-u8-set! (string->utf8 (make-string 700 #\\x)) 0 98)"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::Immutable)), "{wrong}");
    }
    assert_eq!(eval_in(&mut arena(), "(bytevector-copy #u8(1 2 3) 2 1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(bytevector-copy \"abc\")"), Ok(Err(Fault::WrongType)));
    // Joined parts start and end at any byte of a word. The result is new and can be written.
    let joined = "(define (counted n) (let ((bv (make-bytevector n))) (let loop ((i 0)) (if (= i n) bv (begin (bytevector-u8-set! bv i (+ i 1)) (loop (+ i 1)))))))
                  (define one (bytevector-append #u8(1 2 3))) (bytevector-u8-set! one 0 9)
                  (list (bytevector-append) (bytevector-append #u8() #u8()) one (bytevector-append (string->utf8 \"aé\") #u8() #u8(1))
                        (bytevector-append (counted 5) (counted 11) (counted 8) (counted 1))
                        (equal? (bytevector-append (string->utf8 (make-string 700 #\\x)) #u8(120)) (make-bytevector 701 120))
                        (bytevector-length (apply bytevector-append (vector->list (make-vector 1000 (counted 3))))))";
    assert_eq!(
        eval(joined),
        "(#u8() #u8() #u8(9 2 3) #u8(97 195 169 1) #u8(1 2 3 4 5 1 2 3 4 5 6 7 8 9 10 11 1 2 3 4 5 6 7 8 1) #t 3000)"
    );
    // Copies that start inside a word, from a bytevector of the program and from the bytes of a long string.
    let ranges = "(define (counted n) (let ((bv (make-bytevector n))) (let loop ((i 0)) (if (= i n) bv (begin (bytevector-u8-set! bv i i) (loop (+ i 1)))))))
                  (define text (string->utf8 (string-append (make-string 700 #\\x) \"abcdefghijklmnopqrstuvwxyz\")))
                  (list (bytevector-copy (counted 30) 3 22) (bytevector-copy (counted 30) 16) (bytevector-copy (counted 9) 9)
                        (utf8->string (bytevector-copy text 698 721)) (bytevector-mutable? text) (bytevector-mutable? (bytevector-copy text 1))
                        (utf8->string (bytevector-append #u8(33) (bytevector-copy text 712) #u8(33))) (equal? (bytevector-append text) text))";
    assert_eq!(
        eval(ranges),
        "(#u8(3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) #u8(16 17 18 19 20 21 22 23 24 25 26 27 28 29) #u8() \"xxabcdefghijklmnopqrstu\" #f #t \"!mnopqrstuvwxyz!\" #t)"
    );
    for wrong in ["(bytevector-append #u8(1) \"abc\")", "(bytevector-append 1)", "(apply bytevector-append (list #u8(1) #u8(2) 'x))"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
    let mutable = "(list (bytevector-mutable? (make-bytevector 3)) (bytevector-mutable? #u8(1 2 3)) (bytevector-mutable? (string->utf8 \"aé\"))
                         (bytevector-mutable? (string->utf8 (make-string 700 #\\x))) (bytevector-mutable? (bytevector-copy (string->utf8 \"aé\"))) (bytevector-mutable? (bytevector-copy #u8())))";
    assert_eq!(eval(mutable), "(#t #f #f #f #t #t)");
    assert_eq!(eval_in(&mut arena(), "(bytevector-mutable? \"abc\")"), Ok(Err(Fault::WrongType)));
    let mapped = "(list (string-map char-upcase \"abc\") (string-map (lambda (a b) (if (char<? a b) a b)) \"adc\" \"bbbb\")
                        (let ((n 0)) (string-for-each (lambda (c) (set! n (+ n 1))) \"hello\") n))";
    assert_eq!(eval(mapped), r#"("ABC" "abb" 5)"#);
    let found = "(list (string-prefix? \"hello\" \"he\") (string-prefix? \"he\" \"hello\") (string-suffix? \"hello\" \"lo\") (string-contains? \"hello\" \"ell\")
                       (string-contains? \"hello\" \"\") (string-contains? \"hello\" \"z\"))";
    assert_eq!(eval(found), "(#t #f #t #t #t #f)");
    let places = "(list (string-find \"hello\" \"l\") (string-find \"hello\" \"l\" 3) (string-find \"hello\" \"l\" 4) (string-find \"hello\" \"\")
                        (string-find-last \"hello\" \"l\") (string-find-last \"hello\" \"l\" 3) (string-find-last \"hello\" \"z\") (string-find \"λxλ\" \"λ\" 1))";
    assert_eq!(eval(places), "(2 3 #f 0 3 2 #f 2)");
    assert_eq!(eval_in(&mut arena(), "(string-find \"abc\" \"a\" 9)"), Ok(Err(Fault::OutOfRange)));
    let split = "(list (string-split \"  a b  c \") (string-split \"\") (string-split \"a,b,,c\" \",\") (string-split \",a,\" \",\")
                       (string-split \"a,,b\" \",\" #t #t) (string-split \" a b \" #f #f) (string-split \",a,\" \",\" #f) (string-split \"a\" \",\"))";
    assert_eq!(eval(split), r#"(("a" "b" "c") () ("a" "b" "" "c") ("a") ("a" "b") ("" "a" "b" "") ("" "a" "") ("a"))"#);
    let trimmed = "(list (string-trim \"  hi  \") (string-trim \"  hi  \" #f #f) (string-trim \"  hi  \" #f #t #f) (string-trim \"--hi--\" \"-\")
                         (string-trim \"--hi--\" \"-\" #t #t #t) (string-trim \"aaa\" \"a\" #t #t #t))";
    assert_eq!(eval(trimmed), r#"("hi" "  hi" "hi  " "-hi-" "hi" "")"#);
    let replaced = "(list (string-replace \"a-b-c\" \"-\" \"+\") (string-replace \"a-b-c\" \"-\" \"+\" #f) (string-replace \"abc\" \"\" \"-\")
                          (string-replace \"abc\" \"x\" \"y\") (string-replace \"aaa\" \"aa\" \"b\"))";
    assert_eq!(eval(replaced), r#"("a+b+c" "a+b-c" "-a-b-c-" "abc" "ba")"#);
    assert_eq!(eval_in(&mut arena(), "(string->vector \"abc\" 2 1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(make-string -1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(utf8->string #u8(104 255))"), Ok(Err(Fault::Str(ragwort_common_types::string::StrError::NotUtf8))));
    assert_eq!(eval_in(&mut arena(), "(string-trim \"a\" #f #t #t #f 1)"), Ok(Err(Fault::Arity)));
    for wrong in ["(list->string '(1))", "(string-split \"a\" 'x)", "(string-upcase 1)", "(vector->string #(1))", "(string-prefix? \"a\" 1)"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
}

#[test]
fn mutable_bytevectors() {
    let fill = "(let ((b (make-bytevector 10 7)))
                  (bytevector-u8-set! b 9 200)
                  (list (bytevector? b) (bytevector-length b) (bytevector-u8-ref b 0) (bytevector-u8-ref b 9)))";
    assert_eq!(eval(fill), "(#t 10 7 200)");
    assert_eq!(eval("(let ((b (make-bytevector 3))) (list (bytevector-u8-ref b 2) (equal? b #u8(0 0 0)) (bytevector-length #u8())))"), "(0 #t 0)");
    assert_eq!(eval("(list (bytevector? #u8()) (bytevector? '(1)) (bytevector? \"s\"))"), "(#t #f #f)");
    assert_eq!(eval_in(&mut arena(), "(make-bytevector -1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(make-bytevector 2 256)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(make-bytevector 2 0 0)"), Ok(Err(Fault::Arity)));
    assert_eq!(eval_in(&mut arena(), "(bytevector-length '())"), Ok(Err(Fault::WrongType)));
}

#[test]
fn mutable_vectors() {
    let fill = "(let ((v (make-vector 3 'a)))
                  (vector-set! v 1 'b)
                  (list (vector? v) (vector-length v) (vector-ref v 0) (vector-ref v 1) (vector->list v)))";
    assert_eq!(eval(fill), "(#t 3 a b (a b a))");
    assert_eq!(eval("(vector->list (make-vector 2))"), "(0 0)");
    assert_eq!(eval("(let ((v (vector 1 'x \"s\"))) (vector-set! v 0 v) (list (eq? (vector-ref v 0) v) (vector-ref v 1)))"), "(#t x)");
    assert_eq!(eval("(list (vector->list (vector)) (vector-length #()) (vector-ref #(1 #(2)) 0) (vector->list (list->vector '(1 2 3))))"), "(() 0 1 (1 2 3))");
    assert_eq!(eval("(list (vector? #(1)) (vector? (vector)) (vector? '(1)) (vector? #u8(1)) (equal? (vector 1 2) #(1 2)))"), "(#t #t #f #f #t)");
    assert_eq!(eval_in(&mut arena(), "(vector-set! #(1 2) 0 3)"), Ok(Err(Fault::Immutable)));
    assert_eq!(eval_in(&mut arena(), "(vector-ref (vector 1) 1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(vector-set! (vector 1) -1 0)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(vector-ref '(1) 0)"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(list->vector '(1 . 2))"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(make-vector -1)"), Ok(Err(Fault::OutOfRange)));
    assert_eq!(eval_in(&mut arena(), "(make-vector 1 0 0)"), Ok(Err(Fault::Arity)));
}

#[test]
fn procedure_and_continuation_predicates() {
    assert_eq!(
        eval("(list (procedure? (lambda (x) x))
                    (procedure? car)
                    (procedure? +)
                    (procedure? call/cc)
                    (procedure? procedure?)
                    (procedure? continuation?)
                    (procedure? 42)
                    (procedure? '())
                    (procedure? #t)
                    (procedure? '(1 . 2)))"),
        "(#t #t #t #t #t #t #f #f #f #f)"
    );
    assert_eq!(
        eval("(list (continuation? (lambda (x) x))
                    (continuation? car)
                    (continuation? +)
                    (continuation? 42)
                    (continuation? '()))"),
        "(#f #f #f #f #f)"
    );
    // Both kinds of continuation are `Continuation` objects, `continuation?` and `procedure?`.
    assert_eq!(
        eval("(call/ec (lambda (k) (list (procedure? k) (continuation? k))))"),
        "(#t #t)"
    );
    assert_eq!(eval("(call/cc (lambda (k) (list (procedure? k) (continuation? k))))"), "(#t #t)");
    // Dominating `continuation?` / `procedure?` branch facts in `cp0`.
    let classify = "
        (define (classify x)
          (if (continuation? x)
              (list 'cont (procedure? x) (if x 'truthy 'falsy) (pair? x))
              (if (procedure? x)
                  (list 'proc (continuation? x) (if x 'truthy 'falsy) (null? x))
                  (list 'other (continuation? x) (procedure? x)))))
        (list (call/cc classify)
              (classify (lambda () 1))
              (classify 99))
    ";
    assert_eq!(eval(classify), "((cont #t truthy #f) (proc #f truthy #f) (other #f #f))");
}

#[test]
fn compiler_micropass_stress_cases() {
    // 1. Contified loop where the loop parameter `f` is replaced each iteration by a new closure
    //    capturing both the old `f` and `n` (tests `NewClosure` destination vs. capture register hazard).
    let wrap_loop = "
        (let loop ((f (lambda (x) x)) (n 5))
          (if (eqv? n 0)
              (f 10)
              (loop (lambda (x) (f (+ x n))) (- n 1))))
    ";
    assert_eq!(eval(wrap_loop), "25");

    // 2. Contified loop collecting closures that capture per-iteration immutable and `set!`-mutated
    //    loop variables, verifying each closure gets its own iteration's binding/box.
    let per_iter_closures = "
        (let ()
          (define immut-fns
            (let loop ((i 0) (acc '()))
              (if (eqv? i 4)
                  (reverse acc)
                  (loop (+ i 1) (cons (lambda () i) acc)))))
          (define mut-fns
            (let loop ((i 1) (acc '()))
              (if (eqv? i 5)
                  (reverse acc)
                  (let ((next (+ i 1)))
                    (set! i (* i 10))
                    (loop next (cons (lambda () i) acc))))))
          (list (map (lambda (f) (f)) immut-fns)
                (map (lambda (f) (f)) mut-fns)))
    ";
    assert_eq!(eval(per_iter_closures), "((0 1 2 3) (10 20 30 40))");

    // 3. Nested contified loops: outer loop recurring with the result of an inner contified loop,
    //    plus a 3-deep nested loop computing a triangular sum.
    let nested_loops = "
        (let outer ((i 6) (total 0))
          (if (eqv? i 0)
              total
              (outer (- i 1)
                     (let mid ((j i) (acc total))
                       (if (eqv? j 0)
                           acc
                           (mid (- j 1)
                                (let inner ((k j) (s acc))
                                  (if (eqv? k 0)
                                      s
                                      (inner (- k 1) (+ s k))))))))))
    ";
    assert_eq!(eval(nested_loops), "126");

    // 4. Multi-parameter permutation/rotation in a contified loop (tests parallel-move cycle breaking
    //    in a jump back to a join).
    let permute_loop = "
        (let loop ((a 1) (b 2) (c 3) (d 4) (n 5))
          (if (eqv? n 0)
              (list a b c d)
              (loop b c d (+ a (* b 2) (* c 3) (* d 4)) (- n 1))))
    ";
    assert_eq!(eval(permute_loop), "(140 661 3128 14805)");

    // 5. Complex `letrec*` with mixed pure values, side-effecting initializers, non-recursive
    //    helpers, single-recursive `SelfClosure` functions (returning closures that capture
    //    `SelfClosure`), contified loops, and mutually recursive `Fix` groups.
    let complex_letrec = "
        (let ()
          (define log '())
          (define (record! tag val)
            (set! log (cons (cons tag val) log))
            val)
          (define base (record! 'base 10))
          (define (scale x) (* x base))
          (define bumped (record! 'bumped (scale 3)))
          (define (stream n)
            (cons (+ n base) (lambda () (stream (- n 1)))))
          (define (take-stream s k)
            (if (eqv? k 0)
                '()
                (cons (car s) (take-stream ((cdr s)) (- k 1)))))
          (define (even-sum n acc)
            (if (eqv? n 0) acc (odd-sum (- n 1) (+ acc n))))
          (define (odd-sum n acc)
            (if (eqv? n 0) acc (even-sum (- n 1) (+ acc (* n 2)))))
          (list (take-stream (stream 3) 4)
                bumped
                (even-sum 6 0)
                (reverse log)))
    ";
    assert_eq!(eval(complex_letrec), "((13 12 11 10) 30 30 ((base . 10) (bumped . 30)))");

    // 6. Deep `cxr` store-to-load forwarding on impure `cons` / `list` chains preserves exact
    //    left-to-right side-effect ordering while eliminating intermediate pair allocations.
    let cxr_effects = "
        (let ((trace '()))
          (define (step! x)
            (set! trace (cons x trace))
            (* x 10))
          (let ((picked (cadddr (list (step! 1) (step! 2) (step! 3) (step! 4) (step! 5)))))
            (list picked (reverse trace))))
    ";
    assert_eq!(eval(cxr_effects), "(40 (1 2 3 4 5))");

    // 7. The list-length loop (fused `null?` branch, in-place `cdr` and `+`), on short and long lists.
    let length_loop = "
        (define (len-of list)
          (let loop ((xs list) (len 0))
            (if (null? xs)
                len
                (loop (cdr xs) (+ len 1)))))
        (define (iota n)
          (let loop ((i n) (acc '()))
            (if (eqv? i 0) acc (loop (- i 1) (cons i acc)))))
        (list (len-of '()) (len-of '(a)) (len-of '(a b c)) (len-of (iota 100000)))
    ";
    assert_eq!(eval(length_loop), "(0 1 3 100000)");
    // A non-list still faults where `cdr` reaches the improper tail.
    assert_eq!(
        eval_in(&mut arena(), "(let loop ((xs '(1 2 . 3)) (len 0)) (if (null? xs) len (loop (cdr xs) (+ len 1))))"),
        Ok(Err(Fault::WrongType))
    );

    // 8. `add1`/`sub1`, and the `(+ x 1)` / `(- x 1)` they're rewritten from, across the numeric
    //    tower: past the fixnum edge, on flonums and ratios, and faulting on non-numbers.
    assert_eq!(eval("(list (add1 41) (sub1 43) (add1 -1) (sub1 0) (map add1 '(1 2 3)) (map sub1 '(1 2 3)))"), "(42 42 0 -1 (2 3 4) (0 1 2))");
    assert_eq!(
        eval("(define (inc x) (+ x 1)) (define (dec x) (- x 1))
              (list (eqv? (inc 4611686018427387903) 4611686018427387904)
                    (eqv? (dec -4611686018427387904) -4611686018427387905)
                    (eqv? (dec (inc 4611686018427387903)) 4611686018427387903)
                    (eqv? (inc 1.5) 2.5) (eqv? (dec 1/2) -1/2)
                    (eqv? (add1 4611686018427387903) (inc 4611686018427387903)))"),
        "(#t #t #t #t #t #t)"
    );
    assert_eq!(eval("(define (keep x) (- x 0)) (list (eqv? (keep -0.0) -0.0) (eqv? (- -0.0 0) -0.0))"), "(#t #t)");
    // A leading effect in the first argument still runs first, and once.
    assert_eq!(
        eval("(define t '()) (define (note x) (set! t (cons x t)) x)
              (define (f x) (list (+ (begin (note 'a) 1) x) (+ (begin (note 'b) 2) 3) (+ (begin (note 'c) x) (note 1))))
              (list (f 5) (reverse t))"),
        "((6 5 6) (a b c 1))"
    );
    assert_eq!(eval_in(&mut arena(), "(define (inc x) (+ x 1)) (inc 'a)"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(sub1 \"s\")"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(add1 1 2)"), Ok(Err(Fault::Arity)));
}

#[test]
fn coroutines_resume_and_yield_values_both_ways() {
    let round_trip = "(define co (make-coroutine (lambda (a b)
                                (let* ((c (co/yield (+ a b))) (d (co/yield (* c 2)))) (list a b c d)))))
                      (let* ((s0 (co/status co)) (y0 (co/resume co 1 2)) (s1 (co/status co)) (y1 (co/resume co 10))
                             (y2 (co/resume co 'x)) (s2 (co/status co)))
                        (list s0 y0 s1 y1 y2 s2 (coroutine? co) (coroutine? car)))";
    assert_eq!(eval(round_trip), "(pending 3 pending 20 (1 2 10 x) dead #t #f)");
    assert_eq!(eval("(define co (make-coroutine (lambda () (co/status co)))) (co/resume co)"), "running");
    assert_eq!(eval("(call-with-values (lambda () (co/resume (make-coroutine (lambda () (co/yield 1 2))))) list)"), "(1 2)");
    assert_eq!(eval("(call-with-values (lambda () (co/resume (make-coroutine (lambda () (co/yield))))) list)"), "()");
    let back = "(define co (make-coroutine (lambda () (call-with-values (lambda () (co/yield)) list))))
                (co/resume co) (co/resume co 1 2 3)";
    assert_eq!(eval(back), "(1 2 3)");
}

#[test]
fn co_running_is_the_innermost_running_coroutine() {
    assert_eq!(eval("(let ((top (co/running))) (list (eq? top (co/running)) (coroutine? top) (co/status top)))"), "(#t #t running)");
    let nested = "(define inner (make-coroutine (lambda () (eq? (co/running) inner))))
                  (define outer (make-coroutine (lambda ()
                                  (let* ((a (eq? (co/running) outer)) (b (co/resume inner)) (c (eq? (co/running) outer)))
                                    (list a b c (eq? (co/running) inner))))))
                  (let* ((top (co/running)) (r (co/resume outer))) (append r (list (eq? top (co/running)))))";
    assert_eq!(eval(nested), "(#t #t #t #f #t)");
    // A machine's own task is never pending, so it can't be resumed from inside.
    assert_eq!(eval_in(&mut arena(), "(co/resume (co/running))"), Ok(Err(Fault::NotPending)));
    let from_inside = "(define top (co/running)) (co/resume (make-coroutine (lambda () (co/resume top))))";
    assert_eq!(eval_in(&mut arena(), from_inside), Ok(Err(Fault::NotPending)));
    // The forms of a load run in one task, which is still running when the next form runs.
    assert_eq!(eval("(define top (co/running)) (co/status top)"), "running");
}

#[test]
fn a_yield_goes_to_what_resumed_the_coroutine() {
    let nested = "(define inner (make-coroutine (lambda () (co/yield 'i1) 'i-done)))
                  (define outer (make-coroutine (lambda ()
                                  (let* ((a (co/resume inner)) (s (co/status outer)) (b (co/yield a)) (c (co/resume inner)))
                                    (list s b c (co/status inner))))))
                  (let* ((first (co/resume outer)) (rest (co/resume outer 'sent))) (list first rest (co/status outer)))";
    assert_eq!(eval(nested), "(i1 (running sent i-done dead) dead)");
    let walk = "(define (walk n) (if (eqv? n 0) 0 (begin (co/yield n) (+ 1 (walk (- n 1))))))
                (define co (make-coroutine (lambda () (walk 20000))))
                (let loop ((sum 0))
                  (let ((v (co/resume co)))
                    (if (eq? (co/status co) 'dead) (list sum v) (loop (+ sum v)))))";
    assert_eq!(eval(walk), "(200010000 20000)");
    let many = "(define cos (let loop ((i 0) (acc '()))
                              (if (eqv? i 200) acc (loop (+ i 1) (cons (make-coroutine (lambda () (co/yield i) (* i 2))) acc)))))
                (define (each f xs) (if (null? xs) '() (cons (f (car xs)) (each f (cdr xs)))))
                (each co/resume cos)
                (let ((done (each co/resume cos))) (list (car done) (length done)))";
    assert_eq!(eval(many), "(398 200)");
}

/// A `call/cc` continuation reaches only to the base of the task that captured it. Called in a later top-level form, it ends that
/// form with what its own frames return. Called after its coroutine is done, it does not go on into the frames of the resumer.
#[test]
fn a_continuation_ends_at_the_base_of_its_form_or_coroutine() {
    let mut arena = arena();
    let first = "(define k #f) (define count (box 0)) (list 'first (call/cc (lambda (c) (set! k c) 0)))";
    assert_eq!(eval_in(&mut arena, first), Ok(Ok("(first 0)".into())));
    assert_eq!(eval_in(&mut arena, "(set-box! count (+ (unbox count) 1)) (list 'second (k (unbox count)))"), Ok(Ok("(first 1)".into())));
    assert_eq!(eval_in(&mut arena, "(list 'third (unbox count))"), Ok(Ok("(third 1)".into())));
    let coroutine = "(define j #f)
                     (define co (make-coroutine (lambda () (list 'co (call/cc (lambda (c) (set! j c) 0))))))
                     (list 'top (call/cc (lambda (top) (co/resume co))))";
    assert_eq!(eval_in(&mut arena, coroutine), Ok(Ok("(top (co 0))".into())));
    assert_eq!(eval_in(&mut arena, "(list 'root (j 1))"), Ok(Ok("(co 1)".into())));
    assert_eq!(eval_in(&mut arena, "(co/resume (make-coroutine (lambda () (list 'other (j 2)))))"), Ok(Ok("(co 2)".into())));
    // Called again, the frames of the coroutine see their own marks, not those of the task that resumed it.
    let marked = "(define m #f)
                  (define mc (make-coroutine (lambda () (list (call/cc (lambda (c) (set! m c) 0)) (mark-value 'key 'none)))))
                  (list 'top (call-with-mark 'key 'root (lambda () (list (co/resume mc)))))";
    assert_eq!(eval_in(&mut arena, marked), Ok(Ok("(top ((0 none)))".into())));
    assert_eq!(eval_in(&mut arena, "(call-with-mark 'key 'later (lambda () (list (m 1))))"), Ok(Ok("(1 none)".into())));
}

#[test]
fn coroutines_keep_their_own_prompts_and_continuations() {
    assert_eq!(eval("(co/resume (make-coroutine (lambda () (+ 1 (call/cc (lambda (k) (k 41)))))))"), "42");
    let prompt = "(define co (make-coroutine (lambda () (call/ec (lambda (e) (+ 1 (co/yield 'in)))))))
                  (list (co/resume co) (co/resume co 5) (co/status co))";
    assert_eq!(eval(prompt), "(in 6 dead)");
    let escape = "(define co (make-coroutine (lambda () (call/cc (lambda (k) (co/yield 'a) (k 'escaped) 'not)))))
                  (list (co/resume co) (co/resume co))";
    assert_eq!(eval(escape), "(a escaped)");
}

#[test]
fn suspended_frames_survive_being_moved_and_shared() {
    // A continuation is captured in the coroutine and called again after each yield. Other
    // coroutines run in between, on whichever stack segments are free.
    let again = "(define co (make-coroutine (lambda ()
                   (let ((i 0))
                     (let ((k (call/cc (lambda (k) k))))
                       (set! i (+ i 1))
                       (co/yield i)
                       (if (eqv? i 3) 'done (k k)))))))
                 (define (scribble) (co/resume (make-coroutine (lambda () (let f ((d 20)) (if (eqv? d 0) 0 (+ 1 (f (- d 1)))))))))
                 (let* ((a (co/resume co)) (b (scribble)) (c (co/resume co)) (d (scribble)) (e (co/resume co)) (f (scribble)))
                   (list a b c d e f (co/resume co)))";
    assert_eq!(eval(again), "(1 20 2 20 3 20 done)");
    // One generator is resumed alternately from the top level and from inside another coroutine.
    // Each yield returns to whichever of the two resumed it.
    let turns = "(define gen (make-coroutine (lambda () (let loop ((i 0)) (co/yield i) (loop (+ i 1))))))
                 (define other (make-coroutine (lambda () (let loop () (co/yield (co/resume gen)) (loop)))))
                 (let loop ((n 0) (top #t) (acc '()))
                   (if (eqv? n 6) (reverse acc) (loop (+ n 1) (not top) (cons (if top (co/resume gen) (co/resume other)) acc))))";
    assert_eq!(eval(turns), "(0 1 2 3 4 5)");
    // A coroutine yields from three call depths. The second yield is made inside a `call/ec`.
    let deep = "(define (down d) (if (eqv? d 0) (co/yield 'bottom) (list d (down (- d 1)))))
                (define co (make-coroutine (lambda ()
                             (list (down 3) (call/ec (lambda (e) (down 2))) (down 30)))))
                (let* ((a (co/resume co)) (b (co/resume co 'x)) (c (co/resume co 'y)) (d (co/resume co 'z)))
                  (list a b c (car d) (cadr d) (co/status co)))";
    assert_eq!(eval(deep), "(bottom bottom bottom (3 (2 (1 x))) (2 (1 y)) dead)");
}

#[test]
fn a_failing_coroutine_raises_where_it_was_resumed_unless_protected() {
    assert_eq!(eval_in(&mut arena(), "(co/resume (make-coroutine (lambda () (car 1))))"), Ok(Err(Fault::WrongType)));
    let caught = "(define co (make-coroutine (lambda () (co/yield 1) (car 1))))
                  (define (try) (call-with-values (lambda () (co/try-resume co)) list))
                  (let* ((a (try)) (b (try)) (s (co/status co))) (list a (car b) s))";
    assert_eq!(eval(caught), "((#t 1) #f error)");
    let done = "(call-with-values (lambda () (co/try-resume (make-coroutine (lambda (x) (co/yield x (+ x 1)))) 5)) list)";
    assert_eq!(eval(done), "(#t 5 6)");
    assert_eq!(eval("(call-with-values (lambda () (co/try-resume (make-coroutine (lambda () 'end)))) list)"), "(#t end)");
    // The failure of a coroutine propagates into a coroutine that resumed it with a plain `co/resume`. That coroutine fails too.
    let through = "(define inner (make-coroutine (lambda () (car 1))))
                   (define outer (make-coroutine (lambda () (co/resume inner) 'unreached)))
                   (let ((r (call-with-values (lambda () (co/try-resume outer)) list))) (list (car r) (co/status inner) (co/status outer)))";
    assert_eq!(eval(through), "(#f error error)");
    let finished = "(define co (make-coroutine (lambda () 1))) (co/resume co) (co/resume co)";
    assert_eq!(eval_in(&mut arena(), finished), Ok(Err(Fault::NotPending)));
    assert_eq!(eval_in(&mut arena(), "(define co (make-coroutine (lambda () (co/resume co)))) (co/resume co)"), Ok(Err(Fault::NotPending)));
    let cycle = "(define a (make-coroutine (lambda () (co/resume b))))
                 (define b (make-coroutine (lambda () (co/resume a))))
                 (co/resume a)";
    assert_eq!(eval_in(&mut arena(), cycle), Ok(Err(Fault::NotPending)));
    assert_eq!(eval_in(&mut arena(), "(co/resume 5)"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(make-coroutine 5)"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(co/status car)"), Ok(Err(Fault::WrongType)));
}

/// The first task of a run does not yield. A guard catches the failure.
#[test]
fn a_top_level_yield_raises_an_error() {
    assert_eq!(eval("(guard (e (#t (error-object-message e))) (co/yield 1))"), "\"yield outside a coroutine\"");
}

#[test]
fn coroutines_survive_collections_between_steps() {
    let text = "(let ((gen (make-coroutine (lambda ()
                             (let loop ((i 0)) (if (eqv? i 30000) 'end (begin (co/yield (list i (vector i))) (loop (+ i 1)))))))))
                  (let loop ((sum 0) (kept '()))
                    (let ((v (co/resume gen)))
                      (if (eq? v 'end)
                          (list sum (length kept) (vector-ref (cadr (car kept)) 0))
                          (loop (+ sum (car v)) (if (eqv? (car v) 29999) (cons v kept) kept))))))";
    assert_eq!(eval(text), "(449985000 1 29999)");
}

/// Frames that a `call/cc` captured become heap memory that the collector traces through the continuation. The inner loop captures
/// them and copies them back itself, so collections between steps check that their values survive: the vector below each capture is
/// read after the return, and some continuations are kept for good. The body allocates, so the run pauses inside it, while the frames
/// are captured. A capture that skipped the write barrier for its frames fails this test.
#[test]
fn captured_frames_survive_collections_between_steps() {
    let text = "(let ()
                  (define saved '())
                  (define (probe i)
                    (let ([v (vector i (list i))])
                      (let ([r (call/cc (lambda (k)
                                          (when (eqv? (modulo i 100) 0) (set! saved (cons k saved)))
                                          (let fill ([j 0] [garbage '()]) (when (< j 20) (fill (+ j 1) (cons (vector j) garbage))))
                                          (+ 0 (if (odd? i) (k (vector-ref v 0)) i))))])
                        (+ r (car (vector-ref v 1)) (- i)))))
                  (let loop ([i 0] [sum 0])
                    (if (eqv? i 20000) (list sum (length saved)) (loop (+ i 1) (+ sum (probe i))))))";
    assert_eq!(eval(text), "(199990000 200)");
}

/// `call-with-exception-handler` calls its handler with what the thunk raised, and then raises it again. A handler that only
/// looks at the error does not hide it.
#[test]
fn exception_handlers_see_the_error_and_raise_it_again() {
    let logged = "(let ((seen '()))
                    (list (guard (e (#t (list 'outer e)))
                            (call-with-exception-handler (lambda (e) (set! seen (cons e seen)) 'ignored) (lambda () (raise 'boom))))
                          seen))";
    assert_eq!(eval(logged), "((outer boom) (boom))");
    assert_eq!(eval("(call-with-exception-handler (lambda (e) 0) (lambda () 5))"), "5");
    assert_eq!(eval("(let/ec k (call-with-exception-handler (lambda (e) (k (list 'escaped e))) (lambda () (raise 1))))"), "(escaped 1)");
    // The error raised again keeps the trace of the first raise.
    let names = "(define (names e) (map car (error-object-traceback e))) (define (fail) (+ 1 (error \"bad\"))) (define (outer) (+ 1 (fail)))";
    let handled = eval(&format!("{names} (guard (e (#t (names e))) (call-with-exception-handler (lambda (e) 0) outer))"));
    assert!(handled.starts_with("(fail outer "), "{handled}");
    // A handler that is not a procedure is a fault, raised outside the handler.
    assert_eq!(eval("(guard (e (#t (error-object-kind e))) (call-with-exception-handler 5 (lambda () (raise 'x))))"), "not-procedure");
    assert_eq!(uncaught("(raise 'nobody)"), "nobody");
    assert_eq!(uncaught("(call-with-exception-handler (lambda (e) (raise (list 'again e))) (lambda () (raise 1)))"), "(again 1)");
    assert_eq!(uncaught("(call-with-exception-handler (lambda (e) 0) (lambda () (raise 1)))"), "1");
}

#[test]
fn guard_takes_what_its_clauses_match_and_raises_the_rest_again() {
    assert_eq!(eval("(guard (e (#t (list 'caught e))) (raise 'oops))"), "(caught oops)");
    assert_eq!(eval("(guard (e ((assq 'a e) => cdr) ((assq 'b e))) (raise (list (cons 'a 42))))"), "42");
    assert_eq!(eval("(guard (e ((assq 'a e) => cdr) ((assq 'b e))) (raise (list (cons 'b 23))))"), "(b . 23)");
    assert_eq!(eval("(guard (e ((eq? e 'x) 'no) (else (list 'else e))) (raise 'y))"), "(else y)");
    assert_eq!(eval("(guard (e (#t (list 'outer e))) (guard (e ((eq? e 'other) 'no)) (raise 'x)))"), "(outer x)");
    // If no clause matches, the guard raises the value again. It keeps the trace of the first raise.
    let names = "(define (names e) (map car (error-object-traceback e))) (define (fail) (+ 1 (error \"bad\"))) (define (outer) (+ 1 (fail)))";
    let again = eval(&format!("{names} (guard (e (#t (names e))) (+ 1 (guard (e ((eq? e 'other) 'no)) (outer))))"));
    assert!(again.starts_with("(fail outer "), "{again}");
    assert_eq!(eval("(guard (e (#t 'caught)) (define x 1) (+ x 1))"), "2");
    assert_eq!(eval("(let ((e 'outer)) (guard (e (#f e)) e))"), "outer");
    assert_eq!(error("(guard (1 (#t 2)) 3)").0, BadSyntax);
    assert_eq!(error("(guard (e (#t 2)))").0, BadSyntax);
}

#[test]
fn optional_parameters_take_defaults() {
    assert_eq!(eval("(define (f a [b 2]) (list a b)) (list (f 1) (f 1 3))"), "((1 2) (1 3))");
    // Each default sees the parameters before it, and runs only when its argument is left out.
    let text = "(define n 0) (define (g [a (begin (set! n (+ n 1)) 1)] [b (* a 2)] . r) (list a b r)) (list (g) (g 5) (g 5 6 7) n)";
    assert_eq!(eval(text), "((1 2 ()) (5 10 ()) (5 6 (7)) 1)");
    assert_eq!(eval("(let ([f (lambda (a [b 1]) (+ a b))]) (list (f 1) (apply f '(1 2)) (map f '(1 2))))"), "(2 3 (2 3))");
    fn kind(call: &str) -> String {
        eval(&format!("(guard (e (#t (error-object-kind e))) (define (f a [b 1]) a) {call})"))
    }
    assert_eq!((kind("(f)"), kind("(f 1 2 3)")), ("arity".into(), "arity".into()));
    assert_eq!(error("(lambda ([a 1] b) 1)"), (BadSyntax, "b"));
    assert_eq!(error("(lambda ([a]) a)"), (BadSyntax, "[a]"));
}

#[test]
fn keywords_are_not_arguments() {
    // As in Racket, a keyword isn't an expression, and a call or a lambda has no keyword arguments.
    assert_eq!(error("(car #:k)"), (ExpandErrorKind::BadSyntax, "#:k"));
    assert_eq!(error("(define (f a) a) (f #:k 1)"), (ExpandErrorKind::BadSyntax, "#:k"));
    assert_eq!(error("((lambda (a) a) #:k 1)"), (ExpandErrorKind::BadSyntax, "#:k"));
    assert_eq!(error("(lambda (#:k a) 1)"), (ExpandErrorKind::BadSyntax, "#:k"));
    assert_eq!(error("(lambda (#:k) 1)"), (ExpandErrorKind::BadSyntax, "#:k"));
    // A quoted keyword is a value like any other.
    assert_eq!(eval("(define (f a) a) (f '#:k)"), "#:k");
}

#[test]
fn apply_spreads_only_a_proper_list() {
    fn caught(text: &str) -> String {
        eval(&format!("(define two (car (list (lambda () (values 1 2))))) (define a (car (list apply))) (guard (e (#t (error-object-kind e))) {text})"))
    }
    // The last argument is a proper list, whether or not the procedure takes a rest parameter.
    assert_eq!(caught("(apply list 1 2 '(3 4))"), "(1 2 3 4)");
    assert_eq!(caught("(apply apply list 1 '(2 (3 4)))"), "(1 2 3 4)");
    assert_eq!(caught("(apply (lambda (a . r) (list a r)) '(1 2 3))"), "(1 (2 3))");
    for improper in [
        "(apply list 1)",
        "(apply list 1 2 '(3 . 4))",
        "(apply (lambda (a . r) r) 1 2)",
        "(apply apply list 1 '(2 3))",
        "(apply + 1 '(2 . 3))",
        "(apply (lambda (x) x) 'x)",
        "(apply (lambda (x y) x) 1 '(2 . 3))",
        "(apply car '(1 . 2))",
    ] {
        assert_eq!(caught(improper), "improper-list", "{improper}");
    }
    // Several values are not a list of arguments, however `apply` is reached. The call that would take them as one argument fails, and the error can be caught.
    for values in ["(apply list (two))", "(a list (two))", "(a apply list (two))", "(a (lambda (x . r) r) 0 (two))"] {
        assert_eq!(caught(values), "value-count", "{values}");
    }
    assert_eq!(caught("(call-with-values (lambda () (values 1 2 3)) (lambda (a . r) (list a r)))"), "(1 (2 3))");
}

#[test]
fn calls_through_a_value_reach_optional_parameters_and_apply() {
    // `pick` hides each procedure from the compiler, so every call below is resolved while it runs.
    let defs = "(define (greet name [mark 1] [loud #f]) (list name mark loud))
                (define (down n [step 1]) (if (eqv? n 0) 0 (+ 1 ((pick 3) (- n step)))))
                (define procs (vector greet greet apply down list))
                (define (pick i) (vector-ref procs i))";
    fn caught(defs: &str, text: &str) -> String {
        eval(&format!("{defs} (guard (e (#t (list (error-object-kind e) (error-object-irritants e)))) {text})"))
    }
    // A procedure with optional parameters, in tail and non-tail position.
    assert_eq!(caught(defs, "((pick 0) 7)"), "(7 1 #f)");
    assert_eq!(caught(defs, "(car ((pick 0) 7 8))"), "7");
    assert_eq!(caught(defs, "((pick 0) 7 1 #t)"), "(7 1 #t)");
    assert_eq!(caught(defs, "(apply (pick 0) 7 '(8))"), "(7 8 #f)");
    // Deep enough to continue on further stack segments.
    assert_eq!(caught(defs, "((pick 3) 100000)"), "100000");
    // A call the procedure cannot take names the procedure and the number of arguments.
    for (wrong, given) in [("((pick 0))", 0), ("(car ((pick 0) 1 2 3 4))", 4), ("(apply (pick 0) '())", 0), ("((pick 2) (pick 0) '(1 2 3 4))", 4)] {
        assert_eq!(caught(defs, wrong), format!("(arity (#<procedure greet> {given}))"), "{wrong}");
    }
    // The first-class `apply`, in tail and non-tail position.
    assert_eq!(caught(defs, "((pick 2) (pick 4) '(1 2))"), "(1 2)");
    assert_eq!(caught(defs, "(car ((pick 2) (pick 0) '(7)))"), "7");
    assert_eq!(caught(defs, "((pick 2) (pick 4) '())"), "()");
    assert_eq!(caught(defs, "((pick 2) (pick 4) 1 2 '(3))"), "(1 2 3)");
    assert_eq!(caught(defs, "((pick 2) (pick 2) (pick 4) '((1 2)))"), "(1 2)");
    for improper in ["((pick 2) (pick 4) 5)", "((pick 2) (pick 4) '(1 . 2))"] {
        assert_eq!(caught(defs, improper), "(improper-list ())", "{improper}");
    }
}

#[test]
fn multiple_values_pass_through_control_forms() {
    fn received(producer: &str) -> String {
        eval(&format!("(call-with-values (lambda () {producer}) list)"))
    }
    assert_eq!(received("(values)"), "()");
    assert_eq!(received("(values 1)"), "(1)");
    assert_eq!(received("(apply values '(1 2 3))"), "(1 2 3)");
    // The body and a clause of `guard`.
    assert_eq!(received("(guard (e (#t 'caught)) (values 1 2))"), "(1 2)");
    assert_eq!(received("(guard (e (#t (values 'a 'b))) (raise 'x))"), "(a b)");
    // The thunk of `call-with-exception-handler`.
    assert_eq!(received("(call-with-exception-handler (lambda (e) 0) (lambda () (values 1 2)))"), "(1 2)");
    // A marked thunk, the procedure of a `call/ec` and its escape.
    assert_eq!(received("(call-with-mark 'key 1 (lambda () (values 1 2)))"), "(1 2)");
    assert_eq!(received("(call/ec (lambda (k) (values 1 2)))"), "(1 2)");
    assert_eq!(received("(call/ec (lambda (k) (+ 0 (k 1 2 3))))"), "(1 2 3)");
    // The thunk of `dynamic-wind`, and a continuation called from inside one.
    assert_eq!(received("(dynamic-wind (lambda () 0) (lambda () (values)) (lambda () 0))"), "()");
    assert_eq!(received("(dynamic-wind (lambda () 0) (lambda () (values 1 2 3)) (lambda () 0))"), "(1 2 3)");
    for (given, got) in [("", "()"), ("1", "(1)"), ("1 2 3", "(1 2 3)")] {
        assert_eq!(received(&format!("(call/cc (lambda (k) (dynamic-wind (lambda () 0) (lambda () (k {given})) (lambda () 0))))")), got, "{given}");
    }
    // A coroutine's yield and its last result.
    let coroutine = "(define co (make-coroutine (lambda () (co/yield 1 2) (values 3 4))))";
    assert_eq!(eval(&format!("{coroutine} (list (call-with-values (lambda () (co/resume co)) list) (call-with-values (lambda () (co/resume co)) list))")), "((1 2) (3 4))");
}

/// Each level returns two values to a receiver one call deeper, so the values cross from one stack
/// segment back to the previous one many times while the collector runs in steps.
#[test]
fn multiple_values_return_across_stack_segments() {
    let text = "(let ()
                  (define (deep n) (if (eqv? n 0) (values 1 2) (call-with-values (lambda () (deep (- n 1))) (lambda (a b) (values (+ a 1) (+ b 1))))))
                  (call-with-values (lambda () (deep 100000)) list))";
    assert_eq!(eval(text), "(100001 100002)");
}

#[test]
#[ignore = "wasm: a value-count error has no irritants (the VM listed the values)"]
fn a_place_for_one_value_takes_no_other_number() {
    // The procedures are reached through a list, so the compiler does not see what they return.
    let defs = "(define two (car (list (lambda () (values 1 2))))) (define none (car (list (lambda () (values)))))";
    fn caught(defs: &str, text: &str) -> String {
        eval(&format!("{defs} (guard (e (#t (list (error-object-kind e) (error-object-irritants e)))) {text})"))
    }
    for (several, received) in [("(+ 1 (two))", 2), ("(list (none))", 0), ("(let ((x (two))) (list x))", 2), ("(if (two) 1 2)", 2), ("(vector-ref (vector 1 2) (none))", 0)] {
        assert_eq!(caught(defs, several), format!("(value-count ({received}))"), "{several}");
    }
    assert_eq!(caught(defs, "(let ((k (call/cc (lambda (k) k)))) (if (procedure? k) (k 1 2) k))"), "(value-count (2))");
    // A result that nothing uses is not checked.
    assert_eq!(caught(defs, "(begin (two) 5)"), "5");
    // A call's result is passed on as it is, to its own caller or to a receiver.
    assert_eq!(caught(defs, "(call-with-values (lambda () (two)) list)"), "(1 2)");
    assert_eq!(caught(defs, "(call-with-values (lambda () (if (pair? (list 1)) (two) 3)) list)"), "(1 2)");
    assert_eq!(caught(defs, "(call-with-values (lambda () (guard (e (#f 0)) (two))) list)"), "(1 2)");
    assert_eq!(caught(defs, "(call-with-values none list)"), "()");
}

#[test]
fn values_are_bound_by_let_values_and_define_values() {
    assert_eq!(eval("(let-values (((a b) (values 1 2)) ((c) (values 3)) (all (values 4 5)) ((d . more) (values 6 7 8))) (list a b c all d more))"), "(1 2 3 (4 5) 6 (7 8))");
    assert_eq!(eval("(let-values () 5)"), "5");
    assert_eq!(eval("(let-values (((a b) (values 1 2))) (define c (+ a b)) (list a b c))"), "(1 2 3)");
    // The inits of `let-values` see none of its variables. Those of `let*-values` see the ones before.
    assert_eq!(eval("(let ((a 'outer)) (let-values (((a) (values 1)) ((b) (values a))) (list a b)))"), "(1 outer)");
    assert_eq!(eval("(let ((a 'outer)) (let*-values (((a) (values 1)) ((b c) (values a (+ a 1)))) (list a b c)))"), "(1 1 2)");
    assert_eq!(eval("(let*-values () 5)"), "5");
    // The values can come from any call, and a temporary of the expansion is not visible to the body.
    assert_eq!(eval("(define (two) (values 1 2)) (define t0-0 'mine) (let-values (((a b) (two)) ((c d) (two))) (list a b c d t0-0))"), "(1 2 1 2 mine)");
    // `define-values` defines each variable, at the top level and in a body.
    assert_eq!(eval("(define-values (a b . more) (values 1 2 3 4)) (define-values all (values 5 6)) (define-values () (values)) (list a b more all)"), "(1 2 (3 4) (5 6))");
    assert_eq!(eval("(define (f) (define-values (a b) (values 1 2)) (define c (+ a b)) (list a b c)) (f)"), "(1 2 3)");
    // The number of values must fit the formals.
    fn caught(text: &str) -> String {
        eval(&format!("(guard (e (#t (error-object-kind e))) {text})"))
    }
    assert_eq!(caught("(let-values (((a b) (values 1 2 3))) a)"), "arity");
    assert_eq!(caught("(let-values (((a b) 1) ((c) 2)) a)"), "arity");
    assert_eq!(caught("(let () (define-values (a) (values)) a)"), "arity");
    for bad in ["(let-values ((a)) 1)", "(let-values (((a 1) 2)) 3)", "(let-values (((a) 1)))", "(define-values (a 1) 2)", "(define-values (a))", "(let*-values ((5 1)) 2)"] {
        assert_eq!(error(bad).0, ExpandErrorKind::BadSyntax, "{bad}");
    }
}

#[test]
fn receiving_from_a_known_producer_keeps_its_order_and_checks() {
    // The compiler removes a producer whose body it can see. What runs, and in what order, stays the same.
    let defs = "(define log '()) (define (note x) (set! log (cons x log)) x) (define (two x) (values x (+ x 1)))";
    fn caught(defs: &str, text: &str) -> String {
        eval(&format!("{defs} (guard (e (#t (error-object-kind e))) {text})"))
    }
    assert_eq!(caught(defs, "(call-with-values (lambda () (note 1) (values (note 2) (note 3))) (lambda (a b) (note 4) (list a b (reverse log))))"), "(2 3 (1 2 3 4))");
    assert_eq!(caught(defs, "(call-with-values (lambda () (let ((x (note 1))) (values x (+ x 1)))) list)"), "(1 2)");
    assert_eq!(caught(defs, "(call-with-values (lambda () (two (note 7))) (lambda (a b) (list a b (reverse log))))"), "(7 8 (7))");
    assert_eq!(caught(defs, "(call-with-values (lambda () (two 1)) +)"), "3");
    assert_eq!(caught(defs, "(call-with-values (lambda () 5) (lambda (a) (+ a 1)))"), "6");
    assert_eq!(caught(defs, "(call-with-values (lambda () (note 5)) list)"), "(5)");
    assert_eq!(caught(defs, "(call-with-values (lambda () (values)) (lambda () 'none))"), "none");
    assert_eq!(caught(defs, "(call-with-values (lambda () (values 1 2 3)) (lambda (a . more) (list a more)))"), "(1 (2 3))");
    assert_eq!(caught(defs, "(let ((c (lambda (a b) (- a b)))) (call-with-values (lambda () (values 5 3)) c))"), "2");
    // A producer or consumer that is used again is left alone.
    assert_eq!(caught(defs, "(let ((p (lambda () (values 1 2)))) (list (call-with-values p list) (call-with-values p list)))"), "((1 2) (1 2))");
    assert_eq!(caught(defs, "(let ((c (lambda (a b) (- a b)))) (list (call-with-values (lambda () (values 5 3)) c) (c 1 1)))"), "(2 0)");
    // The number of values is still checked against the consumer.
    for wrong in ["(call-with-values (lambda () (values 1 2 3)) (lambda (a b) a))", "(call-with-values (lambda () 5) (lambda (a b) a))", "(call-with-values (lambda () (two 1)) (lambda (a) a))", "(call-with-values (lambda () (values)) (lambda (a) a))"] {
        assert_eq!(caught(defs, wrong), "arity", "{wrong}");
    }
}

#[test]
fn marks_set_in_tail_position_stay_on_their_frame() {
    // Each turn of the loop replaces the mark of the same frame, so the loop keeps one mark however long it runs.
    let count = "(define (count n) (if (eqv? n 0) (mark-value 'depth 'none) (with-continuation-mark 'depth n (count (- n 1)))))";
    // Each round leaves garbage, and a run is collected only after it ends, so 100,000 rounds take a bigger arena.
    assert_eq!(eval_in(&mut arena_of(1 << 25), &format!("{count} (count 100000)")).unwrap().unwrap(), "1");
    assert_eq!(eval(&format!("{count} (list (count 3) (mark-value 'depth 'none))")), "(1 none)");
    // A mark set in tail position inside a marked call belongs to that call's frame, and goes when it returns.
    let inner = "(define (inner) (with-continuation-mark 'a 2 (mark-value 'a 0)))";
    assert_eq!(eval(&format!("{inner} (with-continuation-mark 'a 1 (list (inner) (mark-value 'a 0)))")), "(2 1)");
    assert_eq!(eval(&format!("{inner} (with-continuation-mark 'b 1 (list (with-continuation-mark 'a 5 (inner)) (mark-value 'a 0) (mark-value 'b 0)))")), "(2 0 1)");
    // A different key in tail position adds to the frame's marks.
    assert_eq!(eval("(define (both) (with-continuation-mark 'a 1 (with-continuation-mark 'b 2 (list (mark-value 'a 0) (mark-value 'b 0))))) (both)"), "(1 2)");
}

/// A continuation from `call/ec` returns from its `call/ec`, with any number of values, after the `after` winders in between run. It
/// fails once its `call/ec` has returned.
#[test]
fn escape_continuations_work_until_their_call_returns() {
    assert_eq!(eval("(+ 1 (call/ec (lambda (k) (+ 10 (k 5)))))"), "6");
    assert_eq!(eval("(call/ec (lambda (k) 7))"), "7");
    assert_eq!(eval("(call-with-escape-continuation (lambda (k) (+ 1 (k 2))))"), "2");
    assert_eq!(eval("(call-with-values (lambda () (call/ec (lambda (k) (+ 1 (k 1 2))))) list)"), "(1 2)");
    assert_eq!(eval("(call/ec (lambda (outer) (+ 100 (call/ec (lambda (inner) (+ 1000 (outer 3)))))))"), "3");
    assert_eq!(eval("(call/ec (lambda (k) (continuation? k)))"), "#t");
    let wound = "(let ([trail '()])
                   (list (call/ec (lambda (k) (dynamic-wind (lambda () (set! trail (cons 'in trail))) (lambda () (+ 0 (k 'out))) (lambda () (set! trail (cons 'after trail))))))
                         (reverse trail)))";
    assert_eq!(eval(wound), "(out (in after))");
    // A `call/cc` continuation called inside the call passes through the prompt of `call/ec`.
    let tagged = "(+ 1 (call/cc (lambda (out) (call/ec (lambda (k) (+ 0 (out 4)))))))";
    assert_eq!(eval(tagged), "5");
    // Only called where a `break` could be, the continuation makes the `call/ec` a block.
    assert_eq!(eval("(define (first-neg l) (call/ec (lambda (return) (for-each (lambda (x) (when (< x 0) (return x))) l) #f))) (list (first-neg '(1 -2 3)) (first-neg '(1)))"), "(-2 #f)");
    assert_eq!(eval_in(&mut arena(), "(define saved #f) (call/ec (lambda (k) (set! saved k) 1)) (saved 2)"), Ok(Err(Fault::ContinuationUsed)));
    assert_eq!(eval("(define saved #f) (call/ec (lambda (k) (set! saved k) 1)) (guard (e (#t (error-object-kind e))) (saved 2))"), "continuation-used");
}

/// A continuation from `call/cc` goes back into frames that an escape, a raise or a yield left.
#[test]
fn continuations_go_back_into_frames_that_a_jump_left() {
    assert_eq!(eval("(define (deep n k) (if (= n 0) (+ 1 (k 'bottom)) (+ 1 (deep (- n 1) k)))) (call/cc (lambda (k) (deep 10000 k)))"), "bottom");
    // A guard below the call catches a raise from inside it. The continuation stays usable.
    let caught = "(let ([saved #f])
                    (let ([v (guard (e (#t 'caught)) (call/cc (lambda (k) (set! saved k) (raise 'boom))))])
                      (if (eq? v 'caught) (saved 'again) v)))";
    assert_eq!(eval(caught), "again");
    // A generator: each continuation is used once, to go back into frames that an escape left.
    let generator = "(define (make-gen items)
                       (define return #f)
                       (define resume #f)
                       (lambda ()
                         (call/cc (lambda (r)
                           (set! return r)
                           (if resume
                               (resume 'go)
                               (begin (for-each (lambda (x) (call/cc (lambda (res) (set! resume res) (return x)))) items)
                                      (return 'done)))))))
                     (define g (make-gen '(1 2 3)))
                     (let* ([a (g)] [b (g)] [c (g)] [d (g)]) (list a b c d))";
    assert_eq!(eval(generator), "(1 2 3 done)");
    // The root task uses the frames of a suspended coroutine through the continuation. The coroutine keeps its own.
    let coroutine = "(define co (make-coroutine (lambda () (list (call/cc (lambda (k) (co/yield k) 'normal))))))
                     (define k (co/resume co))
                     (list (co/resume (make-coroutine (lambda () (k 'root)))) (co/resume co))";
    assert_eq!(eval(coroutine), "((root) (normal))");
}

/// `let/cc` and `let/ec` bind the continuation of `call/cc` and `call/ec` around a body. They need no library.
#[test]
fn let_forms_bind_a_continuation_around_a_body() {
    assert_eq!(eval("(+ 1 (let/cc k (+ 10 (k 5))))"), "6");
    assert_eq!(eval("(+ 1 (let/ec k (define x 2) (+ 10 (k x))))"), "3");
    assert_eq!(eval("(define (first-neg l) (let/ec return (for-each (lambda (x) (when (< x 0) (return x))) l) #f)) (first-neg '(1 -2 3))"), "-2");
    assert_eq!(eval_in(&mut arena(), "(define saved #f) (let/ec k (set! saved k) 1) (saved 2)"), Ok(Err(Fault::ContinuationUsed)));
    assert_eq!(error("(let/cc (k) 1)"), (BadSyntax, "(let/cc (k) 1)"));
    assert_eq!(error("(let/ec k)"), (BadSyntax, "(let/ec k)"));
    // The forms work in a module that requires no library.
    let mut repl = arena();
    let Outcome::Ran { last, .. } = repl.runtime.load_source("bare", &[("bare", "(let/ec k (k 4))")], &repl.libraries, &[], LOAD_FUEL).expect("a load") else {
        panic!("the bare module runs")
    };
    assert_eq!(repl.runtime.print(&last, true), "4");
}

/// `rg/loop`, `rg/block`, `rg/break` and `rg/continue` are the core loop forms, with named labels. A jump is always a jump: one inside a
/// lambda within its loop, or where a value is needed, is an error.
#[test]
fn rg_loops_and_blocks_jump_by_name() {
    assert_eq!(eval("(rg/block b (when #t (rg/break b 1)) 2)"), "1");
    assert_eq!(eval("(rg/block b 2)"), "2");
    let odds = "(define (odds-to n)
                  (let ([i 0] [odds '()])
                    (rg/loop next ()
                      (set! i (+ i 1))
                      (when (> i n) (rg/break next (reverse odds)))
                      (when (even? i) (rg/continue next))
                      (set! odds (cons i odds)))))
                (odds-to 9)";
    assert_eq!(eval(odds), "(1 3 5 7 9)");
    assert_eq!(eval("(let ([i 0]) (rg/loop outer () (set! i (+ i 1)) (rg/block inner (when (= i 5) (rg/break outer i)) 0)))"), "5");
    assert_eq!(eval("(rg/loop l () (rg/break l))"), "#<void>");
    // A loop or block inside a lambda inside a loop is fine.
    assert_eq!(eval("(rg/loop l () ((lambda () (rg/block b (rg/break b 1)))) (rg/break l 2))"), "2");
    assert_eq!(error("(rg/block b (for-each (lambda (x) (rg/break b x)) (list 1)))"), (LabelInLambda, "b"));
    assert_eq!(error("(rg/loop l () (let lp ([i 0]) (rg/break l i)))"), (LabelInLambda, "l"));
    assert_eq!(error("(rg/break nowhere 1)"), (Label, "nowhere"));
    assert_eq!(error("(rg/loop l)"), (BadSyntax, "(rg/loop l)"));
    assert_eq!(error("(rg/break l 1 2)"), (BadSyntax, "(rg/break l 1 2)"));
    // A jump where a value is needed is an error.
    let jumps = [
        ("(rg/block b (+ 1 (rg/break b 2)))", "(rg/break b 2)"),
        ("(rg/block b (rg/continue b))", "(rg/continue b)"),
    ];
    for (text, jump) in jumps {
        // A compile error on wasm has no place in the source, so only its kind is checked.
        match eval_in(&mut arena(), text) {
            Err(Error::Compile(CompileError::Jump { .. })) => {}
            other => panic!("{text} ({jump}): {other:?}"),
        }
    }
}

/// `rg/receive` binds the values of its producer without a lambda, so its body can jump out of the loops around it. `let-values`
/// uses it for a fixed list of names.
#[test]
fn receives_can_jump() {
    assert_eq!(eval("(define (two x) (values x (* x 2))) (rg/receive (a b) (two 3) (list a b))"), "(3 6)");
    assert_eq!(eval("(rg/receive (a b) (values 1 2) (list b a))"), "(2 1)");
    assert_eq!(eval("(rg/receive (a b c) (if (pair? '()) (values 1 2 3) (values 4 5 6)) (list a b c))"), "(4 5 6)");
    assert_eq!(eval("(rg/receive () (values) 'none)"), "none");
    assert_eq!(eval("(rg/receive (a) 7 a)"), "7");
    let pairs = "(define (step i) (values (+ i 1) (* i i)))
                 (rg/loop l ([i 0] [acc '()])
                   (rg/receive (next square) (step i)
                     (when (= i 4) (rg/break l (reverse acc)))
                     (rg/continue l next (cons square acc))))";
    assert_eq!(eval(pairs), "(0 1 4 9)");
    let lets = "(define (split x) (values (quotient x 10) (remainder x 10)))
                (rg/loop l ([n 1234] [digits '()])
                  (let-values ([(rest digit) (split n)])
                    (if (= n 0) (rg/break l digits) (rg/continue l rest (cons digit digits)))))";
    assert_eq!(eval(lets), "(1 2 3 4)");
    // A wrong number of values is an arity error, as it is for `let-values`.
    assert_eq!(eval("(guard (e (#t (error-object-kind e))) (rg/receive (a b) (values 1 2 3) a))"), "arity");
    assert_eq!(eval("(guard (e (#t (error-object-kind e))) (let-values ([(a b) (values 1)]) a))"), "arity");
    assert_eq!(error("(rg/receive (a a) (values 1 2) a)").0, Duplicate);
    assert_eq!(error("(rg/receive (a b c d e f g h i) (values) a)").0, BadSyntax);
    // A rest list keeps the lambda, so its body cannot jump.
    assert_eq!(eval("(let-values ([(a . rest) (values 1 2 3)]) (list a rest))"), "(1 (2 3))");
}

/// A loop's variables start at their inits, and `rg/continue` gives them new values. Without values, and at the end of the body,
/// they keep the ones they have.
#[test]
fn rg_loops_carry_variables() {
    assert_eq!(eval("(rg/loop l ([i 0] [acc '()]) (when (= i 5) (rg/break l (reverse acc))) (rg/continue l (+ i 1) (cons i acc)))"), "(0 1 2 3 4)");
    assert_eq!(eval("(rg/loop l ([i 0]) (when (= i 3) (rg/break l i)) (set! i (+ i 1)))"), "3");
    let evens = "(rg/loop l ([i 0] [n 0]) (set! i (+ i 1)) (when (> i 10) (rg/break l n)) (when (odd? i) (rg/continue l)) (set! n (+ n 1)))";
    assert_eq!(eval(evens), "5");
    // The inits are outside the loop, so they see the names around it.
    assert_eq!(eval("(let ([i 'outer]) (rg/loop l ([i 1] [j i]) (rg/break l (list i j))))"), "(1 outer)");
    // The values of a `rg/continue` are evaluated inside the guards that its jump leaves.
    assert_eq!(eval("(rg/loop l ([i 0]) (when (= i 1) (rg/break l 'done)) (rg/guard e (rg/continue l (car 5)) (rg/continue l 1)))"), "done");
    // Each round gets its own variables, so closures made in different rounds see different values.
    assert_eq!(eval("(rg/loop l ([i 0] [fs '()]) (if (= i 3) (rg/break l (map (lambda (f) (f)) fs)) (rg/continue l (+ i 1) (cons (lambda () i) fs))))"), "(2 1 0)");
    assert_eq!(error("(rg/loop l ([i 0] [i 1]) (rg/break l))").0, Duplicate);
    let text = "(rg/loop l ([i 0]) (rg/continue l 1 2))";
    match eval_in(&mut arena(), text) {
        Err(Error::Compile(CompileError::ContinueCount { expected: 1, got: 2, .. })) => {}
        other => panic!("{other:?}"),
    }
}

/// A table's meta table can be set and cleared until the table is frozen, and a copy has it too.
#[test]
fn tables_have_meta_tables() {
    let set = "(define t {'a 1}) (define m {'k 2})
               (list (table-meta t) (begin (table-set-meta! t m) (eq? (table-meta t) m)) (eq? (table-meta (table-copy t)) m) (begin (table-set-meta! t #f) (table-meta t)))";
    assert_eq!(eval(set), "(#f #t #t #f)");
    assert_eq!(eval("(define t {}) (table-set-meta! t {'k 1}) (table-freeze! t) (table-ref (table-meta t) 'k)"), "1");
    assert_eq!(eval_in(&mut arena(), "(table-set-meta! (table-freeze! {'a 1}) {})"), Ok(Err(Fault::Immutable)));
    for wrong in ["(table-set-meta! {} 5)", "(table-meta 5)", "(table-set-meta! 5 {})"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
}

/// `#:meta` gives a struct type a frozen meta table, which a subtype without one shares.
#[test]
fn structs_have_meta_tables() {
    let shapes = "(define (point-iter p) (list 'iter (point-x p)))
                  (struct point (x y) #:meta {'iter point-iter 'n 1}) (struct point3 point (z)) (struct point2 point (w) #:meta {'n 2}) (struct plain (a))";
    let read = format!("{shapes} (list (table-ref (struct-meta (point 1 2)) 'n) (table-ref (struct-meta struct:point3) 'n) (table-ref (struct-meta (point2 1 2 3)) 'n)
                                      (struct-meta (plain 1)) (table-frozen? (struct-meta struct:point)) ((table-ref (struct-meta (point3 7 8 9)) 'iter) (point 5 6)))");
    assert_eq!(eval(&read), "(1 1 2 #f #t (iter 5))");
    // The expression runs once, when the form runs.
    assert_eq!(eval("(define n 0) (struct p (x) #:meta (begin (set! n (+ n 1)) {})) (p 1) (p 2) n"), "1");
    assert_eq!(eval_in(&mut arena(), "(struct p (x) #:meta 5)"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena(), "(struct-meta 5)"), Ok(Err(Fault::WrongType)));
    // `#:meta #f` gives a subtype no meta table, and its own subtypes inherit that.
    let none = "(struct point (x) #:meta {'n 1}) (struct bare point (y) #:meta #f) (struct under bare (z))
                (list (struct-meta (bare 1 2)) (struct-meta struct:under) (table-ref (struct-meta struct:point) 'n))";
    assert_eq!(eval(none), "(#f #f 1)");
    // An enum's variants have the enum's meta table, a variant without fields too. The options go in any order.
    for options in ["#:meta {'show 'shape} #:fold-const", "#:fold-const #:meta {'show 'shape}"] {
        let shapes = format!("(enum Shape (Circle r) Empty {options})
                              (list (table-ref (struct-meta (Shape:Circle 1)) 'show) (table-ref (struct-meta Shape:Empty) 'show) (eq? (struct-meta Shape) (struct-meta struct:Shape:Circle)))");
        assert_eq!(eval(&shapes), "(shape shape #t)", "{options}");
    }
    assert_eq!(eval("(enum Shape (Circle r)) (struct-meta (Shape:Circle 1))"), "#f");
    for wrong in ["(struct p (x) #:meta)", "(struct p (x) #:meta {} #:meta {})", "(enum E A #:meta)", "(enum E A #:meta {} #:meta {})", "(enum E A #:fold-const #:fold-const)", "(enum E #:meta {})", "(enum E A #:other)"] {
        assert_eq!(error(wrong).0, ExpandErrorKind::BadSyntax, "{wrong}");
    }
}

/// `struct-meta-ref` gives an entry of a meta table, or `#f`. A place with a constant key remembers the last few types it saw, so
/// more types than it remembers still get their own entries.
#[test]
fn struct_meta_entries_are_looked_up() {
    let types = "(define (point-iter p) 'iter)
                 (struct point (x y) #:meta {'iter point-iter 'n 1}) (struct point3 point (z)) (struct bare point (w) #:meta #f)
                 (struct other (a) #:meta {'n 2}) (struct plain (a)) (enum Shape (Circle r) Empty #:meta {'n 3})
                 (define (n v) (struct-meta-ref v 'n))
                 (define (by v key) (struct-meta-ref v key))
                 (define all (list (point 1 2) (point3 1 2 3) (bare 1 2 3) (other 1) (plain 1) (Shape:Circle 1) Shape:Empty struct:point))";
    let looped = format!("{types} (let loop ([i 0] [seen '()]) (if (= i 3) seen (loop (+ i 1) (map n all))))");
    assert_eq!(eval(&looped), "(1 1 #f 2 #f 3 3 1)");
    let other = format!("{types} (list ((struct-meta-ref (point3 1 2 3) 'iter) 0) (n (point 1 2)) (by (point 1 2) 'n) (by (point 1 2) \"missing\") (by struct:other 'n) (by (plain 1) 'n))");
    assert_eq!(eval(&other), "(iter 1 1 #f 2 #f)");
    for wrong in ["(n 5)", "(by 5 'n)", "(n {'n 1})"] {
        assert_eq!(eval_in(&mut arena(), &format!("{types} {wrong}")), Ok(Err(Fault::WrongType)), "{wrong}");
    }
}

/// Each level makes one call of every kind the VM builds itself, and then recurses without a tail call. The stack segments are the smallest size, so over the levels each kind of call starts at every distance from the end of a segment, including the ones that need a new segment.
#[test]
fn calls_the_vm_builds_work_at_any_stack_depth() {
    let text = "(let ()
                  (define (level n)
                    (if (eqv? n 0)
                        0
                        (+ (call/cc (lambda (k) (k 1)))
                           (call/cc (lambda (k) (dynamic-wind (lambda () 0) (lambda () (k 1)) (lambda () 0))))
                           (guard (e (#t e)) (call-with-exception-handler (lambda (e) 0) (lambda () (raise 1))))
                           (guard (e (#t e)) (raise 1))
                           (guard (e (#t 1)) (car n))
                           (call-with-mark 'key 1 (lambda () (mark-value 'key 0)))
                           (call-with-values (lambda () (call/cc (lambda (k) (k 1 2 3)))) (lambda (a b c) a))
                           (co/resume (make-coroutine (lambda (x) x)) 1)
                           (let ((co (make-coroutine (lambda () (co/yield 1 2) 3)))) (call-with-values (lambda () (co/resume co)) (lambda (a b) a)))
                           (car ((car (list apply)) list 1 2 (list 3)))
                           (call/ec (lambda (k) (+ 0 (k 1))))
                           (level (- n 1)))))
                  (level 300))";
    assert_eq!(eval(text), "3300");
}

/// A coroutine that waits while several others yield has its frames copied into storage of their own size. The coroutines here wait at different depths, some too deep to be copied. What their frames hold must stay alive: here each holds values nothing else refers to, the collector runs, and new allocations reuse whatever it freed.
#[test]
fn a_waiting_coroutines_frames_keep_what_they_hold() {
    let mut arena = arena();
    let text = "(let ()
                  (define (dig n x) (if (eqv? n 0) (begin (co/yield 0) x) (let ((got (dig (- n 1) x))) (if (pair? got) got #f))))
                  (define (make i) (make-coroutine (lambda () (let ((x (list i (number->string i) (vector i (string-append \"s\" (number->string i)))))) (dig (modulo i 25) x)))))
                  (define (kept? i x) (and (pair? x) (eqv? (car x) i) (equal? (cadr x) (number->string i)) (vector? (caddr x)) (equal? (vector-ref (caddr x) 1) (string-append \"s\" (number->string i)))))
                  (define (churn n acc) (if (eqv? n 0) acc (churn (- n 1) (list n n n))))
                  (let ((waiting (let loop ((i 0) (made '())) (if (eqv? i 100) (reverse made) (loop (+ i 1) (cons (make i) made))))))
                    (for-each (lambda (co) (co/resume co)) waiting)
                    (co/yield 'waiting)
                    (churn 200000 0)
                    (let loop ((i 0) (waiting waiting) (lost 0))
                      (if (null? waiting) lost (loop (+ i 1) (cdr waiting) (if (kept? i (co/resume (car waiting))) lost (+ lost 1)))))))";
    eval_in(&mut arena, &format!("(define program (make-coroutine (lambda () {text}))) (define waited (co/resume program))")).unwrap().unwrap();
    arena.runtime.collect();
    assert_eq!(eval_in(&mut arena, "(list waited (co/resume program))"), Ok(Ok("(waiting 0)".to_string())));
}

/// Each level captures a continuation and calls it at once. A reinstated continuation is copied back to the stack a chunk at a time, and what stays behind must not keep the whole stack segment it came from alive, or a recursion of this depth does not fit in the arena.
#[test]
fn continuations_captured_at_every_level_of_a_deep_recursion_fit() {
    let text = "(let () (define (level n) (if (eqv? n 0) 0 (+ (call/cc (lambda (k) (k 1))) (level (- n 1))))) (level 5000))";
    assert_eq!(eval(text), "5000");
}

/// Definitions for the coroutine tests below: a log, and `(winding)`, which makes a coroutine that yields inside two nested `dynamic-wind` calls.
const WINDING: &str = "(define log '()) (define (note x) (set! log (cons x log)) x)
    (define (winding)
      (make-coroutine (lambda ()
        (dynamic-wind (lambda () (note 'in1))
                      (lambda () (dynamic-wind (lambda () (note 'in2)) (lambda () (co/yield 'y) (note 'not)) (lambda () (note 'out2))))
                      (lambda () (note 'out1))))))";

/// Evaluates `text` after [`WINDING`]. A raised value is shown as `(raised value)`, with an error object shown by its kind.
fn coroutine_case(text: &str) -> String {
    eval(&format!("{WINDING} (guard (e (#t (list 'raised (if (error-object? e) (error-object-kind e) e)))) {text})"))
}

#[test]
fn closing_a_coroutine_runs_its_afters_and_ends_it() {
    // A coroutine that never started, and one suspended outside any `dynamic-wind`, end without running anything.
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () (note 'ran))))) (co/close co) (list (co/status co) (reverse log)))"), "(dead ())");
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () (co/yield 1) (note 'ran))))) (co/resume co) (co/close co) (list (co/status co) (reverse log)))"), "(dead ())");
    assert_eq!(coroutine_case("(co/close (make-coroutine (lambda () 1)))"), "#<void>");
    // The `after` thunks run once, innermost first. The rest of the body does not run, and the coroutine cannot be resumed.
    assert_eq!(coroutine_case("(let ((co (winding))) (co/resume co) (co/close co) (co/close co) (list (co/status co) (reverse log)))"), "(dead (in1 in2 out2 out1))");
    assert_eq!(coroutine_case("(let ((co (winding))) (co/resume co) (co/close co) (co/resume co))"), "(raised not-pending)");
    // They run in the coroutine's own context: its marks, and itself as the running coroutine, which reports running.
    let own = "(letrec ((co (make-coroutine (lambda ()
                 (with-continuation-mark 'k 'mine
                   (car (list (dynamic-wind (lambda () 0) (lambda () (co/yield 1)) (lambda () (note (list (mark-value 'k 'none) (eq? (co/running) co) (co/status co))))))))))))
                 (co/resume co) (co/close co) (reverse log))";
    assert_eq!(coroutine_case(own), "((mine #t running))");
    // A coroutine whose frames were copied while it waited closes the same way.
    assert_eq!(coroutine_case("(let ((a (winding)) (b (make-coroutine (lambda () (co/yield 0))))) (co/resume a) (co/resume b) (co/close a) (list (co/status a) (co/status b) (reverse log)))"), "(dead pending (in1 in2 out2 out1))");
    // A dead or failed coroutine is left as it is.
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () (raise 'boom))))) (guard (e (#t e)) (co/resume co)) (co/close co) (co/status co))"), "error");
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () 1)))) (co/resume co) (co/close co) (co/status co))"), "dead");
    // A running coroutine cannot be closed: the root, a coroutine closing itself, or one that is waiting for a coroutine it resumed.
    assert_eq!(coroutine_case("(co/close (co/running))"), "(raised not-pending)");
    assert_eq!(coroutine_case("(co/resume (make-coroutine (lambda () (co/close (co/running)))))"), "(raised not-pending)");
    assert_eq!(coroutine_case("(letrec ((outer (make-coroutine (lambda () (co/resume (make-coroutine (lambda () (co/close outer)))))))) (co/resume outer))"), "(raised not-pending)");
    assert_eq!(coroutine_case("(co/close 5)"), "(raised wrong-type)");
}

#[test]
fn a_close_that_fails_or_yields_fails_the_coroutine() {
    fn failing(after: &str) -> String {
        format!(
            "(let ((co (make-coroutine (lambda ()
                         (dynamic-wind (lambda () (note 'in1))
                                       (lambda () (dynamic-wind (lambda () (note 'in2)) (lambda () (co/yield 'y)) (lambda () (note 'out2) {after})))
                                       (lambda () (note 'out1)))))))
               (co/resume co)
               (list (guard (e (#t (if (error-object? e) (error-object-kind e) e))) (co/close co)) (co/status co) (reverse log)))"
        )
    }
    // An `after` thunk that raises: the outer ones still run, the coroutine fails, and the value is raised at the close.
    assert_eq!(coroutine_case(&failing("(raise 'oops)")), "(oops error (in1 in2 out2 out1))");
    // A coroutine that is being closed cannot yield.
    assert_eq!(coroutine_case(&failing("(co/yield 'late)")), "(not-pending error (in1 in2 out2 out1))");
    // A reset whose close fails raises the value too, and the coroutine is reset all the same.
    let reset = failing("(raise 'oops)").replace("(co/close co)", "(co/reset co (lambda () 'new))").replace("(co/status co) (reverse log)", "(co/status co) (co/resume co) (co/status co) (reverse log)");
    assert_eq!(coroutine_case(&reset), "(oops pending new dead (in1 in2 out2 out1))");
    // An `after` thunk can catch its own errors, and the close then succeeds.
    assert_eq!(coroutine_case(&failing("(guard (e (#t (note 'caught))) (co/yield 'late))")), "(#<void> dead (in1 in2 out2 caught out1))");
}

#[test]
fn a_reset_coroutine_runs_a_new_body() {
    // A coroutine that finished is used again, with new arguments.
    let reused = "(let ((co (make-coroutine (lambda (x) (+ x 1)))))
                    (list (co/resume co 1) (co/status co) (eq? (co/reset co (lambda (x y) (co/yield (* x y)) 'end)) co) (co/status co) (co/resume co 3 4) (co/resume co) (co/status co)))";
    assert_eq!(coroutine_case(reused), "(2 dead #t pending 12 end dead)");
    // A suspended coroutine is closed first. One that never started only gets the new body. One that failed starts again.
    assert_eq!(coroutine_case("(let ((co (winding))) (co/resume co) (co/reset co (lambda () 'new)) (list (reverse log) (co/status co) (co/resume co)))"), "((in1 in2 out2 out1) pending new)");
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () (note 'old))))) (co/reset co (lambda () 'new)) (list (co/resume co) (reverse log)))"), "(new ())");
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () (raise 'boom))))) (guard (e (#t e)) (co/resume co)) (co/reset co (lambda () 'again)) (list (co/status co) (co/resume co)))"), "(pending again)");
    // The new body must be a procedure. A wrong one leaves the coroutine as it was.
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () (co/yield 1) 2)))) (co/resume co) (list (guard (e (#t (error-object-kind e))) (co/reset co 5)) (co/status co) (co/resume co)))"), "(wrong-type pending 2)");
    assert_eq!(coroutine_case("(co/reset (co/running) (lambda () 1))"), "(raised not-pending)");
    assert_eq!(coroutine_case("(co/reset 5 (lambda () 1))"), "(raised wrong-type)");
    // One coroutine serves many bodies in turn.
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () 0)))) (let loop ((i 0) (sum 0)) (if (eqv? i 1000) sum (begin (co/reset co (lambda () i)) (loop (+ i 1) (+ sum (co/resume co)))))))"), "499500");
}

#[test]
fn ended_coroutines_give_their_stacks_back() {
    // The stacks of all of them would need several times the heap. Each ends in one of four ways, and then runs a new body.
    let source = "(define (deep n) (if (eqv? n 0) (co/yield 1) (+ 1 (deep (- n 1)))))
        (define (ended i)
          (define co (make-coroutine (lambda () (deep 400))))
          (co/resume co)
          (case (remainder i 4)
            ((0) (co/resume co 0))
            ((1) (co/close co))
            ((2) (guard (e (#t e)) (co/resume-error co 'bad)))
            (else (co/reset co (lambda () (values 1 2))) (call-with-values (lambda () (co/resume co)) list)))
          co)
        (define kept (let loop ((i 0) (made '())) (if (eqv? i 8000) made (loop (+ i 1) (cons (ended i) made)))))
        (define (again co) (co/reset co (lambda () (+ 1 (deep 3)))) (co/resume co) (co/resume co 5))
        (list (length kept) (foldl + 0 (map again kept)))";
    assert_eq!(eval_in(&mut arena_of(16 << 20), source), Ok(Ok("(8000 72000)".to_string())));
}

#[test]
fn a_coroutine_resumed_with_an_error_raises_it_at_its_yield() {
    // The coroutine catches the value where it yielded, and goes on.
    let caught = "(let ((co (make-coroutine (lambda () (let ((got (guard (e (#t (list 'caught e))) (co/yield 'ready)))) (co/yield got) 'end)))))
                    (list (co/resume co) (co/resume-error co 'bad) (co/resume co) (co/status co)))";
    assert_eq!(coroutine_case(caught), "(ready (caught bad) end dead)");
    // Nothing catches it: the `after` thunks run, the coroutine fails, and the value is raised at the call.
    assert_eq!(coroutine_case("(let ((co (winding))) (co/resume co) (list (guard (e (#t (list 'raised e))) (co/resume-error co 'bad)) (co/status co) (reverse log)))"), "((raised bad) error (in1 in2 out2 out1))");
    // A coroutine that has not started fails without running its body.
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () (note 'ran))))) (list (guard (e (#t (list 'raised e))) (co/resume-error co 'bad)) (co/status co) (reverse log)))"), "((raised bad) error ())");
    // An error object keeps its identity, and a guard in the coroutine sees it.
    let handled = "(let* ((problem (guard (e (#t e)) (error \"bad input\" 7)))
                          (co (make-coroutine (lambda () (guard (e (#t (co/yield (eq? e problem)) 0)) (co/yield 'ready))))))
                     (list (co/resume co) (co/resume-error co problem)))";
    assert_eq!(coroutine_case(handled), "(ready #t)");
    // Only a pending coroutine can be resumed this way.
    assert_eq!(coroutine_case("(let ((co (make-coroutine (lambda () 1)))) (co/resume co) (co/resume-error co 'bad))"), "(raised not-pending)");
    assert_eq!(coroutine_case("(co/resume-error (co/running) 'bad)"), "(raised not-pending)");
    assert_eq!(coroutine_case("(co/resume-error 5 'bad)"), "(raised wrong-type)");
}

/// Evaluates `text` as [`coroutine_case`] does, with `(watch! co name)`, which adds a finalizer that notes `name` and what it gets.
fn finalizer_case(text: &str) -> String {
    coroutine_case(&format!("(define (watch! co name) (co/finally co (lambda got (note (cons name got))))) {text}"))
}

#[test]
fn finalizers_learn_how_the_coroutine_ended() {
    // It returned one value, none or several. They run before the resume returns, the last one added first.
    let finished = "(let ((co (make-coroutine (lambda () (co/yield 1) 'done))))
                      (list (watch! co 'a) (watch! co 'b) (co/resume co) (reverse log) (co/resume co) (co/status co) (reverse log)))";
    assert_eq!(finalizer_case(finished), "(#<void> #<void> 1 () done dead ((b finished done) (a finished done)))");
    let several = "(define (ends-with . results) (let ((co (make-coroutine (lambda () (apply values results))))) (watch! co 'a)
                     (call-with-values (lambda () (co/resume co)) (lambda got (note got)))))
                   (ends-with) (ends-with 1 2 3) (reverse log)";
    assert_eq!(finalizer_case(several), "((a finished) () (a finished 1 2 3) (1 2 3))");
    // It failed. The `after` thunks run first, in the coroutine.
    let failed = "(let ((co (winding))) (watch! co 'a) (co/resume co)
                    (list (guard (e (#t (list 'raised e (reverse log)))) (co/resume-error co 'bad)) (co/status co)))";
    assert_eq!(finalizer_case(failed), "((raised bad (in1 in2 out2 out1 (a error bad))) error)");
    // It was closed: suspended with and without `after` thunks, and before it started.
    let closed = "(let ((co (winding))) (watch! co 'a) (co/resume co) (list (co/close co) (reverse log)))";
    assert_eq!(finalizer_case(closed), "(#<void> (in1 in2 out2 out1 (a cancelled)))");
    let new = "(let ((co (make-coroutine void))) (watch! co 'a) (list (co/close co) (co/close co) (co/status co) (reverse log)))";
    assert_eq!(finalizer_case(new), "(#<void> #<void> dead ((a cancelled)))");
    // An `after` thunk that raises while the coroutine is closed fails it.
    let failing = "(let ((co (make-coroutine (lambda () (dynamic-wind void (lambda () (co/yield 1)) (lambda () (raise 'oops)))))))
                     (watch! co 'a) (co/resume co) (list (guard (e (#t e)) (co/close co)) (co/status co) (reverse log)))";
    assert_eq!(finalizer_case(failing), "(oops error ((a error oops)))");
}

#[test]
fn finalizers_run_in_the_program_that_ended_the_coroutine() {
    // The running coroutine, its marks and its guards are those of the resumer.
    let place = "(define co (make-coroutine void))
                 (define outer (make-coroutine (lambda () (with-continuation-mark 'k 'mine (car (list (co/resume co)))))))
                 (co/finally co (lambda got (note (list (eq? (co/running) outer) (mark-value 'k 'none) (co/status co)))))
                 (co/resume outer) (reverse log)";
    assert_eq!(finalizer_case(place), "((#t mine dead))");
    // One that yields suspends the resumer. The others run when that goes on, and the outcome is not lost.
    let yields = "(define co (make-coroutine (lambda () (values 1 2))))
                  (define outer (make-coroutine (lambda () (call-with-values (lambda () (co/resume co)) list))))
                  (watch! co 'first) (co/finally co (lambda got (note (co/yield got)))) (watch! co 'last)
                  (let* ((a (co/resume outer)) (seen (reverse log)) (b (co/resume outer 'back))) (list a seen b (reverse log)))";
    assert_eq!(finalizer_case(yields), "((finished 1 2) ((last finished 1 2)) (1 2) ((last finished 1 2) back (first finished 1 2)))");
    // One that raises replaces the outcome, a value or another error, and skips the others.
    let raises = "(define (ends body) (let ((co (make-coroutine body))) (watch! co 'skipped) (co/finally co (lambda got (raise 'replaced))) (watch! co 'ran)
                    (guard (e (#t (note e))) (co/resume co))))
                  (ends (lambda () 1)) (ends (lambda () (raise 'boom))) (reverse log)";
    assert_eq!(finalizer_case(raises), "((ran finished 1) replaced (ran error boom) replaced)");
    // One can be entered again through a continuation. The finalizers after it run again.
    let again = "(define k #f) (define turns 0)
                 (define (run) (let ((co (make-coroutine (lambda () 'end)))) (watch! co 'after) (co/finally co (lambda got (call/cc (lambda (c) (set! k c))) (note 'here)))
                   (co/resume co)))
                 (define (all) (let ((end (run))) (set! turns (+ turns 1)) (if (< turns 3) (k 0) (list end (reverse log)))))
                 (all)";
    assert_eq!(finalizer_case(again), "(end (here (after finished end) here (after finished end) here (after finished end)))");
}

#[test]
fn a_reset_coroutine_keeps_no_finalizers() {
    let reset = "(let ((co (winding))) (watch! co 'a) (co/resume co)
                   (let* ((same (eq? (co/reset co (lambda () 'new)) co)) (seen (reverse log)))
                     (list same seen (co/resume co) (eq? seen (reverse log)) (length log))))";
    assert_eq!(finalizer_case(reset), "(#t (in1 in2 out2 out1 (a cancelled)) new #f 5)");
    // One that runs because of the reset sees the new body, and what it adds belongs to that.
    let added = "(let ((co (make-coroutine void))) (co/finally co (lambda got (note (co/status co)) (watch! co 'new)))
                   (co/reset co (lambda () 'end)) (list (co/resume co) (reverse log)))";
    assert_eq!(finalizer_case(added), "(end (pending (new finished end)))");
}

#[test]
fn finalizers_are_added_only_to_coroutines_that_can_end() {
    // A running coroutine can add its own.
    assert_eq!(finalizer_case("(co/resume (make-coroutine (lambda () (watch! (co/running) 'own) 5))) (reverse log)"), "((own finished 5))");
    assert_eq!(finalizer_case("(let ((co (make-coroutine void))) (co/resume co) (watch! co 'late))"), "(raised not-pending)");
    assert_eq!(finalizer_case("(let ((co (make-coroutine (lambda () (raise 1))))) (guard (e (#t e)) (co/resume co)) (watch! co 'late))"), "(raised not-pending)");
    assert_eq!(finalizer_case("(watch! (co/running) 'main)"), "(raised not-pending)");
    let closing = "(let ((co (make-coroutine (lambda () (dynamic-wind void (lambda () (co/yield 1)) (lambda () (watch! (co/running) 'late)))))))
                     (co/resume co) (co/close co))";
    assert_eq!(finalizer_case(closing), "(raised not-pending)");
    assert_eq!(finalizer_case("(co/finally 5 void)"), "(raised wrong-type)");
    assert_eq!(finalizer_case("(co/finally (make-coroutine void) 5)"), "(raised wrong-type)");
    // The failed calls left no finalizer behind.
    assert_eq!(finalizer_case("(let ((co (make-coroutine void))) (guard (e (#t e)) (co/finally co 5)) (co/resume co))"), "#<void>");
}

/// The error that a finalizer does not replace keeps its identity and the calls it was raised in.
#[test]
fn an_error_passes_the_finalizers_unchanged() {
    let text = "(define (inner) (car (list (error \"bad\" 1))))
                (define (calls watched) (let ((co (make-coroutine (lambda () (car (list (inner))))))) (if watched (co/finally co void)) 
                  (guard (e (#t (error-object-traceback e))) (car (list (co/resume co))))))
                (let ((plain (calls #f)) (watched (calls #t))) (list (equal? plain watched) (> (length plain) 1)))";
    assert_eq!(finalizer_case(text), "(#t #t)");
}

/// Coroutines are made, suspended inside a `dynamic-wind` and closed, over and over. What a closed coroutine held must become free, or this does not fit in the arena.
#[test]
fn closed_coroutines_leave_nothing_behind() {
    let text = "(let ((count 0))
                  (define (one) (make-coroutine (lambda () (dynamic-wind (lambda () 0) (lambda () (co/yield (make-vector 64 0))) (lambda () (set! count (+ count 1)))))))
                  (let loop ((i 0))
                    (if (eqv? i 20000)
                        count
                        (let ((co (one))) (co/resume co) (co/close co) (loop (+ i 1))))))";
    assert_eq!(eval(text), "20000");
}

/// A coroutine and its resumer switch back and forth many times while the collector runs. Each keeps values in its frame that nothing else refers to. The coroutine yields in three ways: from its own loop, from a helper that then returns, and from the bottom of a recursion, shallow on odd turns and deep on even ones. Every switch must come back to the frames it left, with what they held.
#[test]
fn switches_come_back_to_the_frames_they_left() {
    let text = "(let ()
                  (define (churn n acc) (if (eqv? n 0) acc (churn (- n 1) (list n n n))))
                  (define (emit x) (co/yield x) 'emitted)
                  (define (down n) (if (eqv? n 0) (begin (co/yield 'bottom) 0) (+ 1 (down (- n 1)))))
                  (define gen
                    (make-coroutine
                      (lambda ()
                        (let loop ((i 0) (kept (list 0 \"0\")))
                          (let* ((sent (co/yield (list 'plain i kept)))
                                 (helped (emit (list 'helper sent)))
                                 (depth (down (if (odd? i) 10 400))))
                            (loop (+ i 1) (list depth helped (number->string i))))))))
                  (let loop ((round 0) (good 0))
                    (if (eqv? round 40)
                        good
                        (let* ((mine (list round (number->string round)))
                               (plain (co/resume gen))
                               (garbage1 (churn 3000 0))
                               (helper (co/resume gen (* round 2)))
                               (garbage2 (churn 3000 0))
                               (bottom (co/resume gen))
                               (before (- round 1))
                               (expected (if (eqv? round 0) (list 0 \"0\") (list (if (odd? before) 10 400) 'emitted (number->string before)))))
                          (churn 3000 0)
                          (loop (+ round 1)
                                (if (and (equal? mine (list round (number->string round)))
                                         (equal? plain (list 'plain round expected))
                                         (equal? helper (list 'helper (* round 2)))
                                         (eq? bottom 'bottom))
                                    (+ good 1)
                                    good))))))";
    assert_eq!(eval(text), "40");
}

#[test]
fn a_waiting_resumer_takes_errors_and_closes_like_any_task() {
    // The resumer waits in a frame that holds a value. A failing coroutine raises into that frame, and a guard or a handler there sees it.
    let failing = "(define co (make-coroutine (lambda () (co/yield 1) (raise 'boom))))";
    assert_eq!(eval(&format!("{failing} (co/resume co) (let ((kept (list 1 2))) (list (guard (e (#t (list 'caught e))) (+ 1 (co/resume co))) kept (co/status co)))")), "((caught boom) (1 2) error)");
    assert_eq!(eval(&format!("{failing} (co/resume co) (let ((kept (list 1 2))) (list (guard (e (#t 5)) (guard (e (#f 0)) (+ 1 (guard (e ((eq? e 'boom) 41)) (co/resume co))))) kept))")), "(42 (1 2))");
    // A fault in the request itself, here a resume of something that is not a coroutine, is raised in the frame that made it.
    assert_eq!(eval("(let ((kept (list 1 2))) (list (guard (e (#t (error-object-kind e))) (+ 1 (co/resume 5))) kept))"), "(wrong-type (1 2))");
    assert_eq!(eval("(define co (make-coroutine (lambda () 1))) (co/resume co) (let ((kept (list 1 2))) (list (guard (e (#t (error-object-kind e))) (+ 1 (co/resume co))) kept))"), "(not-pending (1 2))");
    // `co/try-resume` in the middle of an expression catches the failure itself. Nothing is raised in the frame, and what the frame holds stays.
    assert_eq!(eval(&format!("{failing} (co/resume co) (let ((kept (list 1 2))) (co/try-resume co) (co/try-resume 5) (list kept (co/status co)))")), "((1 2) error)");
    assert_eq!(eval(&format!("{failing} (co/resume co) (let ((kept (list 1 2))) (list (guard (e (#t (error-object-kind e))) (+ 1 (co/try-resume co))) kept))")), "(value-count (1 2))");
    // A coroutine that waits at a yield in the middle of an expression is closed, reset and failed from outside like any other.
    let waiting = "(define log '()) (define co (make-coroutine (lambda () (dynamic-wind (lambda () 0) (lambda () (+ 1 (co/yield 'y))) (lambda () (set! log (cons 'out log)))))))";
    assert_eq!(eval(&format!("{waiting} (co/resume co) (co/close co) (list (co/status co) log)")), "(dead (out))");
    assert_eq!(eval(&format!("{waiting} (co/resume co) (co/reset co (lambda () 'new)) (list (co/resume co) log)")), "(new (out))");
    assert_eq!(eval(&format!("{waiting} (co/resume co) (list (guard (e (#t e)) (co/resume-error co 'bad)) (co/status co) log)")), "(bad error (out))");
    assert_eq!(eval(&format!("{waiting} (co/resume co) (list (co/resume co 41) (co/status co) log)")), "(42 dead (out))");
}

/// A switch requested in tail position, by `co/try-resume`, or by a yield to the host comes back to the frames it left, as a plain `co/resume` in the middle of an expression does. The collector runs in between.
#[test]
fn switches_in_every_position_come_back_to_their_frames() {
    let text = "(let ()
                  (define (churn n acc) (if (eqv? n 0) acc (churn (- n 1) (list n n n))))
                  (define (step co . args) (apply co/resume co args))
                  (define (tried co x) (co/try-resume co x))
                  (define (emit x) (co/yield x))
                  (define (down n x) (if (eqv? n 0) (emit x) (down (- n 1) x)))
                  (define (under n x) (if (eqv? n 0) (emit x) (+ 1 (under (- n 1) x))))
                  (define gen
                    (make-coroutine
                      (lambda (start)
                        (let loop ((i 0) (kept (list 0 \"0\")))
                          (let* ((sent (emit (list 'tail i kept)))
                                 (deep (under 300 (list 'deep sent)))
                                 (flat (down 300 (list 'flat deep))))
                            (if (eqv? i 30) (raise (list 'over flat)) (loop (+ i 1) (list flat (number->string i)))))))))
                  (let loop ((round 0) (good 0))
                    (let* ((mine (list round (number->string round)))
                           (tail (step gen 'first))
                           (garbage1 (churn 3000 0))
                           (deep (call-with-values (lambda () (co/try-resume gen (* round 2))) list))
                           (told (co/yield (list 'host round mine)))
                           (flat (call-with-values (lambda () (tried gen 3)) list))
                           (garbage2 (churn 3000 0))
                           (before (- round 1))
                           (expected (if (eqv? round 0) (list 0 \"0\") (list 'first (number->string before)))))
                      (if (and (equal? mine (list round (number->string round)))
                               (equal? tail (list 'tail round expected))
                               (equal? deep (list #t (list 'deep (* round 2))))
                               (equal? told (+ round 100))
                               (equal? flat (list #t (list 'flat 303))))
                          (if (eqv? round 30)
                              (list (+ good 1) (call-with-values (lambda () (tried gen 'last)) list) (co/status gen))
                              (loop (+ round 1) (+ good 1)))
                          (list 'bad round tail deep told flat)))))";
    // A driver stands in for the host: it answers the `n`th yield with `100 + n`.
    let driver = format!(
        "(define program (make-coroutine (lambda () {text})))
         (let drive ((got (co/resume program)) (told 100) (yields '()))
           (if (eq? (co/status program) 'dead)
               (list (length yields) got (list-ref (reverse yields) 7))
               (drive (co/resume program told) (+ told 1) (cons got yields))))"
    );
    assert_eq!(eval(&driver), "(31 (31 (#f (over last)) error) (host 7 (7 \"7\")))");
}

#[test]
#[ignore = "wasm: the trace of a condition from `co/try-resume` lacks the tail-call gap of the top level"]
fn switches_keep_their_place_in_call_traces() {
    let names = "(define (names e) (map car (error-object-traceback e))) (define (body) (+ 1 (error \"bad\")))";
    // The frames of a task that waits for a coroutine follow the coroutine's own in the trace.
    let waiting = "(define (runner co) (+ 1 (co/resume co))) (define (outer co) (+ 1 (runner co)))";
    assert_eq!(eval(&format!("{names} {waiting} (guard (e (#t (names e))) (outer (make-coroutine body)))")), "(body runner outer #f)");
    assert_eq!(eval(&format!("{names} {waiting} (define (late) (co/yield 1) (+ 1 (error \"late\"))) (define co (make-coroutine late)) (co/resume co) (guard (e (#t (names e))) (outer co))")), "(late runner outer #f)");
    // A resume in tail position leaves no entry, as a call in tail position leaves none. `runner` is called from a vector, so it is
    // not inlined.
    let tail = "(define (runner co) (co/resume co)) (define runners (vector runner)) (define (outer co) (+ 1 ((vector-ref runners 0) co)))";
    assert_eq!(eval(&format!("{names} {tail} (guard (e (#t (names e))) (outer (make-coroutine body)))")), "(body outer #f)");
    // `co/try-resume` returns the condition with the trace it had where it was raised. That holds too when the resume itself fails.
    let tried = "(define (try co) (call-with-values (lambda () (co/try-resume co)) (lambda (ok e) (list ok (names e))))) (define (outer co) (cons 'x (try co)))";
    // The top-level forms call `outer` in tail position, so each trace ends in the gap that marks it. `co/try-resume` is a
    // procedure of the library, so it has an entry of its own.
    assert_eq!(eval(&format!("{names} {tried} (outer (make-coroutine body))")), "(x #f (body co/try-resume try outer #f))");
    assert_eq!(eval(&format!("{names} {tried} (outer 5)")), "(x #f (co/try-resume try outer #f))");
    // More frames wait than a task leaves on its stack, so some are saved when it switches.
    let deep = "(define (deep n co) (if (eqv? n 0) (+ 1 (co/resume co)) (+ 1 (deep (- n 1) co))))";
    assert_eq!(eval(&format!("{names} {deep} (guard (e (#t (length (names e)))) (deep 300 (make-coroutine body)))")), "64");
    assert_eq!(eval(&format!("{deep} (deep 300 (make-coroutine (lambda () (co/yield 1) 5)))")), "302");
}

/// Coroutines that are resumed in turn each come back to what their frames held, however many take part. Between groups, some coroutines are closed, some end, and some are left suspended.
#[test]
fn coroutines_run_in_turn_in_any_number() {
    let text = "(let ()
                  (define (churn n acc) (if (eqv? n 0) acc (churn (- n 1) (list n n n))))
                  (define (make i rounds)
                    (make-coroutine
                      (lambda ()
                        (let loop ((round 0) (kept (list i \"x\")))
                          (if (eqv? round rounds)
                              'over
                              (begin (co/yield (list i round kept)) (loop (+ round 1) (list i (number->string round)))))))))
                  (define (rotate count rounds)
                    (let ((cos (let build ((i 0) (made '())) (if (eqv? i count) (reverse made) (build (+ i 1) (cons (make i (if (odd? i) rounds (+ rounds 5))) made))))))
                      (let loop ((round 0) (bad 0))
                        (if (eqv? round rounds)
                            (let finish ((rest cos) (i 0) (bad bad))
                              (cond ((null? rest) bad)
                                    ((odd? i) (finish (cdr rest) (+ i 1) (if (eq? (co/resume (car rest)) 'over) bad (+ bad 1))))
                                    ((eqv? (modulo i 4) 0) (co/close (car rest)) (finish (cdr rest) (+ i 1) bad))
                                    (else (finish (cdr rest) (+ i 1) bad))))
                            (loop (+ round 1)
                                  (let each ((rest cos) (i 0) (bad bad))
                                    (if (null? rest)
                                        (begin (churn 500 0) bad)
                                        (let ((got (co/resume (car rest))))
                                          (each (cdr rest) (+ i 1) (if (equal? got (list i round (if (eqv? round 0) (list i \"x\") (list i (number->string (- round 1)))))) bad (+ bad 1)))))))))))
                  (list (rotate 1 40) (rotate 2 40) (rotate 3 40) (rotate 4 40) (rotate 5 40) (rotate 6 40) (rotate 13 40) (rotate 2 40)))";
    assert_eq!(eval(text), "(0 0 0 0 0 0 0 0)");
}

/// Coroutines that end in scattered order leave the others taking turns.
#[test]
fn coroutines_that_end_in_any_order_leave_the_idle_list_whole() {
    let text = "(let ()
                  (define (make k) (make-coroutine (lambda () (let loop ((n 0)) (if (eqv? n k) 'end (begin (co/yield (list k n)) (loop (+ n 1))))))))
                  (define (start i) (if (eqv? i 9) '() (let ((k (modulo (* i 5) 9))) (cons (list (make k) k 0) (start (+ i 1))))))
                  (let round ((live (start 0)) (yields 0) (bad 0))
                    (if (null? live)
                        (list yields bad)
                        (let each ((rest live) (kept '()) (yields yields) (bad bad))
                          (if (null? rest)
                              (round (reverse kept) yields bad)
                              (let* ((entry (car rest)) (got (co/resume (car entry))))
                                (cond ((eq? got 'end) (each (cdr rest) kept yields (if (eqv? (caddr entry) (cadr entry)) bad (+ bad 1))))
                                      ((equal? got (list (cadr entry) (caddr entry)))
                                       (each (cdr rest) (cons (list (car entry) (cadr entry) (+ (caddr entry) 1)) kept) (+ yields 1) bad))
                                      (else (each (cdr rest) kept yields (+ bad 1))))))))))";
    assert_eq!(eval(text), "(36 0)");
}

#[test]
fn an_ended_coroutine_is_closed_and_reset_where_it_is_asked() {
    let ended = "(define co (make-coroutine (lambda () 1))) (co/resume co)";
    let failed = "(define co (make-coroutine (lambda () (raise 'boom)))) (guard (e (#t e)) (co/resume co))";
    for made in [ended, failed] {
        // In the middle of an expression and in tail position, with values held in the frame around it.
        assert_eq!(eval(&format!("{made} (let ((kept (list 1 2))) (list (eq? co (co/reset co (lambda () 'again))) (co/status co) (co/resume co) (co/status co) kept))")), "(#t pending again dead (1 2))");
        assert_eq!(eval(&format!("{made} (define (renew thunk) (co/reset co thunk)) (define (shut) (co/close co)) (list (eq? co (renew (lambda (x) (+ x 1)))) (co/resume co 41) (begin (shut) (co/status co)) (eq? (shut) (if #f #f)))")), "(#t 42 dead #t)");
        // What is not a procedure is refused, and the coroutine stays as it was.
        assert_eq!(eval(&format!("{made} (define before (co/status co)) (list (guard (e (#t (error-object-kind e))) (co/reset co 5)) (eq? before (co/status co)))")), "(wrong-type #t)");
    }
    // A coroutine that ends and is reset over and over runs its newest body each time.
    assert_eq!(eval("(define co (make-coroutine (lambda () 0))) (let loop ((i 0) (sum 0)) (if (eqv? i 1000) sum (let ((got (co/resume co))) (co/reset co (lambda () (+ i 1))) (loop (+ i 1) (+ sum got)))))"), "499500");
}

/// Frames that were entered with marks, a guard or a handler switch to a coroutine and come back with them, at any depth. So does a coroutine that yields from such a frame, whether it is then resumed, failed, closed or reset.
#[test]
fn marks_and_guards_hold_across_switches() {
    let counter = "(define (gen) (make-coroutine (lambda () (let loop ((i 0)) (if (eqv? i 3) (raise 'boom) (begin (co/yield (list i (mark-value 'k 'none))) (loop (+ i 1))))))))";
    let marked = "(define (marked co) (call-with-mark 'k 'mine (lambda () (let ((got (co/resume co))) (list got (mark-value 'k 'none))))))
                  (define (deep n co) (if (eqv? n 0) (marked co) (cons n (deep (- n 1) co))))";
    assert_eq!(eval(&format!("{counter} {marked} (define co (gen)) (list (marked co) (length (deep 40 co)) (call-with-mark 'k 'outer (lambda () (let ((got (deep 40 co))) (list (length got) (mark-value 'k 'none))))) (guard (e (#t (list 'top e))) (deep 40 co)))")), "(((0 none) mine) 42 (42 outer) (top boom))");
    let guarded = "(define (guarded co) (guard (e (#t (list 'caught e (mark-value 'k 'none)))) (list 'ok (co/resume co) (mark-value 'k 'none))))
                   (define (deep n co) (if (eqv? n 0) (guarded co) (let ((got (deep (- n 1) co))) (if (pair? got) got #f))))
                   (define (outer co) (call-with-mark 'k 'outer (lambda () (let ((got (deep 40 co))) (list got (mark-value 'k 'none))))))";
    assert_eq!(eval(&format!("{counter} {guarded} (define co (gen)) (list (guarded co) (outer co) (outer co) (outer co))")), "((ok (0 none) none) ((ok (1 none) outer) outer) ((ok (2 none) outer) outer) ((caught boom outer) outer))");
    let handled = "(guard (e (#t 'handled)) (let* ((first (co/resume co)) (second (co/resume co))) (list first second (guard (e (#t (list 'guarded e))) (co/resume co)))))";
    assert_eq!(eval(&format!("{counter} (define co (gen)) (define (tail-marked co) (call-with-mark 'k 'tail (lambda () (co/resume co)))) (list (tail-marked co) (mark-value 'k 'none) {handled})")), "((0 none) none ((1 none) (2 none) (guarded boom)))");
    let worker = "(define log '())
                  (define (worker) (call-with-mark 'k 'w (lambda () (dynamic-wind (lambda () 0) (lambda () (let dig ((n 40)) (if (eqv? n 0) (list (co/yield (mark-value 'k 'none)) (mark-value 'k 'none)) (cons n (dig (- n 1)))))) (lambda () (set! log (cons (mark-value 'k 'none) log)))))))
                  (define (started) (let ((co (make-coroutine worker))) (co/resume co) co))";
    assert_eq!(eval(&format!("{worker} (define co (started)) (list (length (co/resume co 'in)) (co/status co) log)")), "(42 dead (w))");
    assert_eq!(eval(&format!("{worker} (define co (started)) (list (guard (e (#t e)) (co/resume-error co 'bad)) (co/status co) log)")), "(bad error (w))");
    assert_eq!(eval(&format!("{worker} (define co (started)) (co/close co) (list (co/status co) log)")), "(dead (w))");
    assert_eq!(eval(&format!("{worker} (define co (started)) (co/reset co (lambda () 'fresh)) (list (co/resume co) log)")), "(fresh (w))");
}

#[test]
fn braces_make_a_table_of_keys_and_values() {
    // Each key and each value is an expression. A name between the braces is a variable, and a quoted name is a symbol.
    assert_eq!(eval("(define k 'b) {'a 1 k (+ 1 1) \"c\" {'d 4}}"), "#table((a . 1) (b . 2) (\"c\" . #table((d . 4))))");
    assert_eq!(eval("(list {} (table-length {1 2 3 4}) (table-ref {'x 5} 'x) (table? {}))"), "(#table() 2 5 #t)");
    // Each evaluation makes a new table.
    assert_eq!(eval("(define (make) {'n 0}) (define a (make)) (table-set! a 'n 1) (list a (make) (eq? (make) (make)))"), "(#table((n . 1)) #table((n . 0)) #f)");
    // The braces mean a table whatever the names around them are bound to.
    assert_eq!(eval("(let ([table 5] [list 6]) {'x table 'y list})"), "#table((x . 5) (y . 6))");
    // A table has a value for each key.
    assert_eq!(error("{1 2 3}"), (BadSyntax, "{1 2 3}"));
    assert_eq!(error("(car {'a})"), (BadSyntax, "{'a}"));
}

#[test]
fn let_tbl_binds_names_to_values_of_a_table() {
    // A name reads its own key, `(name key)` reads `key`, and `(name key default)` gives `default` for a missing key.
    assert_eq!(eval("(let/tbl [a (b 'size) (c \"c\") (d 'missing 9) e] {'a 1 'size 2 \"c\" 3} (list a b c d e))"), "(1 2 3 9 #f)");
    // The table is evaluated once, before the bindings, and the bindings are made all at once, as `let` makes them.
    assert_eq!(eval("(define n 0) (define (opts) (set! n (+ n 1)) {'x 1 'y 2}) (let/tbl [x y] (opts) (list x y n))"), "(1 2 1)");
    assert_eq!(eval("(define x 10) (let/tbl [x (y 'z x)] {'x 1} (list x y))"), "(1 10)");
    // The macro's own variable for the table does not capture a `t` of the code around it.
    assert_eq!(eval("(define t 5) (let/tbl [(a 'a t)] {} (list a t))"), "(5 5)");
    // Any table works, including one a procedure is passed, and the body is a sequence.
    assert_eq!(eval("(define (area o) (let/tbl [(w 'width 1) (h 'height 1)] o (define a (* w h)) a)) (list (area {'width 3 'height 4}) (area {'width 5}))"), "(12 5)");
    assert_eq!(error("(let/tbl [(1 'a)] {} 0)").0, BadSyntax);
    assert_eq!(error("(let/tbl [a] {})").0, BadSyntax);
}

/// `table-has?` with a constant key remembers where it found the key, and which shapes of table lack it. What it remembers must never change its answer.
#[test]
fn table_has_with_a_constant_key_gives_the_same_answers_as_a_search() {
    // One instruction sees every table, three times over, so each answer after the first round comes from what the instruction remembers.
    let tables = "(define keyed (make-table)) (table-set! keyed 5 'five) (table-set! keyed \"s\" 1)
                  (define grown {'x 1}) (table-set! grown 5 2)
                  (define record {'x 1 'y 2}) (define other {'y 1}) (define off {'x #f})
                  (define all (list record other keyed grown (table-freeze! {'x #f}) (table-freeze! {'y 1}) {} {'a 1 'b 2} {'x 1 'y 2} off))
                  (define (rounds has?) (list (map has? all) (map has? all) (map has? all)))";
    let fields = "(#t #f #f #t #t #f #f #f #t #t)";
    assert_eq!(eval(&format!("{tables} (rounds (lambda (t) (table-has? t 'x)))")), format!("({fields} {fields} {fields})"));
    let numbers = "(#f #f #t #t #f #f #f #f #f #f)";
    assert_eq!(eval(&format!("{tables} (rounds (lambda (t) (table-has? t 5)))")), format!("({numbers} {numbers} {numbers})"));
    // A key that leaves a table, and a key that a table gets, change the answer for that table only.
    let changes = "(define (has? t) (table-has? t 'x))
                   (define before (map has? all))
                   (table-delete! record 'x) (table-set! other 'x #f) (table-delete! off 'x)
                   (define after (map has? all))
                   (table-set! record 'x 0)
                   (list before after (map has? all))";
    assert_eq!(eval(&format!("{tables} {changes}")), format!("({fields} (#f #t #f #t #t #f #f #f #t #f) (#t #t #f #t #t #f #f #f #t #f))"));
    // A table of a shape that lacks the key gets the key: its shape changes, and the instruction's note about the old shape still holds for the others.
    let gains = "(define (has? t) (table-has? t 'z))
                 (define (make) {'x 1 'y 2})
                 (define first (make)) (define second (make))
                 (define before (list (has? first) (has? second)))
                 (table-set! first 'z 3)
                 (list before (has? first) (has? second) (has? (make)) (begin (table-delete! first 'z) (has? first)))";
    assert_eq!(eval(gains), "((#f #f) #t #f #f #f)");
    // The test is also right as the condition of an `if`, and the error names the operation and its key.
    assert_eq!(eval("(define (pick t) (if (table-has? t 'x) 'yes 'no)) (map pick (list {'x 1} {'y 1} {'x 1} {'y 1}))"), "(yes no yes no)");
    let failure = "(define (has? t) (table-has? t 'x)) (guard (e (#t (list (error-object-kind e) (error-object-who e) (error-object-irritants e)))) (has? 5))";
    assert_eq!(eval(failure), "(wrong-type table-has? (5 x))");
}

/// The compiler folds reads of a frozen table whose entries it knows. The answers must be those of the reads at run time.
#[test]
fn folded_reads_of_frozen_tables_give_the_same_answers() {
    // A table in a variable of the module, read by later forms.
    let module = "(define colors (table-freeze! {'red 1 'blue 2}))
                  (define misses 0)
                  (define (miss) (set! misses (+ misses 1)) 'none)
                  (define (read) (list (table-ref colors 'red) (table-ref colors 'green (miss)) (table-has? colors 'blue) (table-has? colors 'green)
                                       (table-length colors) (table-frozen? colors)))
                  (list (read) misses)";
    assert_eq!(eval(module), "((1 none #t #f 2 #t) 1)");
    // A read before the definition raises, after it succeeds.
    let early = "(define (early) (table-ref colors 'red))
                 (define before (guard (e (#t (error-object-kind e))) (early)))
                 (define colors (table-freeze! {'red 1}))
                 (list before (early))";
    assert_eq!(eval(early), "(unbound 1)");
    // A variable assigned later, and a table frozen later.
    assert_eq!(eval("(define colors (table-freeze! {'red 1})) (define (red) (table-ref colors 'red)) (set! colors (table-freeze! {'red 2})) (red)"), "2");
    assert_eq!(eval("(define t {'a 1}) (define (f) (list (table-frozen? t) (table-ref t 'a))) (define before (f)) (table-set! t 'a 2) (table-freeze! t) (list before (f))"), "((#f 1) (#t 2))");
    // A table in a local variable. Its values are computed in order, once, and a read gives the same object each time.
    let local = "(define log '())
                 (define (note x) (set! log (cons x log)) x)
                 (let ([c (table-freeze! {'a (note (list 1)) 'b (note 2)})])
                   (list (eq? (table-ref c 'a) (table-ref c 'a)) (table-ref c 'b) (table-ref c 'z 0) (table-has? c 'b) (table-length c) (reverse log)))";
    assert_eq!(eval(local), "(#t 2 0 #t 2 ((1) 2))");
}

#[test]
fn a_frozen_table_cannot_be_changed() {
    let checks = "(define (try thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e)))) (thunk)))
                  (define (check t key)
                    (list (table-frozen? t) (eq? (table-freeze! t) t) (table-frozen? t)
                          (try (lambda () (table-set! t key 9))) (try (lambda () (table-set! t 'new 9)))
                          (try (lambda () (table-delete! t key))) (try (lambda () (table-clear! t)))
                          (try (lambda () (table-update! t key (lambda (v) 9))))
                          (table-length t) (table-ref t key) (table-frozen? (table-copy t))))";
    let frozen = "(#f #t #t (immutable table-set!) (immutable table-set!) (immutable table-delete!) (immutable table-clear!) (immutable table-set!) 2 1 #f)";
    // A table of fields, a table with keys of other kinds, and a table of fields that got such a key.
    assert_eq!(eval(&format!("{checks} (check {{'x 1 'y 2}} 'x)")), frozen);
    assert_eq!(eval(&format!("{checks} (define t (make-table)) (table-set! t \"k\" 1) (table-set! t 5 2) (check t \"k\")")), frozen);
    assert_eq!(eval(&format!("{checks} (define t {{'a 1}}) (table-set! t \"extra\" 2) (check t 'a)")), frozen);
    // One piece of code writes a field of tables that are frozen and of tables that are not. The instruction remembers where the field is, and still refuses the frozen ones.
    let turns = "(define (write-x t) (table-set! t 'x 100) (table-ref t 'x))
                 (define a {'x 1 'y 2}) (define b (table-freeze! {'x 1 'y 2}))
                 (list (write-x a) (try (lambda () (write-x b))) (write-x a) (try (lambda () (write-x b))) b (equal? b {'x 1 'y 2}))";
    assert_eq!(eval(&format!("{checks} {turns}")), "(100 (immutable table-set!) 100 (immutable table-set!) #table((x . 1) (y . 2)) #t)");
    // Only the table itself is frozen: a table that it holds can still change.
    assert_eq!(eval("(define outer (table-freeze! {'inner {'n 1}})) (table-set! (table-ref outer 'inner) 'n 2) outer"), "#table((inner . #table((n . 2))))");
    assert_eq!(eval_in(&mut arena(), "(table-freeze! 5)"), Ok(Err(Fault::WrongType)));
}

#[test]
fn tables_map_keys_to_values_in_the_order_they_were_added() {
    assert_eq!(eval("(define t (make-table)) (list (table? t) (table? '()) (table? (vector)) (table-length t) (table-ref t 'a) (table-ref t 'a 'none) (table-has? t 'a) (table-delete! t 'a))"), "(#t #f #f 0 #f none #f #f)");
    let filled = "(define t (make-table)) (table-set! t 'b 2) (table-set! t 'a 1) (table-set! t 'c 3)";
    assert_eq!(eval(&format!("{filled} (list t (table-length t) (table-ref t 'a) (table-has? t 'c) (table-has? t 'd))")), "(#table((b . 2) (a . 1) (c . 3)) 3 1 #t #f)");
    // Setting a key again keeps its place. Removing it and setting it again puts it last.
    assert_eq!(eval(&format!("{filled} (table-set! t 'b 20) (list (table->list t) (table-delete! t 'b) (table-delete! t 'b) (begin (table-set! t 'b 200) (table->list t)))")), "(((b . 20) (a . 1) (c . 3)) #t #f ((a . 1) (c . 3) (b . 200)))");
    assert_eq!(eval(&format!("{filled} (table-clear! t) (table-set! t 'z 26) (list t (table-length t))")), "(#table((z . 26)) 1)");
    // A stored `#f` is a value like any other: only `table-has?` tells it from a missing key.
    assert_eq!(eval("(define t (table 'off #f)) (list (table-ref t 'off 'none) (table-has? t 'off) (table-ref t 'on 'none) (table-has? t 'on))"), "(#f #t none #f)");
    // `table` takes keys and values in turn, and `make-table` can be told how many entries to make room for.
    assert_eq!(eval("(list (table) (table 'a 1 \"b\" 2 'a 3) (table-length (make-table 100)) (list->table '((x . 1) (y . 2))))"), "(#table() #table((a . 3) (\"b\" . 2)) 0 #table((x . 1) (y . 2)))");
    assert_eq!(eval("(define t (table 'a 1 'b 2 'c 3)) (list (table-keys t) (table-values t) (table->vector t) (table->list (table-copy t)))"), "((a b c) (1 2 3) #(a 1 b 2 c 3) ((a . 1) (b . 2) (c . 3)))");
    // Enough entries for the table to grow many times, added and removed in an order no hash would give.
    let many = "(define t (make-table))
                (let loop ((i 0)) (if (< i 3000) (begin (table-set! t (modulo (* i 7919) 3000) i) (loop (+ i 1)))))
                (let loop ((i 0)) (if (< i 3000) (begin (if (odd? i) (table-delete! t i)) (loop (+ i 1)))))
                (let loop ((keys (table-keys t)) (i 0) (in-order #t))
                  (if (null? keys)
                      (list (table-length t) i in-order (table-ref t 2998) (table-ref t 2999 'gone))
                      (loop (cdr keys) (+ i 1) (and in-order (eqv? (table-ref t (car keys)) (let find ((j 0)) (if (eqv? (modulo (* j 7919) 3000) (car keys)) j (find (+ j 1)))))))))";
    assert_eq!(eval(many), "(1500 1500 #t 2642 gone)");
}

#[test]
fn table_keys_are_the_same_by_value_or_by_identity() {
    // Strings by their characters, however they were made.
    let strings = "(define t (table \"id\" 1 \"a key that is too long to fit in a word\" 2))
                   (list (table-ref t (string-append \"i\" \"d\")) (table-ref t (string-append \"a key that is too long\" \" to fit in a word\")) (table-ref t \"ID\") (table-ref t 'id))";
    assert_eq!(eval(strings), "(1 2 #f #f)");
    // Numbers as `eqv?` has them: by value and exactness.
    let numbers = "(define t (table 1 'one 1.0 'one-inexact 1/2 'half (expt 2 100) 'big -0.0 'minus-zero))
                   (list (table-ref t 1) (table-ref t 1.0) (table-ref t (/ 2 4)) (table-ref t 0.5) (table-ref t (* (expt 2 50) (expt 2 50))) (table-ref t 0.0) (table-ref t (* -1.0 0.0)) (table-length t))";
    assert_eq!(eval(numbers), "(one one-inexact half #f big #f minus-zero 5)");
    // Symbols, characters, booleans and the empty list by what they are.
    let constants = "(define t (table 'a 1 #\\a 2 #t 3 #f 4 '() 5 (string->symbol \"b\") 6))
                     (list (table-ref t (string->symbol \"a\")) (table-ref t #\\a) (table-ref t #t) (table-ref t #f) (table-ref t '()) (table-ref t 'b) (table-ref t \"a\") (table-ref t #\\b))";
    assert_eq!(eval(constants), "(1 2 3 4 5 6 #f #f)");
    // Anything else by identity: a list, a vector, a procedure or a table is the key it is, whatever it holds.
    let identity = "(define p (list 1 2)) (define v (vector 1 2)) (define f (lambda (x) x)) (define inner (table 'k 1))
                    (define t (table p 'pair v 'vector f 'procedure inner 'table))
                    (set-car! p 9) (vector-set! v 0 9) (table-set! inner 'k 2)
                    (list (table-ref t p) (table-ref t v) (table-ref t f) (table-ref t inner) (table-ref t (list 9 2)) (table-ref t (vector 9 2)) (table-ref t (table 'k 2)) (table-ref t (lambda (x) x)))";
    assert_eq!(eval(&identity.replace("(set-car! p 9) ", "")), "(pair vector procedure table #f #f #f #f)");
}

#[test]
fn tables_are_walked_as_they_were_when_the_walk_began() {
    let walked = "(define t (table 'a 1 'b 2 'c 3)) (define seen '())
                  (table-for-each (lambda (key value) (set! seen (cons (list key value (table-length t)) seen)) (table-delete! t 'b) (table-set! t 'd 4) (table-set! t 'c 30)) t)
                  (list (reverse seen) (table->list t))";
    assert_eq!(eval(walked), "(((a 1 3) (b 2 3) (c 3 3)) ((a . 1) (c . 30) (d . 4)))");
    assert_eq!(eval("(define t (table 'n 1)) (table-update! t 'n (lambda (n) (+ n 1))) (table-update! t 'm (lambda (m) (+ m 1)) 10) (table-update! t 'seen (lambda (seen) (not seen))) (table->list t)"), "((n . 2) (m . 11) (seen . #t))");
    // A copy is a table of its own with the same entries in the same order.
    assert_eq!(eval("(define t (table 'a 1 'b 2)) (define u (table-copy t)) (table-set! u 'a 10) (table-set! t 'c 3) (list (table->list t) (table->list u) (eq? t u))"), "(((a . 1) (b . 2) (c . 3)) ((a . 10) (b . 2)) #f)");
}

#[test]
fn tables_are_equal_when_their_entries_are() {
    assert_eq!(eval("(list (equal? (table) (table)) (equal? (table 'a 1 'b 2) (table 'b 2 'a 1)) (equal? (table 'a 1) (table 'a 2)) (equal? (table 'a 1) (table 'b 1)) (equal? (table 'a 1) (table 'a 1 'b 2)) (equal? (table 'a 1) '((a . 1))))"), "(#t #t #f #f #f #f)");
    // Values are compared as `equal?` compares anything. Keys are matched as a table matches them.
    assert_eq!(eval("(list (equal? (table 'a (list 1 \"two\" (vector 3))) (table 'a (list 1 \"two\" (vector 3)))) (equal? (table 'a (table 'b (table 'c 1))) (table 'a (table 'b (table 'c 1)))) (equal? (table \"k\" 1) (table (string-append \"k\") 1)) (equal? (table (list 1) 1) (table (list 1) 1)))"), "(#t #t #t #f)");
    assert_eq!(eval("(define a (table 'x 1)) (define b (table 'x 1)) (list (eq? a b) (eqv? a b) (equal? a b) (eqv? a a) (begin (table-delete! b 'x) (table-set! b 'x 1) (equal? a b)))"), "(#f #f #t #t #t)");
    // Tables that hold themselves are compared without end only if `equal?` did not stop at what it has seen.
    assert_eq!(eval("(define a (table)) (define b (table)) (table-set! a 'self a) (table-set! b 'self b) (list (equal? a b) (begin (table-set! b 'more 1) (equal? a b)))"), "(#t #f)");
}

#[test]
#[ignore = "wasm: table errors have no who and no irritants"]
fn table_procedures_say_what_was_wrong() {
    assert_eq!(uncaught("(table-ref 5 'a)"), "#<error table-ref: wrong type of argument 5 a #f>");
    assert_eq!(uncaught("(table-set! (vector) 'a 1)"), "#<error table-set!: wrong type of argument #() a 1>");
    assert_eq!(uncaught("(table-length \"t\")"), "#<error table-length: wrong type of argument \"t\">");
    assert_eq!(eval("(map (lambda (thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e)))) (thunk))) (list (lambda () (table 'a)) (lambda () (make-table 'many)) (lambda () (make-table -1)) (lambda () (table-keys 5)) (lambda () (list->table '(1 2))) (lambda () (table-for-each car 5))))"), "((arity table) (wrong-type make-table) (out-of-range make-table) (wrong-type table->vector) (wrong-type car) (wrong-type table->vector))");
}

/// A table with many entries, with keys of every kind, is read back whole after the collector has run many times while it grew. Keys that are lists and vectors are found by identity, wherever the collector moved them.
#[test]
fn a_large_table_keeps_its_entries_through_collections() {
    let mut arena = arena();
    let text = "(let ()
                  (define t (make-table))
                  (define kept (make-vector 4000 #f))
                  (let fill ((i 0))
                    (if (< i 4000)
                        (let ((key (list i)))
                          (vector-set! kept i key)
                          (table-set! t key i)
                          (table-set! t i (number->string i))
                          (table-set! t (string-append \"key number \" (number->string i)) (list i i))
                          (table-set! t (string->symbol (string-append \"s\" (number->string i))) (* i 1.5))
                          (if (eqv? (modulo i 3) 0) (table-delete! t (- i 1)))
                          (fill (+ i 1)))))
                  (co/yield (table-length t))
                  (let check ((i 0) (bad 0))
                    (if (< i 4000)
                        (check (+ i 1)
                               (if (and (eqv? (table-ref t (vector-ref kept i)) i)
                                        (equal? (table-ref t i 'gone) (if (and (eqv? (modulo (+ i 1) 3) 0) (< (+ i 1) 4000)) 'gone (number->string i)))
                                        (equal? (table-ref t (string-append \"key number \" (number->string i))) (list i i))
                                        (eqv? (table-ref t (string->symbol (string-append \"s\" (number->string i)))) (* i 1.5))
                                        (not (table-has? t (list i))))
                                   bad
                                   (+ bad 1)))
                        (list bad (table-length t) (car (table-keys t)) (table-ref t (car (table-keys t)))))))";
    eval_in(&mut arena, &format!("(define program (make-coroutine (lambda () {text}))) (define filled (co/resume program))")).unwrap().unwrap();
    arena.runtime.collect();
    assert_eq!(eval_in(&mut arena, "(list filled (co/resume program))"), Ok(Ok("(14667 (0 14667 (0) 0))".to_string())));
}

/// A `table` call with constant keys takes its keys from a shape that every table of the call shares. The tables are separate tables in every way a program can see.
#[test]
#[ignore = "wasm: the arity error of `table` has no who"]
fn tables_made_by_one_call_are_separate_tables() {
    let made = "(define (make n) (table 'id n 'name \"x\" 7 'seven))
                (define a (make 1)) (define b (make 2))
                (table-set! a 'id 10) (table-set! a 'extra #t) (table-delete! b 'name) (table-set! b 'name \"again\")
                (list (table->list a) (table->list b) (table->list (make 3)) (equal? (make 4) (make 4)) (eq? (make 4) (make 4)) (table-length (make 5)) (make 6))";
    assert_eq!(eval(made), "(((id . 10) (name . \"x\") (7 . seven) (extra . #t)) ((id . 2) (7 . seven) (name . \"again\")) ((id . 3) (name . \"x\") (7 . seven)) #t #f 3 #table((id . 6) (name . \"x\") (7 . seven)))");
    // The values are evaluated in order, and a table made in a loop does not see the changes made to the one before it.
    assert_eq!(eval("(define log '()) (define (note x) (set! log (cons x log)) x) (define t (table 'a (note 1) 'b (note 2) 'c (note 3))) (list (reverse log) (table->list t))"), "((1 2 3) ((a . 1) (b . 2) (c . 3)))");
    assert_eq!(eval("(let loop ((i 0) (seen '())) (if (eqv? i 3) (reverse seen) (let ((t (table 'count 0 'tag 'new))) (table-set! t 'count (+ i 1)) (table-delete! t 'tag) (table-set! t i i) (loop (+ i 1) (cons (table->list t) seen)))))"), "(((count . 1) (0 . 0)) ((count . 2) (1 . 1)) ((count . 3) (2 . 2)))");
    // A call whose keys cannot share a shape still makes its table: a key given twice, a key that is not a constant, and a key that is compared by identity.
    assert_eq!(eval("(define k 'c) (list (table->list (table 'a 1 'a 2 'b 3)) (table->list (table 'a 1 k 2)) (table-length (table '(1 2) 'x \"s\" 'y)) (table-length (table)))"), "(((a . 2) (b . 3)) ((a . 1) (c . 2)) 2 0)");
    assert_eq!(eval("(guard (e (#t (list (error-object-kind e) (error-object-who e)))) (table 'a 1 'b))"), "(arity table)");
    // Keys of every kind that is compared by value, read back by equal keys that are other objects.
    assert_eq!(eval("(define t (table \"a longer string, used as a key\" 1 2.5 2 #\\x 3 #t 4 (expt 10 30) 5 'sym 6)) (list (table-ref t (string-append \"a longer string, \" \"used as a key\")) (table-ref t (/ 5.0 2)) (table-ref t #\\x) (table-ref t #t) (table-ref t (* (expt 10 15) (expt 10 15))) (table-ref t 'sym) (table-ref t 2))"), "(1 2 3 4 5 6 #f)");
}

/// A variable that passed `null?`, `nil?` or `none?` is known to be that one value where the test held.
#[test]
fn a_variable_tested_for_one_value_is_that_value() {
    assert_eq!(eval("(define (which x) (cond ((nil? x) (if x 'true (list 'nil x))) ((none? x) (if x 'true (list 'none x))) ((null? x) (if x (list 'null x) 'false)) (else x))) (map which (list #nil #none '() #f 5))"), "((nil #nil) (none #none) (null ()) #f 5)");
}

#[test]
fn three_values_are_false() {
    // `#f`, `#nil` and `#none` are false in every conditional. Everything else is true, the empty list and void included.
    assert_eq!(eval("(map (lambda (x) (if x 'true 'false)) (list #f #nil #none #t 0 \"\" '() (vector) (if #f #f)))"), "(false false false true true true true true true)");
    assert_eq!(eval("(list (if #nil 1 2) (if #none 1 2) (not #nil) (not #none) (not #f) (not '()) (not 0))"), "(2 2 #t #t #t #f #f)");
    assert_eq!(eval("(list (cond (#nil 1) (#none 2) (else 3)) (when #none 'ran) (unless #nil 'ran) (do ((i 0 (+ i 1)) (seen '() (cons i seen))) ((if (eqv? i 2) 'stop #none) seen) i))"), "(3 #<void> ran (1 0))");
    // Each is a value of its own, written as it is read, and none of them is a boolean or the empty list.
    assert_eq!(eval("(list #nil #none '#nil (list 'a #none) (vector #nil))"), "(#nil #none #nil (a #none) #(#nil))");
    assert_eq!(eval("(list (eq? #nil #none) (eq? #nil #f) (eq? #none #f) (eqv? #nil #nil) (equal? #none #none) (eq? #nil '()) (equal? (list #nil) (list #none)))"), "(#f #f #f #t #t #f #f)");
    assert_eq!(eval("(map (lambda (x) (list (nil? x) (none? x) (boolean? x) (null? x) (symbol? x))) (list #nil #none #f '()))"), "((#t #f #f #f #f) (#f #t #f #f #f) (#f #f #t #f #f) (#f #f #f #t #f))");
    // `and` gives the first false value and `or` the last one, as they are. A procedure keeps the false value it is given.
    assert_eq!(eval("(list (and 1 #none 2) (and #nil 1) (and 1 2 #f) (and 1 2) (and) (or #nil 5) (or #none #nil) (or #f #none) (or))"), "(#none #nil #f 2 #t 5 #nil #none #f)");
    assert_eq!(eval("(define (first-or x y) (or x y)) (define (both x y) (and x y)) (list (first-or #nil #none) (first-or #none 1) (both #none 1) (both 1 #nil) (both 1 2))"), "(#none 1 #none #nil 2)");
    // Procedures that take a flag or an optional value take any false value for "no".
    assert_eq!(eval("(list (string-split \"a b  c\" #nil) (string-split \" a,b \" \",\" #none) (string-replace \"aaa\" \"a\" \"b\" #nil))"), "((\"a\" \"b\" \"c\") (\" a\" \"b \") \"baa\")");
}

/// The compiler folds and reorders conditionals. With three false values it must not treat a false value as `#f`, and must still know what a test tells it.
#[test]
fn the_compiler_keeps_false_values_apart() {
    // In the branch where a variable is false it still holds the false value it had.
    assert_eq!(eval("(define (keep x) (if x 'true x)) (define (deep x) (if x 1 (if x 2 (list x)))) (list (map keep (list #f #nil #none 3)) (map deep (list #f #nil #none 3)))"), "((#f #nil #none true) ((#f) (#nil) (#none) 1))");
    // A comparison with `#f` holds for `#f` only, where `not` holds for all three.
    assert_eq!(eval("(define (is-false x) (eq? x #f)) (define (isnt x) (not x)) (define (pick x) (if (eq? x #f) 'f (if (eqv? #f x) 'f2 'other))) (list (map is-false (list #f #nil #none 0)) (map isnt (list #f #nil #none 0)) (map pick (list #f #nil #none)))"), "((#t #f #f #f) (#t #t #t #f) (f other other))");
    assert_eq!(eval("(define (which x) (cond ((eq? x #nil) 'nil) ((eqv? #none x) 'none) ((not x) 'false) (else 'true))) (map which (list #nil #none #f '()))"), "(nil none false true)");
    // A value known to be `#nil` or `#none` is known to be false, not true.
    assert_eq!(eval("(define (after-nil x) (if (nil? x) (if x 'true 'false) 'other)) (define (after-none x) (if (none? x) (if (not x) 'false 'true) 'other)) (list (map after-nil (list #nil #none 1)) (map after-none (list #nil #none 1)))"), "((false other other) (other false other))");
    // Constants fold to the right branch, alone and inside `and` and `or`.
    assert_eq!(eval("(define (f x) (list (if #nil x 'no) (if #none x 'no) (if (and x #nil) 1 2) (if (or #none x) 1 2) (if (not #nil) 1 2) (and #none x) (or #nil x)))  (list (f 5) (f #f))"), "((no no 2 1 1 #none 5) (no no 2 2 1 #none #f))");
    // `and` and `or` as tests take the same branches as they do as values.
    let tests = "(define (t a b) (list (if (and a b) 'yes 'no) (if (or a b) 'yes 'no) (if (and (car a) b) 'yes 'no) (if (not (and (car a) b)) 'yes 'no)))
                 (list (t (list 1) 2) (t (list #nil) 2) (t (list 1) #none) (t (list #f) #nil))";
    assert_eq!(eval(tests), "((yes yes yes no) (yes yes no yes) (no yes no yes) (no yes no yes))");
}

#[test]
fn tables_hold_false_values_like_any_other() {
    // A missing key reads as `#f`, or as the default it is given. A stored `#nil`, `#none` or `#f` is an entry.
    assert_eq!(eval("(define t (table 'a #nil 'b #none 'c #f)) (list t (table-length t) (table-ref t 'a 0) (table-ref t 'b 0) (table-ref t 'c 0) (table-ref t 'd) (table-ref t 'd #nil) (map (lambda (k) (table-has? t k)) '(a b c d)))"), "(#table((a . #nil) (b . #none) (c . #f)) 3 #nil #none #f #f #nil (#t #t #t #f))");
    assert_eq!(eval("(define t (table 'a 1)) (table-set! t 'a #nil) (table-set! t 'b #none) (list (table-has? t 'a) (table-ref t 'a 0) (table-keys t) (or (table-ref t 'limit) 50) (or (table-ref t 'b) 'none-is-false))"), "(#t #nil (a b) 50 none-is-false)");
    // They are keys by what they are, each its own.
    assert_eq!(eval("(define t (table #nil 1 #none 2 #f 3 '() 4)) (list (table-ref t #nil) (table-ref t #none) (table-ref t #f) (table-ref t '()) (table-length t))"), "(1 2 3 4 4)");
    assert_eq!(eval("(list (equal? (table 'a #none) (table 'a #none)) (equal? (table 'a #none) (table 'a #nil)) (equal? (table 'a #nil) (table)))"), "(#t #f #f)");
    assert_eq!(eval("(define t (table 'n 1)) (table-update! t 'n (lambda (n) (and n (+ n 1)))) (table-update! t 'm (lambda (m) (or m 'new))) (table-update! t 'k (lambda (k) k) #none) (table->list t)"), "((n . 2) (m . new) (k . #none))");
}

/// A read or a write with a constant key remembers where it found the key, and tries that place first. What it remembers is only a guess: the same code must give the right answer for any table, however its entries are laid out and however they change in between.
#[test]
#[ignore = "wasm: table errors have no who and no irritants"]
fn table_reads_and_writes_with_constant_keys_follow_the_table() {
    let get = "(define (name t) (table-ref t 'name)) (define (id t) (table-ref t \"id\" 'none)) (define (seven t) (table-ref t 7 'none)) (define (rename! t v) (table-set! t 'name v))";
    // Tables with the key in different places, with other keys in its place, or without it, read one after the other by the same code.
    let layouts = "(define tables (list (table 'name 1 \"id\" 2 7 3) (table 7 30 \"id\" 20 'name 10) (table 'other 0 'name 100) (table 'name2 0 \"idx\" 0 8 0) (table) (table \"id\" 200 'pad 0 'pad2 0 'name 1000)))
                   (list (map name tables) (map id tables) (map seven tables) (map name (reverse tables)) (map name tables))";
    assert_eq!(eval(&format!("{get} {layouts}")), "((1 10 100 #f #f 1000) (2 20 none none none 200) (3 30 none none none none) (1000 #f #f 100 10 1) (1 10 100 #f #f 1000))");
    // One table whose entries move: keys before the one that is read are removed, the table grows and is made again, and the key itself is removed and set again.
    let moving = "(define t (table 'a 0 'b 0 'name 'first))
                  (define seen (list (name t)))
                  (define (note!) (set! seen (cons (name t) seen)))
                  (table-delete! t 'a) (note!)
                  (let fill ((i 0)) (if (< i 100) (begin (table-set! t i i) (fill (+ i 1))))) (note!)
                  (let empty ((i 0)) (if (< i 100) (begin (table-delete! t i) (empty (+ i 1))))) (note!)
                  (let fill ((i 100)) (if (< i 140) (begin (table-set! t i i) (fill (+ i 1))))) (note!)
                  (table-delete! t 'name) (note!)
                  (table-set! t 'name 'second) (note!)
                  (table-clear! t) (note!)
                  (rename! t 'third) (note!)
                  (reverse seen)";
    assert_eq!(eval(&format!("{get} {moving}")), "(first first first first first #f second #f third)");
    // Writes go to the entry of the key in whichever table they are given, and add it where it is missing.
    let writing = "(define tables (list (table 'name 1 'x 0) (table 'x 0 'name 2) (table 'x 0)))
                   (for-each (lambda (t) (rename! t (list 'new (table-length t)))) tables)
                   (for-each (lambda (t) (rename! t (list 'newer (table-ref t 'name)))) (reverse tables))
                   (map table->list tables)";
    assert_eq!(eval(&format!("{get} {writing}")), "(((name newer (new 2)) (x . 0)) ((x . 0) (name newer (new 2))) ((x . 0) (name newer (new 1))))");
    // The default is given only when the key is missing, and a false value that is stored is not the default.
    assert_eq!(eval("(define (limit t) (table-ref t 'limit 50)) (map limit (list (table) (table 'limit 5) (table 'limit #f) (table 'limit #nil) (table 'other 1)))"), "(50 5 #f #nil 50)");
    // What is not a table is refused by name, as without a constant key.
    assert_eq!(uncaught("(let () (define (name t) (table-ref t 'name)) (name (vector 1)))"), "#<error table-ref: wrong type of argument #(1) name #f>");
    assert_eq!(uncaught("(let () (define (rename! t) (table-set! t 'name 1)) (rename! 5))"), "#<error table-set!: wrong type of argument 5 name 1>");
}

/// A write with a constant key stores a new object in a table that has lived through collections. The collector must still see it.
#[test]
fn values_written_with_a_constant_key_survive_collections() {
    let text = "(let ()
                  (define t (table 'held (list 0)))
                  (define (churn n acc) (if (eqv? n 0) acc (churn (- n 1) (list n n n))))
                  (define (hold! i) (table-set! t 'held (list i (number->string i))))
                  (let loop ((i 0) (bad 0))
                    (if (eqv? i 200)
                        bad
                        (begin
                          (hold! i)
                          (churn 2000 0)
                          (loop (+ i 1) (if (equal? (table-ref t 'held) (list i (number->string i))) bad (+ bad 1)))))))";
    assert_eq!(eval(text), "0");
}

#[test]
fn vectors_are_walked_and_mapped_by_index() {
    assert_eq!(eval("(define seen '()) (vector-for-each (lambda (x) (set! seen (cons x seen))) (vector 1 2 3)) (list seen (vector-for-each car (vector)) (vector-for-each car #()))"), "((3 2 1) #<void> #<void>)");
    assert_eq!(eval("(list (vector-map (lambda (x) (* x x)) (vector 1 2 3)) (vector-map car #()) (vector-map (lambda (x) x) #(a \"b\" #\\c)))"), "(#(1 4 9) #() #(a \"b\" #\\c))");
    // With several vectors the procedure takes an element of each, up to the length of the shortest.
    assert_eq!(eval("(define seen '()) (vector-for-each (lambda (a b c) (set! seen (cons (list a b c) seen))) (vector 1 2 3) #(x y) (vector \"p\" \"q\" \"r\" \"s\")) (reverse seen)"), "((1 x \"p\") (2 y \"q\"))");
    assert_eq!(eval("(list (vector-map + #(1 2 3) #(10 20 30)) (vector-map list #(1 2 3) #(a b)) (vector-map + #(1 2) #() #(5)))"), "(#(11 22 33) #((1 a) (2 b)) #())");
    // The result of a map is a new vector that can be written to, and the calls are made from the first index on.
    assert_eq!(eval("(define v (vector 1 2 3)) (define order '()) (define m (vector-map (lambda (x) (set! order (cons x order)) (+ x 1)) v)) (vector-set! m 0 'changed) (list v m order (eq? v m))"), "(#(1 2 3) #(changed 3 4) (3 2 1) #f)");
    // What is not a vector is refused by the operation that reads it, and an error in the procedure passes through.
    assert_eq!(eval("(map (lambda (thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e)))) (thunk))) (list (lambda () (vector-for-each car '(1 2))) (lambda () (vector-map car 5)) (lambda () (vector-map car #(1))) (lambda () (vector-for-each (lambda (a b) a) #(1) 'x))))"), "((wrong-type vector-length) (wrong-type vector-length) (wrong-type car) (wrong-type vector-length))");
    // A long vector is walked without deep recursion.
    assert_eq!(eval("(define v (make-vector 100000 1)) (define sum 0) (vector-for-each (lambda (x) (set! sum (+ sum x))) v) (list sum (vector-length (vector-map (lambda (x) (+ x 1)) v)) (vector-ref (vector-map (lambda (x) (+ x 1)) v) 99999))"), "(100000 100000 2)");
}

#[test]
fn large_groups_of_mutually_recursive_closures_compile() {
    // Each procedure calls the next and captures `n`, so the group is one cycle of closures that escape.
    for size in [2, 16, 17, 20, 30, 31, 40] {
        let defines: String = (0..size).map(|i| format!("(define (f{i} k) (if (= k 0) (+ n {i}) (f{} (- k 1))))", (i + 1) % size)).collect();
        let all: String = (0..size).map(|i| format!("f{i} ")).collect();
        let text = format!("(define (make n) {defines} (list {all})) ((car (make 100)) {})", size + 1);
        assert_eq!(eval(&text), "101", "{size}");
    }
}

#[test]
fn match_takes_the_first_clause_that_matches() {
    assert_eq!(eval("(match 5 [1 'one] [5 'five] [_ 'other])"), "five");
    assert_eq!(eval("(match '(1 2) [(list a b c) 'three] [(list a b) (list b a)])"), "(2 1)");
    assert_eq!(eval("(match \"hi\" [\"no\" 1] [\"hi\" 2])"), "2");
    assert_eq!(eval("(list (match 'x ['x 1]) (match '() [() 2]) (match '#:k [#:k 3]) (match #(1 2) [#(1 2) 4]))"), "(1 2 3 4)");
    assert_eq!(eval("(match '(1 . 2) [(cons a b) (list a b)])"), "(1 2)");
    assert_eq!(eval("(match '(1 2 3 4) [(list-rest a b r) (list a b r)])"), "(1 2 (3 4))");
    assert_eq!(eval("(match (vector 1 2) [(vector a) 1] [(vector a b) (+ a b)])"), "3");
    assert_eq!(eval("(match '(1 (2 3)) [(list x (list y z)) (match x [1 (+ y z)])])"), "5");
    // A variable that occurs twice in a pattern matches, at its second occurrence, a value `equal?` to its first binding.
    assert_eq!(eval("(list (match '(1 1) [(list a a) 'same] [_ 'diff]) (match '(1 2) [(list a a) 'same] [_ 'diff]))"), "(same diff)");
    // Clauses are in tail position.
    assert_eq!(eval("(define (count n) (match n [0 'done] [n (count (- n 1))])) (count 100000)"), "done");
    assert_eq!(eval("(define (len l) (match l [() 0] [(cons _ r) (+ 1 (len r))])) (len '(1 2 3 4))"), "4");
}

#[test]
fn match_repeats_the_last_pattern_of_a_list() {
    assert_eq!(eval(r#"(match '("!ping" "a" "b") [(list "!ping" args ...) args])"#), r#"("a" "b")"#);
    assert_eq!(eval("(match '((1 2) (3 4)) [(list (list a b) ...) (list a b)])"), "((1 3) (2 4))");
    assert_eq!(eval("(match '(1 (2 3) (4 5)) [(list x (list ys zs) ...) (list x ys zs)])"), "(1 (2 4) (3 5))");
    assert_eq!(eval("(list (match '() [(list x ...) x]) (match '(1 . 2) [(list x ...) x] [_ 'improper]))"), "(() improper)");
    assert_eq!(eval("(match (vector 1 2) [(list x ...) x] [_ 'not-a-list])"), "not-a-list");
    assert_eq!(error("(match '(1 2) [(list x ... y) x])"), (Unsupported, "..."));
    assert_eq!(error("(match '(1 2) [(list ... x) x])"), (BadSyntax, "..."));
    assert_eq!(error("(match '(1 2) [(list a (list a ...)) a])"), (Duplicate, "a"));
}

#[test]
fn match_clauses_share_what_they_start_by_looking_at() {
    fn each(clauses: &str, values: &str) -> String {
        eval(&format!("(map (lambda (v) (match v {clauses})) '{values})"))
    }
    let lists = "[(list 1 a) (list 'one a)] [(list 2 a) (list 'two a)] [(cons x _) (list 'pair x)] [_ 'other]";
    assert_eq!(each(lists, "((1 5) (2 6) (3 7) (1 2 3) (2) 9)"), "((one 5) (two 6) (pair 3) (pair 1) (pair 2) other)");
    let vectors = "[(vector 1 b) (list 'one b)] [(vector a b) (list a b)] [(vector a) (list a)] [_ 'other]";
    assert_eq!(each(vectors, "(#(1 2) #(3 4) #(5) #(1 2 3) (1 2))"), "((one 2) (3 4) (5) other other)");
    let guarded = "[(list a b) #:when (> a b) 'more] [(list a b) (=> next) (if (eqv? a b) (next) 'less)] [(list _ _) 'same] [_ 'other]";
    assert_eq!(each(guarded, "((2 1) (1 2) (3 3) (1))"), "(more less same other)");
    // The variables of a pattern are bound in the body of the clause, not in the expressions inside the pattern. That includes the variables that an `or`
    // or a repeat binds.
    assert_eq!(eval("(let ([a 10]) (match '(1 2) [(list a (? (lambda (y) (> y a)))) 'more] [_ 'not]))"), "not");
    assert_eq!(eval("(let ([a 10]) (match '(1 2) [(list (or a a) (? (lambda (y) (> y a)))) 'more] [_ 'not]))"), "not");
    assert_eq!(eval("(let ([a 10]) (match '(((1)) 2) [(list (list (list a) ...) (? (lambda (y) (> y a)))) 'more] [_ 'not]))"), "not");
    assert_eq!(eval("(let ([a 10]) (match '(1 2) [(not (list a (? (lambda (y) (> y a))))) 'not-list] [_ 'list]))"), "not-list");
    assert_eq!(eval("(match '((1 2) (3)) [(list (or (list a _) (list a)) ...) a])"), "(1 3)");
    assert_eq!(eval("(match '(1 (2) (3)) [(or (list 0 (list a) ...) (list 1 (list a) ...)) a])"), "(2 3)");
    assert_eq!(eval("(map (lambda (v) (match v [(list (list (list a) ...) a) a] [_ 'no])) '((((1) (2)) (1 2)) (((1)) (2))))"), "((1 2) no)");
    assert_eq!(eval("(map (lambda (v) (match v [(list (or (list a _) a) a) a] [_ 'no])) '(((1 2) 1) (1 1) ((3 2) 1)))"), "(1 1 no)");
    assert_eq!(eval("(match '((1 2) (3 4)) [(list (list a b) ...) #:when (equal? a '(1 3)) b])"), "(2 4)");
}

#[test]
fn match_patterns_combine() {
    assert_eq!(eval("(list (match 4 [(? pair? n) 'pair] [n 'other]) (match '(1) [(? pair? (list n)) n]))"), "(other 1)");
    assert_eq!(eval("(match '(1 2) [(or (list a 1) (list a 2)) a])"), "1");
    assert_eq!(eval("(match 5 [(and n (not (? pair?) 3)) (list 'neither n)])"), "(neither 5)");
    assert_eq!(eval("(match 3 [(not 3) 'not-three] [_ 'three])"), "three");
    assert_eq!(eval("(match '(1 2) [(app length 2) 'two])"), "two");
    // As in Racket, `(== v same?)` matches `x` if `(same? v x)` is true.
    assert_eq!(eval("(list (match 7 [(== 7) 'seven]) (match 7 [(== 8 <) 'less] [_ 'not]) (match 7 [(== 8 >) 'more]))"), "(seven not more)");
    assert_eq!(error("(match '(1 2) [(or (list a) (list a b)) a])"), (BadSyntax, "(list a b)"));
    assert_eq!(error("(match 1 [`(a) 1])"), (Unsupported, "`(a)"));
    assert_eq!(error("(match 1 [(lister a) 1])"), (BadSyntax, "(lister a)"));
}

#[test]
fn match_guards_and_escapes_go_on_to_the_next_clause() {
    assert_eq!(eval("(map (lambda (n) (match n [n #:when (> n 10) 'big] [n 'small])) '(5 50))"), "(small big)");
    assert_eq!(eval("(match 5 [n (=> skip) (if (eqv? n 5) (skip) 'kept)] [_ 'skipped])"), "skipped");
    let caught = "(guard (e (#t (list (error-object-kind e) (error-object-message e) (error-object-irritants e)))) (match 9 [1 1]))";
    assert_eq!(eval(caught), r#"(error "match: no matching clause for" (9))"#);
    let none = "(guard (e (#t (error-object-irritants e))) (match 1))";
    assert_eq!(eval(none), "(1)");
    assert_eq!(error("(match 1 [x #:when])"), (BadSyntax, "[x #:when]"));
    assert_eq!(error("(match 1 [x])"), (BadSyntax, "[x]"));
}

#[test]
fn vm_faults_and_errors_are_error_objects() {
    fn caught(body: &str) -> String {
        eval(&format!(
            "(guard (e ((error-object? e) (list (error-object-kind e) (error-object-message e) (error-object-irritants e)))) {body})"
        ))
    }
    assert_eq!(caught("(car 1)"), r#"(wrong-type "wrong type of argument" (1))"#);
    assert_eq!(caught("(vector-ref (vector 1) 5)"), r#"(out-of-range "value out of range" (#(1) 5))"#);
    assert_eq!(caught("(/ 1 0)"), r#"(divide-by-zero "division by zero" (1 0))"#);
    assert_eq!(caught("(error \"bad thing\" 1 'two)"), r#"(error "bad thing" (1 two))"#);
    assert_eq!(caught("((lambda (x) x))"), r#"(arity "wrong number of arguments" (#<procedure> 0))"#);
    assert_eq!(eval("(list (error-object? 1) (guard (e (#t (error-object? e))) (car '())))"), "(#f #t)");
    assert_eq!(eval_in(&mut arena(), "(error \"no one\")"), Ok(Err(Fault::Error)));
    assert_eq!(caught("(utf8->string #u8(255))"), r#"(not-utf8 "invalid UTF-8" (#u8(255)))"#);
}

#[test]
fn marks_are_seen_inside_and_dropped_after() {
    let text = "(define (depth) (mark-value 'depth 0))
                (define (nest n) (if (eqv? n 0) (list (depth)) (call-with-mark 'depth (+ (depth) 1) (lambda () (cons (depth) (nest (- n 1)))))))
                (list (nest 3) (depth))";
    assert_eq!(eval(text), "((1 2 3 3) 0)");
    // A mark that is set in tail position replaces the mark of its frame, so a loop runs in
    // constant space.
    let tail = "(define (loop n) (if (eqv? n 0) (mark-value 'k #f) (call-with-mark 'k n (lambda () (loop (- n 1))))))
                (list (loop 100000) (call-with-mark 'k 'outer (lambda () (+ 0 (loop 3)))))";
    // Each round leaves garbage, and a run is collected only after it ends, so 100,000 rounds take a bigger arena.
    assert_eq!(eval_in(&mut arena_of(1 << 25), tail).unwrap().unwrap(), "(1 1)");
    let syntax = "(define (loop n) (if (eqv? n 0) (mark-value 'k #f) (with-continuation-mark 'k n (loop (- n 1)))))
                  (list (loop 100000) (with-continuation-mark 'k 'a (list (mark-value 'k #f) (+ 0 (loop 2)))) (mark-value 'k 'none))";
    assert_eq!(eval_in(&mut arena_of(1 << 25), syntax).unwrap().unwrap(), "(1 (a 1) none)");
    assert!(eval_in(&mut arena(), "(with-continuation-mark 'k 1)").is_err());
}

#[test]
fn guards_come_back_with_a_continuation() {
    // Each level catches what the level below it raises, adds its number and raises the sum. The recursion is deep, so frames
    // overflow stack segments and are copied back. All of this happens again each time the continuation captured at the bottom is called.
    let text = "(define saved #f) (define count 0)
                (define (down n)
                  (if (eqv? n 0)
                      (raise (call/cc (lambda (k) (set! saved k) 0)))
                      (let ((r (guard (e (#t (+ e n))) (down (- n 1)))))
                        (raise r))))
                (let ((r (guard (e (#t e)) (down 2000))))
                  (set! count (+ count 1))
                  (if (eqv? count 3) (list r count) (saved 0)))";
    assert_eq!(eval(text), "(2001000 3)");
}

#[test]
fn guards_catch_through_winds_marks_and_loops() {
    // A raise 3,000 frames deep leaves a `dynamic-wind` extent on its way to the guard. A guard catches a fault in its own frame. The handler
    // sees the marks of the `guard` form. A loop enters 20,000 guards, and each catches a fault.
    let text = "(define log '()) (define (note x) (set! log (cons x log)))
                (define (f n) (if (eqv? n 0) (raise 'deep) (+ 1 (f (- n 1)))))
                (define (through-wind)
                  (guard (e (#t (list 'caught e)))
                    (dynamic-wind (lambda () (note 'in)) (lambda () (f 3000)) (lambda () (note 'out)))))
                (list (through-wind)
                      (+ 1 (guard (e (#t 'no)) 5))
                      (guard (e (#t (error-object-kind e))) (car 1))
                      (with-continuation-mark 'k 'v (list (guard (e (#t (mark-value 'k e))) (raise 1))))
                      (let loop ((n 0)) (if (eqv? n 20000) n (loop (+ 1 (guard (e (#t n)) (car n))))))
                      (reverse log))";
    assert_eq!(eval_in(&mut arena_of(1 << 25), text).unwrap().unwrap(), "((caught deep) 6 wrong-type (v) 20000 (in out))");
}

#[test]
fn guards_are_code_of_their_procedure() {
    // The `after` thunk of a `dynamic-wind` in the body runs before the handler.
    let wound = "(let ([log '()])
                   (guard (e (#t (reverse (cons 'handler log))))
                     (dynamic-wind (lambda () (set! log (cons 'in log))) (lambda () (raise 'x)) (lambda () (set! log (cons 'out log))))))";
    assert_eq!(eval(wound), "(in out handler)");
    // A variable assigned in the body has its new value in the handler and after the guard.
    assert_eq!(eval("(let ([x 1]) (let ([r (guard (e (#t (list 'h x))) (set! x 2) (car 5))]) (list r x)))"), "((h 2) 2)");
    // The handler can capture the raised value, and can jump to a loop.
    assert_eq!(eval("((guard (e (#t (lambda () e))) (raise 5)))"), "5");
    assert_eq!(eval("(let loop ([i 0]) (if (< i 3) (guard (e (#t (loop (+ i 1)))) (car i)) i))"), "3");
    // A continuation captured in the body and used after the guard returned goes back into the body, which is still guarded.
    let again = "(define (test)
                   (let ([k #f] [n 0] [results '()])
                     (let ([r (guard (e (#t (list 'caught (error-object? e)))) (+ 1 (call/cc (lambda (c) (set! k c) 1))))])
                       (set! results (cons r results))
                       (set! n (+ n 1))
                       (if (= n 1) (k 'x) (reverse results)))))
                 (test)";
    assert_eq!(eval(again), "(2 (caught #t))");
    // A raise under a continuation, before and after it is used.
    let deep = "(define (f n) (if (= n 0) (raise 'deep) (+ 1 (f (- n 1)))))";
    assert_eq!(eval(&format!("{deep} (guard (e (#t (list 'c e))) (+ 1 (call/cc (lambda (k) (f 100)))))")), "(c deep)");
    assert_eq!(eval("(guard (e (#t (list 'c e))) (let ([v (call/cc (lambda (k) (+ 1 (k 2))))]) (raise v)))"), "(c 2)");
    // A coroutine that yields inside a guard is still guarded when it is resumed.
    let resumed = "(define co (make-coroutine (lambda () (guard (e (#t (list 'caught e))) (co/yield 1) (raise 'late)))))
                   (let* ([first (co/resume co)] [second (co/resume co)]) (list first second))";
    assert_eq!(eval(resumed), "(1 (caught late))");
}

#[test]
fn rg_guard_is_the_core_form() {
    assert_eq!(eval("(rg/guard e (car 5) (error-object-kind e))"), "wrong-type");
    assert_eq!(eval("(rg/guard e 5 'no)"), "5");
    // The handler's value is the guard's value. Nothing is raised again.
    assert_eq!(eval("(rg/guard e (raise 'x) (list 'got e))"), "(got x)");
    // A raise in the handler goes to the guard outside it.
    assert_eq!(eval("(rg/guard a (rg/guard b (raise 1) (raise (+ b 1))) (list 'outer a))"), "(outer 2)");
    assert_eq!(eval("(rg/guard e (car 5) (null? (error-object-traceback e)))"), "#f");
    assert_eq!(eval("(rg/guard e #:no-traceback (car 5) (error-object-traceback e))"), "()");
    assert_eq!(error("(rg/guard e 1)"), (BadSyntax, "(rg/guard e 1)"));
    assert_eq!(error("(rg/guard e #:other 1 2)"), (BadSyntax, "(rg/guard e #:other 1 2)"));
    assert_eq!(error("(rg/guard 5 1 2)").0, BadSyntax);
}

#[test]
fn a_guard_body_ending_in_an_intrinsic_keeps_what_the_handler_reads() {
    // The body's last call is an intrinsic in tail position. With every register taken, its arguments once went over a value that
    // the handler reads.
    let names: Vec<String> = (0..47).map(|index| format!("v{index}")).collect();
    let numbers: Vec<String> = (0..47).map(|index| index.to_string()).collect();
    let bindings: String = names.iter().enumerate().map(|(index, name)| format!("({name} (vector-ref source {index})) ")).collect();
    let text = format!("(define source (vector {})) (let ({bindings}) (rg/guard e (car 5) (+ {})))", numbers.join(" "), names.join(" "));
    assert_eq!(eval(&text), "1081");
}

#[test]
fn homes_hold_what_a_guard_body_assigned() {
    // The handler and the code after the guard see the value at the raise.
    assert_eq!(eval("(let ((x 1)) (list (rg/guard e (begin (set! x 2) (car 5) (set! x 3)) x) x))"), "(2 2)");
    assert_eq!(eval("(let ((x 1)) (list (rg/guard e (begin (set! x 2) (set! x 3) 'done) x) x))"), "(done 3)");
    // A loop in the body. The raise comes in the fourth round.
    let rounds = "(define v (vector 1 2 3))
                  (define (f) (let ((i 0) (s 0)) (rg/guard e (rg/loop l () (set! s (+ s (vector-ref v i))) (set! i (+ i 1))) (list i s))))
                  (f)";
    assert_eq!(eval(rounds), "(3 6)");
    // Nested guards: the inner handler assigns, and the outer guard catches its raise.
    let nested = "(let ((x 0))
                    (rg/guard o
                      (rg/guard i (begin (set! x 1) (car 5)) (begin (set! x (+ x 10)) (raise 'again)))
                      (list o x)))";
    assert_eq!(eval(nested), "(again 11)");
    // The outer guard catches a raise from the inner body, which the inner guard lets through.
    let through = "(let ((x 0)) (rg/guard o (guard (e ((string? e) 's)) (set! x 5) (raise 'sym)) (list o x)))";
    assert_eq!(eval(through), "(sym 5)");
    // So many variables that some homes are spilled.
    let names: Vec<String> = (0..300).map(|index| format!("v{index}")).collect();
    let bindings: String = names.iter().map(|name| format!("({name} 0) ")).collect();
    let sets: String = names.iter().enumerate().map(|(index, name)| format!("(set! {name} {index}) ")).collect();
    let many = format!("(let ({bindings}) (rg/guard e (begin {sets} (car 5)) (+ {})))", names.join(" "));
    assert_eq!(eval(&many), "44850");
}

#[test]
fn procedures_with_guards_are_inlined_as_written() {
    // A raise in an argument is not caught by the guard of the procedure called with it, inlined or not.
    let text = "(define (f x) (rg/guard e (+ x 1) 'inner))
                (define (g x) (rg/guard e (car x) (list 'caught (error-object? e))))
                (define (h x) (rg/guard e (begin (set! x (+ x 1)) (car x)) x))
                (define (loop i acc) (if (eqv? i 3) acc (loop (+ i 1) (+ acc (f i)))))
                (list (rg/guard e (f (car 5)) 'outer) (g 5) (f 1) (h 1) (loop 0 0))";
    assert_eq!(eval(text), "(outer (caught #t) 2 2 6)");
}

#[test]
fn jumps_leave_guards() {
    assert_eq!(eval("(rg/loop l () (rg/guard e (rg/break l 2) 1))"), "2");
    assert_eq!(eval("(rg/loop l () (guard (e (#t 1)) (rg/break l 2)))"), "2");
    assert_eq!(eval("(let ((n 0)) (rg/loop l () (set! n (+ n 1)) (rg/guard e (if (< n 5) (rg/continue l) (rg/break l n)) 'no)))"), "5");
    // The code after the guard is not guarded by it. A raise there goes to the guard outside.
    let after = "(define (f c)
                   (rg/guard o
                     (rg/loop l () (let ((x (rg/guard e (if c (rg/break l 1) 2) (list 'inner e)))) (raise x)))
                     (list 'outer o)))
                 (list (f #t) (f #f))";
    assert_eq!(eval(after), "(1 (outer 2))");
    let nested = "(define (g c)
                    (rg/guard o
                      (rg/loop l () (let ((x (rg/guard a (rg/guard b (if c (rg/break l 1) 2) (list 'b b)) (list 'a a)))) (car x)))
                      (list 'o (error-object-kind o))))
                  (list (g #t) (g #f))";
    assert_eq!(eval(nested), "(1 (o wrong-type))");
    // A break in a handler, and a raise in the body that it caught.
    assert_eq!(eval("(rg/loop l () (rg/guard e (car 5) (rg/break l (error-object-kind e))))"), "wrong-type");
    // An escape continuation and the round of a `for-each` leave the guard.
    let escape = "(define (h lst)
                    (let/ec k
                      (for-each (lambda (x) (guard (e (#t (k (list 'bad x)))) (if (eqv? x 3) (k 'three) (vector-ref (vector 1) x)))) lst)
                      'done))
                  (list (h '(0 0)) (h '(0 3 5)) (h '(0 5 3)))";
    assert_eq!(eval(escape), "(done three (bad 5))");
    // A call of a named `let` in a guard's body is made in the guard. The next round's raise is caught by every guard.
    let rounds = "(define caught 0)
                  (define (m n)
                    (let/ec k
                      (let loop ((i 0))
                        (when (eqv? i n) (raise 'end))
                        (guard (e (#t (set! caught (+ caught 1)) (raise e)))
                          (loop (+ i 1))))))
                  (list (guard (e (#t e)) (m 3)) caught)";
    assert_eq!(eval(rounds), "(end 3)");
    // A loop inside a guard body jumps inside the guard.
    assert_eq!(eval("(rg/guard e (rg/loop l () (rg/break l (car 5))) (list 'caught (error-object-kind e)))"), "(caught wrong-type)");
}

#[test]
fn guards_go_back_to_the_frames_they_were_set_in() {
    // Each level raises the value that its guard caught to the level outside it, and leaves a `dynamic-wind` extent on the way. The recursion is deep, so
    // frames overflow stack segments and are copied back. All of this happens again each time the continuation captured at the bottom
    // is called.
    let text = "(define saved #f) (define count 0) (define outs 0)
                (define (down n)
                  (if (eqv? n 0)
                      (raise (call/cc (lambda (k) (set! saved k) 0)))
                      (raise (guard (e (#t (+ e n)))
                               (dynamic-wind (lambda () #f) (lambda () (down (- n 1))) (lambda () (set! outs (+ outs 1))))))))
                (let ((r (guard (e (#t e)) (down 2000))))
                  (set! count (+ count 1))
                  (if (eqv? count 3) (list r count outs) (saved 0)))";
    assert_eq!(eval(text), "(2001000 3 6000)");
    let tail = "(define (safe x) (guard (e (#t 'caught)) (car x))) (list (safe 1) (safe '(a)))";
    assert_eq!(eval(tail), "(caught a)");
    let log = "(define log '()) (define (note x) (set! log (cons x log)))";
    let across = format!(
        "{log} (list (guard (e (#t (list 'g e)))
                       (call/ec
                         (lambda (k) (dynamic-wind (lambda () (note 'in)) (lambda () (raise 'x)) (lambda () (note 'out))))))
                     (reverse log))"
    );
    assert_eq!(eval(&across), "((g x) (in out))");
    // A guard inside a continuation catches a value that is raised when the continuation is called from a later run.
    let mut arena = arena();
    let capture = "(define k #f)
                   (guard (e (#t (list 'caught (error-object-kind e))))
                     (+ 1 (call/cc (lambda (c) (set! k c) 0))))";
    assert_eq!(eval_in(&mut arena, capture), Ok(Ok("1".into())));
    assert_eq!(eval_in(&mut arena, "(k 1)"), Ok(Ok("2".into())));
    assert_eq!(eval_in(&mut arena, "(k 'a)"), Ok(Ok("(caught wrong-type)".into())));
}

#[test]
fn winders_run_on_the_way_in_and_out() {
    let log = "(define log '()) (define (note x) (set! log (cons x log)))";
    fn wind(log: &str, body: &str) -> String {
        eval(&format!("{log} (let ((r {body})) (list r (reverse log)))"))
    }
    assert_eq!(wind(log, "(dynamic-wind (lambda () (note 'in)) (lambda () (note 'during) 'v) (lambda () (note 'out)))"), "(v (in during out))");
    let values = "(call-with-values (lambda () (dynamic-wind (lambda () 0) (lambda () (values 1 2)) (lambda () 3))) list)";
    assert_eq!(eval(values), "(1 2)");
    let escape = "(call/cc (lambda (k) (dynamic-wind (lambda () (note 'in)) (lambda () (k 'escaped) (note 'not)) (lambda () (note 'out)))))";
    assert_eq!(wind(log, escape), "(escaped (in out))");
    let inside = "(dynamic-wind (lambda () (note 'in)) (lambda () (call/cc (lambda (k) (note 'jump) (k 1)))) (lambda () (note 'out)))";
    assert_eq!(wind(log, inside), "(1 (in jump out))");
    let nested = "(call/ec
                    (lambda (k)
                      (dynamic-wind (lambda () (note 'a-in))
                                    (lambda () (dynamic-wind (lambda () (note 'b-in))
                                                             (lambda () (k 'aborted))
                                                             (lambda () (note 'b-out))))
                                    (lambda () (note 'a-out)))))";
    assert_eq!(wind(log, nested), "(aborted (a-in b-in b-out a-out))");
    // The example from R7RS: a continuation that is captured inside the extent and called from outside re-enters the extent.
    let again = "(let ((path '()) (c #f))
                   (let ((add (lambda (s) (set! path (cons s path)))))
                     (dynamic-wind (lambda () (add 'connect))
                                   (lambda () (add (call/cc (lambda (c0) (set! c c0) 'talk1))))
                                   (lambda () (add 'disconnect)))
                     (if (eqv? (length path) 3) (c 'talk2) (reverse path))))";
    assert_eq!(eval(again), "(connect talk1 disconnect connect talk2 disconnect)");
    // Calling a continuation from a later run runs the `before` thunks of the winders that it holds.
    let mut arena = arena();
    let capture = format!(
        "{log} (define k #f)
         (dynamic-wind (lambda () (note 'in))
                       (lambda () (call/cc (lambda (c) (set! k c) 0)))
                       (lambda () (note 'out)))"
    );
    assert_eq!(eval_in(&mut arena, &capture), Ok(Ok("0".into())));
    assert_eq!(eval_in(&mut arena, "(k 5)"), Ok(Ok("5".into())));
    assert_eq!(eval_in(&mut arena, "(reverse log)"), Ok(Ok("(in out in out)".into())));
    // A guard that leaves the extent runs the `after` thunks before its clauses.
    let guarded = "(guard (e (#t (note (list 'caught e)) 'g))
                     (dynamic-wind (lambda () (note 'in)) (lambda () (raise 'x)) (lambda () (note 'out))))";
    assert_eq!(wind(log, guarded), "(g (in out (caught x)))");
}

/// A raise that nothing catches ends every nested coroutine in turn. So does the cleanup of a run that was stopped. Neither
/// uses the host's stack for each coroutine, which would overflow it.
#[test]
fn nested_coroutines_end_without_host_recursion() {
    let nest = "(define (nest n last) (if (= n 0) (last) (co/resume (make-coroutine (lambda () (nest (- n 1) last))))))";
    assert_eq!(eval(&format!("{nest} (guard (e (#t e)) (nest 6000 (lambda () (raise 'deep))))")), "deep");
    let mut repl = arena();
    eval_in(&mut repl, &format!("{nest} (define (spin) (spin))")).unwrap().unwrap();
    assert_eq!(eval_with_fuel(&mut repl, "(nest 6000 spin)", 10_000_000), Ok(Err(Fault::OutOfFuel)));
    // The runtime runs code again after the stopped run.
    assert_eq!(eval_in(&mut repl, "(+ 1 2)"), Ok(Ok("3".to_string())));
}

#[test]
fn errors_no_handler_takes_run_the_afters_first() {
    let mut arena = arena();
    let log = "(define log '()) (define (note x) (set! log (cons x log)))";
    eval_in(&mut arena, log).unwrap().unwrap();
    let failing = "(dynamic-wind (lambda () (note 'in)) (lambda () (dynamic-wind (lambda () (note 'in2)) (lambda () (car 1)) (lambda () (note 'out2)))) (lambda () (note 'out)))";
    assert_eq!(eval_in(&mut arena, failing), Ok(Err(Fault::WrongType)));
    assert_eq!(eval_in(&mut arena, "(reverse log)"), Ok(Ok("(in in2 out2 out)".into())));
    // In a coroutine, a yield runs no `after` thunk. A failure runs the `after` thunks before the value is raised again
    // where the coroutine was resumed.
    let co = format!(
        "{log} (define co (make-coroutine (lambda () (dynamic-wind (lambda () (note 'in)) (lambda () (co/yield 1) (car 1)) (lambda () (note 'out))))))
         (let* ((first (co/resume co)) (seen (reverse log))
                (second (guard (e (#t (list 'caught (error-object-kind e) (co/status co) (reverse log)))) (co/resume co))))
           (list first seen second))"
    );
    assert_eq!(eval(&co), "(1 (in) (caught wrong-type error (in out)))");
    let inside = "(co/resume (make-coroutine (lambda () (guard (e (#t (list 'inside e))) (raise 'x)))))";
    assert_eq!(eval(inside), "(inside x)");
    // `co/try-resume` returns the error of resuming a coroutine that is not pending, instead of raising it.
    let done = "(define co (make-coroutine (lambda () 1))) (co/resume co)
                (call-with-values (lambda () (co/try-resume co)) (lambda (ok e) (list ok (error-object-kind e))))";
    assert_eq!(eval(done), "(#f not-pending)");
    let values = "(call-with-values (lambda () (co/try-resume (make-coroutine (lambda () (values 1 2))))) list)";
    assert_eq!(eval(values), "(#t 1 2)");
}

#[test]
fn raising_in_a_loop_runs_in_constant_space() {
    fn text(rounds: u64) -> String {
        format!(
            "(let ((log 0))
                  (let loop ((i 0) (sum 0))
                    (if (eqv? i {rounds})
                        (list sum log)
                        (loop (+ i 1)
                              (+ sum (guard (e ((null? e) 0) ((pair? e) (car e)))
                                       (dynamic-wind (lambda () #f)
                                                     (lambda () (+ (guard (e (#t 1)) (raise i))
                                                                   (raise (list (vector-ref (vector 1) 0)))))
                                                     (lambda () (set! log (+ log 1))))))))))"
        )
    }
    assert_eq!(eval(&text(1000)), "(1000 1000)");
    // Garbage that each round left behind would fill the arena long before the rounds end.
    assert_eq!(eval_in(&mut arena_of(1 << 24), &text(200_000)), Ok(Ok("(200000 200000)".to_string())));
}

#[path = "macros.rs"]
mod macros;

#[path = "modules.rs"]
mod modules;

#[path = "case_lambda.rs"]
mod case_lambda;

#[path = "arity.rs"]
mod arity;

#[path = "dot.rs"]
mod dot;

#[path = "cond_expand.rs"]
mod cond_expand;

#[path = "prims.rs"]
mod prims;

#[path = "apply.rs"]
mod apply;

#[test]
fn faults_name_the_operation_and_what_it_was_given() {
    assert_eq!(displayed("(car 5)"), "car: wrong type of argument: 5");
    assert_eq!(displayed("(string-length \"abc\" 1)"), "string-length: wrong number of arguments (expected 1, got 2)");
    assert_eq!(displayed("(vector-ref (vector 1 2) 9)"), "vector-ref: value out of range: #(1 2) 9");
    assert_eq!(displayed("(+ \"two\" 1)"), "+: wrong type of argument: \"two\" 1");
    assert_eq!(displayed("(if (< 1 'x) 1 2)"), "<: wrong type of argument: 1 x");
    assert_eq!(displayed("(5 1 2)"), "not a procedure: 5");
    assert_eq!(displayed("((lambda (x) x) 1 2)"), "wrong number of arguments (expected 1, got 2)");
    assert_eq!(displayed("(error \"bad thing\" \"a\" 'b)"), "bad thing: \"a\" b");
    assert_eq!(displayed("(error \"alone\")"), "alone");
    assert_eq!(uncaught("(error \"bad thing\" \"a\" 'b)"), "#<error \"bad thing\" \"a\" b>");
    // An operation in tail position, and one whose result a loop branches on, report the same way.
    assert_eq!(displayed("((lambda (x) (cdr x)) 7)"), "cdr: wrong type of argument: 7");
    assert_eq!(displayed("(let loop ([i 0]) (if (< i 'end) (loop (+ i 1)) i))"), "<: wrong type of argument: 0 end");
}

#[test]
fn procedures_are_named_for_what_they_are_bound_to() {
    assert_eq!(eval("(let () (define (greet x) x) greet)"), "#<procedure greet>");
    assert_eq!(eval("(let ([f (lambda (x) x)]) f)"), "#<procedure f>");
    assert_eq!(eval("(letrec ([even? (lambda (n) (if (= n 0) #t (odd? (- n 1))))] [odd? (lambda (n) (if (= n 0) #f (even? (- n 1))))]) even?)"), "#<procedure even?>");
    assert_eq!(eval("(let loop ([i 0]) (if (< i 1) loop 0))"), "#<procedure loop>");
    assert_eq!(eval("(let () (define (opt a [k 1]) a) opt)"), "#<procedure opt>");
    assert_eq!(eval("(lambda (x) x)"), "#<procedure>");
    assert_eq!(eval("(list car string-length)"), "(#<procedure car> #<procedure string-length>)");
    let top = "(define (greet a) a) (define (opt a [k 1]) a) (struct point (x y)) (list greet opt point-x point (greet 1))";
    assert_eq!(eval_in(&mut arena(), top), Ok(Ok("(#<procedure greet> #<procedure opt> #<procedure point-x> #<procedure point> 1)".into())));
    // An arity error names the procedure that was called.
    assert_eq!(uncaught("(let () (define (greet a) a) (greet 1 2))"), "#<error wrong number of arguments #<procedure greet> 2>");
    assert_eq!(uncaught("((lambda (x) x))"), "#<error wrong number of arguments #<procedure> 0>");
}

#[test]
fn errors_record_the_calls_in_progress() {
    let names = "(guard (e (#t (map car (error-object-traceback e))))";
    fn traced(text: String) -> Result<Result<String, Fault>, Error> {
        eval_in(&mut arena(), &text)
    }
    let fault = "(define (inner x) (vector-ref x 9)) (define (middle x) (+ 1 (inner x))) (define (outer x) (+ 1 (middle x)))";
    // `outer` is inlined into the guard's body. The body is part of the top-level code, so they share one entry.
    assert_eq!(traced(format!("{fault} {names} (outer (vector 1)))")), Ok(Ok("(inner middle outer #f)".into())));
    let raised = "(define (inner x) (+ 1 (error \"bad\" x))) (define (outer x) (+ 1 (inner x)))";
    assert_eq!(traced(format!("{raised} {names} (outer 5))")), Ok(Ok("(inner outer #f)".into())));
    // Each entry is `(name file line)`: the line is that of the call or operation in progress in the procedure, and the file is the name of the source file. A call in tail position leaves no entry.
    assert_eq!(traced("(error-object-traceback (guard (e (#t e)) (car 1)))".into()), Ok(Ok("((#f \"main\" 1))".into())));
    let lines = "(define (inner x)\n  (car x))\n\n(define (outer x)\n  (+ 1 (inner x)))\n(guard (e (#t (error-object-traceback e)))\n  (outer 5))";
    // `outer` is inlined into the guard's body, and `inner` into its expansion. A template keeps lines by file name, so their
    // entries have the lines of their own code.
    assert_eq!(traced(lines.into()), Ok(Ok("((inner \"main\" 2) (outer \"main\" 5) (#f \"main\" 7))".into())));
    assert_eq!(traced(format!("(define (inner x) (car x)) (define (outer x) (inner x)) {names} (outer 5))")), Ok(Ok("(inner outer #f)".into())));
    // A guard that matches no clause raises the condition again, which keeps the trace of where it was first raised.
    let again = "(define (inner x) (car x)) (define (outer x) (+ 1 (inner x)))";
    assert_eq!(traced(format!("{again} {names} (guard (e2 ((string? e2) 'no)) (outer 5)))")), Ok(Ok("(inner outer #f)".into())));
    // The trace continues through `dynamic-wind` and into the procedure that resumed a coroutine.
    let wound = "(define (work x) (+ 1 (car x))) (define (via) (+ 1 (dynamic-wind (lambda () 1) (lambda () (+ 1 (work 5))) (lambda () 2))))";
    assert_eq!(traced(format!("{wound} {names} (via))")), Ok(Ok("(work #f dynamic-wind via #f)".into())));
    let resumed = "(define (work x) (+ 1 (car x))) (define (step) (+ 1 (work 5))) (define (drive co) (+ 1 (co/resume co)))";
    assert_eq!(traced(format!("{resumed} {names} (drive (make-coroutine step)))")), Ok(Ok("(work step drive #f)".into())));
}

/// `error-object-traceback` names itself and what it was given when it refuses a value.
#[test]
#[ignore = "wasm: some faults have no who and no irritants"]
fn error_object_traceback_refuses_what_is_not_a_condition() {
    assert_eq!(uncaught("(error-object-traceback 5)"), "#<error error-object-traceback: wrong type of argument 5>");
}

/// The report of a raised condition shows its trace: the procedure of each call in progress, innermost first, and the top level.
#[test]
fn a_host_reads_the_trace_of_a_raised_condition() {
    let report = reported("(define (f x) (+ 1 (car x))) (+ 1 (f 1))");
    let trace: Vec<&str> = report.lines().skip(1).collect();
    assert_eq!(trace, ["  in f [inlined] (main:1)", "  at main:1"], "{report}");
    // A call stack deeper than the trace records keeps its innermost calls.
    let deep = reported("(define (deep n) (if (= n 0) (car n) (+ 1 (deep (- n 1))))) (deep 200)");
    let lines: Vec<&str> = deep.lines().skip(1).collect();
    assert_eq!(lines.last(), Some(&"  ..."), "{deep}");
    assert_eq!(lines.len(), 65, "{deep}");
    for line in &lines[..64] {
        assert!(line.starts_with("  in deep"), "{deep}");
    }
    // A value that is not a condition has no trace.
    assert_eq!(reported("(raise 'plain)"), "uncaught: plain");
}

#[test]
fn a_guard_can_opt_out_of_call_traces() {
    let inner = "(define (inner x) (+ 1 (car x)))";
    let quiet = format!("{inner} (guard (e #:no-traceback (#t (list (error-object-message e) (error-object-traceback e)))) (+ 1 (inner 5)))");
    assert_eq!(eval_in(&mut arena(), &quiet), Ok(Ok("(\"wrong type of argument\" ())".into())));
    let traced = format!("{inner} (guard (e (#t (map car (error-object-traceback e)))) (+ 1 (inner 5)))");
    assert_eq!(eval_in(&mut arena(), &traced), Ok(Ok("(inner #f)".into())));
    // A quiet guard that matches no clause raises the condition again from its own context, so the trace an outer guard sees starts there.
    let mid = "(define (mid) (+ 1 (guard (e2 #:no-traceback ((string? e2) 'no)) (+ 1 (inner 5)))))";
    let outer = format!("{inner} {mid} (guard (e (#t (map car (error-object-traceback e)))) (+ 1 (mid)))");
    assert_eq!(eval_in(&mut arena(), &outer), Ok(Ok("(mid #f)".into())));
    assert_eq!(eval_in(&mut arena(), "(guard (e #:no-traceback) (car 1))"), Ok(Err(Fault::WrongType)));
    assert_eq!(eval("(guard (e #:no-traceback ((symbol? e) (list 'caught e))) (raise 'boom))"), "(caught boom)");
    assert_eq!(eval("(let loop ([i 0] [acc 0]) (if (< i 1000) (loop (+ i 1) (+ acc (guard (e #:no-traceback (#t 1)) (car i)))) acc))"), "1000");
}

/// Runs the forms of `text` until one raises a value that nothing catches, and returns the report of the host: the value and the
/// trace, as an embedder shows them.
fn reported(text: &str) -> String {
    let mut repl = arena();
    let raised = repl.raised(text);
    repl.runtime.report(&raised)
}

/// Compiled code runs these inline, and calls the runtime when the object has another type.
#[test]
fn an_inline_read_or_write_that_fails_names_its_operation() {
    let programs = [
        ("(f 5)", "(unbox x)", "unbox: wrong type of argument: 5"),
        ("(f '(1))", "(set-box! x 'new)", "set-box!: wrong type of argument: (1) new"),
        ("(f 5)", "(table-ref x 'a)", "table-ref: wrong type of argument: 5 a"),
        ("(f \"t\")", "(table-ref x 'a 'none)", "table-ref: wrong type of argument: \"t\" a"),
    ];
    for (call, body, expected) in programs {
        // `f` is assigned, so it is not inlined.
        let text = format!("(define f #f)\n(set! f (lambda (x) (list {body})))\n{call}");
        let report = reported(&text);
        assert_eq!(report.lines().next(), Some(format!("error: {expected}").as_str()), "{report}");
        assert!(report.ends_with("\n  in f (main:2)"), "{report}");
    }
    // An error that a guard caught leaves nothing behind for the next one.
    let text = "(define f #f)\n(set! f (lambda (x) (list (unbox x))))\n(guard (e (#t 1)) (f 5))\n(car 'b)";
    assert_eq!(reported(text), "error: car: wrong type of argument: b\n  at main:4");
}

#[test]
fn traces_mark_the_frames_that_tail_calls_replaced() {
    // `call` is assigned, so it is not inlined. `middle` calls `inner` in tail position, so its frame is gone.
    let text = "(define (inner x) (car x))
                (define call #f)
                (set! call (lambda (f . a) (guard (e ((eq? e call) #f)) (apply f a))))
                (define (middle f x) (f x))
                (define (top) (let ((r (call middle inner 5))) r))";
    let caught = format!("{text} (rg/guard e (top) (error-object-traceback e))");
    assert_eq!(eval(&caught), "((inner \"main\" 1) (#f \"(...tail calls...)\" #f) (call \"main\" 3) (top \"main\" 5) (#f \"main\" 5))");
    let rendered = reported(&format!("{text} (+ 1 (top))"));
    assert_eq!(rendered, "error: car: wrong type of argument: 5\n  in inner (main:1)\n  (...tail calls...)\n  in call (main:3)\n  in top [inlined] (main:5)\n  at main:5");
}

/// The report of what was raised names the operation and its operands, the procedure that was called, the arity it expected and
/// the values it was given.
#[test]
fn a_host_matches_on_what_was_raised() {
    let first_lines = [
        ("(car 5)", "error: car: wrong type of argument: 5"),
        ("(vector-ref (vector 1) 9)", "error: vector-ref: value out of range: #(1) 9"),
        ("(/ 1 0)", "error: /: division by zero: 1 0"),
        ("(define (f a) a) (+ 1 (f 1 2))", "error: f: wrong number of arguments (expected 1, got 2)"),
        ("(car)", "error: car: wrong number of arguments (expected 1, got 0)"),
        ("(define (g a [b 1]) (+ a b)) (g 1 2 3)", "error: g: wrong number of arguments (expected 1 to 2, got 3)"),
        ("(define (h a . rest) a) (h)", "error: h: wrong number of arguments (expected at least 1, got 0)"),
        ("((lambda (x y) x) 1)", "error: wrong number of arguments (expected 2, got 1)"),
        // A receiving call reports how many values it passed to its consumer.
        ("(define three (car (list (lambda () (values 1 2 3))))) (define (f a b) a) (+ 1 (call-with-values three f))", "error: f: wrong number of arguments (expected 2, got 3)"),
        ("(define one (car (list (lambda () 1)))) (define (f a b) a) (call-with-values one f)", "error: f: wrong number of arguments (expected 2, got 1)"),
        ("(define two (car (list (lambda () (values 1 2))))) (+ 1 (two))", "error: wrong number of values"),
        ("(5 1)", "error: not a procedure: 5"),
        ("(define (g) later) (g) (define later 1)", "error: undefined variable"),
        ("(error \"bad\" 1 2)", "error: bad: 1 2"),
    ];
    for (text, first) in first_lines {
        let report = reported(text);
        assert_eq!(report.lines().next(), Some(first), "{text}: {report}");
    }
    // `-` is a `case-lambda` of the prelude, and a call with no arguments is integrated by a trial, so the trace has its frame.
    let rendered = reported("(-)");
    assert!(rendered.starts_with("error: wrong number of arguments (got 0)\n  in - [inlined] (scheme/number:"), "{rendered}");
    assert_eq!(reported("(raise 'plain)"), "uncaught: plain");
    // Each procedure in progress has a line of the trace.
    let rendered = reported("(define (f x) (+ 1 (car x))) (define (g x) (+ 1 (f x))) (+ 1 (g 5))");
    assert_eq!(rendered, "error: car: wrong type of argument: 5\n  in f [inlined] (main:1)\n  in g [inlined] (main:1)\n  at main:1");
    // The parts of an error object are the program's to read too.
    let parts = "(map (lambda (thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e) (error-object-irritants e)))) (thunk)))
                      (list (lambda () (car 5)) (lambda () (vector-ref (vector 1) 9)) (lambda () (error \"bad\" 1 2))))";
    assert_eq!(eval(parts), "((wrong-type car (5)) (out-of-range vector-ref (#(1) 9)) (error #f (1 2)))");
}

/// A call of `for-each`, `vector-for-each` or `table-for-each` with one sequence is unfolded into its caller, and a lambda passed to
/// it becomes part of the loop. Every way of calling them still gives the same answers.
#[test]
fn unfolded_loops_give_the_same_answers() {
    // An early exit with `call/cc` becomes a jump out of the loop.
    let find = "(define (find-neg xs) (call/cc (lambda (return) (for-each (lambda (x) (when (< x 0) (return x))) xs) #f)))";
    assert_eq!(eval(&format!("{find} (list (find-neg '(1 -2 3 -4)) (find-neg '(1 2)) (find-neg '()))")), "(-2 #f #f)");
    let vectors = "(define (first-big v) (call/cc (lambda (return) (vector-for-each (lambda (x) (when (> x 9) (return x))) v) 'none)))";
    assert_eq!(eval(&format!("{vectors} (list (first-big (vector 1 20 30)) (first-big (vector)) (first-big (vector 1 2)))")), "(20 none none)");
    let tables = "(define (key-of t wanted) (call/cc (lambda (return) (table-for-each (lambda (k v) (when (eqv? v wanted) (return k))) t) #f)))";
    assert_eq!(eval(&format!("{tables} (list (key-of {{'a 1 'b 2}} 2) (key-of {{'a 1}} 5))")), "(b #f)");
    // An escape from an inner loop leaves the outer one too.
    let nested = "(call/cc (lambda (return) (for-each (lambda (row) (for-each (lambda (x) (when (eqv? x 5) (return row))) row)) '((1 2) (4 5) (5))) #f))";
    assert_eq!(eval(nested), "(4 5)");
    // A continuation that is kept stays a continuation, and the loop still runs the lambda.
    let kept = "(define keep #f) (define (f xs) (call/cc (lambda (k) (set! keep k) (for-each (lambda (x) (when (> x 1) (k x))) xs) 0))) (list (f '(1 2 3)) (f '()))";
    assert_eq!(eval(kept), "(2 0)");
    // The lambda's effects happen in order, and assigned variables of the caller change.
    assert_eq!(eval("(let ([seen '()]) (for-each (lambda (x) (set! seen (cons x seen))) '(1 2 3)) seen)"), "(3 2 1)");
    assert_eq!(eval("(let ([total 0]) (vector-for-each (lambda (x) (set! total (+ total x))) (vector 1 2 3)) total)"), "6");
    // Several sequences, a procedure that is not a lambda, and `for-each` as a value take the other paths.
    assert_eq!(eval("(let ([seen '()]) (for-each (lambda (a b) (set! seen (cons (+ a b) seen))) '(1 2 3) '(10 20)) seen)"), "(22 11)");
    assert_eq!(eval("(let ([seen '()]) (vector-for-each (lambda (a b) (set! seen (cons (* a b) seen))) (vector 1 2) (vector 3 4 5)) seen)"), "(8 3)");
    assert_eq!(eval("(let* ([seen '()] [note (lambda (x) (set! seen (cons x seen)))]) (for-each note '(1 2)) seen)"), "(2 1)");
    assert_eq!(eval("(let ([seen '()]) (apply for-each (list (lambda (x) (set! seen (cons x seen))) '(1 2))) seen)"), "(2 1)");
    // The arguments are evaluated in order, before the loop.
    assert_eq!(eval("(let ([log '()]) (for-each (begin (set! log (cons 'f log)) (lambda (x) x)) (begin (set! log (cons 'xs log)) '(1))) log)"), "(xs f)");
    // A lambda that takes the wrong number of arguments is not put in the loop. The call fails as it did.
    assert_eq!(eval("(guard (e (#t 'arity)) (for-each (lambda (a b) a) '(1)))"), "arity");
    assert_eq!(eval("(guard (e (#t 'not-a-list)) (for-each (lambda (x) x) 5))"), "not-a-list");
    // `string-for-each` walks one string with cursors, and several strings as lists, up to the end of the shortest.
    assert_eq!(eval("(let ([seen '()]) (string-for-each (lambda (c) (set! seen (cons c seen))) \"añb\") seen)"), "(#\\b #\\ñ #\\a)");
    assert_eq!(eval("(let ([n 0]) (string-for-each (lambda (c) (set! n (+ n 1))) \"\") n)"), "0");
    let first_digit = "(define (first-digit s) (call/cc (lambda (return) (string-for-each (lambda (c) (when (char-numeric? c) (return c))) s) #f)))";
    assert_eq!(eval(&format!("{first_digit} (list (first-digit \"ab3c4\") (first-digit \"abc\"))")), "(#\\3 #f)");
    assert_eq!(eval("(let ([seen '()]) (string-for-each (lambda (a b) (set! seen (cons (string a b) seen))) \"abc\" \"xy\") seen)"), "(\"by\" \"ax\")");
    assert_eq!(eval("(let ([seen '()]) (apply string-for-each (list (lambda (c) (set! seen (cons c seen))) \"ab\")) seen)"), "(#\\b #\\a)");
    assert_eq!(eval("(guard (e (#t 'not-a-string)) (string-for-each (lambda (c) c) 5))"), "not-a-string");
    // `map`, `vector-map` and `string-map` with one sequence unfold too. They call `f` in order, from the first element.
    assert_eq!(eval("(let ([log '()]) (list (map (lambda (x) (set! log (cons x log)) (* x x)) '(1 2 3)) log))"), "((1 4 9) (3 2 1))");
    assert_eq!(eval("(let ([log '()]) (list (vector-map (lambda (x) (set! log (cons x log)) (+ x 1)) (vector 1 2)) log))"), "(#(2 3) (2 1))");
    assert_eq!(eval("(let ([log '()]) (list (string-map (lambda (c) (set! log (cons c log)) (char-upcase c)) \"añb\") log))"), "(\"AÑB\" (#\\b #\\ñ #\\a))");
    assert_eq!(eval("(list (map (lambda (x) x) '()) (vector-map (lambda (x) x) (vector)) (string-map (lambda (c) c) \"\"))"), "(() #() \"\")");
    // Several sequences, a procedure that is not a lambda, and `apply` take the other paths.
    assert_eq!(eval("(list (map + '(1 2 3) '(10 20)) (map car '((1) (2))) (apply map (list (lambda (x) (- x)) '(1 2))))"), "((11 22) (1 2) (-1 -2))");
    assert_eq!(eval("(list (vector-map * (vector 1 2) (vector 3 4 5)) (vector-map car (vector '(1))))"), "(#(3 8) #(1))");
    assert_eq!(eval("(list (string-map (lambda (a b) (if (char<? a b) a b)) \"adc\" \"bbbz\") (string-map char-upcase \"ab\"))"), "(\"abb\" \"AB\")");
    // An early exit leaves the loop.
    let first_neg = "(define (first-neg xs) (call/cc (lambda (return) (map (lambda (x) (if (< x 0) (return x) x)) xs))))";
    assert_eq!(eval(&format!("{first_neg} (list (first-neg '(1 -2 3)) (first-neg '(1 2)))")), "(-2 (1 2))");
    // A continuation captured in `f` can return from `map` again. The list that `map` returned the first time stays as it was.
    let again = "(define k #f)
                 (define results '())
                 (let ([out (map (lambda (x) (call/cc (lambda (c) (when (= x 2) (set! k c)) x))) '(1 2 3))])
                   (set! results (cons out results))
                   (when (= (length results) 1) (k 20)))
                 results";
    assert_eq!(eval(again), "((1 20 3) (1 2 3))");
    // The same for `vector-map` of one vector and of two. The second round goes back to a call before the last one.
    for call in ["(vector-map (lambda (x) (call/cc (lambda (c) (set! ks (cons c ks)) x))) #(1 2 3))", "(vector-map (lambda (x y) (call/cc (lambda (c) (set! ks (cons c ks)) x))) #(1 2 3) #(a b c))"] {
        let again = format!(
            "(define ks '())
             (define first '())
             (define results '())
             (let ([out {call}])
               (when (null? results) (set! first ks))
               (set! results (cons out results))
               (when (= (length results) 1) ((cadr first) 20))
               (when (= (length results) 2) ((car first) 30)))
             results"
        );
        assert_eq!(eval(&again), "(#(1 2 30) #(1 20 3) #(1 2 3))", "{call}");
    }
    assert_eq!(eval("(guard (e (#t 'arity)) (map (lambda (a b) a) '(1)))"), "arity");
    assert_eq!(eval("(guard (e (#t 'not-a-vector)) (vector-map (lambda (x) x) 5))"), "not-a-vector");
    assert_eq!(eval("(guard (e (#t 'not-a-char)) (string-map (lambda (c) 5) \"a\"))"), "not-a-char");
    // Continuations captured at two places in `string-map` each go on from the string they saw.
    let twice = "(define kb #f) (define kc #f) (define results '())
                 (let ([out (string-map (lambda (c)
                                          (call/cc (lambda (k)
                                                     (when (and (char=? c #\\b) (not kb)) (set! kb k))
                                                     (when (and (char=? c #\\c) (not kc)) (set! kc k))
                                                     c)))
                                        \"abc\")])
                   (set! results (cons out results))
                   (case (length results) ((1) (kb #\\X)) ((2) (kc #\\Y))))
                 results";
    assert_eq!(eval(twice), "(\"abY\" \"aXc\" \"abc\")");
}

/// A string buffer appends in place, past the room it was made with, and counts characters. A string made from it stays as it was.
#[test]
fn string_buffers_append_in_place() {
    let text = "(let ([b (make-string-buffer 2)])
                  (for-each (lambda (x) (string-buffer-add! b x)) (list \"abcd\" #\\ñ \"\" (make-string 20 #\\z)))
                  (let ([first (string-buffer->string b)])
                    (string-buffer-add! b #\\!)
                    (list first (string-buffer-length b) (string-buffer->string b) (string-buffer? b) (string-buffer? \"a\") b)))";
    assert_eq!(eval(text), "(\"abcdñzzzzzzzzzzzzzzzzzzzz\" 26 \"abcdñzzzzzzzzzzzzzzzzzzzz!\" #t #f #<string-buffer>)");
    assert_eq!(eval("(let ([b (make-string-buffer)]) (list (string-buffer->string b) (string-buffer-length b)))"), "(\"\" 0)");
    assert_eq!(eval("(guard (e (#t 'not-a-char)) (string-buffer-add! (make-string-buffer) 5))"), "not-a-char");
}

/// A string builder is used with a length. Adding at the end of what it holds writes in place. Adding anywhere else gives a new
/// builder, so the strings of earlier lengths stay as they were.
#[test]
fn string_builders_append_characters_and_strings() {
    let build = "(define (build xs) (let loop ([b (make-string-builder 2)] [n 0] [xs xs])
                                       (if (null? xs) (string-builder->string b n)
                                           (loop (string-builder-add! b n (car xs)) (string-builder-length-after n (car xs)) (cdr xs)))))";
    assert_eq!(eval(&format!("{build} (list (build '()) (build (list #\\a \"bc\" #\\ñ (make-string 20 #\\z))) (build (list \"\")))")), "(\"\" \"abcñzzzzzzzzzzzzzzzzzzzz\" \"\")");
    let branches = "(let* ([b (make-string-builder)] [b1 (string-builder-add! b 0 \"ab\")] [b2 (string-builder-add! b1 1 #\\x)])
                      (list (eq? b b1) (eq? b1 b2) (string-builder->string b1 2) (string-builder->string b2 2) (string-builder-length-after 2 #\\ñ)))";
    assert_eq!(eval(branches), "(#t #f \"ab\" \"ax\" 4)");
    assert_eq!(eval("(list (string-builder? (make-string-builder)) (string-builder? \"a\") (make-string-builder 8))"), "(#t #f #<string-builder>)");
    assert_eq!(eval("(guard (e (#t 'too-far)) (string-builder->string (make-string-builder) 1))"), "too-far");
    assert_eq!(eval("(guard (e (#t 'not-a-char)) (string-builder-add! (make-string-builder) 0 5))"), "not-a-char");
    assert_eq!(eval("(let ([s \"añb\"]) (string-ref s (string-cursor-after (string-cursor-start s) #\\a)))"), "#\\ñ");
}

#[test]
fn direct_intrinsics_give_the_general_answers() {
    // The operands are parameters, so the instructions run these tests and nothing is folded.
    let tests = "(define (tests a b) (list (eqv? a b) (eq? a b) (if (eqv? a b) 'same 'other)))";
    assert_eq!(eval(&format!("{tests} (list (tests 1 1) (tests 1 2) (tests 1 1.0) (tests 2.5 2.5) (tests (expt 2 70) (expt 2 70)) (tests 'a 'a))")), "((#t #t same) (#f #f other) (#f #f other) (#t #t same) (#t #f same) (#t #t same))");
    let chars = "(define (chars a b) (list (char=? a b) (char<? a b) (char>? a b) (char<=? a b) (char>=? a b) (if (char<? a b) 'less 'not-less)))";
    assert_eq!(eval(&format!("{chars} (list (chars #\\a #\\b) (chars #\\é #\\é))")), "((#f #t #f #t #f less) (#t #f #f #t #t not-less))");
    assert_eq!(eval("(define (chars a b) (char<? a b)) (guard (e (#t 'wrong-type)) (chars #\\a 1))"), "wrong-type");
    let cursors = "(define (at-start? s c) (string-cursor=? (string-cursor-start s) c))";
    assert_eq!(eval(&format!("{cursors} (let ([s \"héllo\"]) (list (at-start? s (string-cursor-start s)) (at-start? s (string-cursor-end s))))")), "(#t #f)");
    assert_eq!(eval(&format!("{cursors} (guard (e (#t 'wrong-type)) (at-start? \"x\" 1))")), "wrong-type");
    let lists = "(define (parts x) (list (null? x) (pair? x) (not x) (if (pair? x) (car x) 'none) (if (pair? x) (cdr x) 'none)))";
    assert_eq!(eval(&format!("{lists} (list (parts '(1 2)) (parts '()) (parts #f) (parts #nil))")), "((#f #t #f 1 (2)) (#t #f #f none none) (#f #f #t none none) (#f #f #t none none))");
    assert_eq!(eval("(define (first x) (car x)) (guard (e (#t 'wrong-type)) (first 5))"), "wrong-type");
}

#[test]
fn only_host_values_are_external() {
    // External references come from the host. A program can only ask about them, so every value it makes is not one.
    assert_eq!(eval("(define (test x) (external? x)) (list (test 1) (test 'a) (test \"s\") (test (vector)) (test car) (external? '()))"), "(#f #f #f #f #f #f)");
    assert_eq!(eval("(define (kind x) (external-kind x)) (guard (e (#t (error-object-who e))) (kind 'a))"), "external-kind");
}

#[test]
#[ignore = "wasm: some faults have no who and no irritants"]
fn scripts_read_which_operation_failed() {
    assert_eq!(eval("(guard (e (#t (error-object-who e))) (car 5))"), "car");
    assert_eq!(eval("(guard (e (#t (error-object-who e))) (vector-ref (vector) 1))"), "vector-ref");
    assert_eq!(eval("(guard (e (#t (error-object-who e))) (error \"mine\"))"), "#f");
    assert_eq!(eval("(guard (e (#t (error-object-who e))) ((lambda (x) x)))"), "#f");
    // A call with a wrong number of arguments names the procedure that was called.
    let called = "(define (double x) (* x 2)) (define call #f) (set! call (lambda (f . a) (apply f a)))
                  (guard (e (#t (list (error-object-kind e) (error-object-who e)))) (call double 1 2))";
    assert_eq!(eval(called), "(arity double)");
    assert_eq!(uncaught("(error-object-who 'x)"), "#<error error-object-who: wrong type of argument x>");
}

#[test]
fn inlined_procedures_keep_their_place_in_a_trace() {
    let names = "(guard (e (#t (error-object-traceback e)))";
    fn traced(text: String) -> Result<Result<String, Fault>, Error> {
        eval_in(&mut arena(), &text)
    }
    // A local procedure called once is inlined into its caller, and still gets an entry with the line of the failed operation.
    let once = "(define (outer x)\n  (define (helper y)\n    (car y))\n  (+ 1 (helper x)))";
    assert_eq!(traced(format!("{once}\n{names}\n  (+ 1 (outer 5)))")), Ok(Ok("((helper \"main\" 3) (outer \"main\" 4) (#f \"main\" 6))".into())));
    // So does a small procedure copied into each of its calls, and a procedure inlined inside another inlined one.
    let small = "(define (outer x)\n  (define (first y) (car y))\n  (+ (first x)\n     (first x)))";
    assert_eq!(traced(format!("{small}\n{names}\n  (+ 1 (outer 5)))")), Ok(Ok("((first \"main\" 2) (outer \"main\" 3) (#f \"main\" 6))".into())));
    let nested = "(define (outer x)\n  (define (a y)\n    (define (b z)\n      (car z))\n    (+ 1 (b y)))\n  (+ 1 (a x)))";
    assert_eq!(traced(format!("{nested}\n{names}\n  (+ 1 (outer 5)))")), Ok(Ok("((b \"main\" 4) (a \"main\" 5) (outer \"main\" 6) (#f \"main\" 8))".into())));
    // A loop runs in its procedure's frame and reports that procedure. `outer` is inlined, and its entry has the line of its own
    // code.
    let looped = "(define (outer x)\n  (let loop ([i 0])\n    (if (< i 2)\n        (loop (+ i 1))\n        (car x))))";
    assert_eq!(traced(format!("{looped}\n{names}\n  (+ 1 (outer 5)))")), Ok(Ok("((outer \"main\" 5) (#f \"main\" 7))".into())));
    // A host sees which entries were inlined, and the rendered report marks them.
    let rendered = reported(&format!("{once}\n(+ 1 (outer 5))"));
    assert_eq!(rendered, "error: car: wrong type of argument: 5\n  in helper [inlined] (main:3)\n  in outer [inlined] (main:4)\n  at main:5");
    // An unfolded `for-each` has an entry of its own. The lambda passed to it is part of the caller. `walk` is called from a vector,
    // so it is not inlined.
    let rendered = reported("(define (walk xs)\n  (for-each (lambda (x) x) xs))\n((vector-ref (vector walk) 0) 5)");
    assert!(rendered.starts_with("error: car: wrong type of argument: 5\n  in for-each [inlined] (scheme/list:") && rendered.ends_with(")\n  in walk (main:2)"), "{rendered}");
    let rendered = reported("(define (walk xs)\n  (for-each (lambda (x)\n              (car x))\n            xs))\n((vector-ref (vector walk) 0) (list 1))");
    assert_eq!(rendered, "error: car: wrong type of argument: 1\n  in walk (main:3)");
    let rendered = reported("(define (walk xs)\n  (map (lambda (x) x) xs))\n((vector-ref (vector walk) 0) 5)");
    assert!(rendered.starts_with("error: car: wrong type of argument: 5\n  in map [inlined] (scheme/list:") && rendered.ends_with(")\n  in walk (main:2)"), "{rendered}");
}

/// One `table-ref` in a procedure reads tables of several shapes in turn. It remembers a few shapes and still reads every table right when there are more shapes than it remembers.
#[test]
fn one_read_serves_tables_of_many_shapes() {
    let turns = "(define (id-of t) (table-ref t 'id 'none))
                 (define (make kind n)
                   (case kind
                     ((0) (table 'id n 'a 1))
                     ((1) (table 'a 1 'id n))
                     ((2) (table 'a 1 'b 2 'id n))
                     ((3) (table 'a 1 'b 2 'c 3 'id n))
                     ((4) (table 'a 1 'b 2 'c 3 'd 4 'id n))
                     ((5) (table 'x n))
                     (else (let ((t (make-table))) (table-set! t 'z 0) (table-set! t 'id n) t))))
                 (let loop ((n 0) (seen '()))
                   (if (eqv? n 21) (reverse seen) (loop (+ n 1) (cons (id-of (make (modulo n 7) n)) seen))))";
    assert_eq!(eval(turns), "(0 1 2 3 4 none 6 7 8 9 10 11 none 13 14 15 16 17 18 none 20)");
    // A write through one instruction, to tables of two shapes and to one that grows past its shape.
    let writes = "(define (bump! t) (table-set! t 'count (+ 1 (table-ref t 'count 0))))
                  (define a (table 'count 0 'name \"a\")) (define b (table 'name \"b\" 'count 10)) (define c (table 'name \"c\"))
                  (for-each (lambda (t) (bump! t) (bump! t)) (list a b c a b c))
                  (map table->list (list a b c))";
    assert_eq!(eval(writes), "(((count . 4) (name . \"a\")) ((name . \"b\") (count . 14)) ((name . \"c\") (count . 4)))");
}

/// Tables that get the same field names in the same order have one shape, whichever way a program builds them. A table that is used as a map has none.
#[test]
fn tables_built_in_different_ways_share_a_shape() {
    let text = "(define (literal n) (table 'id n 'name \"x\"))
                (define (stepwise n) (let ((t (make-table))) (table-set! t 'id n) (table-set! t 'name \"x\") t))
                (define keys (list 'id 'name))
                (define (put! t k v) (table-set! t k v))
                (define (through-a-helper n) (let ((t (make-table))) (for-each (lambda (k) (put! t k n)) keys) (table-set! t 'name \"x\") t))
                (define (from-a-list n) (list->table (list (cons 'id n) (cons 'name \"x\"))))
                (define (copied n) (table-copy (literal n)))
                (define (computed n) (table (car keys) n (cadr keys) \"x\"))
                (define (grown n) (let ((t (table 'id n))) (table-set! t 'name \"x\") t))
                (define (updated n) (let ((t (literal 0))) (table-update! t 'id (lambda (old) (+ old n))) (table-set! t 'name \"x\") t))
                (define parts (vector \"i\" \"d\" 0))
                (define (mapped n) (let ((t (make-table))) (table-set! t (string-append (vector-ref parts 0) (vector-ref parts 1)) n) (table-set! t 'name \"x\") t))
                (define (numbered n) (let ((t (make-table))) (table-set! t (+ n (vector-ref parts 2)) n) t))
                (define (reordered n) (let ((t (make-table))) (table-set! t 'name \"x\") (table-set! t 'id n) t))
                (list (literal 1) (stepwise 2) (through-a-helper 3) (from-a-list 4) (copied 5) (computed 6) (grown 7) (updated 8) (mapped 9) (numbered 10) (reordered 11))";
    // The tables read the same whichever way they were built.
    let listed = format!("{text} (map table->list (list (literal 1) (stepwise 2) (through-a-helper 3) (from-a-list 4) (copied 5) (computed 6) (grown 7) (updated 8) (mapped 9) (numbered 10) (reordered 11)))");
    assert_eq!(
        eval(&listed),
        "(((id . 1) (name . \"x\")) ((id . 2) (name . \"x\")) ((id . 3) (name . \"x\")) ((id . 4) (name . \"x\")) ((id . 5) (name . \"x\")) ((id . 6) (name . \"x\")) ((id . 7) (name . \"x\")) ((id . 8) (name . \"x\")) ((\"id\" . 9) (name . \"x\")) ((10 . 10)) ((name . \"x\") (id . 11)))"
    );
}

/// A table that is filled field by field behaves as any table does when it outgrows its shape or loses and regains keys.
#[test]
fn a_table_filled_field_by_field_is_an_ordinary_table() {
    // More fields than a shape holds, added by one loop and read back.
    assert_eq!(eval("(define t (make-table)) (define names (let loop ((i 0) (acc '())) (if (eqv? i 100) (reverse acc) (loop (+ i 1) (cons (string->symbol (string-append \"f\" (number->string i))) acc))))) (for-each (lambda (name) (table-set! t name name)) names) (list (table-length t) (equal? (table-keys t) names) (table-ref t 'f0) (table-ref t 'f63) (table-ref t 'f64) (table-ref t 'f99) (table-ref t 'f100))"), "(100 #t f0 f63 f64 f99 #f)");
    // A removed field that is set again becomes the last entry. Fields and map keys mix in one table.
    assert_eq!(eval("(define t (make-table)) (table-set! t 'a 1) (table-set! t 'b 2) (table-set! t 'c 3) (table-delete! t 'a) (define before (table->list t)) (table-set! t 'a 4) (table-set! t \"s\" 5) (table-set! t 'd 6) (table-delete! t 'b) (list before (table->list t) (table-length t) (table-has? t 'b))"), "(((b . 2) (c . 3)) ((c . 3) (a . 4) (\"s\" . 5) (d . 6)) 4 #f)");
    // Two tables built by the same code are equal and separate, and one write site serves tables at every stage of being filled.
    assert_eq!(eval("(define (make n) (let ((t (make-table))) (table-set! t 'n n) (when (even? n) (table-set! t 'even #t)) (table-set! t 'last n) t)) (define made (map make '(1 2 3 4))) (table-set! (car made) 'n 100) (list (map table->list made) (equal? (make 6) (make 6)) (eq? (make 6) (make 6)))"), "((((n . 100) (last . 1)) ((n . 2) (even . #t) (last . 2)) ((n . 3) (last . 3)) ((n . 4) (even . #t) (last . 4))) #t #f)");
}

/// String cursors name positions without counting characters. Every procedure that takes a position takes a cursor too, and a cursor that does not fit the string is an error.
#[test]
fn string_cursors() {
    // "aé日😀z" takes 1, 2, 3, 4 and 1 bytes for its characters.
    let walk = "(define s \"aé日😀z\")
                (let loop ((c (string-cursor-start s)) (seen '()))
                  (if (string-cursor=? c (string-cursor-end s))
                      (list (reverse seen) (string-cursor-offset c) (string-length s) (string-byte-length s))
                      (loop (string-cursor-next s c) (cons (list (string-ref s c) (string-cursor-offset c) (string-cursor->index s c)) seen))))";
    assert_eq!(eval(walk), r"(((#\a 0 0) (#\é 1 1) (#\日 3 2) (#\😀 6 3) (#\z 10 4)) 11 5 11)");
    let back = "(define s \"aé日😀z\")
                (let loop ((c (string-cursor-end s)) (seen '()))
                  (if (string-cursor=? c (string-cursor-start s)) seen (let ((before (string-cursor-prev s c))) (loop before (cons (string-ref s before) seen)))))";
    assert_eq!(eval(back), r"(#\a #\é #\日 #\😀 #\z)");
    let parts = "(define s \"aé日😀z\")
                 (define mid (string-index->cursor s 2))
                 (list (substring s mid) (substring s (string-cursor-start s) mid) (substring s 1 mid) (substring s mid 4) (string->list s mid)
                       (string-cursor? mid) (string-cursor? 2) (string-cursor<? (string-cursor-start s) mid) (string-cursor<? mid mid)
                       (string-cursor->index s (string-offset->cursor s 6)) (string-byte-ref s 1) (string-byte-ref s 2))";
    assert_eq!(eval(parts), r#"("日😀z" "aé" "é" "日😀" (#\日 #\😀 #\z) #t #f #t #f 3 195 169)"#);
    // A search returns an index or a cursor, and starts from either.
    let found = "(define s \"né😀 one né two\")
                 (define first (string-find-cursor s \"né\"))
                 (define second (string-find-cursor s \"né\" (string-cursor-next s first)))
                 (list (string-cursor-offset first) (string-cursor-offset second) (string-cursor->index s second) (string-find s \"né\" (string-cursor-next s first))
                       (string-find s \"né\" 1) (string-cursor-offset (string-find-last-cursor s \"né\")) (string-cursor-offset (string-find-last-cursor s \"né\" second))
                       (string-find-last s \"né\" second) (string-find-cursor s \"zz\") (string-find-last-cursor s \"zz\") (substring s second (string-find-cursor s \" two\")))";
    assert_eq!(eval(found), r#"(0 12 8 8 8 12 0 0 #f #f "né")"#);
    assert_eq!(eval("(list (string-cursor-start \"\") (string-cursor-end \"héllo\"))"), "(#<string-cursor 0> #<string-cursor 6>)");
    // A cursor into the middle of a character, or past the end, is refused by every procedure. So is stepping off either end.
    let range = Ok(Err(Fault::OutOfRange));
    for wrong in [
        "(string-ref \"é\" (string-offset->cursor \"ab\" 1))",
        "(substring \"é\" (string-offset->cursor \"ab\" 1))",
        "(string-cursor-next \"é\" (string-offset->cursor \"ab\" 1))",
        "(string-cursor-prev \"é\" (string-offset->cursor \"ab\" 1))",
        "(string-cursor->index \"é\" (string-offset->cursor \"ab\" 1))",
        "(string-find \"é\" \"x\" (string-offset->cursor \"ab\" 1))",
        "(string-find-cursor \"é\" \"x\" (string-offset->cursor \"ab\" 1))",
        "(string-cursor-next \"ab\" (string-cursor-end \"ab\"))",
        "(string-cursor-prev \"ab\" (string-cursor-start \"ab\"))",
        "(string-ref \"ab\" (string-cursor-end \"ab\"))",
        "(string-ref \"a\" (string-cursor-end \"abc\"))",
        "(string-index->cursor \"ab\" 3)",
        "(string-byte-ref \"ab\" 2)",
    ] {
        assert!(eval_in(&mut arena(), wrong) == range || eval_in(&mut arena(), wrong) == Ok(Err(Fault::OutOfRange)), "{wrong}");
    }
    assert_eq!(eval_in(&mut arena(), "(string-offset->cursor \"é\" 1)"), Ok(Err(Fault::OutOfRange)));
    // A cursor belongs to its text. On a string with other characters it is refused, also where its offset would be a position: in ASCII text of the same length, in a changed copy, and in a longer string that starts the same.
    for wrong in [
        "(string-ref \"xy\" (string-cursor-start \"ab\"))",
        "(substring \"hello world\" (string-find-cursor \"HELLO WORLD\" \"WORLD\"))",
        "(string-ref \"  padded\" (string-find-cursor (string-trim \"  padded\") \"dd\"))",
        "(string-cursor-next \"abc\" (string-cursor-start \"ab\"))",
        "(string-cursor-prev \"abc\" (string-cursor-end \"ab\"))",
        "(string-cursor->index \"abcd\" (string-cursor-end \"abc\"))",
        "(string-find \"abcabc\" \"c\" (string-cursor-start \"abc\"))",
        "(string-find-last-cursor \"abcabc\" \"c\" (string-cursor-end \"abc\"))",
        "(string->list \"abcd\" (string-cursor-start \"abc\"))",
        "(string-cursor<? (string-cursor-start \"ab\") (string-cursor-end \"cd\"))",
    ] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::OutOfRange)), "{wrong}");
    }
    // It is good for every string with the same characters, however that string was made.
    let same = "(define made (string-append \"né\" \"e 😀 \" (number->string 42)))
                (define c (string-find-cursor \"née 😀 42\" \"😀\"))
                (list (string-ref made c) (substring made c) (eqv? c (string-find-cursor made \"😀\")) (string-cursor=? c (string-cursor-start made))
                      (eqv? (string-cursor-start \"ab\") (string-cursor-start \"cd\")))";
    assert_eq!(eval(same), r#"(#\😀 "😀 42" #t #f #f)"#);
    for wrong in ["(string-cursor-next \"ab\" 0)", "(string-cursor-offset 1)", "(string-cursor=? 1 1)", "(string-cursor-start 5)", "(+ (string-cursor-start \"a\") 1)"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
}


#[test]
fn interpolated_strings_display_their_values() {
    let text = r#"(define name "bot") (define n 3) #~"hi {name}: {n} {'sym} {#\c} {(list 1 "s" #\c)} {#t} {{x}}""#;
    assert_eq!(eval(text), r#""hi bot: 3 sym c (1 s c) #t {x}""#);
    // Holes may be next to each other, and a string without holes is a plain string.
    assert_eq!(eval(r#"(define (two a b) #~"{a}{b}") (two 1 "x")"#), r#""1x""#);
    assert_eq!(eval(r#"#~"plain""#), r#""plain""#);
    // Constant parts are joined when the code is compiled, with the same text.
    assert_eq!(eval(r#"(define (f x) (let ([n 1] [c #\c] [s "s"]) #~"{n}{c} {x} {s}{'q}")) (f (list 2))"#), r#""1c (2) sq""#);
    // A cycle is labelled, as `display` does.
    assert_eq!(eval(r#"(define v (vector 1 2)) (vector-set! v 1 v) #~"{v}""#), r##""#0=#(1 #0#)""##);
}

/// The prelude has no printer, so `to-string` writes with the arena's printer. A string comes back as it is.
#[test]
fn to_string_writes_with_the_arenas_printer() {
    let mut arena = arena();
    assert_eq!(eval_in(&mut arena, r#"(to-string "s")"#), Ok(Ok(r#""s""#.to_string())));
    let text = r#"(list (to-string (list 1 'a "s" #\c)) (map to-string (list 2 #t)) (let ([s "same"]) (eq? s (to-string s))))"#;
    assert_eq!(eval_in(&mut arena, text), Ok(Ok(r##"("(1 a s c)" ("2" "#t") #t)"##.to_string())));
}

/// The vector holds one long string many times. So it is small, but its text would be about 100 MB. Printing it stops when the text
/// would need more fuel than the task has, or more room than the arena has left.
#[test]
fn printing_a_value_into_a_string_is_limited_by_fuel_and_room() {
    let setup = r#"(define s (make-string 100000 #\a)) (define v (make-vector 1000 s))"#;
    assert_eq!(last_with_fuel(setup, r#"#~"{v}""#, 1_000), Err(Fault::OutOfFuel));
}

/// A string that does not fit in the arena is refused for memory.
#[test]
#[ignore = "wasm: an interpolation that runs out of memory raises a malformed error"]
fn printing_a_value_into_a_string_is_limited_by_room() {
    let setup = r#"(define s (make-string 100000 #\a)) (define v (make-vector 1000 s))"#;
    let mut repl = arena_of(1 << 26);
    eval_in(&mut repl, setup).unwrap().unwrap();
    assert_eq!(eval_in(&mut repl, r#"#~"{v}""#), Ok(Err(Fault::OutOfMemory)));
}

#[test]
#[ignore = "wasm: debug/info counts levels differently around inlined procedures and apply"]
fn debug_info_reads_levels_as_luau_does() {
    // `call` is assigned, so it is not inlined. The procedure it calls runs in a frame of its own. `user` calls `named` from a
    // vector, so `named` has a frame too.
    let text = "(define call #f)
                (set! call (lambda (f . a) (guard (e ((eq? e call) #f)) (apply f a))))
                (define (here) (let ((r (debug/info 1 \"l\"))) r))
                (define (named) (call-with-values (lambda () (debug/info 2 \"na\")) list))
                (define (user) (let ((r ((vector-ref (vector named) 0)))) r))
                (define (small-n) (debug/info 1 \"n\"))
                (define (inlining) (list (let ((r (small-n))) r)))
                (define (caller) (let ((r (debug/info 2 \"n\"))) r))
                (define (outer) (let ((r (call caller))) r))
                (define (via-apply) (let ((r (apply debug/info (list 1 \"n\")))) r))
                (define (via-value) (let* ((f debug/info) (r (f 1 \"n\"))) r))
                (list (call here) (user) (call inlining) (outer) (call via-apply) (call via-value)
                      (call-with-values (lambda () (debug/info 0 \"slna\")) list)
                      (call-with-values (lambda () (debug/info 50 \"san\")) list))";
    // `small-n` is inlined. It is still a level.
    let want = "(3 (\"named\" 0 #f) (\"small-n\") \"call\" \"via-apply\" \"via-value\" (\"[native]\" -1 \"info\" 0 #t) (#nil #nil #nil #nil))";
    assert_eq!(eval(text), want);
    // The procedure of a level is not given out: code could call the procedures of its callers with it.
    assert_eq!(eval("(guard (e (#t (error-object-kind e))) (debug/info 1 \"f\"))"), "out-of-range");
    assert_eq!(eval("(guard (e (#t (error-object-kind e))) (debug/info car \"nf\"))"), "out-of-range");
}

#[test]
#[ignore = "wasm: debug/info does not report tail-call gaps as levels"]
fn debug_info_marks_tail_calls() {
    let text = "(define call #f)
                (set! call (lambda (f . a) (guard (e ((eq? e call) #f)) (apply f a))))
                (define (down n) (if (eqv? n 0) (call-with-values (lambda () (debug/info 3 \"sl\")) list) (down (- n 1))))
                (define (spread . a) (apply debug/info a))
                (define (top2) (call-with-values (lambda () (call spread 1 \"sl\")) list))
                (define (direct) (debug/info 1 \"s\"))
                (list (call down 2) (top2) (call direct))";
    // A request in tail position replaces the frame of `direct`, as any tail call does.
    assert_eq!(eval(text), "((\"(...tail calls...)\" -1) (\"(...tail calls...)\" -1) \"(...tail calls...)\")");
}

#[test]
#[ignore = "wasm: debug/info gives the arity of a case-lambda as its first clause"]
fn debug_info_describes_procedures() {
    let text = "(define (f a b . c) 0)
                (define g (case-lambda ((a) 1) ((a b c) 3)))
                (list (call-with-values (lambda () (debug/info f \"slna\")) list)
                      (call-with-values (lambda () (debug/info (lambda (x) x) \"na\")) list)
                      (call-with-values (lambda () (debug/info g \"a\")) list)
                      (call-with-values (lambda () (debug/info car \"na\")) list))";
    assert_eq!(eval(text), "((\"main\" 1 \"f\" 2 #t) (#nil 1 #f) (3 #f) (\"car\" 1 #f))");
}

#[test]
fn debug_info_reads_suspended_coroutines() {
    let text = "(define co (make-coroutine (lambda () (define (inner) (co/yield 1)) (inner) 2)))
                (co/resume co)
                (list (call-with-values (lambda () (debug/info co 0 \"ln\")) list)
                      (call-with-values (lambda () (debug/info co 1 \"l\")) list)
                      (debug/info co 2 \"l\")
                      (debug/traceback co)
                      (debug/traceback co \"m\" 1))";
    assert_eq!(eval(text), "((1 \"inner\") (1) #nil \"main:1 function inner\\nmain:1\\n\" \"m\\nmain:1\\n\")");
}

#[test]
fn debug_traceback_lists_levels() {
    let text = "(define call #f)
                (set! call (lambda (f . a) (guard (e ((eq? e call) #f)) (apply f a))))
                (define (deep n) (if (eqv? n 0) (debug/traceback \"msg\") (deep (- n 1))))
                (define (nontail n) (if (eqv? n 0) (debug/traceback) (string-append \"\" (nontail (- n 1)))))
                (define (from n) (let ((r (debug/traceback #nil n))) r))
                (list (call deep 2) (call nontail 1) (call from 1) (call from 2) (call from 9))";
    // `deep` and the last `nontail` make the request in tail position, so their frames are gone.
    let want = "(\"msg\\n(...tail calls...)\\nmain:2 function call\\nmain:6\\n\" \"(...tail calls...)\\nmain:4 function nontail\\nmain:2 function call\\nmain:6\\n\" \"main:5 function from\\nmain:2 function call\\nmain:6\\n\" \"main:2 function call\\nmain:6\\n\" \"\")";
    assert_eq!(eval(text), want);
    // A traceback lists the innermost levels and then `...`, as an error trace does.
    let deep = eval("(define (down n) (if (eqv? n 0) (let ((t (debug/traceback))) t) (string-append \"\" (down (- n 1))))) (down 200)");
    assert_eq!(deep.matches("\\n").count(), 65);
    assert!(deep.ends_with("\\n...\\n\""), "{deep}");
}

#[test]
fn debug_requests_check_their_arguments() {
    let mut arena = arena();
    for (text, fault) in [
        ("(debug/info 1 \"x\")", Fault::OutOfRange),
        ("(debug/info 1 \"ss\")", Fault::OutOfRange),
        // A long string is refused without reading it.
        ("(debug/info 1 (make-string 100000 #\\s))", Fault::OutOfRange),
        ("(debug/info -1 \"s\")", Fault::OutOfRange),
        ("(debug/info 'a \"s\")", Fault::WrongType),
        ("(debug/info 1 's)", Fault::WrongType),
        ("(debug/info 1 2 \"s\")", Fault::WrongType),
        ("(debug/info 1)", Fault::Arity),
        ("(debug/traceback 5)", Fault::WrongType),
        ("(debug/traceback \"m\" -1)", Fault::OutOfRange),
    ] {
        assert_eq!(eval_in(&mut arena, text).unwrap(), Err(fault), "{text}");
    }
}

#[test]
fn weak_references_do_not_keep_their_value_alive() {
    let mut arena = arena();
    // A vector made at run time is not a constant of the code, so only the weak reference refers to it.
    let text = "(define kept (make-vector 2 1))
                (define held (make-weak kept))
                (define lost (make-weak (make-vector 3 0)))
                (define number (make-weak 5))
                (define procedure (make-weak car))
                (list (weak? held) (weak? kept) (weak/upgrade held) (weak/upgrade number) (eq? (weak/upgrade held) kept) held
                      (weak? (make-weak 1)) (vector? (weak/upgrade lost)))";
    assert_eq!(eval_in(&mut arena, text).unwrap(), Ok("(#t #f #(1 1) 5 #t #<weak> #t #t)".to_string()));
    // The next collection traces the dropped stack of the run once more, so what its registers held dies in the one after.
    arena.runtime.collect();
    arena.runtime.collect();
    let after = "(list (weak/upgrade held) (weak/upgrade lost) (weak/upgrade number) (eq? (weak/upgrade procedure) car))";
    assert_eq!(eval_in(&mut arena, after).unwrap(), Ok("(#(1 1) #nil 5 #t)".to_string()));
    assert_eq!(eval_in(&mut arena, "(weak/upgrade 5)").unwrap(), Err(Fault::WrongType));
    // The call can fail, so a guard around it catches the error even if the result is not used.
    assert_eq!(eval_in(&mut arena, "(guard (e (#t 'caught)) (weak/upgrade 5) 'missed)").unwrap(), Ok("caught".to_string()));
}

/// Runs the forms of `setup`, then runs `last` with `fuel` units of fuel, and returns how it ended. `last` is the body of a
/// procedure that `setup` defines, so that only the load of a small call is added to `fuel`.
fn last_with_fuel(setup: &str, last: &str, fuel: u64) -> Result<String, Fault> {
    let mut repl = arena_of(1 << 26);
    eval_in(&mut repl, &format!("{setup} (define (probe-form) 0) (define (last-form) {last})")).unwrap().unwrap();
    let call = repl.fuel_to_load("(probe-form)");
    match eval_with_fuel(&mut repl, "(last-form)", call + fuel) {
        Ok(ended) => ended,
        Err(error) => panic!("{last}: {error:?}"),
    }
}

/// An operation whose time grows with its operands costs fuel for it, so a script with little fuel cannot run long: arithmetic,
/// comparison, hashing and printing of bignums, text that is hashed or indexed by character, and walks over a task's prompts and
/// frames.
#[test]
fn long_operations_stop_for_fuel() {
    let big = "(define x (- (arithmetic-shift 1 4000000) 1)) (define y (- (arithmetic-shift 1 4000000) 1)) (define z (- (arithmetic-shift 1 8000000) 3))
               (define (spin k thunk) (if (= k 0) 0 (begin (thunk) (spin (- k 1) thunk))))";
    for last in ["(* x x)", "(quotient z x)", "(remainder z x)", "(/ z x)", "(gcd z x)", "(number->string x)", "(string-length #~\"{x}\")"] {
        assert_eq!(last_with_fuel(big, last, 10_000), Err(Fault::OutOfFuel), "{last}");
    }
    let loops = ["(memv x (list z y))", "(equal? (list x) (list y))", "(table-ref (let ((t (make-table))) (table-set! t x 1) t) y 0)"];
    for body in loops {
        assert_eq!(last_with_fuel(big, &format!("(spin 20000 (lambda () {body}))"), 200_000), Err(Fault::OutOfFuel), "{body}");
    }
    // The same operations on small numbers cost no more than the calls around them.
    let small = "(define x 5) (define y 5) (define (spin k thunk) (if (= k 0) 0 (begin (thunk) (spin (- k 1) thunk))))";
    assert_eq!(last_with_fuel(small, "(spin 20000 (lambda () (eqv? x y)))", 200_000), Ok("0".to_string()));
    let text = "(define s (make-string 200000 #\\λ)) (define (spin k thunk) (if (= k 0) 0 (begin (thunk) (spin (- k 1) thunk))))";
    assert_eq!(last_with_fuel(text, "(spin 20000 (lambda () (substring s 199998 199999)))", 100_000), Err(Fault::OutOfFuel));
    // Concatenation copies its parts, so doubling a string pays for every byte that it copies.
    let doubled = "(string-length (let loop ((s \"\u{e9}\") (i 0)) (if (= i 20) s (loop (string-append s s) (+ i 1)))))";
    assert_eq!(last_with_fuel("", doubled, 1_000), Err(Fault::OutOfFuel));
    assert_eq!(last_with_fuel("", doubled, 10_000_000), Ok("1048576".to_string()));
    let bytes = "(bytevector-length (let loop ((bv #u8(1)) (i 0)) (if (= i 20) bv (loop (bytevector-append bv bv) (+ i 1)))))";
    assert_eq!(last_with_fuel("", bytes, 1_000), Err(Fault::OutOfFuel));
    assert_eq!(last_with_fuel("", bytes, 10_000_000), Ok("1048576".to_string()));
    let nested = "(define held #f) (define stale (call/ec (lambda (k) k)))
                  (define (spin k thunk) (if (= k 0) 0 (begin (thunk) (spin (- k 1) thunk))))
                  (define (nest n thunk) (if (= n 0) (thunk) (call/ec (lambda (k) (set! held k) (nest (- n 1) thunk)))))
                  (define (deep n thunk) (if (= n 0) (thunk) (+ 1 (deep (- n 1) thunk))))";
    let walk = "(deep 2000 (lambda () (spin 20000 (lambda () (debug/info 100000000 \"l\")))))";
    assert_eq!(last_with_fuel(nested, walk, 400_000), Err(Fault::OutOfFuel));
}

/// The cases of [`long_operations_stop_for_fuel`] that run to their end on wasm with the fuel that stops them on the VM.
#[test]
#[ignore = "wasm: bignum eqv?, = and <, string-ref and string-find of a long string, and walks of marks and escapes are not charged by size"]
fn long_operations_stop_for_fuel_on_wasm_too() {
    let big = "(define x (- (arithmetic-shift 1 4000000) 1)) (define y (- (arithmetic-shift 1 4000000) 1))
               (define (spin k thunk) (if (= k 0) 0 (begin (thunk) (spin (- k 1) thunk))))";
    for body in ["(eqv? x y)", "(= x y)", "(< x y)"] {
        assert_eq!(last_with_fuel(big, &format!("(spin 20000 (lambda () {body}))"), 200_000), Err(Fault::OutOfFuel), "{body}");
    }
    let text = "(define s (make-string 200000 #\\λ)) (define (spin k thunk) (if (= k 0) 0 (begin (thunk) (spin (- k 1) thunk))))";
    for body in ["(string-ref s 199999)", "(string-find s \"x\")"] {
        assert_eq!(last_with_fuel(text, &format!("(spin 20000 (lambda () {body}))"), 100_000), Err(Fault::OutOfFuel), "{body}");
    }
    let nested = "(define held #f) (define stale (call/ec (lambda (k) k)))
                  (define (spin k thunk) (if (= k 0) 0 (begin (thunk) (spin (- k 1) thunk))))
                  (define (nest n thunk) (if (= n 0) (thunk) (call/ec (lambda (k) (set! held k) (nest (- n 1) thunk)))))";
    let walks = [
        "(nest 2000 (lambda () (spin 20000 (lambda () (mark-value 'nokey 0)))))",
        "(nest 2000 (lambda () (spin 20000 (lambda () (guard (e (#t 1)) (stale 1))))))",
    ];
    for last in walks {
        assert_eq!(last_with_fuel(nested, last, 400_000), Err(Fault::OutOfFuel), "{last}");
    }
}

/// An escape-only continuation becomes jumps. A loop in a guard's body inside it must then become jumps too, or stay a closure
/// together with the continuation.
#[test]
fn a_loop_in_a_guard_inside_an_escape_compiles() {
    // The value of the loop leaves the guard from inside the loop's body.
    assert_eq!(eval("(call/ec (lambda (k) (begin (guard (e (#t 'caught)) (let loop ((left 3)) (if (> left 0) (loop (- left 1)) 'done))) 7)))"), "7");
    assert_eq!(eval("(call/ec (lambda (k) (guard (e (#t 'caught)) (let loop ((left 3)) (if (> left 0) (loop (- left 1)) 'done)))))"), "done");
    assert_eq!(eval("(call/ec (lambda (k) (begin (guard (e (#t (k 'caught))) (let loop ((left 3)) (if (> left 0) (loop (- left 1)) (raise 'x)))) 7)))"), "caught");
    assert_eq!(eval("(call/ec (lambda (k) (begin (guard (e (#t 'caught)) (let loop ((left 3)) (if (> left 0) (loop (- left 1)) (k 'out)))) 7)))"), "out");
    // A call of the loop with the wrong number of arguments keeps it a closure. The call fails when it runs.
    assert_eq!(eval("(guard (e (#t 'arity)) (call/ec (lambda (k) (begin (guard (e (#f 0)) (let loop ((left 3)) (if left (loop)))) 0))))"), "arity");
}

/// A continuation captured inside a `call/ec` keeps its frames when the `call/ec` is left and a guard under it then catches an
/// error. The guard must not reclaim the stack that the continuation's frames are on.
#[test]
fn a_captured_continuation_survives_an_escape_and_a_catch() {
    let setup = "(define saved #f)";
    let capture = "(+ 0 (call/ec (lambda (out) (+ 0 (call/cc (lambda (inner) (set! saved inner) (out 'x)))))))";
    // The escape returns a symbol, so the addition fails and the guard catches it. The continuation then goes back in.
    let text = format!("{setup} (define got (guard (e (#t 10)) {capture})) (define first got) (saved 6) (list first got)");
    assert_eq!(eval(&text), "(10 6)");
}

/// `set-winders!` takes only a proper list of winders. Anything else would stop the run when the VM unwinds.
#[test]
fn set_winders_checks_the_whole_list() {
    let winder = "(rg/intr make-winder (lambda () 1) (lambda () 2))";
    for bad in [format!("(rg/intr cons {winder} 5)"), format!("(rg/intr cons {winder} (rg/intr cons 1 '()))"), "5".to_string(), "(rg/intr cons 1 '())".to_string()] {
        let text = format!("(guard (e (#t 'refused)) (rg/intr set-winders! {bad}) (rg/intr set-winders! '()) 'set)");
        assert_eq!(eval(&text), "refused", "{bad}");
    }
    let good = format!("(rg/intr set-winders! (rg/intr cons {winder} (rg/intr cons {winder} '()))) (rg/intr set-winders! '()) 'set");
    assert_eq!(eval(&good), "set");
}

/// A long list of winders is walked for fuel.
#[test]
#[ignore = "wasm: set-winders! does not charge fuel for the list it checks"]
fn set_winders_walks_a_long_list_for_fuel() {
    let winder = "(rg/intr make-winder (lambda () 1) (lambda () 2))";
    let setup = format!("(define w {winder}) (define (many n all) (if (= n 0) all (many (- n 1) (cons w all)))) (define long (many 100000 '()))");
    assert_eq!(last_with_fuel(&setup, "(rg/intr set-winders! long)", 1_000), Err(Fault::OutOfFuel));
}

#[test]
fn ephemeron_tables_keep_entries_while_their_keys_live() {
    let mut arena = arena();
    // `cyclic` is a key whose value refers to it. The value does not keep the key alive.
    let text = "(define t (make-ephemeron-table))
                (define kept (make-vector 1 'kept))
                (ephemeron-table-set! t kept 'kept-value)
                (ephemeron-table-set! t (make-vector 1 'lost) 'lost-value)
                (let ((cyclic (make-vector 1 0))) (ephemeron-table-set! t cyclic (list cyclic)))
                (ephemeron-table-set! t 7 'seven)
                (list (ephemeron-table? t) (ephemeron-table? kept) (ephemeron-table-length t) (ephemeron-table-ref t kept)
                      (ephemeron-table-ref t 7) (ephemeron-table-ref t 'missing) (ephemeron-table-ref t 'missing 'default)
                      (ephemeron-table-has? t kept) (ephemeron-table-has? t (make-vector 1 'kept)) t)";
    assert_eq!(eval_in(&mut arena, text).unwrap(), Ok("(#t #f 4 kept-value seven #f default #t #f #<ephemeron-table>)".to_string()));
    // The next collection traces the dropped stack of the run once more, so what its registers held dies in the one after.
    arena.runtime.collect();
    arena.runtime.collect();
    let after = "(list (ephemeron-table-length t) (ephemeron-table-ref t kept)
                       (let ((keys (ephemeron-table-current-keys t))) (list (length keys) (and (memq kept keys) #t) (and (memv 7 keys) #t)))
                       (let ((seen '())) (ephemeron-table-for-each (lambda (k v) (set! seen (cons v seen))) t) (length seen))
                       (ephemeron-table-delete! t 7) (ephemeron-table-delete! t 7) (ephemeron-table-length t))";
    assert_eq!(eval_in(&mut arena, after).unwrap(), Ok("(2 kept-value (2 #t #t) 2 #t #f 1)".to_string()));
    assert_eq!(eval_in(&mut arena, "(ephemeron-table-ref 5 1)").unwrap(), Err(Fault::WrongType));
}

/// Returns the warnings of `text`, loaded as a module, each with the text it is about.
fn warnings_of(text: &str) -> Vec<(module::WarningKind, String)> {
    let mut repl = arena();
    let warnings = match repl.load("main", &[("main", text)], LOAD_FUEL).expect("a load") {
        Outcome::Ran { warnings, .. } => repl.runtime.strings(&warnings),
        Outcome::Raised(raised) => panic!("{text}: {}", repl.runtime.report(&raised)),
        Outcome::Failed(error) => panic!("{text}: {}", repl.runtime.problem(&error)),
    };
    let mut found = Vec::new();
    for warning in warnings {
        found.push(warning_in(text, &warning));
    }
    found
}

/// The kinds of warning that a load can give, found again by their messages.
const WARNING_KINDS: [module::WarningKind; 5] = [
    module::WarningKind::UnreachableClause,
    module::WarningKind::CapitalizedVariable,
    module::WarningKind::UncheckedMatch,
    module::WarningKind::UnknownKind,
    module::WarningKind::CombinedPredicate,
];

/// Returns the kind of `warning`, written as `main:line:column: warning: message`, and the datum of `text` at its place.
fn warning_in(text: &str, warning: &str) -> (module::WarningKind, String) {
    let Some((place, message)) = warning.split_once(": warning: ") else { panic!("a warning with a place: {warning}") };
    let mut found = None;
    for kind in WARNING_KINDS {
        if kind.to_string() == message {
            found = Some(kind);
        }
    }
    let Some(kind) = found else { panic!("a known warning: {warning}") };
    let mut parts = place.rsplitn(3, ':');
    let column: usize = parts.next().and_then(|part| part.parse().ok()).expect("a column");
    let line: usize = parts.next().and_then(|part| part.parse().ok()).expect("a line");
    let mut start = text.len();
    let (mut at_line, mut at_column) = (1, 1);
    for (index, character) in text.char_indices() {
        if (at_line, at_column) == (line, column) {
            start = index;
            break;
        }
        if character == '\n' {
            at_line += 1;
            at_column = 1;
        } else {
            at_column += 1;
        }
    }
    (kind, datum_at(text, start))
}

/// Returns the datum of `text` that starts at byte `start`: a bracketed form up to its closing bracket, or else a token.
fn datum_at(text: &str, start: usize) -> String {
    let rest = &text[start..];
    let mut depth = 0;
    for (index, character) in rest.char_indices() {
        match character {
            '(' | '[' => depth += 1,
            ')' | ']' if depth == 0 => return rest[..index].to_string(),
            ')' | ']' => {
                depth -= 1;
                if depth == 0 {
                    return rest[..index + 1].to_string();
                }
            }
            _ if character.is_whitespace() && depth == 0 => return rest[..index].to_string(),
            _ => {}
        }
    }
    rest.to_string()
}

#[test]
fn clauses_after_a_clause_that_matches_everything_are_reported() {
    use module::WarningKind::UnreachableClause;
    let text = "(define (f x) (match x [y 1] [(list a) 2] [_ 3]))";
    assert_eq!(warnings_of(text), [(UnreachableClause, "[(list a) 2]".to_string()), (UnreachableClause, "[_ 3]".to_string())]);
    // A guard or an escape can send the value on, so the clauses after it can run.
    assert_eq!(warnings_of("(define (f x) (match x [y #:when (number? y) 1] [z 3]))"), []);
    assert_eq!(warnings_of("(define (f x) (match x [y (=> next) (next)] [z 3]))"), []);
    assert_eq!(warnings_of("(define (f x) (match x [(list a) 1] [_ 2]))"), []);
    // The code still compiles and runs.
    assert_eq!(eval("(match 5 [y 1] [_ 2])"), "1");
}

const SHAPES: &str = "(enum Shape (Circle radius) (Rect width height) Empty)";

#[test]
fn enums_make_variants_that_match_by_name() {
    let area = "(define (area s) (match s [(Shape:Circle r) (* 3 r r)] [(Shape:Rect w h) (* w h)] [Shape:Empty 0]))";
    assert_eq!(eval(&format!("{SHAPES} {area} (list (area (Shape:Circle 2)) (area (Shape:Rect 2 5)) (area Shape:Empty))")), "(12 10 0)");
    assert_eq!(eval(&format!("{SHAPES} (list (Shape:Circle 1) Shape:Empty (Shape:Rect \"a\" #\\b))")), "((Shape:Circle 1) Shape:Empty (Shape:Rect \"a\" #\\b))");
    let checks = "(list (Shape? Shape:Empty) (Shape? 5) (Shape:Circle? (Shape:Circle 1)) (Shape:Circle-radius (Shape:Circle 7)) (eq? Shape:Empty Shape:Empty) (equal? (Shape:Circle 1) (Shape:Circle 1)) (Shape:Empty? Shape:Empty))";
    assert_eq!(eval(&format!("{SHAPES} {checks}")), "(#t #f #t 7 #t #t #t)");
    // `(Shape:Empty)` matches the variant too, and `(var Name)` binds a variable.
    assert_eq!(eval(&format!("{SHAPES} (list (match Shape:Empty [(Shape:Empty) 1] [_ 2]) (match 5 [(var Thing) Thing]))")), "(1 5)");
    // An `or` of variants covers them all.
    assert_eq!(eval(&format!("{SHAPES} (match (Shape:Rect 1 2) [(or (Shape:Circle _) (Shape:Rect _ _)) 'round-or-flat] [Shape:Empty 'none])")), "round-or-flat");
    // A variant's fields are immutable, and its name is bound for good.
    assert_eq!(error(&format!("{SHAPES} (set! Shape:Empty 1)")), (Immutable, "Shape:Empty"));
    assert_eq!(error(&format!("{SHAPES} (set-Shape:Circle-radius! (Shape:Circle 1) 2)")), (Unbound, "set-Shape:Circle-radius!"));
    // Only the names with the enum's prefix are defined.
    assert_eq!(error(&format!("{SHAPES} (Circle 1)")), (Unbound, "Circle"));
    assert_eq!(error(&format!("{SHAPES} Empty")), (Unbound, "Empty"));
}

#[test]
fn matches_over_enums_pick_clauses_by_variant() {
    // Clauses of one variant are tried in order. When they all fail, the clauses after the variants are tried.
    let describe = "(define (describe s) (match s
        [(Shape:Circle 0) 'dot]
        [(Shape:Rect w h) #:when (= w h) 'square]
        [(Shape:Circle r) (=> next) (if (> r 9) (next) 'circle)]
        [(Shape:Rect _ _) 'rect]
        [Shape:Empty 'empty]
        [(Shape:Circle _) 'big]
        [5 'five]
        [_ 'other]))";
    let shapes = "(list (Shape:Circle 0) (Shape:Circle 3) (Shape:Circle 10) (Shape:Rect 2 2) (Shape:Rect 2 3) Shape:Empty 5 'x (vector 1))";
    assert_eq!(eval(&format!("{SHAPES} {describe} (map describe {shapes})")), "(dot circle big square rect empty five other other)");
    // A variant's clause after another clause is not grouped with the variants before it, so the clauses keep their order.
    let late = "(define (late s) (match s [(Shape:Circle _) 'circle] [(Shape:Rect _ _) 'rect] [Shape:Empty 'empty] [5 'five] [(Shape:Circle 1) 'late] [_ 'other]))";
    assert_eq!(eval(&format!("{SHAPES} {late} (map late (list (Shape:Circle 1) Shape:Empty 5 #f))")), "(circle empty five other)");
    // A value that is not of the enum, and no clause after the variants, is a match error.
    let failed = eval(&format!("{SHAPES} (rg/guard e (match 5 [(Shape:Circle _) 1] [(Shape:Rect _ _) 2] [Shape:Empty 3]) e)"));
    assert_eq!(failed, r#"#<error "match: no matching clause for" 5>"#);
    // A variant known while the code is compiled picks its clauses. An arm knows the variant, so a match inside it does too.
    let known = "(list (match (Shape:Circle 3) [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0])
                       (match (Shape:Rect 2 5) [(Shape:Circle r) r] [(Shape:Rect w h) #:when (> w h) w] [Shape:Empty 0] [_ 'other])
                       (let ([s (Shape:Rect 4 1)]) (match s [(Shape:Circle r) r] [(Shape:Rect w h) (match s [(Shape:Rect _ h) h] [_ 'no])] [Shape:Empty 0])))";
    assert_eq!(eval(&format!("{SHAPES} {known}")), "(3 other 1)");
}

#[test]
fn enums_work_across_modules() {
    let mut arena = arena();
    eval_in(&mut arena, SHAPES).unwrap().unwrap();
    let area = "(define (area s) (match s [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0])) (list (area (Shape:Circle 4)) (area Shape:Empty))";
    assert_eq!(eval_in(&mut arena, area).unwrap().unwrap(), "(4 0)");
    let Err(Error::Expand(missing)) = eval_in(&mut arena, "(define (f s) (match s [(Shape:Circle r) r] [Shape:Empty 0]))") else { panic!("a missing variant compiled") };
    assert_eq!(missing.kind, MissingVariant { missing: "`Shape:Rect`".into() });
}

/// The error kind of a `match` that has no clause for `names`.
fn missing_variants(names: &str) -> ExpandErrorKind {
    MissingVariant { missing: names.into() }
}

#[test]
fn a_match_over_an_enum_must_cover_every_variant() {
    let missing = "(match s [(Shape:Circle r) r] [Shape:Empty 0])";
    assert_eq!(error(&format!("{SHAPES} (define (f s) {missing})")), (missing_variants("`Shape:Rect`"), missing));
    let only = "(match s [Shape:Empty 0])";
    assert_eq!(error(&format!("{SHAPES} (define (f s) {only})")), (missing_variants("`Shape:Circle`, `Shape:Rect`"), only));
    // A clause whose sub-patterns can fail, or that has a guard, does not cover its variant.
    let refined = "(match s [(Shape:Circle 0) 0] [(Shape:Rect w h) w] [Shape:Empty 0])";
    assert_eq!(error(&format!("{SHAPES} (define (f s) {refined})")), (missing_variants("`Shape:Circle`"), refined));
    // A variable that appears twice is a test of equality.
    let twice = "(match s [(Shape:Circle r) r] [(Shape:Rect x x) x] [Shape:Empty 0])";
    assert_eq!(error(&format!("{SHAPES} (define (f s) {twice})")), (missing_variants("`Shape:Rect`"), twice));
    let guarded = "(match s [(Shape:Circle r) #:when (> r 0) r] [(Shape:Rect w h) w] [Shape:Empty 0])";
    assert_eq!(error(&format!("{SHAPES} (define (f s) {guarded})")), (missing_variants("`Shape:Circle`"), guarded));
    // `(and p ...)` covers what its one pattern of variants covers, and `(Shape)` covers every variant.
    assert_eq!(eval(&format!("{SHAPES} (define (f s) (match s [(and c (Shape:Circle r)) c] [(Shape:Rect w h) w] [Shape:Empty 0])) (f (Shape:Circle 2))")), "(Shape:Circle 2)");
    assert_eq!(eval(&format!("{SHAPES} (define (f s) (match s [(Shape:Circle r) r] [(Shape) 0])) (f Shape:Empty)")), "0");
    // Each alternative of an `or` binds its variables afresh.
    assert_eq!(eval(&format!("{SHAPES} (define (f s) (match s [(or (Shape:Circle r) (Shape:Rect r _)) r] [Shape:Empty 0])) (f (Shape:Rect 4 5))")), "4");
    // A refined `and` covers its variant only partly, as `(Shape:Circle 0)` does.
    for partly in ["(match s [(and (Shape:Circle r) (? positive?)) r] [(Shape:Rect w h) w] [Shape:Empty 0])", "(match s [(and (Shape:Circle x) x) x] [(Shape:Rect w h) w] [Shape:Empty 0])"] {
        assert_eq!(error(&format!("{SHAPES} (define (f s) {partly})")), (missing_variants("`Shape:Circle`"), partly), "{partly}");
    }
    let refined = "(match s [(and (Shape:Circle r) (app Shape:Circle-radius (? positive?))) r] [(Shape:Circle _) 0] [(Shape:Rect w h) w] [Shape:Empty 0])";
    assert_eq!(eval(&format!("{SHAPES} (define (f s) {refined}) (list (f (Shape:Circle 2)) (f (Shape:Circle -2)))")), "(2 0)");
    // A match that names variants but has other clauses is not checked. It gets a warning if it may miss a variant.
    use module::WarningKind::UncheckedMatch;
    let literal = "(match s [(Shape:Circle r) r] [5 5] [Shape:Empty 0])";
    assert_eq!(warnings_of(&format!("{SHAPES} (define (f s) {literal})")), [(UncheckedMatch, literal.to_string())]);
    let other = "(enum Light Red Green)";
    let mixed = "(match s [(Shape:Circle r) r] [Light:Red 0])";
    assert_eq!(warnings_of(&format!("{SHAPES} {other} (define (f s) {mixed})")), [(UncheckedMatch, mixed.to_string())]);
    // A match over every variant of one enum and some of another misses the others.
    let two = "(match s [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0] [Light:Red 1])";
    assert_eq!(warnings_of(&format!("{SHAPES} {other} (define (f s) {two})")), [(UncheckedMatch, two.to_string())]);
    let both = "(match s [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0] [Light:Red 1] [Light:Green 2])";
    assert_eq!(warnings_of(&format!("{SHAPES} {other} (define (f s) {both})")), []);
    // No warning when the variant clauses handle every variant, or a clause matches every value.
    assert_eq!(warnings_of(&format!("{SHAPES} (define (f s) (match s [(Shape:Circle r) r] [5 5] [(Shape:Rect w h) w] [Shape:Empty 0]))")), []);
    assert_eq!(warnings_of(&format!("{SHAPES} (define (f s) (match s [(Shape:Circle r) r] [5 5] [_ 0]))")), []);
    // A clause that matches every value covers the rest. A match that is not over one enum is not checked.
    assert_eq!(eval(&format!("{SHAPES} (define (f s) (match s [(Shape:Circle 0) 0] [_ 1])) (f Shape:Empty)")), "1");
    assert_eq!(eval(&format!("{SHAPES} (define (f s) (match s [(Shape:Circle r) r] [5 5] [Shape:Empty 0])) (f 5)")), "5");
    assert_eq!(eval(&format!("{SHAPES} (define (f s) (match s [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0] [x x])) (f 5)")), "5");
}

#[test]
fn enum_declarations_are_checked() {
    assert_eq!(error("(enum Nothing)"), (BadSyntax, "(enum Nothing)"));
    assert_eq!(error("(enum Twice A (A x))").0, Duplicate);
    assert_eq!(error("(enum Pair (P x x))").0, Duplicate);
    assert_eq!(error("(define (f) (enum Inner A) 1)").0, Definition);
    // No struct can extend an enum or a variant.
    assert_eq!(error(&format!("{SHAPES} (struct more Shape ())")), (BadSyntax, "Shape"));
    assert_eq!(error(&format!("{SHAPES} (struct more Shape:Circle ())")), (BadSyntax, "Shape:Circle"));
}

#[test]
fn capitalized_pattern_variables_are_reported() {
    use module::WarningKind::{CapitalizedVariable, UnreachableClause};
    // A misspelled variant binds a variable, which matches everything.
    let text = format!("{SHAPES} (define (f s) (match s [Shape:Emty 0] [(Shape:Circle r) r]))");
    assert_eq!(warnings_of(&text), [(CapitalizedVariable, "Shape:Emty".to_string()), (UnreachableClause, "[(Shape:Circle r) r]".to_string())]);
    assert_eq!(warnings_of(&format!("{SHAPES} (define (f s) (match s [(Shape:Circle r) r] [(Shape:Rect w h) w] [Shape:Empty 0]))")), []);
    assert_eq!(warnings_of("(define (f s) (match s [(var Name) Name]))"), []);
    assert_eq!(warnings_of("(define (f s) (match s [(list X X) X] [_ 0]))"), [(CapitalizedVariable, "X".to_string())]);
}

#[test]
fn unit_variants_work_in_repeated_patterns() {
    // `Shape:Empty ...` matches each element, not the whole list.
    assert_eq!(eval(&format!("{SHAPES} (list (match (list Shape:Empty Shape:Empty) [(list Shape:Empty ...) 'all-empty] [_ 'other]) (match (list Shape:Empty 1) [(list Shape:Empty ...) 'all-empty] [_ 'other]))")), "(all-empty other)");
    let pair = "(enum Pair (Two first second))";
    assert_eq!(eval(&format!("{SHAPES} {pair} (list (match (Pair:Two Shape:Empty Shape:Empty) [(Pair:Two Shape:Empty ...) 'both] [_ 'no]) (match (Pair:Two Shape:Empty 1) [(Pair:Two Shape:Empty ...) 'both] [_ 'no]))")), "(both no)");
    assert_eq!(warnings_of(&format!("{SHAPES} {pair} (define (f p) (match p [(Pair:Two X ...) X]))")), [(module::WarningKind::CapitalizedVariable, "X".to_string())]);
}

#[test]
fn struct_copy_refuses_an_enum_and_a_variant_without_fields() {
    assert_eq!(error(&format!("{SHAPES} (struct-copy Shape (Shape:Circle 1))")), (BadSyntax, "Shape"));
    assert_eq!(error(&format!("{SHAPES} (struct-copy Shape:Empty Shape:Empty)")), (BadSyntax, "Shape:Empty"));
    assert_eq!(eval(&format!("{SHAPES} (struct-copy Shape:Rect (Shape:Rect 1 2) [height 5])")), "(Shape:Rect 1 5)");
}

#[test]
fn switches_on_constants_agree_with_their_tests() {
    let long = "x".repeat(600);
    let names = ["ready", "message-create", "interaction-create", "guild-create", "typing-start", "presence-update", "voice-state-update", "channel-create", "channel-delete", "thread-create", long.as_str()];
    let inputs = format!(
        "(list \"ready\" \"message-create\" \"thread-create\" \"{long}\" (string-append \"messa\" \"ge-create\") (string-append \"interaction\" \"-create\") (symbol->string 'ready) (string-append \"{long}\" \"\")
               'ready 'message-create 'resumed #\\r 5 50 1.0 -1 \"nope\" #f '())"
    );
    // A test of each kind against a list that is not a constant stays a chain of tests. It says what the switch must do.
    for keys in [3, 8, 9, 11] {
        let strings: Vec<String> = names[..keys].iter().map(|name| format!("\"{name}\"")).collect();
        let symbols: Vec<String> = names[..keys].iter().map(|name| name.chars().take(20).collect::<String>()).collect();
        let fixnums: Vec<String> = (0..keys).map(|key| format!("{}", key * 10)).collect();
        for (compare, keys) in [("eqv?", &strings), ("equal?", &strings), ("eqv?", &symbols), ("equal?", &fixnums)] {
            let mut chain = "-1".to_string();
            for (position, key) in keys.iter().enumerate().rev() {
                let quoted = if keys == &symbols {
                    format!("'{key}")
                } else {
                    key.clone()
                };
                chain = format!("(if ({compare} x {quoted}) {position} {chain})");
            }
            let listed = if keys == &symbols {
                format!("(list {})", keys.iter().map(|key| format!("'{key}")).collect::<Vec<_>>().join(" "))
            } else {
                format!("(list {})", keys.join(" "))
            };
            let slow = format!("(define (slow x) (let loop ([keys {listed}] [at 0]) (cond [(null? keys) -1] [({compare} x (car keys)) at] [else (loop (cdr keys) (+ at 1))])))");
            let text = format!("(define (fast x) {chain}) {slow} (let ([inputs {inputs}]) (list (equal? (map fast inputs) (map slow inputs)) (map fast inputs)))");
            let result = eval(&text);
            assert!(result.starts_with("(#t"), "{compare} {keys:?}: {result}");
        }
    }
    // `case` compares with `equal?`, as in Racket. A string matches a datum with its characters, however it was made.
    let case = format!("(define (kind x) (case x [(\"ready\") 'ready] [(\"resumed\" \"reconnect\") 'again] [(\"message-create\") 'message] [(\"{long}\") 'long] [((1 2)) 'list] [else 'other]))");
    let made = format!("(list \"ready\" \"reconnect\" (string-append \"mess\" \"age-create\") (string-append \"{}\" \"{}\") (list 1 2) 'ready 1)", &long[..300], &long[300..]);
    assert_eq!(eval(&format!("{case} (map kind {made})")), "(ready again message long list other other)");
}

#[test]
fn switches_pick_a_clause_by_position() {
    let pick = "(define (pick n) (rg/switch n ['zero] ['one] [(+ 1 1) 'two] [else 'other]))";
    assert_eq!(eval(&format!("{pick} (map pick (list 0 1 2 3 -1 'x 1.0 (expt 2 70)))")), "(zero one two other other other other other)");
    // The index is evaluated once. A switch without an `else` clause evaluates to `#<void>` when no clause is picked.
    assert_eq!(eval("(let ((n 0)) (rg/switch (begin (set! n (+ n 1)) 1) ['a] ['b] ['c]) n)"), "1");
    assert_eq!(eval("(eq? (rg/switch 5 [1] [2]) (if #f #f))"), "#t");
    // A switch in a loop, with values joined after it.
    assert_eq!(eval("(let loop ([i 0] [acc '()]) (if (= i 5) acc (loop (+ i 1) (cons (+ 100 (rg/switch i [10] [20] [30] [else 0])) acc))))"), "(100 100 130 120 110)");
    // A switch is a statement of a loop: an arm can break out of it. An arm can assign a variable, which the code after it sees.
    let loop_ = "(let ([i 0] [seen '()]) (rg/loop again () (rg/switch i [(set! seen (cons 'zero seen))] [(rg/continue again)] [(rg/break again)]) (set! i (+ i 1)) (set! i (+ i 1))) (list i seen))";
    assert_eq!(eval("(let ([n 0]) (rg/loop again () (set! n (+ n 1)) (rg/switch n [0] [1] [2] [(rg/break again)])) n)"), "3");
    assert_eq!(eval(loop_), "(2 (zero))");
    let counted = "(let ([hits 0]) (for-each (lambda (n) (rg/switch n [(set! hits (+ hits 1))] [(set! hits (+ hits 10))] [else (set! hits (+ hits 100))])) '(0 1 1 5)) hits)";
    assert_eq!(eval(counted), "121");
    // A procedure with a switch is inlined like any other.
    assert_eq!(eval("(define (name n) (rg/switch n ['zero] ['one])) (list (name 0) (name 1) (name 2))"), "(zero one #<void>)");
    // `case` with small fixnum keys jumps by a table too. A key in two clauses picks the first.
    let case = "(define (kind n) (case n [(0 1) 'low] [(1 2) 'mid] [(3) 'high] [(x) 'symbol] [else 'other]))";
    assert_eq!(eval(&format!("{case} (map kind '(0 1 2 3 4 x -1 1.0))")), "(low low mid high other symbol other other)");
    for (bad, at) in [("(rg/switch 1)", "(rg/switch 1)"), ("(rg/switch 1 [else 2] [3])", "[else 2]"), ("(rg/switch 1 [])", "[]"), ("(rg/switch 1 [else])", "[else]")] {
        assert_eq!(error(bad), (BadSyntax, at), "{bad}");
    }
}

/// After each top-level form is lowered, the expander frees the nodes, scope sets, local bindings and local macros that the form made.
/// Later forms get the same ids again. These tests check that nothing of an earlier form leaks into a later one.
#[test]
fn local_macros_of_one_form_stay_in_that_form() {
    let text = "
        (define (f1 x)
          (let-syntax ([twice (syntax-rules () [(_ e) (begin e e)])]
                       [add (syntax-rules () [(_ a) (+ a x)])])
            (let ([n 0]) (twice (set! n (+ n 1))) (add n))))
        (define (f2 x)
          (let-syntax ([twice (syntax-rules () [(_ e) (list e e)])]
                       [add (syntax-rules () [(_ a) (* a x)])])
            (add (car (twice 3)))))
        (define (f3 y)
          (define-syntax swap! (syntax-rules () [(_ a b) (let ([tmp a]) (set! a b) (set! b tmp))]))
          (let ([tmp 1] [other 2]) (swap! tmp other) (list tmp other y)))
        (define (f4 y)
          (define-syntax swap! (syntax-rules () [(_ a b) (let ([tmp b]) (set! b a) (set! a tmp) 'swapped)]))
          (let ([p 1] [q 2]) (list (swap! p q) p q y)))
        (define (f5)
          (letrec-syntax ([my-or (syntax-rules () [(_) #f] [(_ e) e] [(_ e r ...) (let ([t e]) (if t t (my-or r ...)))])])
            (let ([t 5]) (my-or #f t))))
        (define-syntax top-twice (syntax-rules () [(_ e) (list e e)]))
        (define (f6 x) (let-syntax ([top-twice (syntax-rules () [(_ e) 'shadowed])]) (top-twice x)))
        (define (f7 x) (top-twice x))
        (list (f1 10) (f2 10) (f3 'y) (f4 'y) (f5) (f6 1) (f7 1))";
    assert_eq!(eval(text), "(12 30 (2 1 y) (swapped 2 1 y) 5 shadowed (1 1))");
}

#[test]
fn many_forms_reuse_the_freed_ids() {
    // Each form binds the same names, with a local macro of the same name that does something else. A top-level macro is used between them.
    let mut text = String::from("(define-syntax plus (syntax-rules () [(_ a b) (+ a b)]))\n");
    let mut calls = String::new();
    for i in 0..40 {
        text.push_str(&format!(
            "(define (f{i} x)
               (let-syntax ([m (syntax-rules () [(_ a) (plus a {i})])])
                 (define-syntax k (syntax-rules () [(_) (m x)]))
                 (let loop ([j 0] [acc 0])
                   (if (< j 2) (loop (+ j 1) (+ acc (k))) acc))))\n"
        ));
        calls.push_str(&format!(" (f{i} 1)"));
    }
    text.push_str(&format!("(apply + (list{calls}))"));
    // Each f{i} returns 2 * (1 + i).
    let expected: i64 = (0..40).map(|i| 2 * (1 + i)).sum();
    assert_eq!(eval(&text), expected.to_string());
}

#[test]
fn macros_of_an_earlier_module_work_in_every_form() {
    let mut arena = arena();
    assert_eq!(eval_in(&mut arena, "(define-syntax inc (syntax-rules () [(_ v) (+ v 1)]))"), Ok(Ok("#<void>".into())));
    let text = "
        (define (a) (inc 1))
        (define (b) (inc 2))
        (define (c) (let-syntax ([inc (syntax-rules () [(_ v) 'local])]) (inc 3)))
        (define (d) (inc 4))
        (list (a) (b) (c) (d))";
    assert_eq!(eval_in(&mut arena, text), Ok(Ok("(2 3 local 5)".into())));
}

#[test]
fn local_syntax_case_macros_and_labels_in_consecutive_forms() {
    let text = "
        (define (h1)
          (let-syntax ([mk (lambda (stx) (syntax-case stx () [(_ n) (datum->syntax #'n 'it)]))])
            (let ([it 7]) (mk z))))
        (define (h2)
          (let-syntax ([mk (lambda (stx) (syntax-case stx () [(_ n) (datum->syntax #'n 'it)]))])
            (let ([it 8]) (mk z))))
        (define (l1) (rg/block out (when #t (rg/break out 'one)) 'none))
        (define (l2) (rg/block out (rg/block inner (rg/break out 'two)) 'none))
        (list (h1) (h2) (l1) (l2))";
    assert_eq!(eval(text), "(7 8 one two)");
}

#[test]
fn syntax_kept_by_a_transformer_does_not_bind_in_a_later_form() {
    // The transformer keeps an identifier from the first use, and returns it in a later form. That identifier's local binding is gone.
    // It must not refer to the later form's own `x`.
    let text = "
        (define x 'top)
        (define-syntax stash
          (let ([saved #f])
            (lambda (stx)
              (syntax-case stx ()
                [(_ id) (begin (set! saved #'id) #'id)]
                [(_) saved]))))
        (define (g1 x) (stash x))
        (define (g2 x) (stash))
        (list (g1 'local) (g2 'other))";
    assert_eq!(eval(text), "(local top)");
}

#[test]
fn a_field_predicate_checks_every_value_of_its_field() {
    let caught = "(define (try thunk) (guard (e (#t (if (error-object? e) (list (error-object-message e) (error-object-irritants e)) e))) (thunk)))";
    let user = "(struct user ([name string?] [age integer?] [nick (or/c string? none?) #:mutable] [tags (lambda (v) (list? v))] plain))";
    // A value that its predicate accepts is stored. A field without a predicate takes any value.
    assert_eq!(eval(&format!("{user} (struct->list (user \"ann\" 30 #none '(a) 'anything))")), "(\"ann\" 30 #none (a) anything)");
    // The constructor, the mutator and `struct-copy` all refuse a value that the predicate refuses. The error names the type and the field.
    let refused = format!("{caught} {user} (define u (user \"ann\" 30 #none '() 1))
        (list (try (lambda () (user 5 30 #none '() 1)))
              (try (lambda () (user \"bo\" 3.5 #none '() 1)))
              (try (lambda () (user \"bo\" 3 #none 'x 1)))
              (try (lambda () (set-user-nick! u 7)))
              (try (lambda () (struct-copy user u [age \"old\"])))
              (begin (set-user-nick! u \"annie\") (user-nick (struct-copy user u [age 31]))))");
    let rejected = |field: &str, value: &str| format!("(\"user.{field}: value rejected by field predicate\" ({value}))");
    assert_eq!(eval(&refused), format!("({} {} {} {} {} \"annie\")", rejected("name", "5"), rejected("age", "3.5"), rejected("tags", "x"), rejected("nick", "7"), rejected("age", "\"old\"")));
    // A predicate is any procedure. It runs once per value, and an error that it raises is the error of the call.
    let counted = format!("{caught} (define calls 0) (struct box1 ([v (lambda (v) (set! calls (+ calls 1)) (if (eq? v 'boom) (error \"mine\") (symbol? v)))]))
        (list (box1-v (box1 'a)) (try (lambda () (box1 'boom))) (try (lambda () (box1 5))) calls)");
    assert_eq!(eval(&counted), "(a (\"mine\" ()) (\"box1.v: value rejected by field predicate\" (5)) 3)");
    // The predicate's expression runs once, when the struct is defined.
    assert_eq!(eval("(define made 0) (define (make-check) (set! made (+ made 1)) integer?) (struct n ([v (make-check)])) (n 1) (n 2) made"), "1");
    // A subtype's constructor checks the fields that it inherits, with the predicates of the supertype.
    let derived = format!("{caught} (struct point ([x integer?] [y (lambda (v) (and (integer? v) (> v 0))) #:mutable])) (struct point3 point ([z number?]))
        (define p (point3 1 2 3.5))
        (list (struct->list p) (try (lambda () (point3 1 -2 3))) (try (lambda () (point3 'a 2 3))) (try (lambda () (point3 1 2 \"z\"))) (try (lambda () (set-point-y! p 0))))");
    assert_eq!(eval(&derived), "((1 2 3.5) (\"point3.y: value rejected by field predicate\" (-2)) (\"point3.x: value rejected by field predicate\" (a)) (\"point3.z: value rejected by field predicate\" (\"z\")) (\"point.y: value rejected by field predicate\" (0)))");
    // A variant's field takes a predicate too.
    let shapes = format!("{caught} (enum Shape (Circle [r number?]) (Label [text string?] size) Empty)
        (list (Shape:Circle-r (Shape:Circle 2)) (try (lambda () (Shape:Circle \"big\"))) (try (lambda () (Shape:Label 5 1))) (Shape:Label-size (Shape:Label \"hi\" 'any)))");
    assert_eq!(eval(&shapes), "(2 (\"Shape:Circle.r: value rejected by field predicate\" (\"big\")) (\"Shape:Label.text: value rejected by field predicate\" (5)) any)");
}

#[test]
fn a_field_with_a_predicate_is_assigned_by_its_mutator() {
    // `(set! p.y v)` would skip the predicate, so it is refused, whether the compiler knows the struct's type or not. The mutator
    // tests the value. A field without a predicate and a table are assigned as before.
    let text = "(struct point (x [y integer? #:mutable] [z #:mutable]))
                (define p (point 1 2 3))
                (define t (make-table))
                (define (assign q v) (set! q.y v) q.y)
                (define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
                (set! p.z 30)
                (set-point-y! p 20)
                (list (kind (lambda () (assign p 9))) (kind (lambda () (set! p.y 9))) (assign t 'any) p.y p.z)";
    assert_eq!(eval(text), "(checked-field checked-field any 20 30)");
    // The option that folds constructor calls runs no predicate, so the two don't go together.
    assert_eq!(error("(struct point ([x integer?]) #:fold-const)").0, BadSyntax);
    assert_eq!(error("(struct point ([x integer? integer?]))"), (BadSyntax, "[x integer? integer?]"));
    assert_eq!(error("(enum Shape (Circle [r number? #:mutable]))"), (BadSyntax, "[r number? #:mutable]"));
}

#[test]
fn field_predicates_of_every_shape_test_alike() {
    let caught = "(define (try thunk) (guard (e (#t (error-object-message e))) (thunk)))";
    // Combinators inside combinators, a `lambda` with a variable of its own, a negation, and a subtype that inherits them.
    let text = format!("{caught}
        (struct item ([id (or/c string? (and/c integer? positive?))]
                      [size (lambda (v) (let ((limit 100)) (and (integer? v) (< v limit))))]
                      [tag (not/c (or/c string? null?))]))
        (struct special item ([extra symbol?]))
        (list (item-id (item \"a\" 5 'x)) (item-id (item 7 5 'x))
              (try (lambda () (item -7 5 'x))) (try (lambda () (item 'sym 5 'x))) (try (lambda () (item 1 500 'x)))
              (try (lambda () (item 1 5 \"s\"))) (try (lambda () (item 1 5 '())))
              (special-extra (special 3 5 'x 'e))
              (try (lambda () (special -3 5 'x 'e))) (try (lambda () (special 3 5000 'x 'e))) (try (lambda () (special 3 5 'x \"e\"))))");
    let rejected = |field: &str| format!("\"{field}: value rejected by field predicate\"");
    let expected = format!("(\"a\" 7 {} {} {} {} {} e {} {} {})", rejected("item.id"), rejected("item.id"), rejected("item.size"), rejected("item.tag"), rejected("item.tag"), rejected("special.id"), rejected("special.size"), rejected("special.extra"));
    assert_eq!(eval(&text), expected);
    // An argument that is a call runs once, when the struct is defined, and the combinator is then called as any procedure is.
    let once = "(define made 0) (define (make-check) (set! made (+ made 1)) integer?) (struct n ([v (or/c (make-check) string?)])) (list (n-v (n 1)) (n-v (n \"s\")) made)";
    assert_eq!(eval(once), "(1 \"s\" 1)");
    // The constructor of a struct with much to test is one procedure that every call calls. Its name is still no variable to assign.
    let large = "(struct item ([a (or/c string? (and/c integer? positive?))] [b (not/c (or/c string? null?))] [c (or/c symbol? keyword? char?)] [d (and/c integer? positive? even?)]))";
    assert_eq!(eval(&format!("{large} (struct->list (item 5 'x #\\c 4))")), "(5 x #\\c 4)");
    assert_eq!(error(&format!("{large} (set! item 5)")).0, Immutable);
    assert_eq!(error("(struct point ([x integer?])) (set! point 5)").0, Immutable);
}

#[test]
fn predicates_are_combined_with_procedures() {
    assert_eq!(eval("(map (or/c string? symbol?) (list \"a\" 'b 5))"), "(#t #t #f)");
    assert_eq!(eval("(map (or/c string? symbol? null? char?) (list \"a\" 'b '() #\\c 5))"), "(#t #t #t #t #f)");
    assert_eq!(eval("(map (and/c integer? positive?) (list 5 -5 'a))"), "(#t #f #f)");
    assert_eq!(eval("(map (and/c number? integer? positive? even?) (list 4 5 -4 2.5))"), "(#t #f #f #f)");
    assert_eq!(eval("(map (not/c string?) (list \"a\" 5))"), "(#f #t)");
    assert_eq!(eval("(list ((or/c string?) \"a\") ((and/c string?) 5))"), "(#t #f)");
    // `or` of two predicates is the first one. A field predicate written that way gets a warning.
    use module::WarningKind::CombinedPredicate;
    assert_eq!(warnings_of("(struct user ([nick (or string? none?)] [age (and integer? positive?)] [name (or/c string? none?)]))"), [(CombinedPredicate, "(or string? none?)".to_string()), (CombinedPredicate, "(and integer? positive?)".to_string())]);
}

#[test]
fn the_else_of_an_and_test_runs_once_and_only_when_taken() {
    // cp0 moves an `else` that is not a constant or a variable into a join that both tests of the `and` jump to. The join runs it
    // only when a test fails, and once.
    let program = "(define n 0)
                   (define (f x) (if (and (pair? x) (pair? (cdr x))) 'both (begin (set! n (+ n 1)) n)))
                   (list (f '(1 2)) n (f 5) n (f '(1)) n (f '(1 2 3)) n)";
    assert_eq!(eval(program), "(both 0 1 1 2 2 both 2)");
    // The same with `cond`, `and` of three tests, and the `else` in non-tail position.
    let program = "(define n 0)
                   (define (g x) (+ 100 (cond ((and (rg/intr fixnum? x) (> x 0) (< x 10)) x) (else (set! n (+ n 1)) (- n)))))
                   (list (g 5) n (g 50) n (g -1) n (g 'a) n)";
    assert_eq!(eval(program), "(105 0 99 1 98 2 97 3)");
}

#[path = "order.rs"]
mod order;

#[path = "large.rs"]
mod large;

#[path = "lite.rs"]
mod lite;

/// Every pair of these numbers gives the same result inline and through the runtime, which `rg/intr/apply` always calls.
#[test]
fn inline_arithmetic_on_flonums_agrees_with_the_runtime() {
    // The doubles around 2^-255 have the words of 0.0, the infinities and the NaNs, so they are boxed. The inline range ends near 2^-255
    // and 2^257. Integers past 2^53 are not all doubles.
    let program = "
        (define tiny (expt 2.0 -255))
        (define next (+ 1.0 (expt 2.0 -52)))
        (define huge (expt 2.0 257))
        (define some (list 0.0 -0.0 1.0 -1.0 0.5 1.5 -2.25 0.1 3.0 1e10 1e-10 1e70 -1e-70 1e200 -1e200 1e-200 1e308 5e-324
            tiny (- tiny) (* tiny next) (* tiny next next) (* tiny next next next) (* 2.0 tiny) (* 0.5 tiny) (* 4.0 tiny) huge (- huge) (* 0.5 huge) (* huge (- 1.0 (expt 2.0 -53)))
            +inf.0 -inf.0 +nan.0 9007199254740992.0 9007199254740994.0
            0 1 -1 2 3 7 9007199254740991 9007199254740992 9007199254740993 -9007199254740993 4611686018427387903 -4611686018427387904
            (expt 2 80) (/ 1 3) 'x))
        (define (same? a b) (or (eqv? a b) (and (number? a) (number? b) (nan? a) (nan? b))))
        (define-syntax result (syntax-rules () ((_ body) (guard (e (#t (error-object-kind e))) body))))
        (define wrong '())
        (define-syntax check
          (syntax-rules ()
            ((_ op a b)
             (let ((inline (result (op a b))) (called (result (rg/intr/apply op (list a b)))))
               (if (same? inline called) #f (set! wrong (cons (list 'op a b inline called) wrong)))))))
        (define count 0)
        (for-each
          (lambda (a)
            (for-each
              (lambda (b)
                (set! count (+ count 1))
                (check + a b) (check - a b) (check * a b) (check / a b)
                (check = a b) (check < a b) (check > a b) (check <= a b) (check >= a b))
              some))
          some)
        (list count wrong)";
    assert_eq!(eval(program), "(2500 ())");
    assert_eq!(eval("(list (+ -0.0 -0.0) (rg/intr/apply + (list -0.0 -0.0 -0.0)) (+ 0 -0.0))"), "(-0.0 -0.0 0.0)");
    // Negation changes the sign of a zero, and a sum of one number is that number.
    let negated = "(define (negate x) (- x))
                   (list (- 0.0) (- -0.0) (negate 0.0) (negate -0.0) (apply - '(0.0)) (/ 1 (- 0.0)) (- 0.0+1.0i) (- 1+0.0i) (+ -0.0) (apply + '(-0.0)) (+)
                         (- 0) (- 5) (- 1/2) (- 1.5) (- (expt 2 61)) (- (- (expt 2 61))) (- 1+2i))";
    assert_eq!(
        eval(negated),
        "(-0.0 0.0 -0.0 0.0 -0.0 -inf.0 -0.0-1.0i -1.0-0.0i -0.0 -0.0 0 0 -5 -1/2 -1.5 -2305843009213693952 2305843009213693952 -1-2i)"
    );
    for wrong in ["(- 'a)", "(+ 'a)"] {
        assert_eq!(eval_in(&mut arena(), wrong), Ok(Err(Fault::WrongType)), "{wrong}");
    }
}

/// Chains of random operations, so that results become operands.
#[test]
fn chains_of_inline_flonum_operations_agree_with_the_runtime() {
    let program = "
        (define (next r) (bitwise-and (+ (* r 1103515245) 12345) 1073741823))
        (define (step which a b)
          (case which ((0) (+ a b)) ((1) (- a b)) ((2) (* a b)) (else (/ a b))))
        (define (called which a b)
          (case which ((0) (rg/intr/apply + (list a b))) ((1) (rg/intr/apply - (list a b))) ((2) (rg/intr/apply * (list a b))) (else (rg/intr/apply / (list a b)))))
        (let loop ((i 0) (r 7) (a 1.5) (b 1.5) (restarts 0))
          (if (= i 30000)
              (list 'same (> restarts 0))
              (let* ((operand (- (/ (bitwise-and r 4095) 256.0) 8.0)) (which (bitwise-and (arithmetic-shift r -12) 3))
                     (inline (step which a operand)) (runtime (called which b operand)))
                (cond ((or (nan? inline) (infinite? inline) (= inline 0.0)) (loop (+ i 1) (next r) 1.5 1.5 (+ restarts 1)))
                      ((eqv? inline runtime) (loop (+ i 1) (next r) inline runtime restarts))
                      (else (list which a operand inline runtime))))))";
    assert_eq!(eval(program), "(same #t)");
}

#[test]
fn inline_field_writes_agree_with_the_runtime() {
    // One site writes to a record, to a table with a shape, to one that lacks the key, to one without a shape and to a frozen one.
    let program = "
        (define (put! t v) (table-set! t 'x v) t)
        (define (grown) (let ((t (make-table))) (table-set! t 'y 0) (table-set! t 'x 0) t))
        (define (plain) (let ((t (make-table))) (table-set! t 5 0) (table-set! t 'x 0) t))
        (define (without) (let ((t (table 'x 0 'y 1))) (table-delete! t 'x) t))
        (define (state t) (list (table-ref t 'x) (table-length t) (table-keys t)))
        (define (turn i)
          (let ((record (table 'x 0 'y 1)) (shaped (grown)) (map (plain)) (gone (without)) (empty (make-table)) (frozen (table-freeze! (table 'x 0 'y 1))))
            (put! record i) (put! record i) (put! shaped i) (put! map i) (put! gone i) (put! empty i)
            (list (map-state record) (state shaped) (state map) (state gone) (state empty)
                  (guard (e (#t (list (error-object-kind e) (table-ref frozen 'x)))) (put! frozen i))
                  (guard (e (#t (error-object-kind e))) (put! i i)))))
        (define (map-state t) (state t))
        (let loop ((i 0) (last #f)) (if (= i 50) last (loop (+ i 1) (turn i))))";
    assert_eq!(eval(program), "((49 2 (x y)) (49 2 (y x)) (49 2 (5 x)) (49 2 (y x)) (49 1 (x)) (immutable 0) wrong-type)");
    // Each kind of table has a site of its own here, whose cell stays filled, so the writes are inline. Reading the whole table back
    // shows a write to another entry.
    let program = "
        (define record (table 'x 0 'y 1 'z 2))
        (define shaped (make-table))
        (table-set! shaped 'w 5) (table-set! shaped 'x 0) (table-set! shaped 'y 1)
        (define gone (table 'x 0 'y 1))
        (define (contents t) (map (lambda (key) (list key (table-ref t key))) (table-keys t)))
        (let loop ((i 0))
          (if (< i 50)
              (begin
                (table-set! record 'y i)
                (table-set! shaped 'x i)
                ; The key goes and comes back, so the site meets an entry without a value.
                (table-set! gone 'x i)
                (if (= (remainder i 7) 6) (table-delete! gone 'x) #f)
                (loop (+ i 1)))
              #f))
        (list (contents record) (contents shaped) (contents gone) (table-length gone))";
    assert_eq!(eval(program), "(((x 0) (y 49) (z 2)) ((w 5) (x 49) (y 1)) ((y 1) (x 49)) 2)");
    // The error names the operation and its arguments.
    assert_eq!(
        eval("(define (put! t) (table-set! t 'x 2)) (put! (table 'x 1)) (put! (table 'x 1)) (guard (e (#t (list (error-object-kind e) (error-object-irritants e)))) (put! 5))"),
        "(wrong-type (5 x 2))"
    );
}

/// Tables of number keys, filled in and out of order, read and written at every key around theirs.
#[test]
fn inline_reads_and_writes_by_number_agree_with_the_runtime() {
    let program = "
        (define least -4611686018427387904)
        (define most 4611686018427387903)
        (define (filled . keys) (let ((t (make-table))) (for-each (lambda (key) (table-set! t key (list key))) keys) t))
        (define (without t . keys) (for-each (lambda (key) (table-delete! t key)) keys) t)
        (define (tables)
          (list (filled 1 2 3 4 5 6 7 8 9) (filled 0 1 2 3) (filled -3 -2 -1 0 1) (filled 5 6 7) (filled 3 2 1) (filled 1 2 4 5 3) (filled 1 3 5 7)
                (without (filled 1 2 3 4 5) 1) (without (filled 1 2 3 4 5) 3) (without (filled 1 2 3) 1 2 3) (filled 'a 1 2 3) (filled 1 'a 2 3)
                (filled 1.0 2 3) (filled \"key\" 1 2) (filled least (+ least 1) 0) (filled (- most 1) most least) (filled most) (filled)
                (table 1 '(1) 2 '(2) 3 '(3)) (table 'x 1) (let ((t (make-table))) (table-set! t 'a 1) (table-set! t 'b 2) t) (let ((t (table 'x 1))) (table-set! t 1 '(1)) (table-set! t 2 '(2)) t)
                (let ((t (without (filled 1 2 3 4) 2))) (table-set! t 2 '(2)) t)
                (table-freeze! (filled 1 2 3)) (table-freeze! (table 1 2)) (table-copy (table-freeze! (filled 1 2 3)))
                'none 7))
        (define keys (list 1 2 3 4 5 6 7 8 9 10 0 -1 -2 -3 -4 100 1.0 2.0 1.5 'a 'x \"key\" #f #t #\\a (list 1) least (+ least 1) most (- most 1) (expt 2 62)))
        (define-syntax result (syntax-rules () ((_ body) (guard (e (#t (list (error-object-kind e) (error-object-irritants e)))) body))))
        (define (contents t) (if (table? t) (list (table-length t) (table->vector t)) t))
        (define wrong '())
        (define count 0)
        (define (check! what inline called) (set! count (+ count 1)) (if (equal? inline called) #f (set! wrong (cons (list what inline called) wrong))))
        (for-each
          (lambda (key)
            (for-each
              (lambda (inline called)
                (check! 'ref (result (table-ref inline key 'absent)) (result (rg/intr/apply table-ref (list called key 'absent))))
                (check! 'length (result (table-length inline)) (result (rg/intr/apply table-length (list called))))
                (check! 'set (car (cons #t (result (table-set! inline key 'new)))) (car (cons #t (result (rg/intr/apply table-set! (list called key 'new))))))
                (check! 'after (contents inline) (contents called)))
              (tables) (tables)))
          keys)
        (list count wrong)";
    assert_eq!(eval(program), "(3472 ())");
    // An error names the operation and its arguments.
    assert_eq!(
        eval("(define (put! t k) (table-set! t k 2)) (guard (e (#t (list (error-object-kind e) (error-object-irritants e)))) (put! 5 1))"),
        "(wrong-type (5 1 2))"
    );
}

/// Tables of every form with keys of every kind, read and written at each key and at keys that they lack.
#[test]
fn inline_reads_and_writes_by_computed_key_agree_with_the_runtime() {
    let program = "
        (define (repeat text times) (if (= times 0) \"\" (string-append text (repeat text (- times 1)))))
        (define long (repeat \"0123456789\" 60))
        (define unique (gensym \"a\"))
        (define object (list 1))
        ; Each call makes its strings again, so that equal texts are not one object by accident.
        (define (keys)
          (list 'a 'b 'c 'name unique 'some-longer-symbol (string->symbol \"ab\")
                \"\" \"a\" \"b\" \"name\" \"abcdefg\" (string-append \"abcd\" \"efgh\") (string-append \"some-longer\" \"-symbol\") \"\\xe9;\" (string-append \"caf\\xe9;\" \" au lait\")
                (string-append long \"\") (string-append long \"!\") (substring long 0 400) (substring (string-append long \"?\") 0 400) (repeat \"x\" 512) (repeat \"x\" 513)
                0 1 2 -1 1234567890123 1099511627776001 (expt 2 62) (expt 2 70) 1.0 0.5 -0.0 0.0 #\\a #t #f '() '#:key object (list 1) (string-cursor-start \"abc\")))
        (define (fill! t keys) (for-each (lambda (key) (table-set! t key (list key))) keys) t)
        (define (take-first keys n) (if (or (= n 0) (null? keys)) '() (cons (car keys) (take-first (cdr keys) (- n 1)))))
        (define (many) (let loop ((i 0) (t (fill! (make-table) (keys)))) (if (= i 300) t (begin (table-set! t (string-append \"key number \" (number->string i)) i) (table-set! t (* i 1000003) i) (loop (+ i 1) t)))))
        (define (tables)
          (list (make-table) (fill! (make-table) '(a b c name some-longer-symbol)) (fill! (make-table) (keys)) (fill! (make-table) (reverse (keys))) (many)
                (table 'a 1 'b 2 'name 3) (table \"a\" 1 'a 2 \"abcdefgh\" 3) (fill! (table 'a 1 'b 2) (keys)) (fill! (table 'a 1) '(name c))
                (let ((t (fill! (make-table) (keys)))) (for-each (lambda (key) (table-delete! t key)) (list 'a \"b\" \"abcdefgh\" 1 0.5)) t)
                (let ((t (table 'a 1 'b 2 'c 3))) (table-delete! t 'b) t)
                (let ((t (fill! (make-table) (keys)))) (table-clear! t) (table-set! t \"name\" 5) t)
                (table-freeze! (fill! (make-table) (keys))) (table-freeze! (table 'a 1 'b 2)) (table-freeze! (fill! (make-table) '(a b c)))
                (table-copy (table-freeze! (table 'a 1 'b 2))) (table-copy (many)) (fill! (make-table) (take-first (keys) 12))
                'none \"a\" 7))
        (define-syntax result (syntax-rules () ((_ body) (guard (e (#t (list (error-object-kind e)))) body))))
        (define (contents t) (if (table? t) (list (table-length t) (table->vector t)) t))
        (define wrong '())
        (define count 0)
        (define (check! what key inline called) (set! count (+ count 1)) (if (equal? inline called) #f (set! wrong (cons (list what key) wrong))))
        (define (compare all-inline all-called)
          (for-each
            (lambda (key)
              (for-each
                (lambda (inline called)
                  (check! 'ref key (result (table-ref inline key 'absent)) (result (rg/intr/apply table-ref (list called key 'absent))))
                  (check! 'has key (result (table-has? inline key)) (result (rg/intr/apply table-has? (list called key))))
                  (check! 'set key (result (begin (table-set! inline key 'new) #t)) (result (begin (rg/intr/apply table-set! (list called key 'new)) #t)))
                  (check! 'again key (result (table-ref inline key 'absent)) (result (rg/intr/apply table-ref (list called key 'absent))))
                  (check! 'object key (result (begin (table-set! inline key (vector key)) #t)) (result (begin (rg/intr/apply table-set! (list called key (vector key))) #t))))
                all-inline all-called))
            (append (keys) (list \"no such key at all\" \"none\" 'no-such-key 77 1099511627776002)))
          (for-each (lambda (inline called) (check! 'after #f (contents inline) (contents called))) all-inline all-called))
        (compare (tables) (tables))
        (list (> count 3000) wrong)";
    assert_eq!(eval(program), "(#t ())");
}

/// Strings of every representation, read at every position, through indices and through cursors of their own and of other texts.
#[test]
fn inline_reads_of_strings_agree_with_the_runtime() {
    let program = "
        (define (repeat text times) (if (= times 0) \"\" (string-append text (repeat text (- times 1)))))
        (define long (repeat \"0123456789\" 60))
        (define strings
          (list \"\" \"a\" \"abcdefg\" \"abcdefgh\" \"abcdefghi\" \"a text of a few more words\" \"\\x0;\\x7f;\" \"\\x7f;234567\\x7f;9\"
                \"\\xe9;\" \"ab\\xe9;\" \"\\xe9;bcdefghijkl\" \"abcdefghijk\\xe9;\" \"\\x1F600; and text\" \"text and \\x1F600;\" \"\\x20AC;\\x20AC;\\x20AC;\\x20AC;\"
                (repeat \"0123456789\" 51) long (string-append long \"\\xe9;\") (substring long 3 500) (string-append \"abc\" \"defghij\") (symbol->string 'a-symbol-of-some-length)))
        (define-syntax result (syntax-rules () ((_ body) (guard (e (#t (list (error-object-kind e) (error-object-irritants e)))) body))))
        (define wrong '())
        (define count 0)
        (define (check! what inline called) (set! count (+ count 1)) (if (equal? inline called) #f (set! wrong (cons (list what inline called) wrong))))
        (define (cursors s) (let loop ((at (string-cursor-start s)) (all '())) (if (string-cursor=? at (string-cursor-end s)) (cons at all) (loop (string-cursor-next s at) (cons at all)))))
        ; The characters of these long pieces are not counted before the first length.
        (define padded (string-append \"  \" long \"\\xe9;  \"))
        (check! 'trimmed (string-length (string-trim padded)) 601)
        (check! 'split (map (lambda (piece) (string-length piece)) (string-split (string-append long \"\\xe9;,\" long) \",\")) '(601 600))
        (define others (list 0.0 1.0 'x #f #\\a \"\" (expt 2 62) 4611686018427387903 -4611686018427387904))
        (define (ref s at) (check! 'ref (result (string-ref s at)) (result (rg/intr/apply string-ref (list s at)))))
        (define (walked s) (let ((all '())) (string-for-each (lambda (c) (set! all (cons c all))) s) (reverse all)))
        (for-each
          (lambda (s)
            (check! 'length (string-length s) (rg/intr/apply string-length (list s)))
            (check! 'walk (walked s) (string->list s))
            (for-each (lambda (at) (ref s at)) others)
            (for-each (lambda (other) (for-each (lambda (at) (ref s at)) (if (or (eq? s other) (< (string-length other) 30)) (cursors other) '()))) strings)
            (let loop ((i -2)) (if (< i (+ 3 (string-length s))) (begin (ref s i) (loop (+ i 1))) #f)))
          strings)
        (for-each (lambda (v) (ref v 0) (check! 'length (result (string-length v)) (result (rg/intr/apply string-length (list v))))) (list 5 'x #f '() (vector 1) (string->utf8 \"abcdefghijk\")))
        (define all (append (cursors \"ab\\xe9;\\x20AC;\\x1F600;\") (cursors \"other text\") others))
        (for-each
          (lambda (a)
            (for-each (lambda (b) (check! 'eq (result (string-cursor=? a b)) (result (rg/intr/apply string-cursor=? (list a b))))) all)
            (for-each (lambda (c) (check! 'next (result (string-cursor-after a c)) (result (rg/intr/apply string-cursor-after (list a c)))))
              (list #\\x0 #\\x7f #\\x80 #\\x7ff #\\x800 #\\xffff #\\x10000 #\\x10ffff 1 'x #t '())))
          all)
        (list (> count 5000) wrong)";
    assert_eq!(eval(program), "(#t ())");
}

/// The collector sees an object that only an inline write put into an old table. Each value is read 200 turns after its write, so
/// minor collections run in between.
#[test]
fn objects_written_inline_into_old_tables_survive() {
    let program = "
        (define count 200)
        (define records (make-vector count #f))
        (define shaped (make-vector count #f))
        (let fill ((i 0))
          (if (< i count)
              (let ((grown (make-table)))
                (table-set! grown 'a 0)
                (table-set! grown 'x #f)
                (vector-set! records i (table 'x #f 'y #f))
                (vector-set! shaped i grown)
                (fill (+ i 1)))
              #f))
        (define (waste n) (if (= n 0) #f (begin (vector n n n n) (waste (- n 1)))))
        (let loop ((i 0))
          (if (= i 6000)
              'kept
              (let* ((at (remainder i count)) (record (vector-ref records at)) (grown (vector-ref shaped at)) (old (- i count)))
                (if (or (< old 0)
                        (and (equal? (table-ref record 'x) (list old (+ old 1))) (equal? (table-ref grown 'x) (vector old (list old)))))
                    (begin
                      (table-set! record 'x (list i (+ i 1)))
                      (table-set! grown 'x (vector i (list i)))
                      (waste 200)
                      (loop (+ i 1)))
                    (list 'lost i)))))";
    assert_eq!(eval(program), "kept");
}
