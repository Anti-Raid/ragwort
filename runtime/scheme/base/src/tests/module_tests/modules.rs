use ragwort_common_core::{ExpectedArity, Fault};
use crate::{ExpandError, ExpandErrorKind};
use ragwort::host::{LoadProblem, Root};
use ragwort::host::modules::library_of;

use super::*;
use crate::runtime::{Outcome, TestRuntime};

#[path = "macros.rs"]
mod macros;
#[path = "limits.rs"]
mod limits;

/// The fuel of each load: enough for any test, so that only a test that loops forever runs out.
const LOAD_FUEL: u64 = 1 << 40;

/// A runtime with Scheme's libraries loaded, and the modules that the tests registered since.
struct Runtime {
    runtime: TestRuntime,
    /// The table that `require`s resolve in: Scheme's libraries, `scheme`, and the modules that [`module_in`] registered.
    libraries: Root,
    /// The `scheme` module, which every test module requires implicitly.
    scheme: Root,
}

/// Creates a runtime for a test, with a heap of 16 MiB. Scheme's libraries have already run in it.
fn arena() -> Runtime {
    arena_of(1 << 24)
}

/// Creates a runtime with a heap of `bytes` bytes, and loads Scheme's libraries and `scheme` into it.
fn arena_of(bytes: usize) -> Runtime {
    let mut runtime = TestRuntime::new(bytes);
    let libraries = runtime.make_libraries();
    let mut scheme = None;
    for (name, source) in ragwort::host::modules::MODULES.iter().chain([&ragwort::host::modules::SCHEME]) {
        match runtime.load_source(name, &[(name, source)], &libraries, &[], LOAD_FUEL).expect("the library loads") {
            Outcome::Ran { module, .. } => {
                runtime.add_to_libraries(&libraries, name, &module);
                scheme = Some(module);
            }
            Outcome::Raised(raised) => panic!("{name}: {}", runtime.report(&raised)),
            Outcome::Failed(error) => panic!("{name}: {}", runtime.problem(&error)),
        }
    }
    let scheme = scheme.expect("the scheme module");
    Runtime { runtime, libraries, scheme }
}

/// Loads the module `name` from `files`, runs it, and registers it so that modules loaded later can require it. It requires
/// `scheme` implicitly. Returns the written form of the last form's value, or the fault that a form raised.
fn module_in(arena: &mut Runtime, name: &str, files: &[&str]) -> Result<Result<String, Fault>, Error> {
    let mut named = Vec::with_capacity(files.len());
    for (index, text) in files.iter().enumerate() {
        named.push((format!("{name}-{index}"), *text));
    }
    let mut sources = Vec::with_capacity(named.len());
    for (file, text) in &named {
        sources.push((file.as_str(), *text));
    }
    let loaded = match arena.runtime.load_source(name, &sources, &arena.libraries, &[&arena.scheme], LOAD_FUEL) {
        Ok(loaded) => loaded,
        Err(fault) => return Ok(Err(fault)),
    };
    match loaded {
        Outcome::Ran { module, last, .. } => {
            arena.runtime.add_to_libraries(&arena.libraries, name, &module);
            Ok(Ok(arena.runtime.print(&last, true)))
        }
        Outcome::Raised(raised) => Ok(Err(arena.runtime.raised_fault(&raised))),
        Outcome::Failed(error) => Err(load_failure(&arena.runtime.problem(&error))),
    }
}

impl Runtime {
    /// Loads `text` as a module with `fuel` units of fuel, and does not register it. Returns the written form of its last form's
    /// value, or the fault that stopped it.
    fn load_with_fuel(&mut self, text: &str, fuel: u64) -> Result<Result<String, Fault>, Error> {
        let loaded = match self.runtime.load_source("probe", &[("probe", text)], &self.libraries, &[&self.scheme], fuel) {
            Ok(loaded) => loaded,
            Err(fault) => return Ok(Err(fault)),
        };
        match loaded {
            Outcome::Ran { last, .. } => Ok(Ok(self.runtime.print(&last, true))),
            Outcome::Raised(raised) => Ok(Err(self.runtime.raised_fault(&raised))),
            Outcome::Failed(error) => Err(load_failure(&self.runtime.problem(&error))),
        }
    }

    /// Returns the least fuel with which `text` loads and runs, as [`Runtime::load_with_fuel`] loads it.
    fn fuel_to_load(&mut self, text: &str) -> u64 {
        let (mut short, mut enough) = (0, 1 << 10);
        while self.load_with_fuel(text, enough) == Ok(Err(Fault::OutOfFuel)) {
            short = enough;
            enough *= 2;
        }
        while enough - short > 1 {
            let middle = short + (enough - short) / 2;
            if self.load_with_fuel(text, middle) == Ok(Err(Fault::OutOfFuel)) {
                short = middle;
            } else {
                enough = middle;
            }
        }
        enough
    }
}

/// The expansion errors of [`ExpandErrorKind`] that a load can report, found again by their messages.
const EXPAND_KINDS: [ExpandErrorKind; 23] = {
    use ExpandErrorKind::*;
    [
        BadSyntax, Duplicate, Definition, NoExpression, Immutable, Unbound, Conflict, Resolve, NotProvided, NotDefined, NoConstructor,
        Ambiguous, Unsupported, Transformer, ThreeDSyntax, MacroOutOfFuel, Phase, ForSyntax, UnknownIntrinsic,
        NoSpread, Label, LabelInLambda, Language,
    ]
};

/// The read errors that a load can report, found again by their messages.
const READ_KINDS: [ragwort_reader_scheme::ErrorKind; 13] = {
    use ragwort_reader_scheme::ErrorKind::*;
    [UnexpectedClose, Unclosed, EmptyQuote, BadDot, Unsupported, BadNumber, BadChar, BadEscape, BadByte, InvalidUtf8, LoneBrace, EmptyHole, UnclosedHole]
};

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
        return Error::Expand(ExpandError { kind: ExpandErrorKind::MissingVariant { missing: missing.into() }, start, end });
    }
    for kind in READ_KINDS {
        if kind.to_string() == problem {
            return Error::Read(ragwort_reader_scheme::ReadError { kind, start, end });
        }
    }
    if let Some(kind) = arity_error(problem) {
        return Error::Expand(ExpandError { kind, start, end });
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
                let kind = ExpandErrorKind::Arity { expected, got };
                if kind.to_string() == problem {
                    return Some(kind);
                }
            }
        }
    }
    None
}

#[test]
fn scheme_calls_intrinsics_with_rg_intr() {
    let mut arena = arena();
    let bindings = "(provide add) (define (add a b) (rg/intr + a b)) (add 2 3)";
    assert_eq!(module_in(&mut arena, "host", &[bindings]), Ok(Ok("5".into())));
    assert_eq!(module_in(&mut arena, "bot", &["(require \"host\") (add 4 5)"]), Ok(Ok("9".into())));
    // `rg/intr` names the machine operations too. `mark-value` gives its default when no mark has the key.
    assert_eq!(module_in(&mut arena, "marks", &["(rg/intr mark-value 'missing 7)"]), Ok(Ok("7".into())));
    let unknown = module_in(&mut arena, "plain", &["(rg/intr frob 1 2)"]);
    assert!(matches!(&unknown, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::UnknownIntrinsic), "{unknown:?}");
}

#[test]
fn intrinsic_wrappers_inline_into_the_modules_that_require_them() {
    let mut arena = arena();
    let bindings = "(define (add a b) (rg/intr + a b)) (provide (all-defined-out))";
    assert_eq!(module_in(&mut arena, "host", &[bindings]), Ok(Ok("#<void>".into())));
    // A module that names no group requires `host` and calls the wrapper. A third module
    // requires the second and calls a procedure that wraps the wrapper.
    let wrapper = "(require \"host\") (define (add10 n) (add n 10)) (provide add10) (add 1 2)";
    assert_eq!(module_in(&mut arena, "mid", &[wrapper]), Ok(Ok("3".into())));
    assert_eq!(module_in(&mut arena, "bot", &["(require \"mid\") (list (add10 5) (map add10 '(1 2)))"]), Ok(Ok("(15 (11 12))".into())));
}

#[test]
fn a_modules_files_are_one_body() {
    let mut arena = arena();
    // Code in each file refers by name to the definitions of the other file. The exception is a definition that a macro
    // introduces hygienically.
    let first = "(define (inc x) (+ x 1))
                 (define-syntax def-hidden (syntax-rules () ((_ get) (begin (define secret 42) (define (get) secret)))))
                 (def-hidden get-secret)
                 (define (use) (list (twice 5) (inc 10) (get-secret)))";
    let second = "(define (twice x) (+ x x))
                  (define result (use))
                  result";
    assert_eq!(module_in(&mut arena, "main", &[first, second]), Ok(Ok("(10 11 42)".into())));
    let defines = "(define-syntax def-hidden (syntax-rules () ((_ get) (begin (define secret 42) (define (get) secret))))) (def-hidden get-secret)";
    assert_eq!(module_in(&mut arena, "other", &[defines, "(get-secret)"]), Ok(Ok("42".into())));
    let hidden = module_in(&mut arena, "other", &[defines, "secret"]);
    assert!(matches!(&hidden, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::Unbound), "{hidden:?}");
    // A module can provide definitions from any of its files.
    let provides = "(provide twice) (define (twice x) (+ x x))";
    module_in(&mut arena, "mixed", &["(provide inc) (define (inc x) (+ x 1))", provides]).unwrap().unwrap();
    let main = module_in(&mut arena, "user", &["(require mixed) (inc (twice 2))"]);
    assert_eq!(main, Ok(Ok("5".into())));
}

#[test]
fn procedures_with_optional_parameters_are_called_across_modules_and_files() {
    let mut arena = arena();
    let lib = "(provide greet) (define (greet name [greeting \"hi\"]) (string-append greeting \" \" name))";
    module_in(&mut arena, "lib", &[lib]).unwrap().unwrap();
    let user = module_in(&mut arena, "user", &["(require lib) (list (greet \"al\") (greet \"al\" \"yo\"))"]);
    assert_eq!(user, Ok(Ok("(\"hi al\" \"yo al\")".into())));
    // Within one module, code in each file calls a procedure that the other file defines.
    let first = "(define (f [k 1]) k) (define (use) (g 3))";
    let second = "(define (g j) (f j)) (use)";
    assert_eq!(module_in(&mut arena, "main", &[first, second]), Ok(Ok("3".into())));
    // There are no keyword procedures, so the intrinsic that made them is gone.
    let made = module_in(&mut arena, "made", &["(rg/intr keyword-procedure #f (lambda (k) k) '(#:k) '())"]);
    assert!(matches!(&made, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::UnknownIntrinsic), "{made:?}");
}

/// A procedure that only its own definition names gets no template. A call that a macro builds from a string still runs it, but
/// is not inlined. A procedure that another form names, or that the module exports, keeps its template.
#[test]
fn procedures_that_no_other_form_names_get_no_template() {
    let mut arena = arena();
    // `helper` adds 100.
    let helper = "(define (helper x) (+ x 100))";
    let built = format!(
        "{helper}
         (define-syntax call-built
           (lambda (stx) (syntax-case stx () ((_ e) (with-syntax ((h (datum->syntax stx (string->symbol (string-append \"hel\" \"per\"))))) #'(h e))))))
         (define (use y) (call-built y))"
    );
    assert_eq!(module_in(&mut arena, "built-run", &[&format!("{built} (use 1)")]).unwrap().unwrap(), "101");
    // An exported procedure keeps its template, so a module that requires it can inline it.
    module_in(&mut arena, "exports", &[&format!("(provide helper) {helper}")]).unwrap().unwrap();
}

/// A constructor of another module calls its field predicates through that module's variables, whose templates the module keeps.
/// So a call of the constructor tests the fields in place, and so does a call of a subtype's constructor.
#[test]
fn a_constructor_of_another_module_tests_its_fields_in_place() {
    let mut arena = arena();
    let library = "(provide (struct-out item)) (struct item ([id (lambda (v) (integer? v))] [name (or/c string? symbol?)]))";
    module_in(&mut arena, "items", &[library]).unwrap().unwrap();
    let run = "(require items) (struct tagged item ([tag symbol?]))
               (list (item-id (item 1 \"a\")) (guard (e (#t (error-object-message e))) (tagged 1 2 'x)) (guard (e (#t (error-object-message e))) (item 'no 'x)))";
    assert_eq!(module_in(&mut arena, "item-run", &[run]), Ok(Ok("(1 \"tagged.name: value rejected by field predicate\" \"item.id: value rejected by field predicate\")".into())));
}

#[test]
fn calls_with_the_same_arguments_are_made_once() {
    let mut arena = arena();
    let changed = "(let* ([v (vector 1 2)] [a (vector-ref v 0)]) (vector-set! v 0 5) (list a (vector-ref v 0) (equal? v (vector 5 2))))";
    assert_eq!(module_in(&mut arena, "changed", &[changed]), Ok(Ok("(1 5 #t)".into())));
}

#[test]
fn code_that_gives_the_same_value_in_each_round_runs_before_the_loop() {
    let mut arena = arena();
    // A field read that a test in the loop makes safe stays behind the test.
    let tested = "(struct point (x y)) (define (f s n) (let loop ([i 0] [acc 0]) (if (= i n) acc (loop (+ i 1) (if (point? s) (+ acc (point-x s)) acc))))) (list (f 'x 5) (f (point 2 0) 3))";
    assert_eq!(module_in(&mut arena, "tested", &[tested]), Ok(Ok("(0 6)".into())));
    // An instruction that can fault stays behind one before it in the header that can fault too, so the first fault is the same.
    let order = "(define (f v n) (let loop ([i n]) (if (< (quotient 1 i) (vector-length v)) (loop (- i 1)) i))) (rg/guard e (f 'x 0) e)";
    let raised = module_in(&mut arena, "order", &[order]);
    assert!(matches!(&raised, Ok(Ok(text)) if text.contains("quotient")), "{raised:?}");
    // A loop that runs no round faults where it did before.
    let none = "(define (f v n) (let loop ([i 0]) (if (= i n) 'done (begin (vector-length v) (loop (+ i 1)))))) (f 'x 0)";
    assert_eq!(module_in(&mut arena, "none", &[none]), Ok(Ok("done".into())));
}

/// Another module uses what a library holds after a collection: structs, procedures with optional parameters and clauses, closures, and data.
#[test]
fn a_library_holds_its_modules_values() {
    let library = "(provide (struct-out point) (struct-out user #:omit-constructor) make-user greet next! table big area total pick none)
                   (struct point (x [y #:mutable]))
                   (struct user (name age))
                   (define (make-user name age) (user name age))
                   (define (greet name [greeting \"hello\"]) (string-append greeting \", \" name))
                   (define next! (let ((n 0)) (lambda () (set! n (+ n 1)) n)))
                   (next!)
                   (define table (list 'apple \"a string that is too long to fit in a word\" #(1 2 3) #\\x 1.5 (point 1 2)))
                   (define big (expt 2 100))
                   (define (area p) (match p [(point x y) (* x y)]))
                   (define pick (case-lambda [(a) (list 'one a)] [(a b) (list 'two b)] [(a b . more) more]))
                   (define none (case-lambda))";
    let hosted = "(define (total a b) (rg/intr + a b))";
    let user = "(require library)
                (define p (point 3 4))
                (set-point-y! p 5)
                (list (area p) (match (make-user \"ann\" 3) [(user name _ ...) name]) (greet \"bo\") (greet \"cy\" \"hi\") (next!) (next!)
                      (eq? (car table) 'apple) table (+ big 1) (total 20 22) (struct-copy point p [x 9]) (equal? (point 1 2) (list-ref table 5))
                      (string->symbol \"apple\") (eq? (string->symbol \"apple\") (car table)))";
    let expected = "(15 \"ann\" \"hello, bo\" \"hi, cy\" 2 3 #t (apple \"a string that is too long to fit in a word\" #(1 2 3) #\\x 1.5 #(struct:point 1 2)) 1267650600228229401496703205377 42 #(struct:point 9 5) #t apple #t)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "library", &[library, hosted]).map(|ran| ran.is_ok()), Ok(true));
    arena.runtime.collect();
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
    // The clauses of a procedure come with its code.
    let clauses = "(require library) (list (pick 1) (pick 1 2) (pick 1 2 3) (apply pick '(4)) (guard (e (#t 'refused)) (none)))";
    assert_eq!(module_in(&mut arena, "clauses", &[clauses]), Ok(Ok("((one 1) (two 2) (3) (one 4) refused)".into())));
    let wrong = module_in(&mut arena, "wrong", &["(require library) (user \"ann\" 3)"]);
    assert!(matches!(&wrong, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::NoConstructor), "{wrong:?}");
}

/// A table of a library is complete for the modules that use it after a collection. Its entries keep their order, and each key still finds its entry.
#[test]
fn a_librarys_tables_keep_their_keys() {
    let library = "(provide scores point lookup ann half)
                   (define point (list 1 2))
                   (define scores (table 'ann 1 \"a key that is too long to fit in a word\" 2 3 'three 2.5 'half point 'here))
                   (table-set! scores (expt 2 100) 'big)
                   (table-delete! scores 3)
                   (define (lookup key) (table-ref scores key 'none))
                   (define (ann) (table-ref scores 'ann 'gone))
                   (define (half) (table-ref scores 2.5))
                   (ann) (half)";
    let user = "(require library)
                (list (ann) (half) (table->list scores) (lookup 'ann) (lookup \"a key that is too long to fit in a word\") (lookup 3) (lookup 2.5) (lookup (expt 2 100)) (lookup point) (lookup (list 1 2))
                      (begin (table-set! scores 'new 9) (table-delete! scores 'ann) (table-keys scores)) (ann))";
    let expected = "(1 half ((ann . 1) (\"a key that is too long to fit in a word\" . 2) (2.5 . half) ((1 2) . here) (1267650600228229401496703205376 . big)) 1 2 none half big here none \
                    (\"a key that is too long to fit in a word\" 2.5 (1 2) 1267650600228229401496703205376 new) gone)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "library", &[library]).map(|ran| ran.is_ok()), Ok(true));
    arena.runtime.collect();
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
}

/// A type test that the kinds of its argument decide is compiled away. See `types.rs` in `ragwort-compiler`.
#[test]
fn a_type_test_that_the_kinds_decide_is_compiled_away() {
    let mut arena = arena();
    let run = "(define (a x) (car x) (if (pair? x) 'pair 'other))
               (define (b y) (let ([n (+ y 1)]) (if (number? n) n 0)))
               (define (c . r) (vector? r))
               (define (d x) (guard (e (#t (pair? x))) (car x) 'body))
               (list (a '(1)) (b 2) (c 1 2) (d 5))";
    assert_eq!(module_in(&mut arena, "run", &[run]), Ok(Ok("(pair 3 #f #f)".into())));
}

/// `struct-meta-ref` with a constant key is a cached instruction. On a value of known type whose meta table exists at compile time,
/// as an imported type's does once its module has run, it is a constant.
#[test]
fn a_meta_lookup_is_cached_or_folded() {
    let mut arena = arena();
    let library = "(provide (struct-out point)) (define (point-iter p) 'iter) (struct point (x y) #:meta {'iter point-iter 'n 1})";
    module_in(&mut arena, "metas", &[library]).unwrap().unwrap();
    let run = "(require metas) (define (f p) (struct-meta-ref p 'iter)) (list ((f (point 1 2)) 0) (struct-meta-ref (point 1 2) 'n))";
    assert_eq!(module_in(&mut arena, "meta-run", &[run]), Ok(Ok("(iter 1)".into())));
}

/// A module variable defined as a frozen table of constants is read at compile time by later forms, and by a module that imports it.
/// Nothing is folded where the table could change or the variable could be assigned.
/// A call of a `case-lambda` whose number of arguments is known is inlined from the template of the clause that it runs.
#[test]
fn a_call_of_a_case_lambda_with_a_known_count_runs_its_clause() {
    let mut arena = arena();
    let library = "(provide pair*) (define pair* (case-lambda [(a) a] [(a b) (cons a b)] [(a b . rest) (cons a (cons b rest))]))";
    module_in(&mut arena, "pairs", &[library]).unwrap().unwrap();
    // A call with more arguments gives the rest clause a list that the call builds. The arguments are evaluated in the order written.
    let ordered = "(require pairs) (define seen '()) (define (note x) (set! seen (cons x seen)) x) (list (pair* (note 1) (note 2) (note 3) (note 4)) seen)";
    assert_eq!(module_in(&mut arena, "ordered", &[ordered]), Ok(Ok("((1 2 3 4) (4 3 2 1))".into())));
    // A call that does not know the procedure runs the clause that takes its number of arguments. A number that no clause takes is refused.
    let indirect = "(require pairs) (list (apply pair* '(1 2 3)) (map pair* '(1 2) '(3 4)) (pair* 5))";
    assert_eq!(module_in(&mut arena, "indirect", &[indirect]), Ok(Ok("((1 2 3) ((1 . 3) (2 . 4)) 5)".into())));
    assert_eq!(module_in(&mut arena, "none", &["(require pairs) (pair*)"]), Ok(Err(Fault::Arity)));
    let assigned = "(define two (case-lambda [(a) (list 'one a)] [(a b) (list 'two a b)]))
                    (define (f x y) (two x y))
                    (define before (f 1 2))
                    (set! two (lambda args (cons 'new args)))
                    (list before (f 1 2) (two 3))";
    assert_eq!(module_in(&mut arena, "assigned", &[assigned]), Ok(Ok("((two 1 2) (new 1 2) (new 3))".into())));
    // An assigned procedure exports no clauses, so another module calls whatever the variable holds.
    let exported = "(provide two swap!) (define two (case-lambda [(a) 'one] [(a b) 'two])) (define (swap!) (set! two (lambda args 'new)))";
    module_in(&mut arena, "exported", &[exported]).unwrap().unwrap();
    assert_eq!(module_in(&mut arena, "exported-user", &["(require exported) (define a (two 1 2)) (swap!) (list a (two 1 2))"]), Ok(Ok("(two new)".into())));
    // A clause can call its own procedure, and a `case-lambda` that a macro makes works as before.
    let recursive = "(define len (case-lambda [(xs) (len xs 0)] [(xs n) (if (null? xs) n (len (cdr xs) (+ n 1)))]))
                     (define-syntax two-ways (syntax-rules () ((_ a b) (case-lambda [() a] [(x) b]))))
                     (define made (two-ways 'none 'one))
                     (list (len '(a b c)) (made) (made 1))";
    assert_eq!(module_in(&mut arena, "recursive", &[recursive]), Ok(Ok("(3 none one)".into())));
    // A clause too big for a template does not keep a small clause from being inlined. A call that runs the big one stays a call.
    let big = (0..60).fold("a".to_string(), |sum, _| format!("(+ b {sum})"));
    module_in(&mut arena, "mixed", &[&format!("(provide mixed) (define mixed (case-lambda [(a) (- a 1)] [(a b) {big}]))")]).unwrap().unwrap();
    assert_eq!(module_in(&mut arena, "mixed-result", &["(require mixed) (list (mixed 5) (mixed 1 2))"]), Ok(Ok("(4 121)".into())));
}

#[test]
fn calls_of_the_module_s_own_procedures_are_inlined() {
    let mut arena = arena();
    // A later assignment makes the check fail, and the call goes ahead.
    let reassigned = "(define (sq x) (* x x)) (define (f y) (sq y)) (define before (f 5)) (set! sq (lambda (x) (+ x 1))) (list before (f 5))";
    assert_eq!(module_in(&mut arena, "reassigned", &[reassigned]), Ok(Ok("(25 6)".into())));
    // The template of `f` keeps the plain call of `sq`, and the module keeps the template of `sq`. A module that requires `f`
    // inlines both, so `g` returns a constant.
    assert_eq!(module_in(&mut arena, "own", &["(provide f) (define (sq x) (* x x)) (define (f y) (sq y))"]), Ok(Ok("#<void>".into())));
    assert_eq!(module_in(&mut arena, "own-result", &["(require own) (f 4)"]), Ok(Ok("16".into())));
    // A template holds symbols and keywords by name. Each expansion interns the name, which gives the same symbol or keyword.
    let named = "(provide name) (define (name n) (rg/switch n ['zero] ['#:one] [else 'other])) (define (g x) (list (name x) 'k))";
    assert_eq!(module_in(&mut arena, "named", &[named]), Ok(Ok("#<void>".into())));
    let same = "(require named) (list (eq? (name 0) 'zero) (eq? (name 1) '#:one) (eq? (name 9) 'other))";
    assert_eq!(module_in(&mut arena, "named-user", &[same]), Ok(Ok("(#t #t #t)".into())));
}

#[test]
fn reads_of_frozen_tables_of_constants_are_folded() {
    let mut arena = arena();
    let read = "(list (table-ref colors 'red) (table-ref colors 'green 0) (table-has? colors 'blue) (table-has? colors 'green) (table-length colors) (table-frozen? colors))";
    let defined = format!("(provide colors read) (define colors (table-freeze! {{'red 1 'blue 2}})) (define (read) {read})");
    assert_eq!(module_in(&mut arena, "colors", &[&format!("{defined} (read)")]), Ok(Ok("(1 0 #t #f 2 #t)".into())));
    // A later file assigns the variable. The compiler finds that assignment before it compiles the form that reads the variable.
    let first = "(define colors (table-freeze! {'red 1})) (define (red) (table-ref colors 'red)) (define (other) (table-freeze! {'red 2}))";
    assert_eq!(module_in(&mut arena, "mixed", &[first, "(set! colors (other)) (red)"]), Ok(Ok("2".into())));
}

#[test]
fn structs_provided_without_their_constructor_are_only_matched() {
    use crate::ExpandErrorKind;
    let mut arena = arena();
    let users = "(provide (struct-out user #:omit-constructor) make-user)
                 (struct user (name [age #:mutable]) #:extra-constructor-name raw-user)
                 (define (make-user name age) (if (string? name) (user name age) (raw-user \"nobody\" 0)))
                 (struct-copy user (make-user 'x 1) [age 2])";
    assert_eq!(module_in(&mut arena, "users", &[users]), Ok(Ok("#(struct:user \"nobody\" 2)".into())));
    // Every binding except the constructors is imported, and the struct's name works in a `match` pattern.
    let reader = "(require users) (define u (make-user \"ann\" 3)) (set-user-age! u 4)
                  (list (match u [(user name age) (list name age)]) (match u [(user name _ ...) name]) (match 5 [(user _ ...) 'user] [_ 'other])
                        (user? u) (user-name u) u struct:user)";
    let expected = "((\"ann\" 4) \"ann\" other #t \"ann\" #(struct:user \"ann\" 4) #<struct-type:user>)";
    assert_eq!(module_in(&mut arena, "reader", &[reader]), Ok(Ok(expected.into())));
    let renamed = "(require (prefix-in u: users)) (match (u:make-user \"bo\" 1) [(u:user name _) name])";
    assert_eq!(module_in(&mut arena, "renamed", &[renamed]), Ok(Ok("\"bo\"".into())));
    // A module that requires `users` cannot construct a `user`, except through the other procedures that `users` provides.
    let wrong = [
        ("(user \"ann\" 3)", ExpandErrorKind::NoConstructor),
        ("user", ExpandErrorKind::NoConstructor),
        ("(map user '(\"ann\") '(3))", ExpandErrorKind::NoConstructor),
        ("(struct-copy user (make-user \"ann\" 3) [age 5])", ExpandErrorKind::NoConstructor),
        ("(struct admin user (level))", ExpandErrorKind::BadSyntax),
        ("(raw-user \"ann\" 3)", ExpandErrorKind::Unbound),
        ("(set! user 1)", ExpandErrorKind::Immutable),
    ];
    for (text, kind) in wrong {
        let result = module_in(&mut arena, "wrong", &[&format!("(require users) {text}")]);
        assert!(matches!(&result, Err(Error::Expand(e)) if e.kind == kind), "{text}: {result:?}");
    }
    for (text, kind) in [("(provide (struct-out p #:nope))", ExpandErrorKind::BadSyntax), ("(provide (struct-out p #:omit-constructor) p)", ExpandErrorKind::Duplicate)] {
        let result = module_in(&mut arena, "wrong", &[&format!("{text} (struct p (x))")]);
        assert!(matches!(&result, Err(Error::Expand(e)) if e.kind == kind), "{text}: {result:?}");
    }
}

#[test]
fn structs_are_used_across_modules() {
    let mut arena = arena();
    let shapes = "(provide (struct-out point) (struct-out session) origin)
                  (struct point (x [y #:mutable]))
                  (struct session (token) #:identity-eq?)
                  (define origin (point 0 0))";
    module_in(&mut arena, "shapes", &[shapes]).unwrap().unwrap();
    let user = "(require shapes)
                (struct point3 point (z))
                (define p (point3 1 2 3))
                (set-point-y! p 20)
                (define (first-of p) (point-x p))
                (list p (first-of p) (point-y p) (point? origin) (point3? origin) (equal? origin (point 0 0)) (session-token (session 7)) (equal? (session 1) (session 1))
                      struct:point (map point-x (list origin)))";
    let expected = "(#(struct:point3 1 20 3) 1 20 #t #f #t 7 #f #<struct-type:point> (0))";
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
    // A struct's name refers to its type under whatever name it is required. That also holds for a struct that `(all-defined-out)` exports with everything else.
    let renamed = "(require (prefix-in s: shapes)) (struct p3 s:point (z)) (list (s:point-x (p3 1 2 3)) (s:point? (s:point 1 2)) (s:point? (p3 1 2 3)))";
    assert_eq!(module_in(&mut arena, "renamed", &[renamed]), Ok(Ok("(1 #t #t)".into())));
    module_in(&mut arena, "all", &["(provide (all-defined-out)) (struct pair2 (a b))"]).unwrap().unwrap();
    let all = "(require all) (struct triple pair2 (c)) (list (pair2-b (triple 1 2 3)) (pair2? (pair2 1 2)))";
    assert_eq!(module_in(&mut arena, "uses-all", &[all]), Ok(Ok("(2 #t)".into())));
    // `struct-out` exports exactly the bindings that the struct form defines.
    let hidden = module_in(&mut arena, "hidden", &["(require shapes) set-point-x!"]);
    assert!(matches!(&hidden, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::Unbound), "{hidden:?}");
    let not_one = module_in(&mut arena, "not-one", &["(provide (struct-out f)) (define (f) 1)"]);
    assert!(matches!(&not_one, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::NotDefined), "{not_one:?}");
    // A struct of another module can be extended, assigned, copied and matched. A module's files share their structs.
    module_in(&mut arena, "pairs", &["(provide (struct-out pair2)) (struct pair2 (a [b #:mutable]))"]).unwrap().unwrap();
    let pair_user = "(require pairs) (struct triple pair2 (c)) (define t (triple 1 2 3)) (set-pair2-b! t 20)
                     (list (match t [(triple a b c) (list a b c)]) (struct-copy pair2 t [a 10]) (match (pair2 5 6) [(pair2 a _) a]))";
    assert_eq!(module_in(&mut arena, "pair-user", &[pair_user]), Ok(Ok("((1 20 3) #(struct:pair2 10 20) 5)".into())));
    let mixed = ["(struct cell (v))", "(struct labelled cell (name)) (define (unwrap c) (match c [(cell v) v])) (unwrap (labelled 4 'four))"];
    assert_eq!(module_in(&mut arena, "mixed", &mixed), Ok(Ok("4".into())));
    // A sealed struct stays sealed in the modules that require it.
    let bank = "(provide (struct-out account) (struct-out receipt))
                (struct account (id [balance #:mutable]))
                (struct receipt (amount) #:sealed)";
    module_in(&mut arena, "bank", &[bank]).unwrap().unwrap();
    let customer = "(require bank) (struct savings account (rate)) (define s (savings 1 5 2)) (set-account-balance! s 9) (list s (receipt-amount (receipt 3)))";
    assert_eq!(module_in(&mut arena, "customer", &[customer]), Ok(Ok("(#(struct:savings 1 9 2) 3)".into())));
    let sealed = module_in(&mut arena, "sealed", &["(require bank) (struct more receipt (x))"]);
    assert!(matches!(&sealed, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::BadSyntax), "{sealed:?}");
    // Code cannot use the compiler-only intrinsics that a struct form is built from, by name or with `rg/intr`.
    for name in ["make-struct", "struct-ref", "struct-field", "struct-set!"] {
        let scheme = module_in(&mut arena, "direct", &[&format!("(require bank) ({name} struct:account 1 2)")]);
        assert!(matches!(&scheme, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::Unbound), "{name}: {scheme:?}");
    }
    let direct = [
        ("make-struct", "(rg/intr make-struct struct:account 1 -1)"),
        ("struct-ref", "(rg/intr struct-ref (account 1 1) struct:account 0)"),
        ("struct-set!", "(rg/intr struct-set! (account 1 1) struct:account 1 -1)"),
        ("struct-field", "(rg/intr struct-field (account 1 1) 0)"),
        ("make-struct", "(rg/intr/apply make-struct struct:account '(1 -1))"),
    ];
    for (name, body) in direct {
        let result = module_in(&mut arena, "direct", &[&format!("(require bank) {body}")]);
        assert!(matches!(&result, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::UnknownIntrinsic), "{name}: {result:?}");
    }
    // Any code can use the intrinsics that inspect a whole struct.
    let whole = "(require bank) (define a (account 1 5)) (cons (rg/intr struct-fields (rg/intr struct-type a)) (rg/intr struct->list a))";
    assert_eq!(module_in(&mut arena, "whole", &[whole]), Ok(Ok("((id balance) 1 5)".into())));
    // A module's other file cannot assign a binding that a struct form defines either.
    let assigned = module_in(&mut arena, "main", &["(struct point (x))", "(set! point-x 1)"]);
    assert!(matches!(&assigned, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::Immutable), "{assigned:?}");
    assert_eq!(module_in(&mut arena, "main", &["(struct point (x))", "(point-x (point 4))"]), Ok(Ok("4".into())));
}

#[test]
fn enums_are_used_across_modules() {
    let mut arena = arena();
    module_in(&mut arena, "shapes", &["(provide (enum-out Shape)) (enum Shape (Circle radius) (Rect width height) Empty)"]).unwrap().unwrap();
    let area = "(define (area s) (match s [(Shape:Circle r) (* 3 r r)] [(Shape:Rect w h) (* w h)] [Shape:Empty 0]))";
    let scheme = format!("(require shapes) {area} (list (area (Shape:Circle 2)) (area (Shape:Rect 2 5)) (area Shape:Empty) (Shape? Shape:Empty))");
    assert_eq!(module_in(&mut arena, "scheme-user", &[&scheme]), Ok(Ok("(12 10 0 #t)".into())));
    // A match over the variants of an enum from another module must handle each of them.
    let partial = "(require shapes) (define (f s) (match s [(Shape:Circle r) r] [Shape:Empty 0]))";
    let missing = module_in(&mut arena, "partial", &[partial]);
    let rect = crate::ExpandErrorKind::MissingVariant { missing: "`Shape:Rect`".into() };
    assert!(matches!(&missing, Err(Error::Expand(e)) if e.kind == rect), "{missing:?}");
    // A module's files share an enum, and `enum-out` in one file exports an enum that another file declares.
    let mixed = ["(enum Light Red Green)", "(provide (enum-out Light)) (define (go? l) (match l [Light:Green #t] [Light:Red #f])) (list (go? Light:Green) (go? Light:Red))"];
    assert_eq!(module_in(&mut arena, "mixed", &mixed), Ok(Ok("(#t #f)".into())));
    assert_eq!(module_in(&mut arena, "mixed-user", &["(require mixed) (eq? Light:Red Light:Red)"]), Ok(Ok("#t".into())));
    // A macro that expands to an enum works in another module. The names come from the use.
    let macros = "(define-syntax two-sided (syntax-rules () ((_ name a b) (enum name a b)))) (provide two-sided)";
    module_in(&mut arena, "enum-macros", &[macros]).unwrap().unwrap();
    let used = "(require enum-macros) (two-sided Coin Heads Tails) (define (flip c) (match c [Coin:Heads Coin:Tails] [Coin:Tails Coin:Heads])) (eq? (flip Coin:Heads) Coin:Tails)";
    assert_eq!(module_in(&mut arena, "macro-user", &[used]), Ok(Ok("#t".into())));
    let direct = module_in(&mut arena, "direct", &["(%enum Coin Heads Tails)"]);
    assert!(matches!(&direct, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::Unbound), "{direct:?}");
}

#[test]
fn a_file_assigns_a_procedure_that_another_file_defines() {
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "main", &["(define (f k) k)", "(set! f 1) f"]), Ok(Ok("1".into())));
}

#[test]
fn errors_in_any_file_of_a_module_are_reported() {
    let mut arena = arena();
    let read = module_in(&mut arena, "main", &["(define x", "1"]);
    assert!(matches!(&read, Err(Error::Read(_))), "{read:?}");
    let expand = module_in(&mut arena, "main", &["1", "(if)"]);
    assert!(matches!(&expand, Err(Error::Expand(_))), "{expand:?}");
    // An empty require or provide spec is bad syntax.
    for text in ["(require ())", "(provide ())"] {
        let scheme = module_in(&mut arena, "main", &[text]);
        assert!(matches!(&scheme, Err(Error::Expand(e)) if e.kind == crate::ExpandErrorKind::BadSyntax), "{text}: {scheme:?}");
    }
}

/// Checks the facts that the compiler derives about struct values. The compiler must use each fact and must not assume more than it knows.
#[test]
fn struct_code_is_optimized() {
    let mut arena = arena();
    let kinds = "(provide (struct-out point) (struct-out point3) (struct-out circle) (struct-out cell))
                 (struct point (x y)) (struct point3 point (z)) (struct circle (r)) (struct cell ([v #:mutable]))";
    module_in(&mut arena, "kinds", &[kinds]).unwrap().unwrap();
    // The same holds for any number of clauses. Thirty clauses over three types test for each type once.
    let long: String = (0..30).map(|i| [format!("[(point {i} y) (+ y {i})]"), format!("[(circle {i}) {i}]"), format!("[(cell {i}) {i}]")][i % 3].clone()).collect();

    // The optimized code still computes the right results.
    let run = "(require kinds)
        (define (sum a b) (let ((p (point a b))) (+ (point-x p) (point-y p))))
        (define (twice g) (let ((p (point (g) (g)))) (list (point? p) (point-y p) (point-x p))))
        (define (kept n g) (let ((c (cell n))) (g c) (cell-v c)))
        (define (both p) (+ (point-x p) (point-y p)))
        (define (after p c) (if c (point-x p) 0) (point-y p))
        (define (kind v) (if (point? v) (list (point3? v) (circle? v) (struct? v) (pair? v)) (if (circle? v) 'circle 'other)))
        (define (area v) (match v [(point3 _ _ z) z] [(point x y) (+ x y)] [(circle r) r] [_ 'none]))
        (define n 0) (define (next) (set! n (+ n 1)) n)
        (define (caught thunk) (guard (e (#t (error-object-kind e))) (thunk)))
        (define (bump n) (let ((c (cell n))) (set-cell-v! c (+ (cell-v c) 1)) (if (cell? c) (cell-v c) 0)))
        (define (counter n) (let ((c (cell n))) (lambda () (set-cell-v! c (+ (cell-v c) 1)) (cell-v c))))
        (define count (counter 10))
        (define (which v) (cond [(point3? v) 1] [(point? v) 2] [(point3? v) 3] [else 4]))
        (define (twice-x p) (let ((a (point-x p))) (+ a (point-x p))))
        (define (square-x p) (* (point-x p) (point-x p)))
        (define (helped n) (let ((c (cell n)) (get (lambda (x) (cell-v x)))) (set-cell-v! c (+ (get c) 1)) (get c)))
        (define (origin-sum) (+ (* (point-x origin) (point-x origin)) (point-y origin)))
        (define (stale c g) (let ((a (cell-v c))) (g c) (+ a (cell-v c))))
        (define (pick v) (match v [(point 0 y) y] [(circle r) r] [(point x y) (+ x y)] [_ 'none]))
        (define (deep v) (match v [(point3 0 _ z) z] [(circle 0) 'dot] [(point3 x _ _) x] [(circle r) r] [(point x y) (+ x y)] [(cell (? pair?)) 'pair] [(cell v) v] [_ 'other]))
        (define (long v) (match v LONG [_ 'none]))
        (define (through p) (lambda (h) (let ((a (point-x p))) (h) (+ a (point-x p) (point-y p)))))
        (define (branched c h) (let ((a (point-x origin))) (if c (h) 0) (+ a (if c (point-y origin) (point-x origin)))))
        (define picked (list (map pick (list (point 0 7) (point 1 2) (circle 3) (point3 0 1 2) 5))
                             (map deep (list (point3 0 1 2) (point3 4 5 6) (circle 0) (circle 9) (point 1 2) (cell '(1)) (cell 8) 'x))))
        (define origin (point 1 2))
        (define (moved v) (let ((a (point-x origin))) (set! origin v) (list a (caught (lambda () (point-y origin))))))
        (define (swapped) (let ((a (point-x origin))) (set! origin (point 5 6)) (+ a (point-y origin))))
        (define more
          (list (map long (list (point 27 1) (point 0 1) (circle 28) (cell 29) (cell 2) (point 5 5) (point3 9 1 1) 'x))
                ((through (point 3 4)) list) (branched #f list) (branched #t (lambda () (set! origin (point 5 60)))) (begin (set! origin (point 1 2)) 'reset)
                (bump 4) (count) (count) (map which (list (point3 1 2 3) (point 1 2) (circle 1))) (twice-x (point 4 5))
                (stale (cell 1) (lambda (c) (set-cell-v! c 10))) (square-x (point 3 0)) (helped 6) (origin-sum) (swapped) (moved 'gone)
                (caught (lambda () (twice-x 5))) (caught (lambda () (square-x 'x)))))
        (list (sum 1 2) (twice next) (kept 1 (lambda (c) (set-cell-v! c 9))) (both (point3 1 2 3)) (after (point 1 2) #f)
              (kind (point 1 2)) (kind (point3 1 2 3)) (kind (circle 1)) (kind 5)
              (map area (list (point3 1 2 3) (point 1 2) (circle 4) 'x))
              (caught (lambda () (both 5))) (caught (lambda () (both (circle 1)))) (caught (lambda () (after (circle 1) #f)))
              more picked)";
    let expected = "(3 (#t 2 1) 9 3 2 (#f #f #t #f) (#t #f #t #f) circle other (3 3 4 none) wrong-type wrong-type wrong-type \
                    ((28 1 28 29 2 none 10 none) 10 2 61 reset 5 11 12 (1 2 4) 8 11 9 7 3 7 (5 wrong-type) wrong-type wrong-type) \
                    ((7 3 3 1 none) (2 4 dot 9 3 pair 8 other)))";
    assert_eq!(module_in(&mut arena, "runs", &[&run.replace("LONG", &long)]), Ok(Ok(expected.into())));
}

/// A table literal that the code uses only through constant keys is never made: its keys become variables. The code gives the
/// values that a table would give.
#[test]
fn local_table_literals_are_replaced_by_their_keys() {
    let mut arena = arena();
    let text = "(provide opts f g h d r area)
                (define (opts a o) (+ a (table-ref o 'size 1) (table-ref o 'hello 2)))
                (define (f i) (opts i {'size 3 'hello 4}))
                (define (g i) (opts i {'size 3}))
                (define (h i)
                  (let ((o {'a i 'b 2}))
                    (table-set! o 'a (+ (table-ref o 'a) 1))
                    (list (table-ref o 'a) (table-has? o 'b) (table-has? o 'c) (table-length o) (table? o) (table-frozen? o))))
                (define (d)
                  (let ((o {'k 1}) (n 0))
                    (+ (table-ref o 'k (begin (set! n (+ n 1)) 0)) (table-ref o 'z (begin (set! n (+ n 10)) 5)) n)))
                (define (r) (let ((o {'k 1})) (table-set! o 'k 7) o))
                (define (area w) (let/tbl [(width 'width 1) (height 'height 1)] {'width w} (* width height)))";
    let run = format!("{text} (list (f 1) (g 1) (h 5) (d) (table-ref (r) 'k) (area 6))");
    assert_eq!(module_in(&mut arena, "run", &[&run]), Ok(Ok("(8 6 (6 #t #f 2 #t #f) 17 7 6)".into())));
}

/// Dots on a local table literal give the values that dots on a table would give.
#[test]
fn dots_on_local_table_literals_agree_with_tables() {
    let text = "(define pass #f) (set! pass (lambda (t) t)) (define n 0) (define (next) (set! n (+ n 1)) n)
                (define (refused thunk) (guard (e (#t (error-object-kind e))) (thunk)))
                (define (reads t) (list t.a t.b t.none))
                (define (writes i) (let ((o {'a i 'b (next)})) (set! o.a (+ o.a o.b)) (set! o.b (next)) (list o.a o.b o.none (table-ref o 'a) (table-length o))))
                (define (added) (let ((o {'a 1})) (set! o.b 2) (list o.a o.b (table-length o))))
                (define (looped) (let ((o {'sum 0})) (let loop ((i 0)) (if (< i 10) (begin (set! o.sum (+ o.sum i)) (loop (+ i 1))) o.sum))))
                (define (captured) (let ((o {'k 1})) (define (bump) (set! o.k (+ o.k 1)) o.k) (bump) (bump) o.k))
                (define (frozen) (let ((o (table-freeze! {'a 1}))) (list o.a (refused (lambda () (set! o.a 2))) o.a)))
                (define (after) (let ((o {'a 1})) (set! o.a 5) (table-ref (pass o) 'a)))
                (list (let ((t {'a 1 'b 2})) (reads t)) (reads (pass {'a 1 'b 2})) (writes 10) (added) (looped) (captured) (frozen) (after))";
    let expected = "((1 2 #nil) (1 2 #nil) (11 2 #nil 11 2) (1 2 2) 45 3 (1 immutable 1) 5)";
    assert_eq!(module_in(&mut arena(), "dots", &[text]), Ok(Ok(expected.into())));
}

/// A table literal that is passed on before a read, or whose read passes it on, stays a table, so the read sees what the callee
/// did to it. A frozen literal refuses writes.
#[test]
fn table_literals_that_escape_before_a_read_stay_tables() {
    let mut arena = arena();
    let text = "(define bump #f)
                (set! bump (lambda (t) (table-set! t 'k (+ (table-ref t 'k) 10)) 0))
                (define (after) (let ((o {'k 1})) (table-set! o 'k 2) (bump o) (table-ref o 'k)))
                (define (inside) (let ((o {'k 1})) (table-ref o 'k (bump o))))
                (define (twice) (let ((o {'k 1})) (bump o) (bump o) (table-ref o 'k)))
                (define (frozen) (let ((o (table-freeze! {'k 1}))) (table-ref o 'k)))
                (list (after) (inside) (twice) (frozen))";
    assert_eq!(module_in(&mut arena, "escapes", &[text]), Ok(Ok("(12 11 21 1)".into())));
    let refused = "(define (write) (let ((o (table-freeze! {'k 1}))) (table-set! o 'k 2) (table-ref o 'k))) (write)";
    assert_eq!(module_in(&mut arena, "refused", &[refused]), Ok(Err(Fault::Immutable)));
}

/// A frozen table of fields has a shape of its own, the frozen twin of the shape of its keys. A module that uses the library sees the
/// table frozen, and the tables that it makes with the same keys are not.
#[test]
fn a_librarys_frozen_tables_stay_frozen() {
    let library = "(provide fresh fields keyed grown)
                   (define (fresh n) {'id n 'name \"a name\"})
                   (define fields (table-freeze! (fresh 1)))
                   (define keyed (let ([t (make-table)]) (table-set! t 10 'ten) (table-set! t \"a key that is too long to fit in a word\" 'long) (table-freeze! t)))
                   (define grown (let ([t (fresh 2)]) (table-set! t 7 'seven) (table-freeze! t)))";
    let user = "(require library)
                (define (refused thunk) (guard (e (#t (error-object-kind e))) (thunk)))
                (define made (fresh 3))
                (table-set! made 'id 30)
                (table-set! made 'more #t)
                (list (table-frozen? fields) (table-frozen? keyed) (table-frozen? grown) (table-frozen? made)
                      (refused (lambda () (table-set! fields 'id 9))) (refused (lambda () (table-set! fields 'more 9)))
                      (refused (lambda () (table-set! keyed 10 9))) (refused (lambda () (table-delete! grown 7)))
                      (table->list fields) (table-ref keyed 10) (table-ref grown 7) (table->list made)
                      (table-frozen? (table-copy fields)) (table-frozen? (table-freeze! (fresh 4))) (equal? fields (fresh 1)))";
    let expected = "(#t #t #t #f immutable immutable immutable immutable ((id . 1) (name . \"a name\")) ten seven ((id . 30) (name . \"a name\") (more . #t)) #f #t #t)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "library", &[library]).map(|ran| ran.is_ok()), Ok(true));
    arena.runtime.collect();
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
}

/// A shape is a constant of the code that uses it. The code makes working tables from it in the modules that use it.
#[test]
fn a_librarys_table_calls_keep_their_keys() {
    let library = "(provide fresh kept)
                   (define (fresh n) (table 'id n \"a key that is too long to fit in a word\" 'long 2.5 'half))
                   (define kept (fresh 1))";
    let user = "(require library)
                (list (table->list kept) (table->list (fresh 2)) (begin (table-set! kept 'more 3) (table-delete! kept 2.5) (table-keys kept))
                      (table-ref (fresh 4) \"a key that is too long to fit in a word\") (table-ref (fresh 5) 'id) (equal? (fresh 6) (fresh 6)))";
    let expected = "(((id . 1) (\"a key that is too long to fit in a word\" . long) (2.5 . half)) ((id . 2) (\"a key that is too long to fit in a word\" . long) (2.5 . half)) \
                    (id \"a key that is too long to fit in a word\" more) long 5 #t)";
    let mut arena = arena();
    assert_eq!(module_in(&mut arena, "library", &[library]).map(|ran| ran.is_ok()), Ok(true));
    arena.runtime.collect();
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
}
