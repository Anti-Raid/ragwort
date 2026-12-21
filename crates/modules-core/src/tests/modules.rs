use std::sync::OnceLock;

use ragwort_common_core::{ExpectedArity, Fault};
use ragwort_common_core::host::{HostCx, HostLibrary, host_call};
use ragwort_common_types::num::NumError;
use ragwort_common_types::string::StrError;
use ragwort_scheme::{ExpandError, ExpandErrorKind};
use ragwort_wasm_host::{Access, Engine, Export, HostDispatch, Loaded, WasmHandle, WasmHostLib, WasmRuntime};
use ragwort_wasm_wasmtime::Wasmtime;

use super::*;

#[path = "macros.rs"]
mod macros;
#[path = "hosts.rs"]
mod hosts;
#[path = "intrinsics.rs"]
mod intrinsics;

/// The fuel of each load: enough for any test, so that only a test that loops forever runs out.
const LOAD_FUEL: u64 = 1 << 40;

/// The engine and the compiled runtime, shared by every test: the runtime compiles once per run of the tests.
static ENGINE: OnceLock<(Wasmtime, <Wasmtime as Engine>::Module)> = OnceLock::new();

/// Returns the shared engine and runtime. The runtime is the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names.
fn engine() -> &'static (Wasmtime, <Wasmtime as Engine>::Module) {
    ENGINE.get_or_init(|| {
        let path = match std::env::var("RAGWORT_TEST_RUNTIME") {
            Ok(path) => path,
            Err(_) => concat!(env!("CARGO_MANIFEST_DIR"), "/../../assets/ragwort_wasm_gc.wasm").to_string(),
        };
        let bytes = std::fs::read(path).expect("the runtime asset");
        let engine = Wasmtime::new().expect("an engine");
        let module = engine.load(&bytes).expect("the runtime compiles");
        (engine, module)
    })
}

/// A runtime with Scheme's libraries loaded, and the modules that the tests registered since.
struct Runtime {
    runtime: WasmRuntime<Wasmtime>,
    /// The table that `require`s resolve in: Scheme's libraries, `scheme`, and the modules that [`module_in`] registered.
    libraries: WasmHandle,
    /// The `scheme` module, which every test module requires implicitly.
    scheme: WasmHandle,
}

/// The host calls of every test runtime. A runtime takes its host calls once, when it starts, so it has those of every test.
static LIBS: [WasmHostLib; 9] = [
    WasmHostLib::of::<Calc>(),
    WasmHostLib::of::<sums::Sums>(),
    WasmHostLib::of::<products::Products>(),
    WasmHostLib::of::<events::Events>(),
    WasmHostLib::of::<shaped::Shaped>(),
    WasmHostLib::of::<hosts::Text>(),
    WasmHostLib::of::<hosts::Calls>(),
    WasmHostLib::of::<intrinsics::Calc>(),
    WasmHostLib::of::<intrinsics::Other>(),
];

const HOSTS: HostDispatch = HostDispatch { libs: &LIBS };

/// Creates a runtime for a test, with a heap of 16 MiB and the host calls of [`HOSTS`]. Scheme's libraries have already run in it.
fn arena() -> Runtime {
    arena_of(1 << 24)
}

/// Creates a runtime with a heap of `bytes` bytes and the host calls of [`HOSTS`], and loads Scheme's libraries and `scheme`
/// into it.
fn arena_of(bytes: usize) -> Runtime {
    let (engine, module) = engine();
    let heap = u32::try_from(bytes).expect("a heap that fits the runtime");
    let mut runtime = WasmRuntime::with_module(engine, module, heap, HOSTS).expect("a runtime");
    let libraries = runtime.make_libraries().expect("the libraries' table");
    let mut scheme = None;
    for (name, source) in ragwort_scheme::MODULES.iter().chain([&ragwort_scheme::SCHEME]) {
        match runtime.load_source(name, &[(name, source)], &libraries, &[], LOAD_FUEL).expect("the library loads") {
            Loaded::Ran { module, .. } => {
                runtime.add_to_libraries(&libraries, name, &module).expect("room for the library");
                scheme = Some(module);
            }
            Loaded::Raised { message, .. } | Loaded::Failed { message, .. } => panic!("{name}: {message}"),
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
        Loaded::Ran { module, last, .. } => {
            arena.runtime.add_to_libraries(&arena.libraries, name, &module).expect("room for the module");
            Ok(Ok(arena.runtime.print(&last, true).expect("the value prints")))
        }
        Loaded::Raised { raised, .. } => Ok(Err(raised_fault(arena, &raised))),
        Loaded::Failed { message, span } => Err(load_failure(&message, span)),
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
            Loaded::Ran { last, .. } => Ok(Ok(self.runtime.print(&last, true).expect("the value prints"))),
            Loaded::Raised { raised, .. } => Ok(Err(raised_fault(self, &raised))),
            Loaded::Failed { message, span } => Err(load_failure(&message, span)),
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

/// The fault of each kind of [`Fault::KINDS`], in its order: what a raised error object of that kind stands for here.
const FAULTS: [Fault; 26] = [
    Fault::Malformed,
    Fault::OutOfMemory,
    Fault::WrongType,
    Fault::OutOfRange,
    Fault::Immutable,
    Fault::Arity,
    Fault::NotProcedure,
    Fault::Unbound,
    Fault::Finished,
    Fault::OutOfFuel,
    Fault::Error,
    Fault::NotPending,
    Fault::Num(NumError::DivideByZero),
    Fault::Num(NumError::NoExactValue),
    Fault::Num(NumError::NotInteger),
    Fault::Str(StrError::TooLong),
    Fault::Syntax,
    Fault::Str(StrError::NotUtf8),
    Fault::ValueCount,
    Fault::ContinuationUsed,
    Fault::NoField,
    Fault::NoCoroutine,
    Fault::Cancelled,
    Fault::CheckedField,
    Fault::NotBuilt,
    Fault::ImproperList,
];

/// Returns the fault of the error object `raised`, by its kind.
fn raised_fault(arena: &mut Runtime, raised: &WasmHandle) -> Fault {
    let kind = arena
        .runtime
        .step(|session| {
            let bits = session.with_cx(|cx| cx.root_value(raised)).expect("the raised value").bits();
            let mut result = [0];
            session.instance().call(Export::ErrorKind, &[bits], &mut result).expect("gc_error_kind");
            result[0] as i32
        })
        .expect("a step");
    let index = usize::try_from(kind).unwrap_or_else(|_| panic!("raised a value that is not an error object"));
    FAULTS[index]
}

/// The expansion errors of [`ExpandErrorKind`] that a load can report, found again by their messages.
const EXPAND_KINDS: [ExpandErrorKind; 25] = {
    use ExpandErrorKind::*;
    [
        BadSyntax, Duplicate, Definition, NoExpression, Immutable, Unbound, Conflict, Resolve, NotProvided, NotDefined, NoConstructor,
        Ambiguous, Unsupported, Transformer, ThreeDSyntax, MacroOutOfFuel, Phase, ForSyntax, NotAForm, UnknownIntrinsic,
        UnknownRequest, NoSpread, Label, LabelInLambda, Language,
    ]
};

/// The read errors that a load can report, found again by their messages.
const READ_KINDS: [ragwort_reader_scheme::ErrorKind; 13] = {
    use ragwort_reader_scheme::ErrorKind::*;
    [UnexpectedClose, Unclosed, EmptyQuote, BadDot, Unsupported, BadNumber, BadChar, BadEscape, BadByte, InvalidUtf8, LoneBrace, EmptyHole, UnclosedHole]
};

/// Returns the error of a source that did not load, from the `file:line:column: problem` message and the span of a load.
fn load_failure(message: &str, span: Option<(u32, u32)>) -> Error {
    let problem = match message.splitn(4, ':').nth(3) {
        Some(problem) => problem.trim_start(),
        None => message,
    };
    let (start, end) = span.unwrap_or((0, 0));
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
    panic!("a load failed with {message}")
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

/// A library with one host call: `add` adds two fixnums.
#[derive(HostLibrary)]
#[host_library(crate = ragwort_common_core::host)]
enum Calc {
    Add,
}

#[host_call(crate = ragwort_common_core::host, name = "add")]
fn add(first: i64, second: i64) -> Result<i64, Fault> {
    first.checked_add(second).ok_or(Fault::OutOfRange)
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
    assert!(matches!(&unknown, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::UnknownIntrinsic), "{unknown:?}");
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
    assert!(matches!(&hidden, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{hidden:?}");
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
    assert!(matches!(&made, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::UnknownIntrinsic), "{made:?}");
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
    arena.runtime.collect().expect("a collection");
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
    // The clauses of a procedure come with its code.
    let clauses = "(require library) (list (pick 1) (pick 1 2) (pick 1 2 3) (apply pick '(4)) (guard (e (#t 'refused)) (none)))";
    assert_eq!(module_in(&mut arena, "clauses", &[clauses]), Ok(Ok("((one 1) (two 2) (3) (one 4) refused)".into())));
    let wrong = module_in(&mut arena, "wrong", &["(require library) (user \"ann\" 3)"]);
    assert!(matches!(&wrong, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::NoConstructor), "{wrong:?}");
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
    arena.runtime.collect().expect("a collection");
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
}

/// A type test that the kinds of its argument decide is compiled away. See `types.rs` in `ragwort-common-compiler`.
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

/// Host-owned data exposed as external tables: an event that the host received, which programs read, and a set of counters, which programs also modify.
mod events {
    use ragwort_common_core::host::{HostCx, HostOut, HostTable, HostVector, Key, Refused};

    use super::*;

    /// A message with the kinds of field that a JSON payload has: a number, text, a nested object, an array, `false` and `null`.
    struct Message;
    struct Author;

    #[derive(Default)]
    struct Counters(Vec<(String, i64)>);

    /// The names that a message mentions. This is an array of the payload, exposed as an external vector and read in place.
    struct Mentions;

    /// A vector of numbers that programs can modify.
    struct Numbers(Vec<i64>);

    impl HostVector for Mentions {
        fn len(&self) -> usize {
            2
        }

        fn get(&self, index: usize, out: &mut dyn HostOut) {
            out.string(["ann", "bo"][index]);
        }
    }

    impl HostVector for Numbers {
        fn writable(&self) -> bool {
            true
        }

        fn len(&self) -> usize {
            self.0.len()
        }

        fn get(&self, index: usize, out: &mut dyn HostOut) {
            out.integer(self.0[index]);
        }

        fn set(&mut self, index: usize, value: Key<'_>) -> Result<(), Refused> {
            let Key::Integer(number) = value else { return Err(Refused) };
            self.0[index] = number;
            Ok(())
        }
    }

    const FIELDS: [&str; 6] = ["id", "content", "author", "mentions", "pinned", "edited"];

    impl HostTable for Message {
        fn len(&self) -> usize {
            FIELDS.len()
        }

        fn has(&self, key: Key<'_>) -> bool {
            matches!(key, Key::Symbol(name) if FIELDS.contains(&name))
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            match key {
                Key::Symbol("id") => out.integer(7),
                Key::Symbol("content") => out.string("hello from the host"),
                Key::Symbol("author") => out.table(Box::new(Author), 0),
                Key::Symbol("mentions") => out.vector(Box::new(Mentions), 0),
                Key::Symbol("pinned") => out.boolean(false),
                Key::Symbol("edited") => out.none(),
                _ => return false,
            }
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            FIELDS.into_iter().map(Key::Symbol).collect()
        }
    }

    impl HostTable for Author {
        fn len(&self) -> usize {
            1
        }

        fn has(&self, key: Key<'_>) -> bool {
            key == Key::Symbol("name")
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            if !self.has(key) {
                return false;
            }
            out.string("cy");
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            vec![Key::Symbol("name")]
        }
    }

    impl HostTable for Counters {
        fn writable(&self) -> bool {
            true
        }

        fn len(&self) -> usize {
            self.0.len()
        }

        fn has(&self, key: Key<'_>) -> bool {
            matches!(key, Key::String(name) if self.0.iter().any(|(held, _)| held == name))
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            let Key::String(name) = key else { return false };
            let Some(&(_, count)) = self.0.iter().find(|(held, _)| held == name) else { return false };
            out.integer(count);
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            self.0.iter().map(|(name, _)| Key::String(name)).collect()
        }

        fn set(&mut self, key: Key<'_>, value: Key<'_>) -> Result<(), Refused> {
            let (Key::String(name), Key::Integer(count)) = (key, value) else { return Err(Refused) };
            match self.0.iter_mut().find(|(held, _)| held == name) {
                Some(entry) => entry.1 = count,
                None => self.0.push((name.to_string(), count)),
            }
            Ok(())
        }

        fn delete(&mut self, key: Key<'_>) -> bool {
            let before = self.0.len();
            self.0.retain(|(held, _)| key != Key::String(held));
            self.0.len() < before
        }

        fn clear(&mut self) {
            self.0.clear();
        }
    }

    /// The host calls that make the host's tables. They run on every back end.
    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_common_core::host)]
    pub enum Events {
        #[host(MakeMessage)] Message,
        #[host(MakeCounters)] Counters,
        #[host(MakeNumbers)] Numbers,
        #[host(MakeSquared)] Squared,
        #[host(MakeText)] Text,
        #[host(TextRange)] Range,
    }

    /// The host's text of `make-text`, which counts its reads.
    #[derive(Clone)]
    pub struct Counted(std::sync::Arc<str>);

    thread_local! {
        /// The reads of every `Counted` text so far.
        pub static TEXT_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    impl ragwort_common_core::host::HostText for Counted {
        fn text(&self) -> &str {
            TEXT_READS.with(|reads| reads.set(reads.get() + 1));
            &self.0
        }
    }

    /// Makes a string of the host's text: `len` copies of `x`.
    #[host_call(crate = ragwort_common_core::host, name = "make-text")]
    fn make_text<'gc, C: HostCx<'gc>>(cx: &mut C, len: i64) -> Result<C::Value, Fault> {
        let len = usize::try_from(len).map_err(|_| Fault::OutOfRange)?;
        let made = cx.external_string(Counted("x".repeat(len).into()))?;
        Ok(cx.str_value(made))
    }

    /// Returns the byte range of `string` in the host's text that it was made of, as a list, or `#f`.
    #[host_call(crate = ragwort_common_core::host, name = "text-range")]
    fn text_range<'gc, C: HostCx<'gc>>(cx: &mut C, string: C::Value) -> Result<C::Value, Fault> {
        let string = cx.as_str(string).ok_or(Fault::WrongType)?;
        let Some((_, range)) = cx.host_text::<Counted>(string) else { return Ok(cx.boolean(false)) };
        let start = cx.integer(range.start as i64)?;
        let end = cx.integer(range.end as i64)?;
        cx.list(&[start, end])
    }

    #[host_call(crate = ragwort_common_core::host, name = "message")]
    fn make_message<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<C::Table, Fault> {
        cx.external_table(Message, None, 0)
    }

    #[host_call(crate = ragwort_common_core::host, name = "counters")]
    fn make_counters<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<C::Table, Fault> {
        cx.external_table(Counters::default(), None, 0)
    }

    #[host_call(crate = ragwort_common_core::host, name = "numbers")]
    fn make_numbers<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<C::Vector, Fault> {
        cx.external_vector(Numbers(vec![1, 2, 3]), 24)
    }

    thread_local! {
        /// The reads of every `Squared` table so far.
        pub static SQUARED_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    /// Squares under integer keys, and an `Author` table under `-1`. It holds its cache limit.
    struct Squared(Option<usize>);

    impl HostTable for Squared {
        fn len(&self) -> usize {
            0
        }

        fn has(&self, key: Key<'_>) -> bool {
            matches!(key, Key::Integer(_))
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            let Key::Integer(number) = key else { return false };
            SQUARED_READS.with(|reads| reads.set(reads.get() + 1));
            if number == -1 {
                out.table(Box::new(Author), 0);
            } else {
                out.integer(number.wrapping_mul(number));
            }
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            Vec::new()
        }

        fn cache_limit(&self) -> Option<usize> {
            self.0
        }
    }

    /// Makes a `Squared` table with the cache limit `limit`, or with none if `limit` is negative.
    #[host_call(crate = ragwort_common_core::host, name = "squared")]
    fn make_squared<'gc, C: HostCx<'gc>>(cx: &mut C, limit: i64) -> Result<C::Table, Fault> {
        cx.external_table(Squared(usize::try_from(limit).ok()), None, 0)
    }
}

/// A host call makes a string of the host's text without a copy, and a later host call gets the text back with the string's
/// range in it. A part that shares the text keeps it, and a short text is copied, so it has no host text.
#[test]
fn a_host_text_comes_back_to_the_host() {
    let mut arena = arena();
    let bindings = "(define (make-text len) (rg/intr make-text len)) (define (text-range s) (rg/intr text-range s)) (provide (all-defined-out))";
    assert_eq!(module_in(&mut arena, "texts", &[bindings]), Ok(Ok("#<void>".into())));
    let program = "(require \"texts\")
                   (define s (make-text 100))
                   (list (string-length s) (text-range s) (text-range (substring s 10 90)) (text-range (substring s 0 3))
                         (text-range (make-text 10)) (string=? (make-text 10) \"xxxxxxxxxx\"))";
    assert_eq!(module_in(&mut arena, "ranges", &[program]), Ok(Ok("(100 (0 100) (10 90) #f #f #t)".into())));
    let kept = "(require \"texts\") (define kept (make-text 70)) (provide kept)";
    assert_eq!(module_in(&mut arena, "kept", &[kept]), Ok(Ok("#<void>".into())));
    // The range comes from the string, so getting the text back reads none of it.
    let before = events::TEXT_READS.with(std::cell::Cell::get);
    let back = "(require \"texts\" \"kept\") (text-range kept)";
    assert_eq!(module_in(&mut arena, "back", &[back]), Ok(Ok("(0 70)".into())));
    assert_eq!(events::TEXT_READS.with(std::cell::Cell::get), before);
}

/// A program uses a host-owned table as it uses a table of its own: it can read it, iterate over it, compare it and print it. It can modify the table only if the host's type is writable.
#[test]
fn programs_use_tables_the_host_holds() {
    let mut arena = arena();
    let bindings = "(define (message) (rg/intr message)) (define (counters) (rg/intr counters)) (define (numbers) (rg/intr numbers)) (provide (all-defined-out))";
    assert_eq!(module_in(&mut arena, "events", &[bindings]), Ok(Ok("#<void>".into())));
    let reading = "(require \"events\")
                   (define msg (message))
                   (list (table? msg) (table-length msg) (table-ref msg 'id) (table-ref msg 'content) (table-ref (table-ref msg 'author) 'name) (vector-ref (table-ref msg 'mentions) 1)
                         (eq? (table-ref msg 'author) (table-ref msg 'author)) (eq? (table-ref msg 'content) (table-ref msg 'content))
                         (table-ref msg 'missing) (table-ref msg 'missing 'none) (table-ref msg \"id\") (table-has? msg 'missing) (table-ref msg (list 'id)))";
    assert_eq!(module_in(&mut arena, "reading", &[reading]), Ok(Ok("(#t 6 7 \"hello from the host\" \"cy\" \"bo\" #t #t #f none #f #f #f)".into())));
    // `false`, `null` and a missing key are three distinct cases.
    let nothing = "(require \"events\")
                   (define msg (message))
                   (map (lambda (key) (list (table-has? msg key) (table-ref msg key 'absent) (if (table-ref msg key) 'true 'false))) '(pinned edited deleted))";
    assert_eq!(module_in(&mut arena, "nothing", &[nothing]), Ok(Ok("((#t #f false) (#t #none false) (#f absent false))".into())));
    let walking = "(require \"events\")
                   (define msg (message))
                   (define seen '())
                   (table-for-each (lambda (key value) (set! seen (cons key seen))) msg)
                   (list (reverse seen) (table-keys msg) (length (table->list msg)) (table->list (table-copy (table-ref msg 'author)))
                         (equal? (table-ref msg 'author) (table 'name \"cy\")) (equal? (table 'name \"cy\") (table-ref msg 'author)) (equal? msg (message)) (equal? msg (table 'id 7))
                         msg)";
    let written = "((id content author mentions pinned edited) (id content author mentions pinned edited) 6 ((name . \"cy\")) #t #t #t #f \
                   #table((id . 7) (content . \"hello from the host\") (author . #table((name . \"cy\"))) (mentions . #(\"ann\" \"bo\")) (pinned . #f) (edited . #none)))";
    assert_eq!(module_in(&mut arena, "walking", &[walking]), Ok(Ok(written.into())));
    let refused = "(require \"events\")
                   (define msg (message))
                   (define (kind thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e)))) (thunk)))
                   (list (kind (lambda () (table-set! msg 'id 8))) (kind (lambda () (table-delete! msg 'id))) (kind (lambda () (table-clear! msg))) (kind (lambda () (table-update! msg 'id (lambda (id) (+ id 1)))))
                         (table-ref msg 'id) (table-length msg))";
    assert_eq!(module_in(&mut arena, "refused", &[refused]), Ok(Ok("((immutable table-set!) (immutable table-delete!) (immutable table-clear!) (immutable table-set!) 7 6)".into())));
    // A table that programs cannot modify is frozen, and its host promises that it never changes. A module that imports one reads it when it
    // is compiled. A writable table is read when the code runs.
    let exported = "(require \"events\") (provide msg counted) (define msg (message)) (define counted (counters))";
    assert_eq!(module_in(&mut arena, "event-data", &[exported]), Ok(Ok("#<void>".into())));
    let same = "(require \"event-data\") (define (f) (list (table-ref msg 'id) (table-has? msg 'missing) (table-length msg) (table-frozen? msg) (eq? (table-ref msg 'author) (car (list (table-ref msg 'author))))))";
    assert_eq!(module_in(&mut arena, "same", &[&format!("{same} (f)")]), Ok(Ok("(7 #f 6 #t #t)".into())));
    // An array of the payload is a host-owned vector. A vector that the program can modify is host-owned too.
    let arrays = "(require \"events\")
                  (define msg (message))
                  (define names (table-ref msg 'mentions))
                  (define nums (numbers))
                  (define (kind thunk) (guard (e (#t (list (error-object-kind e) (error-object-who e)))) (thunk)))
                  (list (vector? names) (vector-length names) (vector-ref names 0) (vector->list names) (equal? names (vector \"ann\" \"bo\")) (equal? (vector \"ann\" \"bo\") names) (equal? names (vector \"ann\"))
                        (eq? names (table-ref msg 'mentions)) names
                        (kind (lambda () (vector-set! names 0 \"x\"))) (kind (lambda () (vector-ref names 2))) (kind (lambda () (vector-ref names -1)))
                        (begin (vector-set! nums 1 20) (vector->list nums)) (kind (lambda () (vector-set! nums 0 \"one\"))) (kind (lambda () (vector-set! nums 3 1))) (vector-ref nums 1) nums
                        (vector-map string-length names) (vector-map (lambda (name n) (list name n)) names nums) (let ((sum 0)) (vector-for-each (lambda (n) (set! sum (+ sum n))) nums) sum))";
    let read = "(#t 2 \"ann\" (\"ann\" \"bo\") #t #t #f #t #(\"ann\" \"bo\") (immutable vector-set!) (out-of-range vector-ref) (out-of-range vector-ref) \
                (1 20 3) (wrong-type vector-set!) (out-of-range vector-set!) 20 #(1 20 3) #(3 2) #((\"ann\" 1) (\"bo\" 20)) 24)";
    assert_eq!(module_in(&mut arena, "arrays", &[arrays]), Ok(Ok(read.into())));
    let counting = "(require \"events\")
                    (define counts (counters))
                    (table-set! counts \"hits\" 1)
                    (table-update! counts \"hits\" (lambda (hits) (+ hits 1)))
                    (table-update! counts \"misses\" (lambda (misses) (+ misses 1)) 0)
                    (define (kind thunk) (guard (e (#t (error-object-kind e))) (thunk)))
                    (list (table->list counts) (table-length counts) (kind (lambda () (table-set! counts \"hits\" \"many\"))) (kind (lambda () (table-set! counts 'hits 1))) (table-ref counts \"hits\")
                          (table-delete! counts \"hits\") (table-delete! counts \"hits\") (table-keys counts) (table->list counts) (begin (table-clear! counts) (list (table-length counts) counts)))";
    assert_eq!(module_in(&mut arena, "counting", &[counting]), Ok(Ok("(((\"hits\" . 2) (\"misses\" . 1)) 2 wrong-type wrong-type 2 #t #f (\"misses\") ((\"misses\" . 1)) (0 #table()))".into())));
}

/// The libraries `sums` and `products` each have a host call that combines two fixnums. The two host calls do different things, and each module
/// calls one of them.
mod sums {
    use super::*;

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_common_core::host)]
    pub enum Sums {
        CombineSum,
    }

    #[host_call(crate = ragwort_common_core::host, name = "combine-sum")]
    fn combine_sum(first: i64, second: i64) -> Result<i64, Fault> {
        first.checked_add(second).ok_or(Fault::OutOfRange)
    }
}

mod products {
    use super::*;

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_common_core::host)]
    pub enum Products {
        CombineProduct,
    }

    #[host_call(crate = ragwort_common_core::host, name = "combine-product")]
    fn combine_product(first: i64, second: i64) -> Result<i64, Fault> {
        first.checked_mul(second).ok_or(Fault::OutOfRange)
    }
}

/// Each module calls the host call of its own library, although the two have the same name in Scheme.
#[test]
fn each_library_calls_its_own_host_call() {
    let user = "(require (prefix-in s: sums) (prefix-in p: products)) (list (s:combine 3 4) (p:combine 3 4) (map s:combine '(1 2) '(3 4)) (map p:combine '(1 2) '(3 4)))";
    let mut arena = arena();
    module_in(&mut arena, "sums", &["(provide combine) (define (combine a b) (rg/intr combine-sum a b))"]).unwrap().unwrap();
    module_in(&mut arena, "products", &["(provide combine) (define (combine a b) (rg/intr combine-product a b))"]).unwrap().unwrap();
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok("(7 12 (4 6) (3 8))".into())));
}

#[test]
fn structs_provided_without_their_constructor_are_only_matched() {
    use ragwort_scheme::ExpandErrorKind;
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
    assert!(matches!(&hidden, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{hidden:?}");
    let not_one = module_in(&mut arena, "not-one", &["(provide (struct-out f)) (define (f) 1)"]);
    assert!(matches!(&not_one, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::NotDefined), "{not_one:?}");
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
    assert!(matches!(&sealed, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::BadSyntax), "{sealed:?}");
    // Code cannot use the compiler-only intrinsics that a struct form is built from, by name or with `rg/intr`.
    for name in ["make-struct-type", "make-struct", "struct-ref", "struct-field", "struct-set!"] {
        let scheme = module_in(&mut arena, "direct", &[&format!("(require bank) ({name} struct:account 1 2)")]);
        assert!(matches!(&scheme, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{name}: {scheme:?}");
    }
    let direct = [
        ("make-struct-type", "(rg/intr make-struct-type 'forged #f '() '() 0)"),
        ("make-struct", "(rg/intr make-struct struct:account 1 -1)"),
        ("struct-ref", "(rg/intr struct-ref (account 1 1) struct:account 0)"),
        ("struct-set!", "(rg/intr struct-set! (account 1 1) struct:account 1 -1)"),
        ("struct-field", "(rg/intr struct-field (account 1 1) 0)"),
        ("make-struct", "(rg/intr/apply make-struct struct:account '(1 -1))"),
    ];
    for (name, body) in direct {
        let result = module_in(&mut arena, "direct", &[&format!("(require bank) {body}")]);
        assert!(matches!(&result, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::UnknownIntrinsic), "{name}: {result:?}");
    }
    // Any code can use the intrinsics that inspect a whole struct.
    let whole = "(require bank) (define a (account 1 5)) (cons (rg/intr struct-fields (rg/intr struct-type a)) (rg/intr struct->list a))";
    assert_eq!(module_in(&mut arena, "whole", &[whole]), Ok(Ok("((id balance) 1 5)".into())));
    // A module's other file cannot assign a binding that a struct form defines either.
    let assigned = module_in(&mut arena, "main", &["(struct point (x))", "(set! point-x 1)"]);
    assert!(matches!(&assigned, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Immutable), "{assigned:?}");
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
    let rect = ragwort_scheme::ExpandErrorKind::MissingVariant { missing: "`Shape:Rect`".into() };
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
    assert!(matches!(&direct, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{direct:?}");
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
        assert!(matches!(&scheme, Err(Error::Expand(e)) if e.kind == ragwort_scheme::ExpandErrorKind::BadSyntax), "{text}: {scheme:?}");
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
    arena.runtime.collect().expect("a collection");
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
    arena.runtime.collect().expect("a collection");
    assert_eq!(module_in(&mut arena, "user", &[user]), Ok(Ok(expected.into())));
}

mod shaped {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use ragwort_common_core::host::{HostCx, HostOut, HostTable, Key};

    use super::*;

    const FIELDS: [&str; 3] = ["id", "channel", "pinned"];
    /// The fields of a reaction, a second kind of event. It has `id` at another position than [`FIELDS`] has it.
    const REACTION: [&str; 3] = ["emoji", "user", "id"];
    /// The number of reads that asked an [`Event`] by key, and the number that asked it by position.
    pub static BY_KEY: AtomicUsize = AtomicUsize::new(0);
    pub static BY_POSITION: AtomicUsize = AtomicUsize::new(0);

    /// An event whose fields are in the order of its shape. Field `position` of event `number` is `10 * number + position`. The second field is the list of its field names.
    struct Event(i64, &'static [&'static str; 3]);

    impl HostTable for Event {
        fn len(&self) -> usize {
            FIELDS.len()
        }

        fn has(&self, key: Key<'_>) -> bool {
            matches!(key, Key::Symbol(name) if self.1.contains(&name))
        }

        fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool {
            BY_KEY.fetch_add(1, Ordering::Relaxed);
            let Key::Symbol(name) = key else { return false };
            let Some(position) = self.1.iter().position(|&field| field == name) else { return false };
            out.integer(10 * self.0 + position as i64);
            true
        }

        fn keys(&self) -> Vec<Key<'_>> {
            self.1.iter().copied().map(Key::Symbol).collect()
        }

        fn get_at(&self, position: usize, out: &mut dyn HostOut) -> Option<bool> {
            BY_POSITION.fetch_add(1, Ordering::Relaxed);
            if position >= FIELDS.len() {
                return Some(false);
            }
            out.integer(10 * self.0 + position as i64);
            Some(true)
        }
    }

    /// Returns the field names of an event of kind `kind`: 0 for a message and anything else for a reaction.
    fn fields(kind: i64) -> &'static [&'static str; 3] {
        if kind == 0 {
            &FIELDS
        } else {
            &REACTION
        }
    }

    /// The host calls of the shaped events. `event-shape` makes the shape of the events of the kind that the caller passes. The
    /// module that names them calls it once for each kind and keeps the shapes in variables. `event` makes event `number` of kind
    /// `kind` with the shape that the caller passes.
    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_common_core::host)]
    pub enum Shaped {
        EventShape,
        #[host(MakeEvent)] Event,
    }

    #[host_call(crate = ragwort_common_core::host, name = "event-shape")]
    fn event_shape<'gc, C: HostCx<'gc>>(cx: &mut C, kind: i64) -> Result<C::Shape, Fault> {
        let mut keys = Vec::new();
        for name in fields(kind) {
            let symbol = cx.symbol(name)?;
            keys.push(cx.symbol_value(symbol));
        }
        cx.shape(&keys)
    }

    #[host_call(crate = ragwort_common_core::host, name = "event")]
    fn make_event<'gc, C: HostCx<'gc>>(cx: &mut C, shape: C::Shape, kind: i64, number: i64) -> Result<C::Table, Fault> {
        cx.external_table(Event(number, fields(kind)), Some(shape), 0)
    }
}

/// A program reads a new external table of a shape for each event. An instruction with a constant key remembers the position of its key from the first event, and from then on asks the host by position.
#[test]
#[ignore = "wasm: reads of a host table of a shape always ask by key"]
fn programs_read_the_events_of_a_shape_by_position() {
    use std::sync::atomic::Ordering;
    let mut arena = arena();
    let bindings = "(define message-shape (rg/intr event-shape 0)) (define reaction-shape (rg/intr event-shape 1))
                    (define (event number) (rg/intr event message-shape 0 number))
                    (define (reaction number) (rg/intr event reaction-shape 1 number))
                    (provide event reaction)";
    assert_eq!(module_in(&mut arena, "shaped", &[bindings]), Ok(Ok("#<void>".into())));
    let reading = "(require \"shaped\")
                   (define (sum number) (let ((e (event number))) (+ (table-ref e 'id) (table-ref e 'pinned) (table-ref e 'pinned) (table-ref e 'missing 1000))))
                   (define (by-name number key) (table-ref (event number) key))
                   (list (map sum '(1 2 3 4)) (by-name 5 'channel) (table->list (event 6)) (table-length (event 7)) (equal? (event 8) (event 8)) (table? (event 9)))";
    let (key_before, position_before) = (shaped::BY_KEY.load(Ordering::Relaxed), shaped::BY_POSITION.load(Ordering::Relaxed));
    assert_eq!(module_in(&mut arena, "reading", &[reading]), Ok(Ok("((1034 1064 1094 1124) 51 ((id . 60) (channel . 61) (pinned . 62)) 3 #t #t)".into())));
    let (by_key, by_position) = (shaped::BY_KEY.load(Ordering::Relaxed) - key_before, shaped::BY_POSITION.load(Ordering::Relaxed) - position_before);
    // The key `missing` is asked for by key, once for each of the four events. The two reads of `id` and `pinned` in the first event may ask by key before their positions are known. Every later read of them asks by position.
    assert!(by_position >= 6, "{by_position} reads by position, {by_key} by key");
    assert!((4..=4 + 2 + 1 + 3 + 6).contains(&by_key), "{by_position} reads by position, {by_key} by key");
    // One procedure reads the `id` of messages and of reactions in turn. The two kinds have `id` at different positions. The read remembers both shapes, so only the first event of each kind can be asked by key.
    let turns = "(require \"shaped\")
                 (define (id-of e) (table-ref e 'id))
                 (let loop ((n 0) (ids '()))
                   (if (eqv? n 10) (reverse ids) (loop (+ n 1) (cons (id-of (if (even? n) (event n) (reaction n))) ids))))";
    let (key_before, position_before) = (shaped::BY_KEY.load(Ordering::Relaxed), shaped::BY_POSITION.load(Ordering::Relaxed));
    assert_eq!(module_in(&mut arena, "turns", &[turns]), Ok(Ok("(0 12 20 32 40 52 60 72 80 92)".into())));
    let (by_key, by_position) = (shaped::BY_KEY.load(Ordering::Relaxed) - key_before, shaped::BY_POSITION.load(Ordering::Relaxed) - position_before);
    assert!(by_key <= 2 && by_position >= 8, "{by_position} reads by position, {by_key} by key");
}


