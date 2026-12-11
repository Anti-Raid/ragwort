use ragwort_types::gc::{Arena, Mutation, Value};
use ragwort_vm::{Fault, Group, Groups, HostContext, MIN_SEGMENT, Machine, Operands, Outcome};
use ragwort_front::Callable;
use ragwort_front::bundle::BundleError;

use super::*;
use ragwort_front::bundle::{Bundle, Shelf};
use crate::{Error, load};

ragwort_vm::group! {
    /// A group with one operation: `twice` doubles a fixnum.
    enum Twice in "twice" calls twice {
        Twice = value("twice", 1),
    }
}

fn twice<'gc>(_: Twice, _: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    let number = args.get(0).as_fixnum().ok_or(Fault::WrongType)?;
    Value::fixnum(number * 2).ok_or(Fault::OutOfRange)
}

/// The groups of the machines that run the libraries of the tests.
type TwiceOnly = ragwort_vm::Standard<ragwort_vm::intrinsics!(Twice)>;

/// Builds `libraries` for machines with the groups [`TwiceOnly`].
fn build(libraries: &[&'static PrebuiltModule]) -> Result<Bundle, BundleError<Located>> {
    Bundle::build_with(&SchemeLoader, libraries, 64 << 20, Groups::of::<TwiceOnly>(), ragwort_vm::MachineRunner::boxed)
}

/// A library with state: each arena counts the counters that it made. It requires the two libraries of Scheme that its code uses.
static COUNTER: PrebuiltModule = PrebuiltModule {
    name: "lib/counter",
    implicit: &[],
    files: &[ModuleFile::scheme(
        "counter.rg",
        "(require scheme/number scheme/table)
         (provide make-counter counters-made)
         (define made (make-table))
         (table-set! made 'count 0)
         (define (make-counter start)
           (table-set! made 'count (+ 1 (table-ref made 'count 0)))
           (let ((n start)) (lambda () (set! n (+ n 1)) n)))
         (define (counters-made) (table-ref made 'count 0))",
    )],
    intrinsics: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[scheme::module("scheme/number"), scheme::module("scheme/table")],
};

/// A library of two files that requires another library and calls a host function.
static TEXT: PrebuiltModule = PrebuiltModule {
    name: "lib/text",
    implicit: &[],
    files: &[
        ModuleFile::scheme("host.rg", "(define (twice n) (rg/intr twice n))"),
        ModuleFile::scheme(
            "text.rg",
            "(require lib/counter scheme/string)
             (provide shout doubled-counter label)
             (define label (string-append \"made by lib/text, \" \"in a string that is an object\"))
             (define (shout text) (string-append text \"!\"))
             (define (doubled-counter start) (let ((next (make-counter start))) (lambda () (twice (next)))))",
        ),
    ],
    intrinsics: &[Twice::TABLE],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&COUNTER, scheme::module("scheme/string")],
};

/// A library with a large value, which an arena should hold only if it requires the library.
static LARGE: PrebuiltModule = PrebuiltModule {
    name: "lib/large",
    implicit: &[],
    files: &[ModuleFile::scheme("large.rg", "(require scheme/vector) (provide large) (define large (make-vector 5000 0))")],
    intrinsics: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[scheme::module("scheme/vector")],
};

/// A library that makes tables of two fields.
static POINTS: PrebuiltModule = PrebuiltModule {
    name: "lib/points",
    implicit: &[],
    files: &[ModuleFile::scheme("points.rg", "(provide point) (define (point x y) {'x x 'y y})")],
    intrinsics: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
};

/// A library that freezes a table whose shape another library made. The frozen twin of that shape is in this library's image, and the
/// shape itself is in the image of `lib/points`.
static ORIGIN: PrebuiltModule = PrebuiltModule {
    name: "lib/origin",
    implicit: &[],
    files: &[ModuleFile::scheme("origin.rg", "(require lib/points scheme/table) (provide origin) (define origin (table-freeze! (point 0 0)))")],
    intrinsics: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&POINTS, scheme::module("scheme/table")],
};

/// Starts an arena from `libraries`. Root 0 holds the shelf.
fn started(libraries: &Bundle) -> Arena {
    let mut arena = Arena::new(1 << 24, 1);
    arena.mutate(|mc| mc.set_root(0, libraries.start(mc).unwrap().value(mc)));
    arena
}

fn finish<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Value<'gc> {
    let mut machine = Machine::start(mc, ragwort_vm::Groups::of::<TwiceOnly>(), MIN_SEGMENT, thunk, &[]).unwrap();
    loop {
        match machine.run(mc).unwrap() {
            Outcome::Paused => {}
            Outcome::Done(value) => return value,
            _ => panic!("the program did not finish"),
        }
    }
}

/// Compiles `text` as a module in the arena and runs it. The module starts with no procedure. The code can require the libraries in `allowed`, or all of them for `None`.
/// Returns the written form of the last form's value.
fn program(arena: &mut Arena, libraries: &Bundle, allowed: Option<&[&str]>, text: &str) -> Result<String, Error> {
    arena.mutate(|mc| {
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, text).unwrap();
        let files = [&session];
        let mut resolver = libraries.resolver(shelf, allowed);
        let source = Source { name: "main", callable: Callable::new(Groups::of::<TwiceOnly>(), &[]), printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[] };
        let loaded = load(mc, shelf.symbols(mc), &source, &mut resolver)?;
        assert!(resolver.failed().is_none());
        let mut last = Value::VOID;
        for thunk in loaded.thunks {
            last = finish(mc, thunk);
        }
        Ok(ragwort_printer_scheme::to_string(mc, last, ragwort_printer_scheme::Mode::Write, usize::MAX).unwrap())
    })
}

fn loaded(arena: &mut Arena) -> usize {
    arena.mutate(|mc| Shelf::of(mc, mc.root(0)).unwrap().loaded(mc))
}

/// A frozen table stays frozen in every arena that loads its library, also when its shape came from another library's image. Tables that an
/// arena makes with the same keys are not frozen.
#[test]
fn a_frozen_table_of_a_library_stays_frozen() {
    let libraries = build(&[&ORIGIN, scheme::module("scheme/error"), scheme::module("scheme/core"), scheme::module("scheme/list")]).unwrap();
    let text = "(require lib/origin lib/points scheme/table scheme/error scheme/core scheme/list)
                (define made (point 1 2))
                (table-set! made 'x 10)
                (list (table-frozen? origin) (guard (e (#t (error-object-kind e))) (table-set! origin 'x 9)) (table->list origin)
                      (table-frozen? made) (table->list made) (table-frozen? (table-freeze! (point 3 4))) (equal? origin (point 0 0)))";
    for _ in 0..2 {
        let mut arena = started(&libraries);
        assert_eq!(program(&mut arena, &libraries, None, text).unwrap(), "(#t immutable ((x . 0) (y . 0)) #f ((x . 10) (y . 2)) #t #t)");
        // A second program of the arena uses the shapes that the first one left.
        assert_eq!(program(&mut arena, &libraries, None, text).unwrap(), "(#t immutable ((x . 0) (y . 0)) #f ((x . 10) (y . 2)) #t #t)");
    }
}

/// An arena gets a library when its code first requires it, together with the libraries that the library needs. Each arena has its own
/// state of a library. An arena does not hold a library that it never requires.
#[test]
fn an_arena_loads_a_library_when_its_code_requires_it() {
    let libraries = build(&[&TEXT, &LARGE]).unwrap();
    // A library is built after the libraries that it requires, which join the set by themselves. That includes the libraries of Scheme that are used.
    assert_eq!(libraries.names().collect::<Vec<_>>(), ["scheme/number", "scheme/table", "lib/counter", "scheme/string", "lib/text", "scheme/vector", "lib/large"]);

    let mut first = started(&libraries);
    // A new arena holds no library. A program that uses only the forms of the language loads none.
    assert_eq!(loaded(&mut first), 0);
    assert_eq!(program(&mut first, &libraries, None, "(let ((x 'a)) (if x 'yes 'no))").unwrap(), "yes");
    assert_eq!(loaded(&mut first), 0);
    // A procedure is in a library. Without the library, the name is unbound.
    assert!(program(&mut first, &libraries, None, "(+ 1 2)").is_err());
    assert_eq!(program(&mut first, &libraries, None, "(require scheme/number) (+ 1 2)").unwrap(), "3");
    assert_eq!(loaded(&mut first), 1);
    first.collect();
    let bare = first.objects();
    // The program requires one library. The arena loads it, and the libraries that it requires.
    let text = "(require lib/text) (define next (doubled-counter 10)) (vector (next) (next) (shout label))";
    assert!(program(&mut first, &libraries, None, text).is_err());
    let text = "(require lib/text scheme/vector) (define next (doubled-counter 10)) (vector (next) (next) (shout label))";
    assert_eq!(program(&mut first, &libraries, None, text).unwrap(), "#(22 24 \"made by lib/text, in a string that is an object!\")");
    assert_eq!(loaded(&mut first), 6);
    // The library's code keeps working after a collection that moves its objects, and a second requirement finds the loaded library.
    first.set_evacuate_all(true);
    first.collect();
    let again = "(require lib/text) (require lib/counter scheme/vector) (vector (shout \"again\") (counters-made))";
    assert_eq!(program(&mut first, &libraries, None, again).unwrap(), "#(\"again!\" 1)");
    assert_eq!(loaded(&mut first), 6);

    // A second arena has its own state of the library, and loads only what it requires.
    let mut second = started(&libraries);
    let counting = "(require lib/counter scheme/vector) (define a (make-counter 0)) (define b (make-counter 5)) (vector (a) (b) (counters-made))";
    assert_eq!(program(&mut second, &libraries, None, counting).unwrap(), "#(1 6 2)");
    assert_eq!(loaded(&mut second), 4);
    assert_eq!(program(&mut first, &libraries, None, "(require lib/counter) (counters-made)").unwrap(), "1");

    // Neither arena holds the large library. A third arena that requires it holds its vector of 5000 slots, which a fourth arena with
    // only the vector procedures does not.
    first.collect();
    second.collect();
    let mut third = started(&libraries);
    assert_eq!(program(&mut third, &libraries, None, "(require lib/large scheme/vector) (vector-length large)").unwrap(), "5000");
    third.collect();
    let mut fourth = started(&libraries);
    assert_eq!(program(&mut fourth, &libraries, None, "(require scheme/vector) (vector-length (vector 'a))").unwrap(), "1");
    fourth.collect();
    assert!(fourth.occupied_bytes() + 40_000 <= third.occupied_bytes(), "{} and {} bytes", fourth.occupied_bytes(), third.occupied_bytes());
    assert!(first.objects() > bare && second.objects() < first.objects());
}

/// The embedder chooses the libraries that an arena's code can require.
#[test]
fn code_requires_only_the_libraries_that_it_is_allowed() {
    let libraries = build(&[&TEXT, &LARGE]).unwrap();
    let mut arena = started(&libraries);
    assert!(program(&mut arena, &libraries, Some(&["lib/counter"]), "(require lib/text) (shout \"no\")").is_err());
    // Nothing was loaded.
    assert_eq!(loaded(&mut arena), 0);
    assert_eq!(program(&mut arena, &libraries, Some(&["lib/counter"]), "(require lib/counter) (counters-made)").unwrap(), "0");
    // A name that no library has is not found either.
    assert!(program(&mut arena, &libraries, None, "(require lib/missing) 1").is_err());
    // A set that was built without a library does not have it.
    let small = build(&[&COUNTER]).unwrap();
    let mut other = started(&small);
    assert!(program(&mut other, &small, None, "(require lib/large) 1").is_err());
    assert_eq!(program(&mut other, &small, None, "(require lib/counter) (counters-made)").unwrap(), "0");
}

static FIRST_OF_TWO: PrebuiltModule = PrebuiltModule { name: "lib/first", implicit: &[&SCHEME], files: &[], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[&SECOND_OF_TWO] };
static SECOND_OF_TWO: PrebuiltModule = PrebuiltModule { name: "lib/second", implicit: &[&SCHEME], files: &[], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[&FIRST_OF_TWO] };
static FAILING: PrebuiltModule = PrebuiltModule { name: "lib/failing", implicit: &[&SCHEME], files: &[ModuleFile::scheme("failing.rg", "(car 5)")], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
static FAILING_LATER: PrebuiltModule = PrebuiltModule { name: "lib/later", implicit: &[&SCHEME], files: &[ModuleFile::scheme("later.rg", "(define (fail) (car 5))")], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
static UNBOUND: PrebuiltModule = PrebuiltModule { name: "lib/unbound", implicit: &[&SCHEME], files: &[ModuleFile::scheme("unbound.rg", "(define x 1)\n(no-such-procedure x)")], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
static OTHER_COUNTER: PrebuiltModule = PrebuiltModule { name: "lib/counter", implicit: &[&SCHEME], files: &[ModuleFile::scheme("other.rg", "(provide one) (define one 1)")], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
/// A Scheme library that uses only the forms of the language needs no other library.
static BARE: PrebuiltModule = PrebuiltModule { name: "lib/bare", implicit: &[], files: &[ModuleFile::scheme("bare.rg", "(provide x) (define x 'bare)")], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };

#[test]
fn a_set_that_cannot_be_built_says_which_library_is_wrong() {
    assert!(matches!(build(&[&FIRST_OF_TWO]), Err(BundleError::Cycle(_))));
    assert!(matches!(build(&[&COUNTER, &FAILING]), Err(BundleError::Raised { module: "lib/failing", fault: Some(Fault::WrongType) })));
    assert!(matches!(build(&[&UNBOUND]), Err(BundleError::Load { module: "lib/unbound", error: Located { file: Some(0), .. } })));
    assert!(matches!(build(&[&COUNTER, &OTHER_COUNTER]), Err(BundleError::SameName("lib/counter"))));
    assert_eq!(build(&[&BARE]).unwrap().names().collect::<Vec<_>>(), ["lib/bare"]);
    // The same library twice is one library. The libraries that it requires join by themselves.
    assert_eq!(build(&[&COUNTER, &TEXT, &COUNTER]).unwrap().names().collect::<Vec<_>>(), ["scheme/number", "scheme/table", "lib/counter", "scheme/string", "lib/text"]);
    // A library that uses all of Scheme without requiring it brings the `scheme` library and the sixteen that it passes on.
    assert_eq!(build(&[&FAILING_LATER]).unwrap().names().count(), 18);
}

/// A library that stands for the base library of another language. It uses no library of Scheme: it calls an intrinsic and a host function itself.
static OTHER_BASE: PrebuiltModule = PrebuiltModule {
    name: "other/base",
    implicit: &[],
    files: &[ModuleFile::scheme("base.rg", "(provide add twice) (define (add a b) (rg/intr + a b)) (define (twice n) (rg/intr twice n))")],
    intrinsics: &[Twice::TABLE],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
};

/// A second library of that language, which requires the first.
static OTHER_LIBRARY: PrebuiltModule = PrebuiltModule {
    name: "other/math",
    implicit: &[],
    files: &[ModuleFile::scheme("math.rg", "(require other/base) (provide add-twice) (define (add-twice a b) (twice (add a b)))")],
    intrinsics: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&OTHER_BASE],
};

/// A set can hold libraries that use none of Scheme's, as the libraries of another language would. An arena that runs code that needs
/// only those does not hold the libraries of Scheme.
#[test]
fn code_that_needs_no_library_of_scheme_loads_none() {
    let libraries = build(&[&OTHER_LIBRARY, &TEXT]).unwrap();
    assert_eq!(libraries.names().collect::<Vec<_>>(), ["other/base", "other/math", "scheme/number", "scheme/table", "lib/counter", "scheme/string", "lib/text"]);
    let mut arena = started(&libraries);
    arena.collect();
    let bare = arena.occupied_bytes();
    // The arena loads the other library and its base, and code calls the library.
    arena.mutate(|mc| {
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        libraries.require(mc, shelf, "other/math").unwrap().unwrap();
        assert!(libraries.require(mc, shelf, "other/none").unwrap().is_none());
    });
    assert_eq!(program(&mut arena, &libraries, None, "(require other/math) (add-twice 3 4)").unwrap(), "14");
    assert_eq!(loaded(&mut arena), 2);
    arena.collect();
    // The libraries of Scheme are tens of kilobytes of objects. This arena holds a page or two more than an empty one.
    assert!(arena.occupied_bytes() <= bare + 2 * 16384, "{} bytes, {bare} when empty", arena.occupied_bytes());
    // The same arena can run Scheme code later, and loads the libraries of Scheme that the code needs then.
    assert_eq!(program(&mut arena, &libraries, None, "(require lib/text) (shout \"both\")").unwrap(), "\"both!\"");
    assert_eq!(loaded(&mut arena), 7);
}

/// A library that exports macros. Its macros use a procedure that it does not export. It requires no library, so it calls the
/// intrinsic `+` itself.
static LOOPS: PrebuiltModule = PrebuiltModule {
    name: "lib/loops",
    implicit: &[],
    files: &[ModuleFile::scheme(
        "loops.rg",
        "(define-syntax while
           (syntax-rules ()
             ((_ test body ...) (rg/loop again () (if test (begin body ...) (rg/break again))))))
         (define-syntax tally
           (syntax-rules ()
             ((_ body) (begin (note) body (notes)))))
         (define count 0)
         (define (note) (set! count (rg/intr + count 1)))
         (define (notes) count)
         (provide while tally)",
    )],
    intrinsics: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
};

/// A Scheme library that exports a macro. The macro uses a macro of another library and a procedure of its own.
static REPEAT: PrebuiltModule = PrebuiltModule {
    name: "lib/repeat",
    implicit: &[&SCHEME],
    files: &[ModuleFile::scheme(
        "repeat.rg",
        "(require lib/loops)
         (provide repeat tally)
         (define (step n) (+ n 1))
         (define-syntax repeat
           (syntax-rules (times)
             ((_ count times body ...) (let ((n 0)) (while (< n count) body ... (set! n (step n)))))))",
    )],
    intrinsics: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&LOOPS],
};

/// A library's macros are saved in its image. An arena that loads the library can use them, and their output refers to the library's own bindings.
#[test]
fn a_librarys_macros_work_from_its_image() {
    let libraries = build(&[&REPEAT]).unwrap();
    let mut arena = started(&libraries);
    let text = "(require lib/repeat lib/loops scheme)
                (define (step n) 'mine)
                (define total 0)
                (repeat 4 times (set! total (+ total 10)))
                (list total (tally 'done) (tally 'again))";
    assert_eq!(program(&mut arena, &libraries, None, text).unwrap(), "(40 1 2)");
    // Each arena has its own state of the library that the macro's output uses. `lib/repeat` passes on `tally` from `lib/loops`.
    let mut other = started(&libraries);
    assert_eq!(program(&mut other, &libraries, None, "(require lib/repeat) (tally 'first)").unwrap(), "1");
}

/// A library whose `match` has a clause that never runs.
static WARNED: PrebuiltModule = PrebuiltModule { name: "lib/warned", implicit: &[&SCHEME], files: &[ModuleFile::scheme("warned.rg", "(define (f x) (match x [y 1] [_ 2]))")], intrinsics: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };

#[test]
fn a_library_with_warnings_is_built_and_keeps_them() {
    let libraries = build(&[&WARNED]).unwrap();
    let warning = ("lib/warned", "warned.rg:1:30: warning: unreachable match clause: an earlier clause already matches all values".to_string());
    assert_eq!(libraries.warnings(), [warning]);
}

#[path = "intrinsics.rs"]
mod intrinsics;
