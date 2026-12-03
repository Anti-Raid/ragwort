use ragwort_types::gc::{Arena, Mutation, Value};
use ragwort_vm::{Fault, HostArgs, HostContext, HostDef, MIN_SEGMENT, Machine, Outcome, Purity, Reply, host};

use super::*;
use ragwort_front::libraries::{Libraries, Shelf};
use crate::{Error, load};

fn twice<'s, 'gc>(_: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
    let number = args.get(0).and_then(Value::as_fixnum).ok_or(Fault::WrongType)?;
    Ok(Reply::Value(Value::fixnum(number * 2).ok_or(Fault::OutOfRange)?))
}

static HOSTS: [HostDef; 1] = [host!("twice", 1, Purity::Pure, twice)];

/// A library with state: each arena counts the counters that it made. It requires the two libraries of Scheme that its code uses.
static COUNTER: Library = Library {
    name: "lib/counter",
    implicit: &[],
    files: &[LibraryFile::scheme(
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
    hosts: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[scheme::library("scheme/number"), scheme::library("scheme/table")],
    internals: false,
};

/// A library in two languages that requires another library and calls a host function.
static TEXT: Library = Library {
    name: "lib/text",
    implicit: &[],
    files: &[
        LibraryFile::native("text.rgn", "(%define twice (%lambda (n) (%call-host twice n)))"),
        LibraryFile::scheme(
            "text.rg",
            "(require lib/counter scheme/string)
             (provide shout doubled-counter label)
             (define label (string-append \"made by lib/text, \" \"in a string that is an object\"))
             (define (shout text) (string-append text \"!\"))
             (define (doubled-counter start) (let ((next (make-counter start))) (lambda () (twice (next)))))",
        ),
    ],
    hosts: &HOSTS,
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&COUNTER, scheme::library("scheme/string")],
    internals: false,
};

/// A library with a large value, which an arena should hold only if it requires the library.
static LARGE: Library = Library {
    name: "lib/large",
    implicit: &[],
    files: &[LibraryFile::scheme("large.rg", "(require scheme/vector) (provide large) (define large (make-vector 5000 0))")],
    hosts: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[scheme::library("scheme/vector")],
    internals: false,
};

/// A library that makes tables of two fields.
static POINTS: Library = Library {
    name: "lib/points",
    implicit: &[],
    files: &[LibraryFile::scheme("points.rg", "(provide point) (define (point x y) {'x x 'y y})")],
    hosts: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
    internals: false,
};

/// A library that freezes a table whose shape another library made. The frozen twin of that shape is in this library's image, and the
/// shape itself is in the image of `lib/points`.
static ORIGIN: Library = Library {
    name: "lib/origin",
    implicit: &[],
    files: &[LibraryFile::scheme("origin.rg", "(require lib/points scheme/table) (provide origin) (define origin (table-freeze! (point 0 0)))")],
    hosts: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&POINTS, scheme::library("scheme/table")],
    internals: false,
};

/// Starts an arena from `libraries`. Root 0 holds the shelf.
fn started(libraries: &Libraries) -> Arena {
    let mut arena = Arena::new(1 << 24, 1);
    arena.mutate(|mc| mc.set_root(0, libraries.start(mc).unwrap().value(mc)));
    arena
}

fn finish<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Value<'gc> {
    let mut machine = Machine::new(mc, MIN_SEGMENT, thunk, &[]).unwrap();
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
fn program(arena: &mut Arena, libraries: &Libraries, allowed: Option<&[&str]>, text: &str) -> Result<String, Error> {
    arena.mutate(|mc| {
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, text).unwrap();
        let files = [File { language: Language::Scheme, session: &session }];
        let mut resolver = libraries.resolver(shelf, allowed);
        let source = Source { name: "main", hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[], internals: false };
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
    let libraries = Libraries::build(&Languages, &[&ORIGIN, scheme::library("scheme/error"), scheme::library("scheme/core"), scheme::library("scheme/list")], 64 << 20).unwrap();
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
    let libraries = Libraries::build(&Languages, &[&TEXT, &LARGE], 64 << 20).unwrap();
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
    let libraries = Libraries::build(&Languages, &[&TEXT, &LARGE], 64 << 20).unwrap();
    let mut arena = started(&libraries);
    assert!(program(&mut arena, &libraries, Some(&["lib/counter"]), "(require lib/text) (shout \"no\")").is_err());
    // Nothing was loaded.
    assert_eq!(loaded(&mut arena), 0);
    assert_eq!(program(&mut arena, &libraries, Some(&["lib/counter"]), "(require lib/counter) (counters-made)").unwrap(), "0");
    // A name that no library has is not found either.
    assert!(program(&mut arena, &libraries, None, "(require lib/missing) 1").is_err());
    // A set that was built without a library does not have it.
    let small = Libraries::build(&Languages, &[&COUNTER], 64 << 20).unwrap();
    let mut other = started(&small);
    assert!(program(&mut other, &small, None, "(require lib/large) 1").is_err());
    assert_eq!(program(&mut other, &small, None, "(require lib/counter) (counters-made)").unwrap(), "0");
}

static FIRST_OF_TWO: Library = Library { name: "lib/first", implicit: &[&SCHEME], files: &[], hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[&SECOND_OF_TWO], internals: false };
static SECOND_OF_TWO: Library = Library { name: "lib/second", implicit: &[&SCHEME], files: &[], hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[&FIRST_OF_TWO], internals: false };
static FAILING: Library = Library { name: "lib/failing", implicit: &[&SCHEME], files: &[LibraryFile::scheme("failing.rg", "(car 5)")], hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[], internals: false };
static FAILING_LATER: Library = Library { name: "lib/later", implicit: &[&SCHEME], files: &[LibraryFile::scheme("later.rg", "(define (fail) (car 5))")], hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[], internals: false };
static UNBOUND: Library = Library { name: "lib/unbound", implicit: &[&SCHEME], files: &[LibraryFile::scheme("unbound.rg", "(define x 1)\n(no-such-procedure x)")], hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[], internals: false };
static OTHER_COUNTER: Library = Library { name: "lib/counter", implicit: &[&SCHEME], files: &[LibraryFile::scheme("other.rg", "(provide one) (define one 1)")], hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[], internals: false };
/// A Scheme library that uses only the forms of the language needs no other library.
static BARE: Library = Library { name: "lib/bare", implicit: &[], files: &[LibraryFile::scheme("bare.rg", "(provide x) (define x 'bare)")], hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[], internals: false };

#[test]
fn a_set_that_cannot_be_built_says_which_library_is_wrong() {
    assert!(matches!(Libraries::build(&Languages, &[&FIRST_OF_TWO], 64 << 20), Err(BuildError::Cycle(_))));
    assert!(matches!(Libraries::build(&Languages, &[&COUNTER, &FAILING], 64 << 20), Err(BuildError::Raised { library: "lib/failing", fault: Some(Fault::WrongType) })));
    assert!(matches!(Libraries::build(&Languages, &[&UNBOUND], 64 << 20), Err(BuildError::Load { library: "lib/unbound", error: Located { file: Some(0), .. } })));
    assert!(matches!(Libraries::build(&Languages, &[&COUNTER, &OTHER_COUNTER], 64 << 20), Err(BuildError::SameName("lib/counter"))));
    assert_eq!(Libraries::build(&Languages, &[&BARE], 64 << 20).unwrap().names().collect::<Vec<_>>(), ["lib/bare"]);
    // The same library twice is one library. The libraries that it requires join by themselves.
    assert_eq!(Libraries::build(&Languages, &[&COUNTER, &TEXT, &COUNTER], 64 << 20).unwrap().names().collect::<Vec<_>>(), ["scheme/number", "scheme/table", "lib/counter", "scheme/string", "lib/text"]);
    // A library that uses all of Scheme without requiring it brings the `scheme` library and the fifteen that it passes on.
    assert_eq!(Libraries::build(&Languages, &[&FAILING_LATER], 64 << 20).unwrap().names().count(), 17);
}

/// A library of another language: a few procedures in native code, which requires nothing.
static OTHER_BASE: Library = Library {
    name: "other/base",
    implicit: &[],
    files: &[LibraryFile::native("base.rgn", "(%provide add twice) (%define add (%lambda (a b) (%intrinsic + a b))) (%define twice (%lambda (n) (%call-host twice n)))")],
    hosts: &HOSTS,
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
    internals: false,
};

/// A second library of that language. This test has no front end for another language, so the library is native code that requires the first.
static OTHER_LIBRARY: Library = Library {
    name: "other/math",
    implicit: &[],
    files: &[LibraryFile::native("math.rgn", "(%require other/base) (%provide add-twice) (%define add-twice (%lambda (a b) (%app twice (%app add a b))))")],
    hosts: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&OTHER_BASE],
    internals: false,
};

/// A set holds the libraries of several languages. An arena that runs code of one language does not hold the libraries of another.
#[test]
fn each_language_has_its_own_libraries() {
    let libraries = Libraries::build(&Languages, &[&OTHER_LIBRARY, &TEXT], 64 << 20).unwrap();
    assert_eq!(libraries.names().collect::<Vec<_>>(), ["other/base", "other/math", "scheme/number", "scheme/table", "lib/counter", "scheme/string", "lib/text"]);
    let mut arena = started(&libraries);
    arena.collect();
    let bare = arena.occupied_bytes();
    // The arena loads the other language's library and its base, and calls the library.
    let result = arena.mutate(|mc| {
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        libraries.require(mc, shelf, "other/math").unwrap().unwrap();
        assert!(libraries.require(mc, shelf, "other/none").unwrap().is_none());
        // Native code calls the library. It requires it through the same resolver.
        let session = SyntaxSession::new(mc, "(%require other/math) (%app add-twice 3 4)").unwrap();
        let mut resolver = libraries.resolver(shelf, None);
        let loaded = ragwort_native::load(mc, shelf.symbols(mc), "main", &[], Some(&ragwort_printer_scheme::PRINTER), &[&session], &mut resolver).unwrap();
        let mut last = Value::VOID;
        for thunk in loaded.thunks {
            last = finish(mc, thunk);
        }
        last.as_fixnum()
    });
    assert_eq!(result, Some(14));
    assert_eq!(loaded(&mut arena), 2);
    arena.collect();
    // The libraries of Scheme are tens of kilobytes of objects. This arena holds a page or two more than an empty one.
    assert!(arena.occupied_bytes() <= bare + 2 * 16384, "{} bytes, {bare} when empty", arena.occupied_bytes());
    // The same arena can run Scheme code later, and loads the libraries of Scheme that the code needs then.
    assert_eq!(program(&mut arena, &libraries, None, "(require lib/text) (shout \"both\")").unwrap(), "\"both!\"");
    assert_eq!(loaded(&mut arena), 7);
}

/// A native library that exports macros. Its macros use a procedure that it does not export.
static LOOPS: Library = Library {
    name: "lib/loops",
    implicit: &[],
    files: &[LibraryFile::native(
        "loops.rgn",
        "(%define-syntax while
           (%syntax-rules ()
             ((_ test body ...) (%loop again (%if test (%begin body ...) (%break again))))))
         (%define-syntax tally
           (%syntax-rules ()
             ((_ body) (%begin (%app note) body (%app notes)))))
         (%define count 0)
         (%define note (%lambda () (%set! count (%intrinsic + count 1))))
         (%define notes (%lambda () count))
         (%provide while tally)",
    )],
    hosts: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
    internals: false,
};

/// A Scheme library that exports a macro. The macro uses a macro of another library and a procedure of its own.
static REPEAT: Library = Library {
    name: "lib/repeat",
    implicit: &[&SCHEME],
    files: &[LibraryFile::scheme(
        "repeat.rg",
        "(require lib/loops)
         (provide repeat tally)
         (define (step n) (+ n 1))
         (define-syntax repeat
           (syntax-rules (times)
             ((_ count times body ...) (let ((n 0)) (while (< n count) body ... (set! n (step n)))))))",
    )],
    hosts: &[],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&LOOPS],
    internals: false,
};

/// A library's macros are saved in its image. An arena that loads the library can use them, and their output refers to the library's own bindings.
#[test]
fn a_librarys_macros_work_from_its_image() {
    let libraries = Libraries::build(&Languages, &[&REPEAT], 64 << 20).unwrap();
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
static WARNED: Library = Library { name: "lib/warned", implicit: &[&SCHEME], files: &[LibraryFile::scheme("warned.rg", "(define (f x) (match x [y 1] [_ 2]))")], hosts: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[], internals: false };

#[test]
fn a_library_with_warnings_is_built_and_keeps_them() {
    let libraries = Libraries::build(&Languages, &[&WARNED], 64 << 20).unwrap();
    let warning = ("lib/warned", "warned.rg:1:30: warning: this clause never runs: a clause before it matches every value".to_string());
    assert_eq!(libraries.warnings(), [warning]);
}
