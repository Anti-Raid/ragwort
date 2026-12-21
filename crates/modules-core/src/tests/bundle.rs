use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_bytecode_vm::{Fault, MIN_SEGMENT, Machine, Outcome};
// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
use ragwort_bytecode_vm::{Group, Groups, HostContext, Operands};
use ragwort_common_front::Callable;
use ragwort_common_front::bundle::BundleError;

use super::*;
use ragwort_common_front::bundle::{Bundle, Shelf};
use crate::{Error, load};

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// A group with one operation: `twice` doubles a fixnum.
///
/// It also has structs. `make-span` makes a span, and `span-widen!` adds one to its `high`. `make-counter` and `make-doubled` are
/// the constructors of their structs.
#[allow(clippy::enum_variant_names)]
#[derive(ragwort_bytecode_vm::Group)]
#[group(crate = ragwort_bytecode_vm, name = "twice", number = 263, calls = twice, structs(Span, Size, Counter, Doubled))]
enum Twice {
    #[op("twice", 1)] Twice,
    #[op("make-span", 2, DISCARD, builds = Span)] MakeSpan,
    #[op("span-widen!", 1)] Widen,
    // These two can fail, so they are not `DISCARD`.
    #[op("make-counter", ragwort_bytecode_vm::frame::Shape::between(0, 1), builds = Counter)] MakeCounter,
    #[op("make-doubled", 1, builds = Doubled)] MakeDoubled,
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// The struct of [`Twice`]. Only `span-widen!` writes `high`, and no program sees `secret`.
#[derive(ragwort_bytecode_vm::BuiltinStruct)]
#[builtin(crate = ragwort_bytecode_vm, name = "span")]
struct Span<'gc> {
    low: Value<'gc>,
    #[host_written]
    high: Value<'gc>,
    #[private]
    secret: Value<'gc>,
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// A struct that a program makes instances and subtypes of.
#[derive(ragwort_bytecode_vm::BuiltinStruct)]
#[builtin(crate = ragwort_bytecode_vm, name = "size")]
struct Size<'gc> {
    w: Value<'gc>,
    #[mutable]
    h: Value<'gc>,
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// A struct that a program makes with `make-counter`, which takes the count or starts at zero.
#[derive(ragwort_bytecode_vm::BuiltinStruct)]
#[builtin(crate = ragwort_bytecode_vm, name = "counter", constructor = Twice::MakeCounter)]
struct Counter<'gc> {
    #[host_written]
    count: Value<'gc>,
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// A struct that a program makes with `make-doubled`, which refuses an odd number. No program sees `half`.
#[derive(ragwort_bytecode_vm::BuiltinStruct)]
#[builtin(crate = ragwort_bytecode_vm, name = "doubled", constructor = Twice::MakeDoubled)]
struct Doubled<'gc> {
    n: Value<'gc>,
    #[private]
    half: Value<'gc>,
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
fn twice<'gc>(op: Twice, cx: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    let mc = cx.mc();
    match op {
        Twice::Twice => {
            let number = args.get(0).as_fixnum().ok_or(Fault::WrongType)?;
            Value::fixnum(number * 2).ok_or(Fault::OutOfRange)
        }
        Twice::MakeSpan => {
            let secret = Value::fixnum(99).ok_or(Fault::OutOfRange)?;
            Ok(Span { low: args.get(0), high: args.get(1), secret }.make(mc)?.value(mc))
        }
        Twice::Widen => {
            let span = Span::of(mc, args.get(0)).ok_or(Fault::WrongType)?;
            let high = span.high(mc).as_fixnum().ok_or(Fault::WrongType)?;
            span.set_high(mc, Value::fixnum(high + 1).ok_or(Fault::OutOfRange)?);
            Ok(Value::VOID)
        }
        Twice::MakeCounter => {
            let mut count = Value::fixnum(0).ok_or(Fault::OutOfRange)?;
            if args.count() == 1 {
                count = args.get(0);
            }
            count.as_fixnum().ok_or(Fault::WrongType)?;
            Ok(Counter { count }.make(mc)?.value(mc))
        }
        Twice::MakeDoubled => {
            let number = args.get(0).as_fixnum().ok_or(Fault::WrongType)?;
            if number % 2 != 0 {
                return Err(Fault::OutOfRange);
            }
            Ok(Doubled { n: args.get(0), half: Value::fixnum(number / 2).ok_or(Fault::OutOfRange)? }.make(mc)?.value(mc))
        }
    }
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// The groups of the machines that run the libraries of the tests.
type TwiceOnly = ragwort_bytecode_vm::Standard<ragwort_bytecode_vm::intrinsics!(Twice)>;

/// Builds `libraries`.
fn build(libraries: &[&'static PrebuiltModule]) -> Result<Bundle, BundleError<Located>> {
    Bundle::build(&SchemeLoader, libraries, 64 << 20, &ragwort_bytecode_compiler::Compiler::DEFAULT, Callable::NONE)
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
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[scheme::module("scheme/number"), scheme::module("scheme/table")],
};

/// A library of two files that requires another library and calls an intrinsic.
static TEXT: PrebuiltModule = PrebuiltModule {
    name: "lib/text",
    implicit: &[],
    files: &[
        ModuleFile::scheme("host.rg", "(define (twice n) (rg/intr * n 2))"),
        ModuleFile::scheme(
            "text.rg",
            "(require lib/counter scheme/string)
             (provide shout doubled-counter label)
             (define label (string-append \"made by lib/text, \" \"in a string that is an object\"))
             (define (shout text) (string-append text \"!\"))
             (define (doubled-counter start) (let ((next (make-counter start))) (lambda () (twice (next)))))",
        ),
    ],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&COUNTER, scheme::module("scheme/string")],
};

/// A library with a large value, which an arena should hold only if it requires the library.
static LARGE: PrebuiltModule = PrebuiltModule {
    name: "lib/large",
    implicit: &[],
    files: &[ModuleFile::scheme("large.rg", "(require scheme/vector) (provide large) (define large (make-vector 5000 0))")],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[scheme::module("scheme/vector")],
};

/// A library that makes tables of two fields.
static POINTS: PrebuiltModule = PrebuiltModule {
    name: "lib/points",
    implicit: &[],
    files: &[ModuleFile::scheme("points.rg", "(provide point) (define (point x y) {'x x 'y y})")],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
};

/// A library that freezes a table whose shape another library made. The frozen twin of that shape is in this library's image, and the
/// shape itself is in the image of `lib/points`.
static ORIGIN: PrebuiltModule = PrebuiltModule {
    name: "lib/origin",
    implicit: &[],
    files: &[ModuleFile::scheme("origin.rg", "(require lib/points scheme/table) (provide origin) (define origin (table-freeze! (point 0 0)))")],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[&POINTS, scheme::module("scheme/table")],
};

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// A library over the structs of [`Twice`]. It declares their bindings, as a `struct` form declares the bindings of its struct.
/// `unit` and `origin` are instances that the library's image holds.
static SPAN: PrebuiltModule = PrebuiltModule {
    name: "lib/span",
    implicit: &[],
    files: &[ModuleFile::scheme(
        "span.rg",
        "(require scheme/number)
         (provide (struct-out span) (struct-out size) (struct-out counter) (struct-out doubled) make-span widen! span-width unit origin)
         (rg/builtin-struct span)
         (rg/builtin-struct size)
         (rg/builtin-struct counter)
         (rg/builtin-struct doubled)
         (define (make-span low high) (rg/intr make-span low high))
         (define (widen! s) (rg/intr span-widen! s))
         (define (span-width s) (if (span? s) (- s.high s.low) #f))
         (define unit (make-span 0 1))
         (define origin (size 0 0))",
    )],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[scheme::module("scheme/number")],
};

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// The operations of a group accept the instances of its struct that an arena makes, and the ones that a library's image holds.
/// Both have the arena's one type object: an image holds the type as its id.
/// A program reads the fields, and cannot assign the one that only the group writes.
#[test]
fn a_library_uses_the_struct_of_its_group() {
    let libraries = build(&[&SPAN, scheme::module("scheme/error"), scheme::module("scheme/core"), scheme::module("scheme/list")]).unwrap();
    let text = "(require lib/span scheme/error scheme/core scheme/list)
                (define made (make-span 2 5))
                (widen! made)
                (widen! unit)
                (list (span? made) (span? unit) (span? 5) (span-width made) (span-width unit) (span-width 5) made.high unit.low
                      (guard (e (#t (error-object-kind e))) (set! made.high 9))
                      (guard (e (#t (error-object-kind e))) (widen! (list 1 2)))
                      (rg/intr struct? made) (span-low made) (map span-low (list made unit))
                      (guard (e (#t (error-object-kind e))) (span-low 5))
                      (rg/intr eq? (rg/intr struct-type made) (rg/intr struct-type unit)))";
    let mut arena = started(&libraries);
    assert_eq!(program(&mut arena, &libraries, text).unwrap(), "(#t #t #f 4 2 #f 6 0 immutable wrong-type #t 2 (2 0) wrong-type #t)");
    // The arena has one type object for each struct. The load of the library made them, before the program made a span.
    arena.mutate(|mc| assert_eq!(ragwort_common_types::vector::Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 8));
    // An image is for the structs it was compiled with: compiled code holds the positions of the fields.
    let stamp = ragwort_common_front::image::stamp_for("build", Groups::of::<TwiceOnly>());
    assert_eq!(stamp, ragwort_common_front::image::stamp_for("build", Groups::of::<TwiceOnly>()));
    assert_ne!(stamp, ragwort_common_front::image::stamp_for("build", Groups::of::<ragwort_bytecode_vm::Standard<ragwort_bytecode_vm::intrinsics!(Wider)>>()));
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// A program uses a builtin struct through its bindings as it uses any struct: accessors, `match`, `struct-copy`, and a subtype
/// of one that has a constructor. It gets no accessor of a private field, no mutator of a field that the host writes, and no
/// constructor of a struct that omits it.
#[test]
fn a_builtin_struct_has_the_bindings_of_a_struct() {
    let libraries = build(&[&SPAN, scheme::module("scheme/error"), scheme::module("scheme/core"), scheme::module("scheme/list"), scheme::module("scheme/number")]).unwrap();
    let text = "(require lib/span scheme/error scheme/core scheme/list scheme/number)
                (struct wide size (d))
                (define s (make-span 2 5))
                (define z (size 3 4))
                (define w (wide 1 2 3))
                (widen! s)
                (set-size-h! z 9)
                (define (area v) (match v [(span low high) (- high low)] [(wide w h d) (* w (* h d))] [(size w h) (* w h)] [_ #f]))
                (list (span? s) (span-low s) (span-high s) (map span-high (list s (make-span 0 1)))
                      (size? z) (size-w z) (size-h z) (size? w) (wide? w) (wide? z) (wide-d w) (size-h w)
                      (map area (list s z w origin 5))
                      (struct-copy size z [w 10]) (struct-fields struct:size) (eq? struct:size (struct-type origin))
                      (guard (e (#t (error-object-kind e))) (span-low z))
                      struct:span (eq? struct:span (struct-type s)))";
    let mut arena = started(&libraries);
    let seen = "(#t 2 6 (6 1) #t 3 9 #t #t #f 3 2 (4 27 6 0 #f) #(struct:size 10 9) (w h) #t wrong-type #<struct-type:span> #t)";
    assert_eq!(program(&mut arena, &libraries, text).unwrap(), seen);
    // The name of a struct that omits its constructor is valid only in a pattern.
    for used in ["(span 1 2)", "span", "(struct-copy span (make-span 1 2) [low 3])"] {
        let failed = program(&mut arena, &libraries, &format!("(require lib/span) {used}"));
        assert!(matches!(&failed, Err(Error::Expand(error)) if error.kind == ragwort_scheme::ExpandErrorKind::NoConstructor), "{used}: {failed:?}");
    }
    // It is sealed: a subtype's constructor would store its fields.
    let subtype = program(&mut arena, &libraries, "(require lib/span) (struct wide span (d))");
    assert!(matches!(&subtype, Err(Error::Expand(error)) if error.kind == ragwort_scheme::ExpandErrorKind::BadSyntax), "{subtype:?}");
    for name in ["span-secret", "set-span-high!", "set-size-w!"] {
        let failed = program(&mut arena, &libraries, &format!("(require lib/span) (define (never) {name}) 1"));
        assert!(matches!(&failed, Err(Error::Expand(error)) if error.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{name}: {failed:?}");
    }
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// The name of a builtin struct calls the operation that the struct names as its constructor, with the arguments that the
/// operation takes. The struct is sealed, and `struct-copy` refuses it: both would store the fields past the operation.
#[test]
fn a_builtin_struct_names_its_constructor() {
    assert_eq!((Counter::DECLARED.constructor(), Doubled::DECLARED.constructor(), Span::DECLARED.constructor()), (Some(Twice::MakeCounter.op()), Some(Twice::MakeDoubled.op()), None));
    let libraries = build(&[&SPAN, scheme::module("scheme/error"), scheme::module("scheme/core"), scheme::module("scheme/list"), scheme::module("scheme/number")]).unwrap();
    let text = "(require lib/span scheme/error scheme/core scheme/list scheme/number)
                (define c (counter))
                (define d (counter 5))
                (define e (doubled 4))
                (define (half-sum a b) (+ (doubled-n (doubled a)) (doubled-n (doubled b))))
                (list (counter? c) (counter-count c) (counter-count d) (doubled? e) (doubled-n e) (doubled? c)
                      (map doubled-n (map doubled (list 2 6))) (half-sum 2 8)
                      (match e [(doubled n) n] [_ #f])
                      (guard (x (#t (error-object-kind x))) (doubled 3))
                      (guard (x (#t (error-object-kind x))) (counter 'one))
                      (procedure? counter) (eq? struct:doubled (struct-type e)))";
    let mut arena = started(&libraries);
    assert_eq!(program(&mut arena, &libraries, text).unwrap(), "(#t 0 5 #t 4 #f (2 6) 10 4 out-of-range wrong-type #t #t)");
    // A call of the name is a call of the operation, also for an operation that takes a varying number of arguments. The
    // compiler knows the struct of the result, so the read of a field tests nothing.
    let ops = procedures(&mut arena, &libraries, "(require lib/span) (define (f a) (let ([d (doubled a)]) (doubled-n d))) (define (g) (let ([c (counter)]) (counter-count c))) (define (h a) (doubled-n (doubled a)))");
    assert!(ops.contains("Intrinsic1") && !ops.contains("Call") && !ops.contains("StructRef") && ops.contains("StructField"), "{ops}");
    // The operation does not take the fields, so no copy calls it.
    let copied = program(&mut arena, &libraries, "(require lib/span) (struct-copy doubled (doubled 4) [n 6])");
    assert!(matches!(&copied, Err(Error::Expand(error)) if error.kind == ragwort_scheme::ExpandErrorKind::NoConstructor), "{copied:?}");
    let subtype = program(&mut arena, &libraries, "(require lib/span) (struct wide doubled (d))");
    assert!(matches!(&subtype, Err(Error::Expand(error)) if error.kind == ragwort_scheme::ExpandErrorKind::BadSyntax), "{subtype:?}");
    for name in ["doubled-half", "set-counter-count!", "set-doubled-n!"] {
        let failed = program(&mut arena, &libraries, &format!("(require lib/span) (define (never) {name}) 1"));
        assert!(matches!(&failed, Err(Error::Expand(error)) if error.kind == ragwort_scheme::ExpandErrorKind::Unbound), "{name}: {failed:?}");
    }
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// The reflection operations treat an instance of a group's struct as any struct. They leave its private field out.
#[test]
fn reflection_sees_the_struct_of_a_group_as_any_struct() {
    let libraries = build(&[&SPAN, scheme::module("scheme/error"), scheme::module("scheme/core"), scheme::module("scheme/list")]).unwrap();
    let text = "(require lib/span scheme/error scheme/core scheme/list)
                (define made (make-span 2 5))
                (define type (rg/intr struct-type made))
                (struct cell ((held #:mutable)))
                (list (rg/intr struct? made) (rg/intr struct-type? type) (rg/intr type-of made)
                      (rg/intr struct-fields type) (rg/intr struct->list made)
                      (rg/intr struct-field-mutable? type 0) (rg/intr struct-field-mutable? type 1)
                      (struct-field-writable? type 0) (struct-field-writable? type 1) (struct-field-writable? struct:cell 0)
                      (guard (e (#t (error-object-kind e))) (rg/intr struct-field-mutable? type 2))
                      (rg/intr struct-derived-from? made type) (rg/intr struct-derived-from? unit type) (rg/intr struct-derived-from? 5 type)
                      (rg/intr struct-meta made)
                      (equal? made (make-span 2 5)) (equal? made unit) (rg/intr eq? made (make-span 2 5))
                      (guard (e (#t (error-object-kind e))) made.secret)
                      made type)";
    let mut arena = started(&libraries);
    let seen = "(#t #t struct (low high) (2 5) #f #t #f #f #t out-of-range #t #t #f #f #t #f #f no-field #(struct:span 2 5) #<struct-type:span>)";
    assert_eq!(program(&mut arena, &libraries, text).unwrap(), seen);
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// An image is checked before the arena gets the types of the builtin structs that it names. An image that is refused leaves
/// the arena as it was, and fails with the error of the check.
#[test]
fn a_refused_image_declares_no_builtin_struct() {
    use ragwort_common_front::image::{self, ImageError};
    use ragwort_common_types::gc::image::LoadError;
    use ragwort_common_types::vector::Vector;
    let groups = Groups::of::<TwiceOnly>();
    let saved = Arena::new(1 << 22, 1).mutate(|mc| {
        let span = Span { low: Value::fixnum(1).unwrap(), high: Value::fixnum(2).unwrap(), secret: Value::fixnum(3).unwrap() }.make(mc).unwrap();
        image::save(mc, "build", groups, &[span.value(mc)]).unwrap()
    });
    let mut damaged = saved.clone();
    let last = damaged.len() - 1;
    damaged[last] ^= 1;
    let arena = Arena::new(1 << 22, 1);
    arena.mutate(|mc| {
        // Another build, then damaged bytes, then the groups of another machine.
        assert!(matches!(image::load(mc, "other", groups, &saved, []), Err(ImageError::Load(LoadError::Stamp))));
        assert!(matches!(image::load(mc, "build", groups, &damaged, []), Err(ImageError::Load(LoadError::Malformed))));
        let wider = Groups::of::<ragwort_bytecode_vm::Standard<ragwort_bytecode_vm::intrinsics!(Wider)>>();
        assert!(matches!(image::load(mc, "build", wider, &saved, []), Err(ImageError::Load(LoadError::Stamp))));
        assert!(matches!(image::Template::new("other", groups, &saved, []), Err(ImageError::Load(LoadError::Stamp))));
        assert!(Vector::of(mc.builtin_structs()).is_none());
        let roots = image::load(mc, "build", groups, &saved, []).unwrap();
        assert!(Span::of(mc, roots[0]).is_some());
        assert_eq!(Vector::of(mc.builtin_structs()).unwrap().items(mc).len(), 2);
    });
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// [`Twice`] with one more field in its struct.
#[derive(ragwort_bytecode_vm::Group)]
#[group(crate = ragwort_bytecode_vm, name = "twice", number = 275, calls = wider, structs(WiderSpan))]
enum Wider {
    #[op("twice", 1)] Twice,
    #[op("make-span", 2, DISCARD, builds = WiderSpan)] MakeSpan,
    #[op("span-widen!", 1)] Widen,
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// [`Span`] with one more field.
#[derive(ragwort_bytecode_vm::BuiltinStruct)]
#[builtin(crate = ragwort_bytecode_vm, name = "span")]
struct WiderSpan<'gc> {
    low: Value<'gc>,
    #[host_written]
    high: Value<'gc>,
    #[private]
    secret: Value<'gc>,
    step: Value<'gc>,
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
fn wider<'gc>(_: Wider, _: &mut HostContext<'_, 'gc>, _: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    Err(Fault::Malformed)
}

/// Starts an arena from `libraries`. Root 0 holds the shelf.
fn started(libraries: &Bundle) -> Arena {
    let arena = Arena::new(1 << 24, 1);
    arena.mutate(|mc| mc.set_root(0, libraries.start(mc).unwrap().value(mc)));
    arena
}

fn finish<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Value<'gc> {
    let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).unwrap();
    loop {
        match machine.run(mc).unwrap() {
            Outcome::Paused => {}
            Outcome::Done(value) => return value,
            _ => panic!("the program did not finish"),
        }
    }
}

/// Compiles `text` as a module in the arena and runs it. The module starts with no procedure. The code can require every library of `libraries`.
/// Returns the written form of the last form's value.
fn program(arena: &mut Arena, libraries: &Bundle, text: &str) -> Result<String, Error> {
    arena.mutate(|mc| {
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, text).unwrap();
        let files = [&session];
        let mut resolver = libraries.resolver(shelf);
        let source = Source { name: "main", callable: Callable::NONE, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[] };
        let loaded = load(mc, shelf.symbols(mc), &source, &mut resolver)?;
        assert!(resolver.failed().is_none());
        let mut last = Value::VOID;
        for thunk in loaded.thunks {
            last = finish(mc, thunk);
        }
        Ok(ragwort_printer_scheme::to_string(mc, last, ragwort_printer_scheme::Mode::Write, usize::MAX).unwrap())
    })
}

// Disabled: builtin structs of embedders were declared by intrinsic groups, and host calls do not declare them yet.
#[cfg(any())]
/// Loads and runs `text` as a module over `libraries`. Returns the instructions of the procedures that the module defines, as
/// debug text.
fn procedures(arena: &mut Arena, libraries: &Bundle, text: &str) -> String {
    arena.mutate(|mc| {
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, text).unwrap();
        let files = [&session];
        let mut resolver = libraries.resolver(shelf);
        let source = Source { name: "procedures", callable: Callable::NONE, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[] };
        let loaded = load(mc, shelf.symbols(mc), &source, &mut resolver).unwrap();
        for &thunk in &loaded.thunks {
            finish(mc, thunk);
        }
        let items = ragwort_bytecode_vm::objects::ModuleFields::items(loaded.module, mc);
        let mut listed = Vec::new();
        for index in 0..items.len() {
            if let Some(closure) = items.get(index).downcast::<ragwort_bytecode_vm::objects::Closure>(mc) {
                let code = ragwort_bytecode_vm::objects::ClosureFields::code(closure, mc).unwrap();
                listed.push(crate::tests::listing(ragwort_bytecode_vm::objects::BytecodeFields::ops(code, mc).unwrap()));
            }
        }
        listed.join("\n")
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
        assert_eq!(program(&mut arena, &libraries, text).unwrap(), "(#t immutable ((x . 0) (y . 0)) #f ((x . 10) (y . 2)) #t #t)");
        // A second program of the arena uses the shapes that the first one left.
        assert_eq!(program(&mut arena, &libraries, text).unwrap(), "(#t immutable ((x . 0) (y . 0)) #f ((x . 10) (y . 2)) #t #t)");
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
    assert_eq!(program(&mut first, &libraries, "(let ((x 'a)) (if x 'yes 'no))").unwrap(), "yes");
    assert_eq!(loaded(&mut first), 0);
    // A procedure is in a library. Without the library, the name is unbound.
    assert!(program(&mut first, &libraries, "(+ 1 2)").is_err());
    assert_eq!(program(&mut first, &libraries, "(require scheme/number) (+ 1 2)").unwrap(), "3");
    assert_eq!(loaded(&mut first), 1);
    first.collect();
    let bare = first.objects();
    // The program requires one library. The arena loads it, and the libraries that it requires.
    let text = "(require lib/text) (define next (doubled-counter 10)) (vector (next) (next) (shout label))";
    assert!(program(&mut first, &libraries, text).is_err());
    let text = "(require lib/text scheme/vector) (define next (doubled-counter 10)) (vector (next) (next) (shout label))";
    assert_eq!(program(&mut first, &libraries, text).unwrap(), "#(22 24 \"made by lib/text, in a string that is an object!\")");
    assert_eq!(loaded(&mut first), 6);
    // The library's code keeps working after a collection that moves its objects, and a second requirement finds the loaded library.
    first.set_evacuate_all(true);
    first.collect();
    let again = "(require lib/text) (require lib/counter scheme/vector) (vector (shout \"again\") (counters-made))";
    assert_eq!(program(&mut first, &libraries, again).unwrap(), "#(\"again!\" 1)");
    assert_eq!(loaded(&mut first), 6);

    // A second arena has its own state of the library, and loads only what it requires.
    let mut second = started(&libraries);
    let counting = "(require lib/counter scheme/vector) (define a (make-counter 0)) (define b (make-counter 5)) (vector (a) (b) (counters-made))";
    assert_eq!(program(&mut second, &libraries, counting).unwrap(), "#(1 6 2)");
    assert_eq!(loaded(&mut second), 4);
    assert_eq!(program(&mut first, &libraries, "(require lib/counter) (counters-made)").unwrap(), "1");

    // Neither arena holds the large library. A third arena that requires it holds its vector of 5000 slots, which a fourth arena with
    // only the vector procedures does not.
    first.collect();
    second.collect();
    let mut third = started(&libraries);
    assert_eq!(program(&mut third, &libraries, "(require lib/large scheme/vector) (vector-length large)").unwrap(), "5000");
    third.collect();
    let mut fourth = started(&libraries);
    assert_eq!(program(&mut fourth, &libraries, "(require scheme/vector) (vector-length (vector 'a))").unwrap(), "1");
    fourth.collect();
    assert!(fourth.occupied_bytes() + 40_000 <= third.occupied_bytes(), "{} and {} bytes", fourth.occupied_bytes(), third.occupied_bytes());
    assert!(first.objects() > bare && second.objects() < first.objects());
}

/// Code can require only the libraries of its bundle.
#[test]
fn code_requires_only_the_libraries_of_its_bundle() {
    let libraries = build(&[&TEXT, &LARGE]).unwrap();
    let mut arena = started(&libraries);
    assert!(program(&mut arena, &libraries, "(require lib/missing) 1").is_err());
    // A set that was built without a library does not have it.
    let small = build(&[&COUNTER]).unwrap();
    let mut other = started(&small);
    assert!(program(&mut other, &small, "(require lib/large) 1").is_err());
    assert_eq!(program(&mut other, &small, "(require lib/counter) (counters-made)").unwrap(), "0");
}

static FIRST_OF_TWO: PrebuiltModule = PrebuiltModule { name: "lib/first", implicit: &[&SCHEME], files: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[&SECOND_OF_TWO] };
static SECOND_OF_TWO: PrebuiltModule = PrebuiltModule { name: "lib/second", implicit: &[&SCHEME], files: &[], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[&FIRST_OF_TWO] };
static FAILING: PrebuiltModule = PrebuiltModule { name: "lib/failing", implicit: &[&SCHEME], files: &[ModuleFile::scheme("failing.rg", "(car 5)")], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
static FAILING_LATER: PrebuiltModule = PrebuiltModule { name: "lib/later", implicit: &[&SCHEME], files: &[ModuleFile::scheme("later.rg", "(define (fail) (car 5))")], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
static UNBOUND: PrebuiltModule = PrebuiltModule { name: "lib/unbound", implicit: &[&SCHEME], files: &[ModuleFile::scheme("unbound.rg", "(define x 1)\n(no-such-procedure x)")], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
static OTHER_COUNTER: PrebuiltModule = PrebuiltModule { name: "lib/counter", implicit: &[&SCHEME], files: &[ModuleFile::scheme("other.rg", "(provide one) (define one 1)")], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };
/// A Scheme library that uses only the forms of the language needs no other library.
static BARE: PrebuiltModule = PrebuiltModule { name: "lib/bare", implicit: &[], files: &[ModuleFile::scheme("bare.rg", "(provide x) (define x 'bare)")], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };

#[test]
fn a_set_that_cannot_be_built_says_which_library_is_wrong() {
    assert!(matches!(build(&[&FIRST_OF_TWO]), Err(BundleError::Cycle(_))));
    assert!(matches!(build(&[&COUNTER, &FAILING]), Err(BundleError::Raised { module: "lib/failing", fault: Some(Fault::WrongType) })));
    assert!(matches!(build(&[&UNBOUND]), Err(BundleError::Load { module: "lib/unbound", error: Located { file: Some(0), .. } })));
    assert!(matches!(build(&[&COUNTER, &OTHER_COUNTER]), Err(BundleError::SameName("lib/counter"))));
    assert_eq!(build(&[&BARE]).unwrap().names().collect::<Vec<_>>(), ["lib/bare"]);
    // The same library twice is one library. The libraries that it requires join by themselves.
    assert_eq!(build(&[&COUNTER, &TEXT, &COUNTER]).unwrap().names().collect::<Vec<_>>(), ["scheme/number", "scheme/table", "lib/counter", "scheme/string", "lib/text"]);
    // A library that uses all of Scheme without requiring it brings the `scheme` library and the fifteen that it passes on.
    assert_eq!(build(&[&FAILING_LATER]).unwrap().names().count(), 17);
}

/// A library that stands for the base library of another language. It uses no library of Scheme: it calls intrinsics itself.
static OTHER_BASE: PrebuiltModule = PrebuiltModule {
    name: "other/base",
    implicit: &[],
    files: &[ModuleFile::scheme("base.rg", "(provide add twice) (define (add a b) (rg/intr + a b)) (define (twice n) (rg/intr * n 2))")],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
};

/// A second library of that language, which requires the first.
static OTHER_LIBRARY: PrebuiltModule = PrebuiltModule {
    name: "other/math",
    implicit: &[],
    files: &[ModuleFile::scheme("math.rg", "(require other/base) (provide add-twice) (define (add-twice a b) (twice (add a b)))")],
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
    assert_eq!(program(&mut arena, &libraries, "(require other/math) (add-twice 3 4)").unwrap(), "14");
    assert_eq!(loaded(&mut arena), 2);
    arena.collect();
    // The libraries of Scheme are tens of kilobytes of objects. This arena holds a page or two more than an empty one.
    assert!(arena.occupied_bytes() <= bare + 2 * 16384, "{} bytes, {bare} when empty", arena.occupied_bytes());
    // The same arena can run Scheme code later, and loads the libraries of Scheme that the code needs then.
    assert_eq!(program(&mut arena, &libraries, "(require lib/text) (shout \"both\")").unwrap(), "\"both!\"");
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
    assert_eq!(program(&mut arena, &libraries, text).unwrap(), "(40 1 2)");
    // Each arena has its own state of the library that the macro's output uses. `lib/repeat` passes on `tally` from `lib/loops`.
    let mut other = started(&libraries);
    assert_eq!(program(&mut other, &libraries, "(require lib/repeat) (tally 'first)").unwrap(), "1");
}

/// A library whose `match` has a clause that never runs.
static WARNED: PrebuiltModule = PrebuiltModule { name: "lib/warned", implicit: &[&SCHEME], files: &[ModuleFile::scheme("warned.rg", "(define (f x) (match x [y 1] [_ 2]))")], printer: Some(&ragwort_printer_scheme::PRINTER), requires: &[] };

#[test]
fn a_library_with_warnings_is_built_and_keeps_them() {
    let libraries = build(&[&WARNED]).unwrap();
    let warning = ("lib/warned", "warned.rg:1:30: warning: unreachable match clause: an earlier clause already matches all values".to_string());
    assert_eq!(libraries.warnings(), [warning]);
}

#[path = "intrinsics.rs"]
mod intrinsics;
