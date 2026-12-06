use ragwort_front::Callable;
use ragwort_front::libraries::BuildError;
use ragwort_vm::{IntrinsicOp, IntrinsicTable, Group, Groups, HostArgs, Operands, Reply, Traits};

use super::*;

/// A group for the tests: `calc-twice` doubles a fixnum, `calc-call` calls a procedure with a value, `calc-raise` raises its
/// argument and `calc-wait` waits for the host.
struct Calc;

impl Group for Calc {
    const TABLE: &'static IntrinsicTable = &IntrinsicTable {
        name: "calc",
        ops: &[
            IntrinsicOp::value("calc-twice", 1, Traits::FOLD.union(Traits::DISCARD)),
            IntrinsicOp::reply("calc-call", 2, Traits::empty()),
            IntrinsicOp::reply("calc-raise", 1, Traits::empty()),
            IntrinsicOp::reply("calc-wait", 0, Traits::empty()),
        ],
    };

    fn call<'gc>(op: u16, _: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            0 => {
                let number = args.get(0).as_fixnum().ok_or(Fault::WrongType)?;
                Value::fixnum(number * 2).ok_or(Fault::OutOfRange)
            }
            _ => Err(Fault::Malformed),
        }
    }

    fn reply<'s, 'gc>(op: u16, cx: &mut HostContext<'s, 'gc>, args: HostArgs<'s, 'gc>) -> Result<Reply<'gc>, Fault> {
        let first = args.get(0).unwrap_or(Value::VOID);
        match op {
            1 => Ok(Reply::Call(first, ragwort_types::pair::Pairs::new(cx.mc()).list(&[args.get(1).unwrap_or(Value::VOID)])?)),
            2 => Ok(Reply::Raise(first)),
            3 => Ok(Reply::Defer(Box::new(()))),
            _ => Err(Fault::Malformed),
        }
    }
}

/// Another group, which a machine can have after `calc`.
struct Other;

impl Group for Other {
    const TABLE: &'static IntrinsicTable = &IntrinsicTable { name: "other", ops: &[IntrinsicOp::value("other-zero", 0, Traits::empty())] };

    fn call<'gc>(_: u16, _: &mut HostContext<'_, 'gc>, _: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        Value::fixnum(0).ok_or(Fault::OutOfRange)
    }
}

type CalcOnly = ragwort_vm::Standard<ragwort_vm::intrinsics!(Calc)>;
type CalcAndOther = ragwort_vm::Standard<ragwort_vm::intrinsics!(Calc, Other)>;

/// A library whose procedures call the operations of `calc`.
static CALC: Library = Library {
    name: "lib/calc",
    implicit: &[],
    files: &[LibraryFile::scheme(
        "calc.rg",
        "(provide twice call-with raise-it wait doubled)
         (define (twice n) (rg/intr calc-twice n))
         (define (call-with f x) (rg/intr calc-call f x))
         (define (raise-it x) (rg/intr calc-raise x))
         (define (wait) (rg/intr calc-wait))
         (define doubled (twice 21))",
    )],
    intrinsics: &[Calc::TABLE],
    printer: Some(&ragwort_printer_scheme::PRINTER),
    requires: &[],
};

/// The libraries of the tests, built for machines with the groups `groups`.
fn calc_libraries(groups: Groups) -> Result<Libraries, BuildError<crate::Located>> {
    Libraries::build_with(&SchemeLoader, &[&CALC, scheme::library("scheme/number"), scheme::library("scheme/list")], 64 << 20, groups, ragwort_vm::Runs::boxed)
}

/// What a program ended with: the written form of its value, a raised value, or a wait for the host.
#[derive(Debug, PartialEq, Eq)]
enum Ended {
    Done(String),
    Raised(String),
    Waiting,
}

/// Compiles `text` as a module and runs it in a machine with the groups `B`. Its code names the operations of `calc` too.
fn run_calc<B: ragwort_vm::Intrinsics>(libraries: &Libraries, text: &str) -> Ended {
    let mut arena = started(libraries);
    arena.mutate(|mc| {
        let shelf = Shelf::of(mc, mc.root(0)).unwrap();
        let session = SyntaxSession::new(mc, text).unwrap();
        let files = [&session];
        let mut resolver = libraries.resolver(shelf, None);
        let callable = Callable::new(Groups::of::<B>(), &[Calc::TABLE]);
        let source = Source { name: "main", callable, printer: Some(&ragwort_printer_scheme::PRINTER), files: &files, implicit: &[] };
        let loaded = load(mc, shelf.symbols(mc), &source, &mut resolver).unwrap();
        let mut last = Ended::Done(String::new());
        for thunk in loaded.thunks {
            let mut machine = Machine::start(mc, ragwort_vm::Groups::of::<B>(), MIN_SEGMENT, thunk, &[]).unwrap();
            last = loop {
                match machine.run(mc).unwrap() {
                    Outcome::Paused => {}
                    Outcome::Done(value) => break Ended::Done(written(mc, value)),
                    Outcome::Raised(raised) => break Ended::Raised(written(mc, raised)),
                    Outcome::Deferred(_) => break Ended::Waiting,
                    Outcome::Yielded(_) => panic!("the program yielded"),
                }
            };
        }
        last
    })
}

fn written<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> String {
    ragwort_printer_scheme::to_string(mc, value, ragwort_printer_scheme::Mode::Write, usize::MAX).unwrap()
}

#[test]
fn a_library_calls_the_operations_of_its_groups() {
    let libraries = calc_libraries(Groups::of::<CalcOnly>()).unwrap();
    let text = "(require lib/calc scheme/number scheme/list)
                (list doubled (twice 5) (call-with (lambda (x) (+ x 1)) 41) (rg/intr calc-twice 4))";
    assert_eq!(run_calc::<CalcOnly>(&libraries, text), Ended::Done("(42 10 42 8)".into()));
    assert_eq!(run_calc::<CalcOnly>(&libraries, "(require lib/calc) (raise-it 'oops)"), Ended::Raised("oops".into()));
    assert_eq!(run_calc::<CalcOnly>(&libraries, "(require lib/calc) (wait)"), Ended::Waiting);
    // A machine with more groups after `calc` runs the same images.
    assert_eq!(run_calc::<CalcAndOther>(&libraries, "(require lib/calc) (twice 7)"), Ended::Done("14".into()));
}

#[test]
fn a_library_that_names_a_group_of_no_machine_does_not_build() {
    let Err(BuildError::Load { library: "lib/calc", error }) = calc_libraries(Groups::NONE) else { panic!("built") };
    let crate::Error::Expand(error) = error.error else { panic!("not an expansion error: {error:?}") };
    assert_eq!(error.kind, ragwort_scheme::ExpandErrorKind::MissingGroup { group: "calc" });
}

/// An image of code that calls `calc` loads for a machine whose first group is `calc`, and for no other.
#[test]
fn an_image_loads_where_its_groups_come_first() {
    let mut arena = Arena::new(1 << 24, 0);
    let bytes = arena.mutate(|mc| {
        let symbols = ragwort_types::symbol::Symbols::of_arena(mc).unwrap();
        let session = SyntaxSession::new(mc, "(define (twice n) (rg/intr calc-twice n))").unwrap();
        let files = [&session];
        let callable = Callable::new(Groups::of::<CalcOnly>(), &[Calc::TABLE]);
        let source = Source { name: "main", callable, printer: None, files: &files, implicit: &[] };
        let loaded = load(mc, symbols, &source, &mut ragwort_front::module::NoModules).unwrap();
        crate::image::save_with(mc, Groups::of::<CalcOnly>(), &[Value::object(mc, loaded.module)]).unwrap()
    });
    assert!(loads(&bytes, Groups::of::<CalcOnly>()));
    assert!(loads(&bytes, Groups::of::<CalcAndOther>()));
    assert!(!loads(&bytes, Groups::NONE));
    assert!(!loads(&bytes, Groups::of::<ragwort_vm::Standard<ragwort_vm::intrinsics!(Other, Calc)>>()));
    // Instructions name an operation by its position in its group. A group of the same name and operations in another order would
    // run other operations, so it does not load the image either.
    assert!(!loads(&bytes, Groups::of::<ragwort_vm::Standard<ragwort_vm::intrinsics!(Reordered)>>()));
}

/// `calc` with its first two operations swapped.
struct Reordered;

impl Group for Reordered {
    const TABLE: &'static IntrinsicTable = &IntrinsicTable {
        name: "calc",
        ops: &[
            IntrinsicOp::reply("calc-call", 2, Traits::empty()),
            IntrinsicOp::value("calc-twice", 1, Traits::FOLD.union(Traits::DISCARD)),
            IntrinsicOp::reply("calc-raise", 1, Traits::empty()),
            IntrinsicOp::reply("calc-wait", 0, Traits::empty()),
        ],
    };

    fn call<'gc>(_: u16, _: &mut HostContext<'_, 'gc>, _: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        Err(Fault::Malformed)
    }
}

/// Returns whether the image in `bytes` loads into a new arena for a machine with the groups `groups`.
fn loads(bytes: &[u8], groups: Groups) -> bool {
    Arena::new(1 << 24, 0).mutate(|mc| crate::image::load_with(mc, groups, bytes, []).is_ok())
}
