use std::cell::{Cell, RefCell};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

use ragwort_wasm_engine::layout::{HOST_STATUS_FAULT, HOST_STATUS_RAISE, HOST_STATUS_VALUE, VALUE_NULL};

use crate::host::code::call::Call;
use crate::host::support::{FUEL, Loader, start};
use crate::host::{Loaded, PrintMode, Resumed};

use super::*;

#[path = "nested.rs"]
mod nested;
#[path = "yields.rs"]
mod yields;

const HEAP: u32 = 16 << 20;

fn list(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let mut rest = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL)])?;
    for index in (0..args.len()).rev() {
        rest = host.push_cons(args.at(index)?, rest)?;
    }
    Ok(Reply::Value(rest))
}

/// `(length text)`: the bytes of a string.
fn bytes(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let text = host.read_string(args.at(0)?)?;
    Ok(Reply::Value(host.push_integer(text.len() as i64)?))
}

/// `(immediate index ...)`: returns one of the values that need no slot, with something on the stack.
fn immediate(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let real = Immediate::real(-1.5).ok_or(Fault::OutOfRange)?;
    let integer = Immediate::integer(-5_000_000_000).ok_or(Fault::OutOfRange)?;
    let values = [
        Immediate::VOID,
        Immediate::EMPTY_LIST,
        Immediate::NIL,
        Immediate::NONE,
        true.into(),
        false.into(),
        Immediate::from(i32::MIN),
        Immediate::from(u32::MAX),
        integer,
        real,
    ];
    let index = host.read_integer(args.at(0)?)?;
    host.push_string("left on the stack")?;
    Ok(Reply::Immediate(values[index as usize]))
}

fn past_the_end(_host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    Ok(Reply::Value(args.at(args.len())?))
}

fn refuse(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    Err(host.failure("not today", &[args.at(0)?])?)
}

fn throw(_host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    Err(Failure::Raise(args.at(0)?))
}

fn end_run(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let faults = [Fault::OutOfMemory, Fault::OutOfFuel, Fault::Malformed, Fault::Immutable, Fault::Suspended];
    Err(faults[host.read_integer(args.at(0)?)? as usize].into())
}

/// `(depth 0)`: returns how many slots of the stack are below its argument.
fn depth(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    Ok(Reply::Value(host.push_integer(i64::from(args.at(0)?.index()))?))
}

/// `(call procedure arg ...)`: becomes a call of the procedure, with something else on the stack below it.
fn call(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    host.push_string("not an argument")?;
    for index in 0..args.len() {
        host.base_mut().push_slot(args.at(index)?)?;
    }
    Ok(Reply::TailCall { nargs: args.len() - 1 })
}

/// Returns a list of its first argument and a new string, after enough garbage and a full collection.
fn collecting(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let made = host.push_string("made before the collection")?;
    let end = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL)])?;
    for _ in 0..2_000 {
        let garbage = host.push_string("a string that nothing keeps")?;
        host.base_mut().pop_to(garbage)?;
    }
    host.base_mut().call_status(Export::CollectInStep, &[])?;
    let rest = host.push_cons(made, end)?;
    Ok(Reply::Value(host.push_cons(args.at(0)?, rest)?))
}

/// Pushes more than a stack segment holds, and returns its argument.
fn messy(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    for number in 0..5_000 {
        host.push_integer(number)?;
    }
    Ok(Reply::Value(host.base_mut().push_slot(args.at(0)?)?))
}

fn work(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let units = host.read_integer(args.at(0)?)?;
    host.spend_work(units as u64)?;
    Ok(Reply::Value(host.push_void()?))
}

fn panics(_host: &mut Host<'_>, _args: Args) -> Result<Reply, Failure> {
    panic!("a bug of the host");
}

/// Adds its second argument to the counter that is its first.
fn count(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
    let counter = host.read_external::<Cell<i64>>(args.at(0)?)?;
    counter.set(counter.get() + host.read_integer(args.at(1)?)?);
    Ok(Reply::Value(host.push_integer(counter.get())?))
}

static ALL: &[HostFunction] = &[
    HostFunction::new("list0", Arity::Exactly(0), list),
    HostFunction::new("list1", Arity::Exactly(1), list),
    HostFunction::new("list3", Arity::Exactly(3), list),
    HostFunction::new("list8", Arity::Exactly(8), list),
    HostFunction::new("list9", Arity::Exactly(9), list),
    HostFunction::new("some", Arity::Range { min: 1, max: 3 }, list),
    // A script can still call the primitive of this name.
    HostFunction::new("car", Arity::AtLeast(0), list),
];
static MORE: &[HostFunction] = &[
    HostFunction::new("bytes", Arity::Exactly(1), bytes),
    HostFunction::new("bytes/any", Arity::AtLeast(1), bytes),
    HostFunction::new("immediate", Arity::Exactly(1), immediate),
    HostFunction::new("immediate/any", Arity::AtLeast(1), immediate),
    HostFunction::new("past-the-end", Arity::Exactly(0), past_the_end),
    HostFunction::new("refuse", Arity::Exactly(1), refuse),
    HostFunction::new("throw", Arity::Exactly(1), throw),
    HostFunction::new("throw/any", Arity::AtLeast(1), throw),
    HostFunction::new("end-run", Arity::Exactly(1), end_run),
    HostFunction::new("end-run/any", Arity::AtLeast(1), end_run),
    HostFunction::new("call", Arity::Exactly(2), call),
    HostFunction::new("depth", Arity::Exactly(1), depth),
    HostFunction::new("call/any", Arity::AtLeast(1), call),
    HostFunction::new("collecting", Arity::Exactly(1), collecting),
    HostFunction::new("collecting/any", Arity::AtLeast(1), collecting),
    HostFunction::new("messy", Arity::Exactly(1), messy),
    HostFunction::new("messy/any", Arity::AtLeast(1), messy),
    HostFunction::new("work", Arity::Exactly(1), work),
    HostFunction::new("panics", Arity::Exactly(0), panics),
    HostFunction::new("count", Arity::Exactly(2), count),
    HostFunction::new("count/unused", Arity::Exactly(2), count).with_flags(HostFlags::DISCARD),
];

fn loader() -> Loader {
    let mut loader = Loader::over(start(HEAP, &[ALL, MORE]).expect("the runtime starts"));
    loader.add_scheme();
    loader
}

impl Loader {
    /// Runs `body` with Scheme's libraries, and returns its last value as `write` prints it.
    fn shows(&mut self, body: &str) -> String {
        let last = self.last(&format!("(require scheme) {body}"));
        self.print(&last, PrintMode::Write)
    }

    /// Runs `body` as [`Loader::shows`] does, and returns the work that is left.
    fn work_after(&mut self, body: &str) -> u64 {
        self.shows(body);
        let mut step = self.runtime.step().unwrap();
        let host = step.host().unwrap();
        host.base().work_left().unwrap()
    }

    /// Returns the error of a source that does not compile.
    fn refuses(&mut self, body: &str) -> String {
        match self.load("main", &format!("(require scheme) {body}")) {
            Loaded::Failed(error) => self.problem(&error).message,
            other => panic!("the source compiles: {other:?}"),
        }
    }

    /// Returns the report of what `body` raises.
    fn raises(&mut self, body: &str) -> String {
        match self.load("main", &format!("(require scheme) {body}")) {
            Loaded::Raised(raised) => self.report(&raised),
            other => panic!("the source raises nothing: {other:?}"),
        }
    }
}

#[test]
fn a_function_gets_its_arguments_in_order() {
    let mut loader = loader();
    assert_eq!(loader.shows("(rg/host list0)"), "()");
    assert_eq!(loader.shows("(rg/host list1 'a)"), "(a)");
    assert_eq!(loader.shows("(rg/host list3 1 \"two\" 3.5)"), "(1 \"two\" 3.5)");
    assert_eq!(loader.shows("(rg/host list8 1 2 3 4 5 6 7 8)"), "(1 2 3 4 5 6 7 8)");
    // These have no typed import.
    assert_eq!(loader.shows("(rg/host list9 1 2 3 4 5 6 7 8 9)"), "(1 2 3 4 5 6 7 8 9)");
    assert_eq!(loader.shows("(list (rg/host some 1) (rg/host some 1 2) (rg/host some 1 2 3))"), "((1) (1 2) (1 2 3))");
    assert_eq!(loader.shows("(list (rg/host car) (rg/host car '(1)) (car '(1)) (rg/intr car '(1)))"), "(() ((1)) 1 1)");
    // Around other values that are in use, and in a loop.
    let source = "(define (f a b) (cons a (cons (rg/host list1 b) (rg/host some b a)))) (map f '(1 2) '(3 4))";
    assert_eq!(loader.shows(source), "((1 (3) 3 1) (2 (4) 4 2))");
}

#[test]
fn a_library_wraps_a_function() {
    let mut loader = loader();
    loader.add("host/list", "(require scheme) (provide pack) (define (pack a b c) (rg/host list3 a b c))");
    assert_eq!(loader.shows("(require host/list) (list (pack 1 2 3) (map pack '(1) '(2) '(3)))"), "((1 2 3) ((1 2 3)))");
}

#[test]
fn a_call_that_cannot_work_does_not_compile() {
    let mut loader = loader();
    assert_eq!(loader.refuses("(rg/host sned 1)"), "no host function named sned");
    // A primitive is no host function.
    assert_eq!(loader.refuses("(rg/host cdr '(1))"), "no host function named cdr");
    assert_eq!(loader.refuses("(rg/intr list3 1 2 3)"), "unknown intrinsic");
    assert_eq!(loader.refuses("(rg/host list3 1)"), "wrong number of arguments (expected 3, got 1)");
    assert_eq!(loader.refuses("(rg/host \"list3\" 1 2 3)"), "bad syntax");
    assert_eq!(loader.refuses("(rg/host)"), "bad syntax");
    let long = loader.refuses(&format!("(rg/host {} 1)", "x".repeat(200_000)));
    assert_eq!(long, format!("no host function named {}...", "x".repeat(100)));
    let mut bare = Loader::bare(HEAP);
    bare.add_scheme();
    assert_eq!(bare.refuses("(rg/host list3 1 2 3)"), "no host function named list3");
}

#[test]
fn two_functions_cannot_share_a_name() {
    let refused = start(HEAP, &[ALL, MORE, ALL]).err();
    assert!(matches!(refused, Some(EngineError::HostName("list0"))), "{refused:?}");
}

#[test]
fn a_fault_names_the_function() {
    let mut loader = loader();
    for name in ["bytes", "bytes/any"] {
        let report = loader.raises(&format!("(rg/host {name} 5)"));
        assert!(report.starts_with(&format!("error: {name}: wrong type of argument")), "{report}");
    }
    let report = loader.raises("(rg/host past-the-end)");
    assert!(report.starts_with("error: past-the-end: "), "{report}");
    let caught = "(define (kind f) (guard (e (#t (list (error-object-kind e) (error-object-irritants e)))) (f) 'fine))
        (list (kind (lambda () (rg/host bytes 5))) (kind (lambda () (+ 1 (rg/host bytes/any 5)))) (kind (lambda () (rg/host past-the-end)))
              (kind (lambda () (rg/host end-run 3))) (kind (lambda () (rg/host end-run/any 4))) (kind (lambda () (rg/host bytes \"\"))))";
    let expected = "((wrong-type ()) (wrong-type ()) (out-of-range ()) (immutable ()) (not-pending ()) fine)";
    assert_eq!(loader.shows(caught), expected);
}

#[test]
fn a_function_raises_values() {
    let mut loader = loader();
    let report = loader.raises("(rg/host refuse 'x)");
    assert!(report.starts_with("error: not today: x"), "{report}");
    let source = "(guard (e (#t (list (error-object-message e) (error-object-irritants e)))) (rg/host refuse 'x))";
    assert_eq!(loader.shows(source), "(\"not today\" (x))");
    let source = "(list (guard (e (#t (list 'caught e))) (rg/host throw \"a\")) (guard (e (#t (list 'caught e))) (+ 1 (rg/host throw/any 'b))))";
    assert_eq!(loader.shows(source), "((caught \"a\") (caught b))");
}

/// No guard sees these, and the runtime works on.
#[test]
fn a_fault_that_ends_the_run_passes_every_guard() {
    let mut loader = loader();
    for name in ["end-run", "end-run/any"] {
        for (number, fault) in [Fault::OutOfMemory, Fault::OutOfFuel, Fault::Malformed].into_iter().enumerate() {
            let source = format!("(require scheme) (guard (e (#t 'caught)) (rg/host {name} {number}))");
            assert_eq!(loader.load_with("main", &[("main", &source)], &[], FUEL).err(), Some(fault), "{name}");
            assert_eq!(loader.shows("(rg/host list1 1)"), "(1)");
        }
    }
}

#[test]
fn a_call_can_become_a_call_of_a_procedure() {
    let mut loader = loader();
    assert_eq!(loader.shows("(rg/host call list 1)"), "(1)");
    assert_eq!(loader.shows("(list (rg/host call/any list 1 \"b\" 'c) (rg/host call/any list))"), "((1 \"b\" c) ())");
    // It is a tail call: a long loop through the host does not grow the stack.
    for name in ["call", "call/any"] {
        let source = format!("(define (down n) (if (= n 0) 'done (rg/host {name} down (- n 1)))) (down 200000)");
        assert_eq!(loader.shows(&source), "done");
        // The procedure takes its argument from the stack, or in a list.
        for params in ["(n)", "(n . rest)"] {
            let source = format!(
                "(define (down . all) 0) (set! down (lambda {params} (if (= n 0) (rg/host depth 0) (rg/host {name} down (- n 1)))))
                 (define short (down 10)) (define long (down 1000)) (- long short)"
            );
            assert_eq!(loader.shows(&source), "0", "{name} {params}");
        }
    }
    let report = loader.raises("(rg/host call 5 1)");
    assert!(report.contains('5'), "{report}");
    let source = "(guard (e (#t (error-object-kind e))) (rg/host call/any car 1 2 3))";
    assert_eq!(loader.shows(source), "arity");
}

/// Compiled code takes the arguments of a call from the stack or in a list, depending on the procedure.
#[test]
fn a_call_reaches_every_kind_of_procedure() {
    let mut loader = loader();
    let cases = [
        ("(lambda () 'none)", "", "none"),
        ("(lambda (a) (list a))", "1", "(1)"),
        ("(lambda (a b c d e f) (list f e d c b a))", "1 2 3 4 5 6", "(6 5 4 3 2 1)"),
        ("(lambda (a b c d e f g h) (list h g f e d c b a))", "1 2 3 4 5 6 7 8", "(8 7 6 5 4 3 2 1)"),
        ("(lambda (a . rest) (list a rest))", "1 2 3", "(1 (2 3))"),
        ("(lambda all all)", "", "()"),
        ("(case-lambda ((a) 'one) ((a b) (list b a)))", "1 2", "(2 1)"),
        ("+", "1 2 3", "6"),
    ];
    for (procedure, args, shown) in cases {
        // The value kept across the call shows that the stack is as it was.
        let source = format!("(define (f kept) (let ((got (rg/host call/any {procedure} {args}))) (list kept got))) (f \"kept\")");
        assert_eq!(loader.shows(&source), format!("(\"kept\" {shown})"), "{procedure}");
    }
    assert_eq!(loader.shows("(list (call/cc (lambda (k) (+ 1 (rg/host call k 5)))))"), "(5)");
    assert_eq!(loader.shows("(call-with-values (lambda () (call/cc (lambda (k) (rg/host call/any k 1 2)))) list)"), "(1 2)");
}

#[test]
fn arguments_and_new_values_live_through_a_collection() {
    let mut loader = loader();
    for name in ["collecting", "collecting/any"] {
        let source = format!("(define (f n) (let ((kept (list n))) (cons kept (rg/host {name} (list n (number->string n)))))) (f 12)");
        assert_eq!(loader.shows(&source), "((12) (12 \"12\") \"made before the collection\")");
    }
}

#[test]
fn what_a_function_pushes_is_popped() {
    let mut loader = loader();
    for name in ["messy", "messy/any"] {
        let source = format!("(let loop ((n 0) (seen '())) (if (= n 100) (length seen) (loop (+ n 1) (cons (rg/host {name} n) seen))))");
        assert_eq!(loader.shows(&source), "100");
    }
}

#[test]
fn a_function_spends_work() {
    let mut loader = loader();
    let little = loader.work_after("(rg/host work 0)");
    let much = loader.work_after("(rg/host work 1000000)");
    assert!((1_000_000..1_010_000).contains(&(little - much)), "{little} {much}");
    let source = "(require scheme) (guard (e (#t 'caught)) (rg/host work 1000000000000000))";
    assert_eq!(loader.load_with("main", &[("main", source)], &[], FUEL).err(), Some(Fault::OutOfFuel));
    // A loop of calls ends for its fuel.
    let source = "(require scheme) (let loop () (rg/host list0) (loop))";
    assert_eq!(loader.load_with("main", &[("main", source)], &[], 1 << 20).err(), Some(Fault::OutOfFuel));
}

/// The compiled code around a call spends work too, so this runs the functions as an import does.
#[test]
fn a_call_costs_one_unit_and_leaves_nothing_on_the_stack() {
    let functions = Functions::new(&[MORE]);
    let mut loader = loader();
    let mut step = loader.runtime.step().unwrap();
    let mut host = step.host().unwrap();
    let left = host.base().work_left().unwrap();
    let void = host.push_void().unwrap();
    let top = host.base().stack_top().unwrap();
    let word = host.base().slot(void).unwrap().word();
    let past = MORE.iter().position(|function| function.name == "past-the-end").unwrap() as u32;
    let throw = MORE.iter().position(|function| function.name == "throw").unwrap() as u32;
    let end_run = MORE.iter().position(|function| function.name == "end-run").unwrap() as u32;
    let immediate = MORE.iter().position(|function| function.name == "immediate").unwrap() as u32;
    let raised = Call { functions: &functions, number: throw }.typed(&mut host, &[word.bits()]).results();
    assert_eq!(raised, (HOST_STATUS_RAISE, word.bits() as i64));
    assert_eq!(host.base().work_left(), Ok(left - 1));
    assert_eq!(host.base().stack_top(), Ok(top));
    // The answer of the other import takes the place of its arguments.
    assert_eq!(Call { functions: &functions, number: throw }.on_stack(&mut host, void, 1), HOST_STATUS_RAISE);
    assert_eq!(host.base().slot(void).unwrap().word().bits(), word.bits());
    assert_eq!(host.base().stack_top(), Ok(void.above(1)));
    // Compiled code lowers the stack after a typed import by itself, so only the host sees what a call leaves there.
    let returned = Call { functions: &functions, number: immediate }.typed(&mut host, &[Word::from_u32(0).bits()]).results();
    assert_eq!(returned, (HOST_STATUS_VALUE, word.bits() as i64));
    assert_eq!(host.base().stack_top(), Ok(void.above(1)));
    let ended = Call { functions: &functions, number: end_run }.typed(&mut host, &[Word::from_u32(0).bits()]).results();
    assert_eq!(ended, (HOST_STATUS_FAULT, 0));
    assert_eq!(host.base().stack_top(), Ok(void.above(1)));
    host.spend_work(host.base().work_left().unwrap()).unwrap();
    assert_eq!(host.base().work_left(), Ok(0));
    assert_eq!(Call { functions: &functions, number: past }.typed(&mut host, &[]).results(), (HOST_STATUS_FAULT, 0));
    assert_eq!(host.base().last_status(), Ok(-(ErrorKind::OutOfFuel as i32 + 2)));
}

#[test]
fn a_panic_reaches_the_host_and_breaks_the_runtime() {
    let mut loader = loader();
    let ran = catch_unwind(AssertUnwindSafe(|| loader.load("main", "(rg/host panics)")));
    let panic = ran.expect_err("the panic goes on");
    assert_eq!(panic.downcast_ref::<&str>(), Some(&"a bug of the host"));
    assert!(loader.load_with("main", &[("main", "1")], &[], FUEL).is_err());
    assert!(loader.runtime.step().is_err());
    // Other runtimes are not affected.
    assert_eq!(self::loader().shows("(rg/host list1 1)"), "(1)");
}

#[test]
fn runtimes_share_a_table_and_no_state() {
    let counters = [Rc::new(Cell::new(0)), Rc::new(Cell::new(100))];
    let mut loaders = [loader(), loader()];
    for (loader, counter) in loaders.iter_mut().zip(&counters) {
        let module = loader.add("bot", "(require scheme) (provide on) (define (on counter n) (rg/host count counter n))");
        for expected in [counter.get() + 5, counter.get() + 10] {
            let mut step = loader.runtime.step().unwrap();
            let mut host = step.host().unwrap();
            let co = host.new_coroutine().unwrap();
            let on = host.push_provided(&module, "on").unwrap().expect("a provided name");
            let counter = host.push_external(Rc::clone(counter)).unwrap();
            let number = host.push_integer(5).unwrap();
            let Resumed::Returned(values) = host.run_on(&co, on, &[counter, number]).unwrap() else { panic!("it returns") };
            let values = host.push_root(&values).unwrap();
            let values = host.read_list(values).unwrap();
            let total = host.push_root(&values[0]).unwrap();
            assert_eq!(host.read_integer(total), Ok(expected));
        }
    }
    assert_eq!((counters[0].get(), counters[1].get()), (10, 110));
}

/// Only the flag lets the compiler drop a call.
#[test]
fn a_call_with_an_unused_result_is_dropped_only_if_the_flag_allows_it() {
    let mut loader = loader();
    let counter = Rc::new(Cell::new(0i64));
    let source = "(require scheme) (provide on) (define (on counter) (rg/host count counter 1) (rg/host count/unused counter 10) 'done)";
    let module = loader.add("bot", source);
    let mut step = loader.runtime.step().unwrap();
    let mut host = step.host().unwrap();
    let main = host.main_coroutine().unwrap();
    let on = host.push_provided(&module, "on").unwrap().expect("a provided name");
    let external = host.push_external(Rc::clone(&counter)).unwrap();
    let ran = host.run_on(&main, on, &[external]).unwrap();
    assert!(matches!(ran, Resumed::Returned(_)));
    assert_eq!(counter.get(), 1);
}

/// A macro can call a function while its module loads.
#[test]
fn a_macro_calls_a_function() {
    let mut loader = loader();
    let source = "(define-syntax made (lambda (stx) (datum->syntax stx (list 'quote (rg/host collecting 'a))))) (made)";
    assert_eq!(loader.shows(source), "(a \"made before the collection\")");
    assert_eq!(loader.refuses("(define-syntax made (lambda (stx) (rg/host bytes 5))) (made)"), "macro transformer failed");
}

/// More functions than a stack segment has room for.
#[test]
fn a_runtime_takes_many_functions() {
    let mut functions = Vec::new();
    for number in 0..3_000 {
        let name: &'static str = Box::leak(format!("function/{number}").into_boxed_str());
        functions.push(HostFunction::new(name, Arity::Exactly(1), list));
    }
    let table: &'static [HostFunction] = Box::leak(functions.into_boxed_slice());
    let mut loader = Loader::over(start(HEAP, &[table]).expect("the runtime starts"));
    loader.add_scheme();
    assert_eq!(loader.shows("(cons (rg/host function/0 1) (rg/host function/2999 2))"), "((1) 2)");
}

/// The example of [`HostFunction`]: a table that names an outbox by an external.
#[test]
fn an_immediate_is_returned_without_a_slot() {
    let mut loader = loader();
    let shown = "(#<void> () #nil #none #t #f -2147483648 4294967295 -5000000000 -1.5)";
    for name in ["immediate", "immediate/any"] {
        let source = format!("(map (lambda (index) (rg/host {name} index)) '(0 1 2 3 4 5 6 7 8 9))");
        assert_eq!(loader.shows(&source), shown, "{name}");
    }
}

#[test]
fn state_arrives_as_an_external() {
    fn send(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
        let outbox = host.read_external::<RefCell<Vec<String>>>(args.at(0)?)?;
        let text = host.read_string(args.at(1)?)?;
        outbox.borrow_mut().push(text);
        Ok(Reply::Value(host.push_void()?))
    }
    static BOT: &[HostFunction] = &[HostFunction::new("send", Arity::Exactly(2), send)];
    let mut loader = Loader::over(start(HEAP, &[BOT]).expect("the runtime starts"));
    loader.add_scheme();
    let source = "(require scheme) (provide on) (define (on outbox name) (rg/host send outbox (string-append \"hi \" name)))";
    let module = loader.add("bot", source);
    let outbox = Rc::new(RefCell::new(Vec::<String>::new()));
    let mut step = loader.runtime.step().unwrap();
    let mut host = step.host().unwrap();
    let main = host.main_coroutine().unwrap();
    let on = host.push_provided(&module, "on").unwrap().expect("a provided name");
    let external = host.push_external(Rc::clone(&outbox)).unwrap();
    let name = host.push_string("ada").unwrap();
    let ran = host.run_on(&main, on, &[external, name]).unwrap();
    assert!(matches!(ran, Resumed::Returned(_)));
    let ran = host.run_on(&main, on, &[name, name]).unwrap();
    assert!(matches!(ran, Resumed::Raised(_)));
    assert_eq!(*outbox.borrow(), ["hi ada"]);
}
