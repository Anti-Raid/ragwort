use std::cell::{Cell, RefCell};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

use ragwort_wasm_engine::layout::{HOST_STATUS_FAULT, HOST_STATUS_RAISE, HOST_STATUS_VALUE, VALUE_NULL};

use crate::host::base::{Kind, objects};
use crate::host::code::call::Caller;
use crate::host::support::{Ended, FUEL, Loader, Outcome, stack, start};
use crate::host::{PrintMode};

use super::*;

#[path = "lite.rs"]
mod lite;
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
    let faults = [Fault::OutOfMemory, Fault::OutOfFuel, Fault::Malformed, Fault::Immutable, Fault::Suspended, Fault::Duplicate];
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
    host.base_mut().call_status(Export::MaybeCollect, &[])?;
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
    let counter = host.read_external::<Rc<Cell<i64>>>(args.at(0)?)?;
    counter.set(counter.get() + host.read_integer(args.at(1)?)?);
    Ok(Reply::Value(host.push_integer(counter.get())?))
}

fn all(functions: &mut HostFunctions) {
    functions.define("list0", Arity::Exactly(0), stack(list));
    functions.define("list1", Arity::Exactly(1), stack(list));
    functions.define("list3", Arity::Exactly(3), stack(list));
    functions.define("list8", Arity::Exactly(8), stack(list));
    functions.define("list9", Arity::Exactly(9), stack(list));
    functions.define("some", Arity::Range { min: 1, max: 3 }, stack(list));
    // A script can still call the primitive of this name.
    functions.define("car", Arity::AtLeast(0), stack(list));
}
fn more(functions: &mut HostFunctions) {
    functions.define("bytes", Arity::Exactly(1), stack(bytes));
    functions.define("bytes/any", Arity::AtLeast(1), stack(bytes));
    functions.define("immediate", Arity::Exactly(1), stack(immediate));
    functions.define("immediate/any", Arity::AtLeast(1), stack(immediate));
    functions.define("past-the-end", Arity::Exactly(0), stack(past_the_end));
    functions.define("refuse", Arity::Exactly(1), stack(refuse));
    functions.define("throw", Arity::Exactly(1), stack(throw));
    functions.define("throw/any", Arity::AtLeast(1), stack(throw));
    functions.define("end-run", Arity::Exactly(1), stack(end_run));
    functions.define("end-run/any", Arity::AtLeast(1), stack(end_run));
    functions.define("call", Arity::Exactly(2), stack(call));
    functions.define("depth", Arity::Exactly(1), stack(depth));
    functions.define("call/any", Arity::AtLeast(1), stack(call));
    functions.define("collecting", Arity::Exactly(1), stack(collecting));
    functions.define("collecting/any", Arity::AtLeast(1), stack(collecting));
    functions.define("messy", Arity::Exactly(1), stack(messy));
    functions.define("messy/any", Arity::AtLeast(1), stack(messy));
    functions.define("work", Arity::Exactly(1), stack(work));
    functions.define("panics", Arity::Exactly(0), stack(panics));
    functions.define("count", Arity::Exactly(2), stack(count));
    functions.define("count/unused", Arity::Exactly(2), stack(count)).flags(HostFlags::DISCARD);
}

fn loader() -> Loader {
    let mut loader = Loader::over(start(HEAP, &[all, more]).expect("the runtime starts"));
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
        let host = self.runtime.host().unwrap();
        host.base().work_left().unwrap()
    }

    /// Returns the error of a source that does not compile.
    fn refuses(&mut self, body: &str) -> String {
        match self.load("main", &format!("(require scheme) {body}")) {
            Outcome::Failed(error) => self.problem(&error).message,
            other => panic!("the source compiles: {other:?}"),
        }
    }

    /// Returns the report of what `body` raises.
    fn raises(&mut self, body: &str) -> String {
        match self.load("main", &format!("(require scheme) {body}")) {
            Outcome::Raised(raised) => self.report(&raised),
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

/// The compiler knows the elements of a `(list ...)`, and calls the function as `rg/host` does. It leaves a quoted list to the runtime.
#[test]
fn the_elements_of_a_list_become_arguments() {
    let mut loader = loader();
    let cases = [
        ("list0", "", ""),
        ("list1", "", "1"),
        ("list1", "1", ""),
        ("list3", "1", "\"two\" 3.5"),
        ("list3", "1 \"two\" 3.5", ""),
        ("list8", "1 2", "3 4 5 6 7 8"),
        ("list9", "", "1 2 3 4 5 6 7 8 9"),
        ("some", "", "1"),
        ("some", "1", "2 3"),
        ("car", "", ""),
        ("car", "1 2", "3"),
    ];
    for (name, leading, rest) in cases {
        let shown = format!("({})", format!("{leading} {rest}").trim());
        for list in [format!("'({rest})"), format!("(list {rest})")] {
            assert_eq!(loader.shows(&format!("(rg/host/apply {name} {leading} {list})")), shown, "{name} {list}");
            // With a value that is in use after the call, and as a tail call of a procedure.
            let source = format!("(define (f kept) (let ((got (rg/host/apply {name} {leading} {list}))) (list kept got))) (car (list (f \"kept\")))");
            assert_eq!(loader.shows(&source), format!("(\"kept\" {shown})"), "{name} {list}");
            let source = format!("(define (f xs) (rg/host/apply {name} {leading} xs)) (map f (list {list}))");
            assert_eq!(loader.shows(&source), format!("({shown})"), "{name} {list}");
        }
    }
    loader.add("host/pack", "(require scheme) (provide pack) (define (pack . all) (rg/host/apply some 'packed all))");
    assert_eq!(loader.shows("(require host/pack) (list (pack) (pack 1) (apply pack '(1 2)))"), "((packed) (packed 1) (packed 1 2))");
}

#[test]
fn a_list_of_any_length_becomes_arguments() {
    let mut loader = loader();
    let source = "(define (count n) (let loop ((n n) (all '())) (if (= n 0) all (loop (- n 1) (cons n all)))))
        (define all (count 20000)) (define got (rg/host/apply car 0 all)) (list (length got) (equal? got (cons 0 all)))";
    assert_eq!(loader.shows(source), "(20001 #t)");
    // Each element costs work.
    let source = |list: &str| format!("(define short '(1)) (define long (vector->list (make-vector 100000 1))) (rg/host/apply car {list}) 0");
    let little = loader.work_after(&source("short"));
    let much = loader.work_after(&source("long"));
    assert!(little - much >= 100_000, "{little} {much}");
    // It is a tail call: a long loop does not grow the stack.
    let source = "(define (down n) (if (= n 0) 'done (rg/host/apply call/any down (rg/host car (- n 1))))) (down 200000)";
    assert_eq!(loader.shows(source), "done");
}

/// The host function does not run, and the error names it.
#[test]
fn a_list_of_the_wrong_length_raises() {
    let mut loader = loader();
    let cases = [
        ("list3", "", "()", "expected 3, got 0", "()"),
        ("list3", "1", "(2)", "expected 3, got 2", "(1 2)"),
        ("list3", "1 2 3", "(4)", "expected 3, got 4", "(1 2 3 4)"),
        ("list0", "", "(1)", "expected 0, got 1", "(1)"),
        ("list9", "", "(1)", "expected 9, got 1", "(1)"),
        ("some", "", "()", "expected 1 to 3, got 0", "()"),
        ("some", "1 2", "(3 4)", "expected 1 to 3, got 4", "(1 2 3 4)"),
        ("bytes/any", "", "()", "expected at least 1, got 0", "()"),
        ("panics", "", "(1)", "expected 0, got 1", "(1)"),
    ];
    for (name, leading, rest, numbers, irritants) in cases {
        for list in [format!("'{rest}"), rest.replacen('(', "(list ", 1)] {
            let call = format!("(rg/host/apply {name} {leading} {list})");
            let report = loader.raises(&call);
            assert!(report.starts_with(&format!("error: {name}: wrong number of arguments ({numbers})")), "{call}: {report}");
            let seen = format!(
                "(define (seen f) (guard (e (#t (list (error-object-kind e) (error-object-who e) (error-object-irritants e)))) (f)))
                 (list (seen (lambda () {call})) (seen (lambda () (cons 1 {call}))) (guard (e (#t 'here)) {call}))"
            );
            let expected = format!("(arity {name} {irritants})");
            assert_eq!(loader.shows(&seen), format!("({expected} {expected} here)"), "{call}");
        }
    }
    for list in ["5", "'(1 . 2)", "(cons 1 2)"] {
        for leading in ["", "0"] {
            let source = format!("(guard (e (#t (error-object-kind e))) (rg/host/apply car {leading} {list}))");
            assert_eq!(loader.shows(&source), "improper-list", "{source}");
        }
    }
    // An error of another call does not get the name of the last refused one.
    let source = "(define (kind f) (guard (e (#t (list (error-object-kind e) (error-object-who e)))) (f)))
        (list (kind (lambda () (rg/host/apply list3 '(1)))) (kind (lambda () (rg/host/apply list3 5))) (kind (lambda () (rg/intr/apply + 5))))";
    assert_eq!(loader.shows(source), "((arity list3) (improper-list #f) (improper-list #f))");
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
    assert_eq!(loader.refuses("(rg/host/apply sned '(1))"), "no host function named sned");
    assert_eq!(loader.refuses("(rg/host/apply cdr '(1))"), "no host function named cdr");
    assert_eq!(loader.refuses("(rg/host/apply \"list3\" '(1 2 3))"), "bad syntax");
    assert_eq!(loader.refuses("(rg/host/apply list3)"), "bad syntax");
    assert_eq!(loader.refuses("(rg/host/apply)"), "bad syntax");
    let long = loader.refuses(&format!("(rg/host {} 1)", "x".repeat(200_000)));
    assert_eq!(long, format!("no host function named {}...", "x".repeat(100)));
    let mut bare = Loader::bare(HEAP);
    bare.add_scheme();
    assert_eq!(bare.refuses("(rg/host list3 1 2 3)"), "no host function named list3");
}

#[test]
fn two_functions_cannot_share_a_name() {
    let refused = start(HEAP, &[all, more, all]).err();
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
              (kind (lambda () (rg/host end-run 3))) (kind (lambda () (rg/host end-run/any 4))) (kind (lambda () (rg/host end-run 5))) (kind (lambda () (rg/host bytes \"\"))))";
    let expected = "((wrong-type ()) (wrong-type ()) (out-of-range ()) (immutable ()) (not-pending ()) (out-of-range ()) fine)";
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

/// Runs the function `name` as its import does, and returns the import's results.
fn by_import(host: &mut Host<'_>, functions: &HostFunctions, name: &str, args: &[u64]) -> (i32, i64) {
    let number = functions.all.iter().position(|defined| defined.name == name).unwrap() as u32;
    let mut caller = Caller::new(host.base.reborrow(), host.state);
    caller.import(args, number, functions.get(number).unwrap())
}

/// Runs the function `name` as `ragwort.host_call` does, on the arguments `args`, and returns the status.
fn by_stack(host: &mut Host<'_>, functions: &HostFunctions, name: &str, args: Args) -> i32 {
    let number = functions.all.iter().position(|defined| defined.name == name).unwrap() as u32;
    let mut caller = Caller::new(host.base.reborrow(), host.state);
    caller.on_stack(args, number, functions.get(number).unwrap())
}

/// The compiled code around a call spends work too, so this runs the functions as an import does.
#[test]
fn a_call_costs_one_unit_and_leaves_nothing_on_the_stack() {
    let mut functions = HostFunctions::new();
    more(&mut functions);
    let mut loader = loader();
    let mut host = loader.runtime.host().unwrap();
    let left = host.base().work_left().unwrap();
    let void = host.push_void().unwrap();
    let top = host.base().stack_top().unwrap();
    let word = host.base().slot(void).unwrap().word();
    let raised = by_import(&mut host, &functions, "throw", &[word.bits()]);
    assert_eq!(raised, (HOST_STATUS_RAISE, word.bits() as i64));
    assert_eq!(host.base().work_left(), Ok(left - 1));
    assert_eq!(host.base().stack_top(), Ok(top));
    // The answer of the other import takes the place of its arguments.
    assert_eq!(by_stack(&mut host, &functions, "throw", Args::new(void, 1)), HOST_STATUS_RAISE);
    assert_eq!(host.base().slot(void).unwrap().word().bits(), word.bits());
    assert_eq!(host.base().stack_top(), Ok(void.above(1)));
    // Compiled code lowers the stack after a typed import by itself, so a call may leave slots there.
    let returned = by_import(&mut host, &functions, "immediate", &[Word::from_u32(0).bits()]);
    assert_eq!(returned, (HOST_STATUS_VALUE, word.bits() as i64));
    host.base_mut().pop_to(void.above(1)).unwrap();
    let ended = by_import(&mut host, &functions, "end-run", &[Word::from_u32(0).bits()]);
    assert_eq!(ended, (HOST_STATUS_FAULT, 0));
    assert_eq!(host.base().stack_top(), Ok(void.above(1)));
    host.spend_work(host.base().work_left().unwrap()).unwrap();
    assert_eq!(host.base().work_left(), Ok(0));
    assert_eq!(by_import(&mut host, &functions, "past-the-end", &[]), (HOST_STATUS_FAULT, 0));
    assert_eq!(host.base().last_status(), Ok(-(ErrorKind::OutOfFuel as i32 + 2)));
}

/// Functions that read their arguments where compiled code passed them.
fn direct(functions: &mut HostFunctions) {
    functions.define("digits", Arity::Exactly(3), digits);
    functions.define("digits/any", Arity::AtLeast(0), digits);
    functions.define("bytes-of", Arity::Exactly(1), |mut call| {
        match call.values()?.at(0)?.view_cells::<objects::FlatString>()? {
            Some(string) => Ok(Reply::Immediate(Immediate::from(string.text()?.len() as u32))),
            None => Err(Fault::WrongType.into()),
        }
    });
    functions.define("add", Arity::Exactly(1), |mut call| {
        let externals = call.externals();
        let counter: Rc<Cell<i64>> = externals.find(call.values()?.at(0)?)?;
        counter.set(counter.get() + 1);
        Ok(Reply::Immediate(Immediate::VOID))
    });
    functions.define("nothing", Arity::Exactly(0), |_call| Ok(Reply::Immediate(Immediate::VOID)));
    functions.define("both", Arity::Exactly(2), both);
    functions.define("both/any", Arity::AtLeast(0), both);
    functions.define("next", Arity::Exactly(1), next);
    functions.define("next/any", Arity::AtLeast(0), next);
    functions.define("host-only", Arity::Exactly(1), |call| {
        call.host()?.push_integer(5)?;
        Ok(Reply::Immediate(Immediate::VOID))
    });
}

/// `(digits 1 2 3)`: 123.
fn digits(mut call: HostCall<'_>) -> Result<Reply, Failure> {
    let mut number = 0;
    let digits = call.values()?;
    for index in 0..digits.len() {
        number = 10 * number + digits.at(index)?.word().as_fixnum().ok_or(Fault::WrongType)?;
    }
    Ok(Reply::Immediate(Immediate::integer(number).ok_or(Fault::OutOfRange)?))
}

/// `(both a b)`: returns `(kind a b)` after it read its arguments in place and then pushed them.
fn both(mut call: HostCall<'_>) -> Result<Reply, Failure> {
    let values = call.values()?;
    assert_eq!((values.len(), values.at(2).err()), (2, Some(Fault::OutOfRange)));
    let is_string = values.at(0)?.kind() == Kind::String;
    let words = [values.at(0)?.word(), values.at(1)?.word()];
    let (mut host, args) = call.push_args()?;
    for (index, word) in (0..).zip(words) {
        assert_eq!(host.base().slot(args.at(index)?)?.word(), word);
    }
    let end = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL)])?;
    let second = host.push_cons(args.at(1)?, end)?;
    let first = host.push_cons(args.at(0)?, second)?;
    let kind = host.push_boolean(is_string)?;
    Ok(Reply::Value(host.push_cons(kind, first)?))
}

/// `(next n)`: returns `(n + 1)`, and pushes values but not its argument.
fn next(mut call: HostCall<'_>) -> Result<Reply, Failure> {
    let number = call.values()?.at(0)?.word().as_fixnum().ok_or(Fault::WrongType)?;
    let mut host = call.host()?;
    host.push_integer(0)?;
    let number = host.push_integer(number + 1)?;
    let end = host.base_mut().push_args(&[Word::from_bits(VALUE_NULL)])?;
    Ok(Reply::Value(host.push_cons(number, end)?))
}

#[test]
fn a_function_reads_its_arguments_with_and_without_the_stack() {
    let mut loader = Loader::over(start(HEAP, &[direct]).expect("the runtime starts"));
    loader.add_scheme();
    for name in ["digits", "digits/any"] {
        assert_eq!(loader.shows(&format!("(rg/host {name} 1 2 3)")), "123");
        let report = loader.raises(&format!("(rg/host {name} 1 'two 3)"));
        assert!(report.starts_with(&format!("error: {name}: wrong type of argument")), "{report}");
    }
    assert_eq!(loader.shows("(rg/host digits/any)"), "0");
    assert_eq!(loader.shows("(rg/host digits/any 1 2 3 4 5 6 7 8 9 0)"), "1234567890");
    for name in ["both", "both/any"] {
        assert_eq!(loader.shows(&format!("(rg/host {name} \"a longer text\" 2)")), "(#t \"a longer text\" 2)");
        assert_eq!(loader.shows(&format!("(rg/host {name} 1 '(2))")), "(#f 1 (2))");
    }
    for name in ["next", "next/any"] {
        assert_eq!(loader.shows(&format!("(rg/host {name} 41)")), "(42)");
    }
    assert_eq!(loader.shows("(rg/host bytes-of (string-append \"twelve\" \" bytes\"))"), "12");
}

/// A function that takes no host leaves the stack alone, and one without work left does not run.
#[test]
fn arguments_that_are_read_in_place_are_not_pushed() {
    let mut functions = HostFunctions::new();
    direct(&mut functions);
    let mut loader = loader();
    let mut host = loader.runtime.host().unwrap();
    let counter = Rc::new(Cell::new(0_i64));
    let external = host.push_external(Rc::clone(&counter)).unwrap();
    let external = host.base().slot(external).unwrap().word().bits();
    let (left, top) = (host.base().work_left().unwrap(), host.base().stack_top().unwrap());
    let digits = [1, 2, 3].map(|digit| Word::from_u32(digit).bits());
    assert_eq!(by_import(&mut host, &functions, "digits", &digits), (HOST_STATUS_VALUE, Word::from_u32(123).bits() as i64));
    assert_eq!(by_import(&mut host, &functions, "add", &[external]).0, HOST_STATUS_VALUE);
    assert_eq!(by_import(&mut host, &functions, "nothing", &[]).0, HOST_STATUS_VALUE);
    assert_eq!((host.base().work_left().unwrap(), host.base().stack_top().unwrap()), (left - 3, top));
    // Each of them spends one unit too, whether or not it read its arguments first.
    for (name, spent) in [("both", 4), ("next", 5), ("host-only", 6)] {
        let args = &digits[..1 + usize::from(name == "both")];
        assert_eq!(by_import(&mut host, &functions, name, args).0, HOST_STATUS_VALUE, "{name}");
        assert_eq!(host.base().work_left().unwrap(), left - spent, "{name}");
        host.base_mut().pop_to(top).unwrap();
    }
    assert_eq!(by_import(&mut host, &functions, "add", &digits[..1]).0, HOST_STATUS_RAISE);
    assert_eq!(host.base().stack_top().unwrap(), top);
    host.spend_work(host.base().work_left().unwrap()).unwrap();
    for (name, args) in [("add", [external].as_slice()), ("nothing", &[]), ("both", &digits[..2]), ("host-only", &digits[..1])] {
        assert_eq!(by_import(&mut host, &functions, name, args), (HOST_STATUS_FAULT, 0), "{name}");
    }
    assert_eq!((counter.get(), host.base().stack_top().unwrap()), (1, top));
}

/// A function that replies with an immediate leaves what it pushed on the stack, and the code that called it takes it off.
#[test]
fn what_a_function_leaves_on_the_stack_goes_with_its_call() {
    fn leaving(functions: &mut HostFunctions) {
        functions.define("leave", Arity::Exactly(1), |call| {
            let (mut host, _) = call.push_args()?;
            for number in 0..100 {
                host.push_integer(number)?;
            }
            Ok(Reply::Immediate(Immediate::from(7)))
        });
    }
    let mut loader = Loader::over(start(HEAP, &[leaving]).expect("the runtime starts"));
    loader.add_scheme();
    // Were the slots to stay, a loop would need 80 MB of stack.
    for call in ["(rg/host leave i)", "(tail i)", "(guard (e (#t e)) (rg/host leave i))", "(guard (e (#t 7)) (rg/host leave i) (raise i))"] {
        let source = format!(
            "(define (tail i) (rg/host leave i))
             (define (go i sum) (if (< i 100000) (go (+ i 1) (+ sum {call})) sum))
             (define (among a) (list a {call_with} a (call-with-values (lambda () (values a {call_with} a)) list)))
             (list (go 0 0) (among 'a))",
            call_with = call.replace(" i)", " 1)"),
        );
        assert_eq!(loader.shows(&source), "(700000 (a 7 a (a 7 a)))", "{call}");
    }
    let source = "(define (each) (let loop ((i 0)) (if (< i 100000) (begin (co/yield (rg/host leave i)) (loop (+ i 1))) (rg/host leave i))))
        (define co (make-coroutine each))
        (let loop ((i 0) (sum 0)) (if (< i 100001) (loop (+ i 1) (+ sum (co/resume co))) (list sum (co/status co))))";
    assert_eq!(loader.shows(source), "(700007 dead)");
    let source = "(define k #f) (define count 0)
        (define (again) (+ 1 (call/cc (lambda (c) (set! k c) (rg/host leave 0)))))
        (let ((n (again))) (set! count (+ count 1)) (if (< count 3) (k (rg/host leave 0)) (list n count)))";
    assert_eq!(loader.shows(source), "(8 3)");
    // The same from the host, whose own slots stay where they are.
    let module = loader.add("bot", "(require scheme) (provide on) (define (on i) (rg/host leave i))");
    let mut host = loader.runtime.host().unwrap();
    let co = host.new_coroutine().unwrap();
    let on = host.push_provided(&module, "on").unwrap().expect("a provided name");
    let number = host.push_integer(5).unwrap();
    let top = host.base().stack_top().unwrap();
    for _ in 0..3 {
        assert!(matches!(Ended::call(&mut host, &co, on, &[number]).unwrap(), Ended::Returned(_)));
        assert_eq!(host.base().stack_top().unwrap(), top);
    }
    assert_eq!(host.read_integer(number), Ok(5));
}

#[test]
fn a_panic_reaches_the_host_and_breaks_the_runtime() {
    let mut loader = loader();
    let ran = catch_unwind(AssertUnwindSafe(|| loader.load("main", "(rg/host panics)")));
    let panic = ran.expect_err("the panic goes on");
    assert_eq!(panic.downcast_ref::<&str>(), Some(&"a bug of the host"));
    assert!(loader.load_with("main", &[("main", "1")], &[], FUEL).is_err());
    assert!(loader.runtime.host().is_err());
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
            let mut host = loader.runtime.host().unwrap();
            let co = host.new_coroutine().unwrap();
            let on = host.push_provided(&module, "on").unwrap().expect("a provided name");
            let counter = host.push_external(Rc::clone(counter)).unwrap();
            let number = host.push_integer(5).unwrap();
            let Ended::Returned(values) = Ended::call(&mut host, &co, on, &[counter, number]).unwrap() else { panic!("it returns") };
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
    let mut host = loader.runtime.host().unwrap();
    let main = host.main_coroutine().unwrap();
    let on = host.push_provided(&module, "on").unwrap().expect("a provided name");
    let external = host.push_external(Rc::clone(&counter)).unwrap();
    let ran = Ended::call(&mut host, &main, on, &[external]).unwrap();
    assert!(matches!(ran, Ended::Returned(_)));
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
    fn many(functions: &mut HostFunctions) {
        for number in 0..3_000 {
            let name: &'static str = Box::leak(format!("function/{number}").into_boxed_str());
            functions.define(name, Arity::Exactly(1), stack(list));
        }
    }
    let mut loader = Loader::over(start(HEAP, &[many]).expect("the runtime starts"));
    loader.add_scheme();
    assert_eq!(loader.shows("(cons (rg/host function/0 1) (rg/host function/2999 2))"), "((1) 2)");
}

#[test]
fn an_immediate_is_returned_without_a_slot() {
    let mut loader = loader();
    let shown = "(#<void> () #nil #none #t #f -2147483648 4294967295 -5000000000 -1.5)";
    for name in ["immediate", "immediate/any"] {
        let source = format!("(map (lambda (index) (rg/host {name} index)) '(0 1 2 3 4 5 6 7 8 9))");
        assert_eq!(loader.shows(&source), shown, "{name}");
    }
}

/// The example of [`HostCall`]: a function that names an outbox by an external.
#[test]
fn state_arrives_as_an_external() {
    fn send(host: &mut Host<'_>, args: Args) -> Result<Reply, Failure> {
        let outbox = host.read_external::<Rc<RefCell<Vec<String>>>>(args.at(0)?)?;
        let text = host.read_string(args.at(1)?)?;
        outbox.borrow_mut().push(text);
        Ok(Reply::Value(host.push_void()?))
    }
    fn bot(functions: &mut HostFunctions) {
        functions.define("send", Arity::Exactly(2), stack(send));
    }
    let mut loader = Loader::over(start(HEAP, &[bot]).expect("the runtime starts"));
    loader.add_scheme();
    let source = "(require scheme) (provide on) (define (on outbox name) (rg/host send outbox (string-append \"hi \" name)))";
    let module = loader.add("bot", source);
    let outbox = Rc::new(RefCell::new(Vec::<String>::new()));
    let mut host = loader.runtime.host().unwrap();
    let main = host.main_coroutine().unwrap();
    let on = host.push_provided(&module, "on").unwrap().expect("a provided name");
    let external = host.push_external(Rc::clone(&outbox)).unwrap();
    let name = host.push_string("ada").unwrap();
    let ran = Ended::call(&mut host, &main, on, &[external, name]).unwrap();
    assert!(matches!(ran, Ended::Returned(_)));
    let ran = Ended::call(&mut host, &main, on, &[name, name]).unwrap();
    assert!(matches!(ran, Ended::Raised(_)));
    assert_eq!(*outbox.borrow(), ["hi ada"]);
}
