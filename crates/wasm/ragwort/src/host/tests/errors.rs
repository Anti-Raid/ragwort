//! Error objects made by the host.

use super::support::{FUEL, Loader};
use crate::host::{ErrorKind, Fault, Loaded, PrintMode, Resumed, Root, TraceCall};

const HEAP: u32 = 48 << 20;

/// Loads `source`, which must yield, on a new coroutine, and returns the coroutine.
fn waiting(loader: &mut Loader, source: &str) -> Root {
    let co = {
        let mut step = loader.runtime.step().expect("a step");
        step.host().expect("memory").new_coroutine().expect("room")
    };
    let loaded = loader.load_on("main", &[("main", source)], &[], &co, FUEL).expect("the load runs");
    assert!(matches!(loaded, Loaded::Yielded { .. }));
    co
}

/// Raises an error object about two strings, with `calls` of the host, in the coroutine `co`.
fn time_out(loader: &mut Loader, co: &Root, message: Option<&str>, calls: &[TraceCall<'_>]) -> Resumed {
    let mut step = loader.runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let top = host.base().stack_top().expect("the stack");
    let name = host.push_string("the database of the tests").expect("room");
    let key = host.push_string("db").expect("room");
    let error = host.new_error(ErrorKind::NotPending, message, &[name, key], calls).expect("room");
    host.base_mut().pop_to(top).expect("the stack");
    let resumed = host.resume_error(co, &error).expect("the coroutine runs");
    assert_eq!(host.base().stack_top().expect("the stack"), top);
    resumed
}

#[test]
fn a_program_reads_an_error_object_of_the_host() {
    let mut loader = Loader::scheme(HEAP);
    let source = "(require scheme)
(guard (e ((error-object? e) (list (error-object-kind e) (error-object-message e) (error-object-irritants e)))) (co/yield 1))";
    let co = waiting(&mut loader, source);
    let Resumed::Returned(values) = time_out(&mut loader, &co, Some("the request timed out"), &[]) else { panic!("the guard catches it") };
    let mut step = loader.runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    let values = host.push_root(&values).expect("room");
    let text = host.print(values, PrintMode::Write).expect("room");
    assert_eq!(text, "((not-pending \"the request timed out\" (\"the database of the tests\" \"db\")))");
}

#[test]
fn a_report_of_an_error_object_has_its_message_or_the_words_of_its_kind() {
    let mut loader = Loader::scheme(HEAP);
    for (message, words) in [(Some("the request timed out"), "the request timed out"), (None, "coroutine is not suspended")] {
        let co = waiting(&mut loader, "(require scheme) (co/yield 1)");
        let Resumed::Raised(raised) = time_out(&mut loader, &co, message, &[]) else { panic!("nothing catches it") };
        let report = loader.report(&raised);
        let first = report.lines().next().expect("a line");
        assert!(first.contains(words) && first.contains("\"the database of the tests\" \"db\""), "{report}");
    }
}

#[test]
fn an_error_object_has_any_kind_that_a_guard_can_see() {
    let mut loader = Loader::scheme(HEAP);
    let mut refused = Vec::new();
    for kind in ErrorKind::ALL {
        let made = {
            let mut step = loader.runtime.step().expect("a step");
            step.host().expect("memory").new_error(kind, None, &[], &[])
        };
        match made {
            Ok(error) => assert_eq!(loader.error_kind(&error), kind.name()),
            Err(fault) => {
                assert_eq!(fault, Fault::OutOfRange);
                refused.push(kind);
            }
        }
    }
    let fatal = [ErrorKind::Malformed, ErrorKind::OutOfMemory, ErrorKind::Finished, ErrorKind::OutOfFuel, ErrorKind::Cancelled];
    assert_eq!(refused, fatal);
}

/// A call with all its parts, and one with none.
const CALLS: [TraceCall<'_>; 2] = [
    TraceCall { procedure: Some("query"), file: Some("src/database.js"), line: Some(12) },
    TraceCall { procedure: None, file: None, line: None },
];

/// Returns what `form` gives for the error `e` that the host raises with `calls`, as `write` prints it.
fn caught(loader: &mut Loader, form: &str, calls: &[TraceCall<'_>]) -> String {
    let source = format!("(require scheme)\n(define (wait) (+ 1 (co/yield 1)))\n(guard (e (#t {form})) (+ 1 (wait)))");
    let co = waiting(loader, &source);
    let Resumed::Returned(values) = time_out(loader, &co, None, calls) else { panic!("the guard catches it") };
    let mut step = loader.runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    let values = host.push_root(&values).expect("room");
    host.print(values, PrintMode::Write).expect("room")
}

#[test]
fn a_traceback_has_the_calls_of_the_host_before_those_of_the_program() {
    let mut loader = Loader::scheme(HEAP);
    let own = caught(&mut loader, "(error-object-traceback e)", &[]);
    let program = own.strip_prefix("((").expect("a list of calls");
    assert!(program.contains("(wait \"main\" 2)"), "{own}");
    let both = caught(&mut loader, "(error-object-traceback e)", &CALLS);
    assert_eq!(both, format!("(((query \"src/database.js\" 12) (#f #f #f) {program}"));
}

#[test]
fn a_report_shows_the_calls_of_the_host() {
    let mut loader = Loader::scheme(HEAP);
    let co = waiting(&mut loader, "(require scheme)\n(define (wait) (+ 1 (co/yield 1)))\n(+ 1 (wait))");
    let Resumed::Raised(raised) = time_out(&mut loader, &co, None, &CALLS) else { panic!("nothing catches it") };
    let report = loader.report(&raised);
    let host = report.find("query (src/database.js:12)").expect(&report);
    let program = report.find("wait [inlined] (main:2)").expect(&report);
    assert!(host < program, "{report}");
}

#[test]
fn a_traceback_has_at_most_64_calls() {
    let mut loader = Loader::scheme(HEAP);
    let deep = [CALLS[0]; 70];
    assert_eq!(caught(&mut loader, "(length (error-object-traceback e))", &deep), "(64)");
}

#[test]
fn a_call_with_a_long_name_or_the_line_0_is_refused() {
    let mut loader = Loader::scheme(HEAP);
    let longest = "x".repeat(4096);
    let long = "x".repeat(4097);
    let none = TraceCall::default();
    let mut step = loader.runtime.step().expect("a step");
    let mut host = step.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let top = host.base().stack_top().expect("the stack");
    let fits = TraceCall { procedure: Some(&longest), file: Some(&longest), line: Some(u32::MAX) };
    host.new_error(ErrorKind::Error, None, &[], &[fits]).expect("names that fit");
    let refused = [
        TraceCall { procedure: Some(&long), ..none },
        TraceCall { file: Some(&long), ..none },
        TraceCall { line: Some(0), ..none },
    ];
    for call in refused {
        assert_eq!(host.new_error(ErrorKind::Error, None, &[], &[none, call]).err(), Some(Fault::OutOfRange));
        assert_eq!(host.base().stack_top().expect("the stack"), top);
    }
}
