//! How values and errors are written: with `gch_print`, and in the message of a load that raised. Each text is checked against the
//! VM's.

use super::support::{FUEL, Loader, Outcome};
use super::vm_recorded::vm_recorded_text;
use crate::host::{Fault, PrintMode, REPORT_LIMIT, Root};

/// The heap of the runtimes of these tests.
const HEAP: u32 = 16 << 20;

/// Returns what the VM gave for every form of `source`: the last form's value written in `mode`, or the rendered error if a form
/// raised. Recorded before the VM was deleted.
fn printed_on_vm(source: &str, mode: PrintMode) -> String {
    vm_recorded_text(&format!("printed::{mode:?}::{source}"))
}

/// Returns the last value of `source` written in `mode`, or the message of the error if a form raised.
fn printed(source: &str, mode: PrintMode) -> String {
    let mut loader = Loader::bare(HEAP);
    match loader.load("main", source) {
        Outcome::Ran { last, .. } => loader.print(&last, mode),
        Outcome::Yielded(_) | Outcome::HostYielded(_) => panic!("a form yielded"),
        Outcome::Raised(raised) => loader.report(&raised),
        Outcome::Failed(error) => panic!("the source does not load: {}", loader.problem(&error)),
    }
}

/// Checks that the last value of `source` prints the same on the VM and in the runtime, in both modes.
fn prints_alike(source: &str) {
    for mode in [PrintMode::Write, PrintMode::Display] {
        assert_eq!(printed(source, mode), printed_on_vm(source, mode), "{mode:?} of {source}");
    }
}

#[test]
fn the_runtime_prints_data_as_the_vm_does() {
    prints_alike(r#"(rg/intr cons 1 (rg/intr cons 2.5 (rg/intr cons "a\nb" (rg/intr cons #\x (rg/intr cons (rg/intr string->symbol "hello world") '(a . b))))))"#);
    prints_alike("(rg/intr vector 1 (rg/intr vector) 'sym 12345678901234567890123 1/3)");
    prints_alike("(let ((t (rg/intr make-table))) (rg/intr table-set! t 'k 1) (rg/intr table-set! t \"s\" '(1 2)) t)");
    prints_alike("(let ((v (rg/intr make-vector 2 0))) (rg/intr vector-set! v 0 v) v)");
    prints_alike("(rg/intr make-error \"bad thing\" 1 \"two\" 'three)");
    prints_alike("#~\"x is {(rg/intr vector 1 2)} and {'sym}\"");
}

#[test]
fn the_runtime_names_its_own_objects_as_the_vm_does() {
    prints_alike("(define (named x) x) named");
    prints_alike("(rg/intr make-coroutine (lambda () 1))");
    prints_alike("(rg/intr call/cc (lambda (k) k))");
}

#[test]
fn the_runtime_renders_raised_errors_as_the_vm_does() {
    let fault = "(rg/intr string-ref \"abc\" 10)";
    assert_eq!(printed(fault, PrintMode::Write), printed_on_vm(fault, PrintMode::Write));
    // The VM left out the place of a raise at the end of the code.
    for source in ["(rg/intr raise 'plain)", "(rg/intr raise (rg/intr make-error \"boom\" 1 \"two\"))"] {
        assert_eq!(printed(source, PrintMode::Write), format!("{}\n  at main:1", printed_on_vm(source, PrintMode::Write)), "{source}");
    }
    // The VM inlines `inner` and `outer` into the top-level form, and so does the runtime's own compile.
    let nested = "(define (inner x) (rg/intr string-ref x 10))\n(define (outer x) (rg/intr string-append \"a\" (inner x)))\n(outer \"abc\")";
    let on_wasm = printed(nested, PrintMode::Write);
    assert_eq!(on_wasm, "error: string-ref: value out of range: \"abc\" 10\n  in inner [inlined] (main:1)\n  in outer [inlined] (main:2)\n  at main:3");
    assert_eq!(on_wasm, printed_on_vm(nested, PrintMode::Write));
}

/// Defines `twice`, which makes data that holds itself twice at each of `n` levels, so its text doubles with each level.
const TWICE: &str = "(define (twice v n) (if (rg/intr = n 0) v (twice (rg/intr cons v (rg/intr cons v '())) (rg/intr - n 1))))";

/// Prints `value` with `fuel` through `Host::print`, and returns the length of the text. The stack must be as before.
fn print_with_fuel(loader: &mut Loader, value: &Root, fuel: u64) -> Result<usize, Fault> {
    let mut host = loader.runtime.host().expect("memory");
    host.set_fuel(fuel).expect("a running runtime");
    let slot = host.push_root(value).expect("room");
    let top = host.base().stack_top().expect("memory");
    let printed = host.print(slot, PrintMode::Write);
    assert_eq!(host.base().stack_top(), Ok(top));
    printed.map(|text| text.len())
}

#[test]
fn a_large_value_prints_in_full() {
    let mut loader = Loader::bare(HEAP);
    let numbers = loader.last("(rg/loop next ((n 40000) (rest '())) (if (rg/intr = n 0) (rg/break next rest) (rg/continue next (rg/intr - n 1) (rg/intr cons n rest))))");
    let mut expected = String::from("(1");
    for number in 2..=40_000 {
        expected.push_str(&format!(" {number}"));
    }
    expected.push(')');
    assert!(expected.len() > REPORT_LIMIT as usize);
    assert_eq!(loader.print(&numbers, PrintMode::Write), expected);

    let mut host = loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let value = host.push_root(&numbers).expect("room");
    let text = host.push_print(value, PrintMode::Display).expect("the value prints");
    assert_ne!(text, value);
    assert_eq!(host.read_string(text), Ok(expected));
}

#[test]
fn a_large_raised_value_does_not_hide_the_traceback() {
    let report = printed("(rg/intr string-ref (rg/intr make-string 100000 #\\x) 200000)", PrintMode::Write);
    assert_eq!(report, "error: ...\n  at main:1");
}

#[test]
fn a_print_stops_when_the_fuel_or_the_memory_ends() {
    let mut loader = Loader::bare(HEAP);
    let endless = loader.last(&format!("{TWICE}\n(twice 1 64)"));
    assert_eq!(print_with_fuel(&mut loader, &endless, FUEL), Err(Fault::OutOfMemory));
    assert_eq!(print_with_fuel(&mut loader, &endless, 1_000), Err(Fault::OutOfFuel));
    let small = loader.last(&format!("{TWICE}\n(twice 1 12)"));
    assert_eq!(print_with_fuel(&mut loader, &small, 1), Err(Fault::OutOfFuel));
    // 4,096 ones, and the brackets and spaces of 4,095 lists of two.
    assert_eq!(print_with_fuel(&mut loader, &small, FUEL), Ok(4_096 + 3 * 4_095));
}

#[test]
fn the_text_of_a_failed_print_is_paid_for() {
    let mut loader = Loader::bare(HEAP);
    let source = "(let ((text (rg/intr make-string 1000000 #\\x))) (rg/loop next ((n 100) (rest '())) (if (rg/intr = n 0) (rg/break next rest) (rg/continue next (rg/intr - n 1) (rg/intr cons text rest)))))";
    let texts = loader.last(source);
    let mut host = loader.runtime.host().expect("memory");
    host.set_fuel(FUEL).expect("a running runtime");
    let slot = host.push_root(&texts).expect("room");
    let before = host.base().work_left().expect("memory");
    assert_eq!(host.print(slot, PrintMode::Write), Err(Fault::OutOfMemory));
    let spent = before - host.base().work_left().expect("memory");
    assert!(spent > 1_000_000, "the print took {spent} units of work");
}

#[test]
fn a_string_that_the_heap_has_no_room_for_does_not_break_the_runtime() {
    let mut loader = Loader::bare(64 << 20);
    {
        // The scratch buffer keeps its size, so the heap fills up before the arena reaches its limit.
        let mut host = loader.runtime.host().expect("memory");
        host.push_string(&"x".repeat(8 << 20)).expect("room");
    }
    let source = "(define (held n rest) (if (rg/intr = n 0) rest (held (rg/intr - n 1) (rg/intr cons (rg/intr make-string 1000000 #\\x) rest))))\n(held 100 '())";
    assert_eq!(loader.load_with("main", &[("main", source)], &[], FUEL).err(), Some(Fault::OutOfMemory));
    assert_eq!(loader.number("(rg/intr + 40 2)"), 42);
}

#[test]
fn a_print_that_fills_the_heap_does_not_break_the_runtime() {
    const LARGE: u32 = 60 << 20;
    let held = "(define (held n rest) (if (rg/intr = n 0) rest (held (rg/intr - n 1) (rg/intr cons (rg/intr make-string 1000000 #\\x) rest))))";
    // The first text is longer than the heap has room for. The second needs memory that the held strings take.
    for (strings, depth) in [(0, 23), (45, 22)] {
        let mut loader = Loader::bare(LARGE);
        let source = format!("{held}\n{TWICE}\n(define kept (held {strings} '()))\n(rg/intr string-interpolate #f (twice 1 {depth}))");
        assert_eq!(loader.load_with("main", &[("main", &source)], &[], FUEL).err(), Some(Fault::OutOfMemory), "{source}");
        assert_eq!(loader.number("(rg/intr + 40 2)"), 42);
    }
}
