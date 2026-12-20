//! What embedders need of a runtime that loads its own source with `gc_load_module`
//! (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20): host calls by name, the printer, modules of several files
//! with implicit modules and warnings, reading a module's variables by name, and cancelling a run. Each result is checked
//! against the VM.

use ragwort_bytecode_vm::host::HostLib;
use ragwort_bytecode_vm::{MIN_SEGMENT, Machine, Outcome};
use ragwort_common_core::host::HostLibrary;
use ragwort_common_core::objects::ModuleFields;
use ragwort_common_front::{Backend, Callable};
use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_modules_core::{Source, load};
use ragwort_wasm_host::{Export, HostDispatch, Wasm, WasmHostLib, WasmSession};
use ragwort_wasm_layout::{ERR_INVALID_ARG, ERROR_SENTINEL, PRINT_DISPLAY, PRINT_WRITE};

use super::*;

/// The heap of the runtimes of these tests.
const HEAP: u32 = 16 << 20;

/// Enough fuel for every program.
const FUEL: u64 = 1 << 32;

mod hosts {
    use ragwort_common_core::Fault;
    use ragwort_common_core::host::{HostLibrary, host_call};

    /// Adds two numbers. It takes two arguments, so compiled code calls its typed import.
    #[host_call(crate = ragwort_common_core::host, name = "p52/add")]
    fn add(left: i64, right: i64) -> Result<i64, Fault> {
        left.checked_add(right).ok_or(Fault::OutOfRange)
    }

    /// Adds nine numbers. It takes more than eight arguments, so compiled code calls it through `ragwort.host_call`.
    #[host_call(crate = ragwort_common_core::host, name = "p52/add9")]
    #[allow(clippy::too_many_arguments)]
    fn add9(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64, i: i64) -> i64 {
        a + b + c + d + e + f + g + h + i
    }

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_common_core::host)]
    pub enum Lib {
        #[host(Add)]
        Add,
        #[host(Add9)]
        Add9,
    }
}

static DEFS: &[&[ragwort_common_core::host::HostDef]] = &[hosts::Lib::DEFS];
static LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<hosts::Lib>()];
static VM_LIBS: [HostLib; 1] = [HostLib::of::<hosts::Lib>()];

/// Finds no module.
struct NoModules;

impl<'gc> ragwort_common_front::module::Resolver<'gc> for NoModules {
    fn resolve(&mut self, _: &Mutation<'gc>, _: &str, _: Value<'gc>) -> Option<ragwort_common_types::gc::Gc<'gc, ragwort_common_core::objects::Module>> {
        None
    }
}

/// What a load gave: every form ran (with the value of the last one), a form raised, or the source did not compile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Loaded {
    Ran(u64),
    Raised(u64),
    Failed(u64),
}

/// Calls the export `export` with `args` and returns its one result.
fn call(session: &mut WasmSession<'_, '_, Wasmtime>, export: Export, args: &[u64]) -> u64 {
    let mut result = [0];
    session.instance().call(export, args, &mut result).expect("the export does not trap");
    result[0]
}

/// Makes a string of `text` that the session holds until the step ends.
fn kept_string(session: &mut WasmSession<'_, '_, Wasmtime>, text: &str) -> u64 {
    session
        .with_cx(|cx| {
            let string = ragwort_common_core::host::HostCx::string(cx, text)?;
            Ok::<u64, ragwort_common_core::Fault>(ragwort_common_core::host::HostCx::str_value(cx, string).bits())
        })
        .expect("the string is made")
}

/// Loads `source` as the module `main` with `gc_load_module`, and says how it went.
fn load_main(session: &mut WasmSession<'_, '_, Wasmtime>, source: &str) -> Loaded {
    let name = kept_string(session, "main");
    let text = kept_string(session, source);
    let result = call(session, Export::LoadModule, &[name, text, Value::FALSE.to_bits(), Value::FALSE.to_bits()]);
    assert_ne!(result, ERROR_SENTINEL, "the load fails with a status");
    let tag = call(session, Export::Car, &[result]);
    let rest = call(session, Export::Cdr, &[result]);
    if tag == Value::TRUE.to_bits() {
        Loaded::Ran(call(session, Export::VectorRef, &[rest, 1]))
    } else if tag == Value::FALSE.to_bits() {
        Loaded::Raised(rest)
    } else {
        Loaded::Failed(rest)
    }
}

/// Returns the fixnum `bits`.
fn fixnum(bits: u64) -> i64 {
    assert_eq!(bits & 1, 0, "not a fixnum");
    bits as i64 >> 1
}

/// Runs every form of `source` on the VM with the hosts of [`hosts::Lib`], and returns the last form's fixnum.
fn on_vm(source: &str) -> i64 {
    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let src = Source { name: "main", callable: Callable::new(DEFS), printer: None, files: &files, implicit: &[] };
        let loaded = load(mc, symbols, &src, &mut NoModules).expect("the VM compiles it");
        let mut last = Value::VOID.to_bits();
        for thunk in loaded.thunks {
            let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).expect("a machine");
            machine.set_hosts(&VM_LIBS);
            machine.set_fuel(FUEL);
            last = loop {
                match machine.run(mc).expect("a run") {
                    Outcome::Paused => {}
                    Outcome::Done(value) => break value.to_bits(),
                    other => panic!("the VM ended with {other:?}"),
                }
            };
        }
        fixnum(last)
    })
}

/// Loads `source` in a runtime with the hosts of [`hosts::Lib`], and returns the last form's fixnum.
fn on_wasm(source: &str) -> i64 {
    let mut runtime = test_runtime(HEAP, HostDispatch { libs: &LIBS });
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            match load_main(session, source) {
                Loaded::Ran(last) => fixnum(last),
                other => panic!("the load ended with {other:?}"),
            }
        })
        .expect("a step")
}

/// Host calls by name in source that the runtime loads: a typed import and a call through `ragwort.host_call`.
const HOST_CALLS: &str = "(define (twice x) (rg/intr p52/add x x))
    (define total (rg/intr p52/add9 1 2 3 4 5 6 7 8 9))
    (rg/intr p52/add (twice 20) total)";

#[test]
fn source_loaded_in_the_runtime_calls_host_functions_by_name() {
    assert_eq!(on_vm(HOST_CALLS), 85);
    assert_eq!(on_wasm(HOST_CALLS), 85);
}

#[test]
fn a_runtime_without_the_declarations_does_not_know_the_names() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            assert!(matches!(load_main(session, HOST_CALLS), Loaded::Failed(_)));
        })
        .expect("a step");
}

#[test]
fn an_instance_takes_its_host_declarations_once() {
    let mut runtime = test_runtime(HEAP, HostDispatch { libs: &LIBS });
    runtime
        .step(|session| {
            let empty = call(session, Export::MakeVector, &[0, Value::FALSE.to_bits()]);
            assert_eq!(call(session, Export::SetHosts, &[empty]) as i64 as i32, -ERR_INVALID_ARG);
        })
        .expect("a step");
}

/// Runs every form of `source` on the VM, with the VM's printer as the arena's, and returns the last form's value written in
/// `mode`, or the rendered error if a form raised.
fn printed_on_vm(source: &str, mode: ragwort_printer_scheme::Mode) -> String {
    Arena::new(1 << 26, 0).mutate(|mc| {
        ragwort_common_core::printer::Printers(mc).set_arena(&ragwort_printer_scheme::PRINTER).expect("room for the printer");
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::named(mc, "main", source).expect("room for the source");
        let files = [&session];
        let src = Source { name: "main", callable: Callable::new(DEFS), printer: None, files: &files, implicit: &[] };
        let loaded = load(mc, symbols, &src, &mut NoModules).expect("the VM compiles it");
        let mut last = Value::VOID;
        for thunk in loaded.thunks {
            let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).expect("a machine");
            machine.set_hosts(&VM_LIBS);
            machine.set_fuel(FUEL);
            last = loop {
                match machine.run(mc).expect("a run") {
                    Outcome::Paused => {}
                    Outcome::Done(value) => break value,
                    Outcome::Raised(raised) => {
                        let report = ragwort_bytecode_vm::report::Report::of(mc, ragwort_bytecode_vm::report::VmCode, raised);
                        return ragwort_printer_scheme::render(mc, &report, 1 << 16);
                    }
                    other => panic!("the VM ended with {other:?}"),
                }
            };
        }
        ragwort_printer_scheme::to_string(mc, last, mode, 1 << 16).expect("the value prints")
    })
}

/// Loads `source` in a runtime and returns its last form's value written by `gc_print` in `mode`, or the error that
/// `gc_render_error` renders if a form raised.
fn printed_on_wasm(source: &str, mode: u32) -> String {
    let mut runtime = test_runtime(HEAP, HostDispatch { libs: &LIBS });
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let text = match load_main(session, source) {
                Loaded::Ran(last) => call(session, Export::Print, &[last, u64::from(mode), 1 << 16]),
                Loaded::Raised(raised) => call(session, Export::RenderError, &[raised, 1 << 16]),
                Loaded::Failed(error) => panic!("the source does not load: {error:#x}"),
            };
            assert_ne!(text, ERROR_SENTINEL, "the value prints");
            session
                .with_cx(|cx| {
                    let value = cx.value_from_bits(text);
                    ragwort_common_core::host::HostCx::as_string(cx, value)
                })
                .expect("the text reads")
                .expect("a string")
        })
        .expect("a step")
}

/// Checks that the last value of `source` prints the same on the VM and in the runtime, in both modes.
fn prints_alike(source: &str) {
    let written = printed_on_vm(source, ragwort_printer_scheme::Mode::Write);
    assert_eq!(printed_on_wasm(source, PRINT_WRITE), written, "write of {source}");
    let displayed = printed_on_vm(source, ragwort_printer_scheme::Mode::Display);
    assert_eq!(printed_on_wasm(source, PRINT_DISPLAY), displayed, "display of {source}");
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
    prints_alike("(rg/req call/cc (lambda (k) k))");
}

#[test]
fn the_runtime_renders_raised_errors_as_the_vm_does() {
    for source in ["(rg/req raise 'plain)", "(rg/req raise (rg/intr make-error \"boom\" 1 \"two\"))", "(rg/intr string-ref \"abc\" 10)"] {
        assert_eq!(printed_on_wasm(source, PRINT_WRITE), printed_on_vm(source, ragwort_printer_scheme::Mode::Write), "{source}");
    }
    // The VM inlines `inner` and `outer` into the top-level form, while the runtime's own compile calls them, so the frames
    // differ; the error line and the frames that both have are the same.
    let nested = "(define (inner x) (rg/intr string-ref x 10))\n(define (outer x) (rg/intr string-append \"a\" (inner x)))\n(outer \"abc\")";
    let on_wasm = printed_on_wasm(nested, PRINT_WRITE);
    assert_eq!(on_wasm, "error: string-ref: value out of range: \"abc\" 10\n  in inner (main:1)\n  in outer (main:2)");
    assert!(printed_on_vm(nested, ragwort_printer_scheme::Mode::Write).starts_with("error: string-ref: value out of range: \"abc\" 10\n"));
}

/// Loads the module `name` from `sources` with `gc_load_module`, requiring from `libraries` and seeing `implicit`, and returns
/// the result's tag and payload.
fn load_with_args(session: &mut WasmSession<'_, '_, Wasmtime>, name: &str, sources: u64, libraries: u64, implicit: u64) -> (u64, u64) {
    let name = kept_string(session, name);
    let result = call(session, Export::LoadModule, &[name, sources, libraries, implicit]);
    assert_ne!(result, ERROR_SENTINEL, "the load fails with a status");
    (call(session, Export::Car, &[result]), call(session, Export::Cdr, &[result]))
}

/// Makes the list of `(file-name . text)` pairs of `files` and holds it in a root slot.
fn files_of(session: &mut WasmSession<'_, '_, Wasmtime>, files: &[(&str, &str)]) -> ragwort_wasm_host::WasmHandle {
    let mut list = rooted(session, Value::NULL.to_bits());
    for (name, text) in files.iter().rev() {
        let name = kept_string(session, name);
        let text = kept_string(session, text);
        let pair = call(session, Export::Cons, &[name, text]);
        let pair = rooted(session, pair);
        let pair = held(session, &pair);
        let rest = held(session, &list);
        let made = call(session, Export::Cons, &[pair, rest]);
        list = rooted(session, made);
    }
    list
}

/// Holds `bits` in a root slot of the session, and returns the handle.
fn rooted(session: &mut WasmSession<'_, '_, Wasmtime>, bits: u64) -> ragwort_wasm_host::WasmHandle {
    session.with_cx(|cx| ragwort_common_core::host::HostCx::root(cx, cx.value_from_bits(bits))).expect("a root slot")
}

/// Returns the bits that the root slot of `handle` holds.
fn held(session: &mut WasmSession<'_, '_, Wasmtime>, handle: &ragwort_wasm_host::WasmHandle) -> u64 {
    session.with_cx(|cx| ragwort_common_core::host::HostCx::root_value(cx, handle).map(|value| value.bits())).expect("the value")
}

#[test]
fn a_module_of_several_files_loads_in_order() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let files = files_of(session, &[("a.rg", "(define x 40)"), ("b.rg", "(define y 2) (rg/intr + x y)")]);
            let sources = held(session, &files);
            let (tag, payload) = load_with_args(session, "two", sources, Value::FALSE.to_bits(), Value::FALSE.to_bits());
            assert_eq!(tag, Value::TRUE.to_bits());
            assert_eq!(fixnum(call(session, Export::VectorRef, &[payload, 1])), 42);
            // An error in the second file is placed in that file.
            let bad = files_of(session, &[("a.rg", "(define x 40)"), ("c.rg", "(rg/intr + x\n  nowhere)")]);
            let sources = held(session, &bad);
            let (tag, error) = load_with_args(session, "bad", sources, Value::FALSE.to_bits(), Value::FALSE.to_bits());
            assert_eq!(tag, Value::NIL.to_bits());
            let irritants = call(session, Export::ErrorIrritants, &[error]);
            let file = call(session, Export::Car, &[irritants]);
            let file = session.with_cx(|cx| ragwort_common_core::host::HostCx::as_string(cx, cx.value_from_bits(file))).expect("the file").expect("a string");
            assert_eq!(file, "c.rg");
        })
        .expect("a step");
    // The VM loads the same two files to the same value.
    let value = Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let first = SyntaxSession::named(mc, "a.rg", "(define x 40)").expect("room");
        let second = SyntaxSession::named(mc, "b.rg", "(define y 2) (rg/intr + x y)").expect("room");
        let files = [&first, &second];
        let src = Source { name: "two", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let loaded = load(mc, symbols, &src, &mut NoModules).expect("the VM compiles it");
        let mut last = Value::VOID.to_bits();
        for thunk in loaded.thunks {
            let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).expect("a machine");
            machine.set_fuel(FUEL);
            last = match machine.run(mc).expect("a run") {
                Outcome::Done(value) => value.to_bits(),
                other => panic!("the VM ended with {other:?}"),
            };
        }
        fixnum(last)
    });
    assert_eq!(value, 42);
}

#[test]
fn a_module_sees_its_implicit_modules() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let source = kept_string(session, "(provide helper) (define (helper x) (rg/intr * x 2))");
            let (tag, payload) = load_with_args(session, "lib", source, Value::FALSE.to_bits(), Value::FALSE.to_bits());
            assert_eq!(tag, Value::TRUE.to_bits());
            // From the load's result to the cons, nothing allocates; the cons keeps its arguments.
            let module = call(session, Export::VectorRef, &[payload, 0]);
            let implicit = call(session, Export::Cons, &[module, Value::NULL.to_bits()]);
            let implicit = rooted(session, implicit);
            let main = kept_string(session, "(helper 21)");
            let implicit = held(session, &implicit);
            let (tag, payload) = load_with_args(session, "main", main, Value::FALSE.to_bits(), implicit);
            assert_eq!(tag, Value::TRUE.to_bits());
            assert_eq!(fixnum(call(session, Export::VectorRef, &[payload, 1])), 42);
            // Without it, the name is unknown.
            let main = kept_string(session, "(helper 21)");
            let (tag, _) = load_with_args(session, "alone", main, Value::FALSE.to_bits(), Value::NULL.to_bits());
            assert_eq!(tag, Value::NIL.to_bits());
        })
        .expect("a step");
}

#[test]
fn a_load_returns_the_warnings_of_its_compile() {
    let mut runtime = test_runtime(48 << 20, HostDispatch::NONE);
    let libraries = super::loading::prelude(&mut runtime);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let table = super::loading::libraries_of(session, &libraries);
            let source = kept_string(session, "(require scheme)\n(define (f x) (case (type-of x) [(strng) 1] [else 2]))\n(f 1)");
            let (tag, payload) = load_with_args(session, "main", source, table, Value::FALSE.to_bits());
            assert_eq!(tag, Value::TRUE.to_bits());
            assert_eq!(fixnum(call(session, Export::VectorRef, &[payload, 1])), 2);
            let warnings = call(session, Export::VectorRef, &[payload, 2]);
            let first = call(session, Export::Car, &[warnings]);
            assert_eq!(call(session, Export::Cdr, &[warnings]), Value::NULL.to_bits(), "one warning");
            let text = session.with_cx(|cx| ragwort_common_core::host::HostCx::as_string(cx, cx.value_from_bits(first))).expect("the text").expect("a string");
            assert_eq!(text, "main:2:35: warning: unknown type-of kind: this datum will never match");
        })
        .expect("a step");
}

#[test]
fn a_host_reads_what_a_module_provides_by_name() {
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let source = kept_string(
                session,
                "(provide count bump!) (define count 1) (define (bump!) (set! count (rg/intr + count 1))) (bump!) (bump!)",
            );
            let (tag, payload) = load_with_args(session, "counter", source, Value::FALSE.to_bits(), Value::FALSE.to_bits());
            assert_eq!(tag, Value::TRUE.to_bits());
            let module = call(session, Export::VectorRef, &[payload, 0]);
            let module = rooted(session, module);
            // A read shows the `set!`s that ran since the variable was defined.
            let name = kept_string(session, "count");
            let module_bits = held(session, &module);
            let read = call(session, Export::ModuleGet, &[module_bits, name]);
            assert_eq!(call(session, Export::Car, &[read]), Value::TRUE.to_bits());
            assert_eq!(fixnum(call(session, Export::Cdr, &[read])), 3);
            // A name the module does not provide reads as nothing.
            for missing in ["nothing", "missing"] {
                let name = kept_string(session, missing);
                let module_bits = held(session, &module);
                assert_eq!(call(session, Export::ModuleGet, &[module_bits, name]), Value::FALSE.to_bits(), "{missing}");
            }
        })
        .expect("a step");
}

/// A loop that runs far past one slice of work, so it pauses.
const SPIN: &str = "(define (spin n) (if (rg/intr = n 0) 0 (spin (rg/intr - n 1)))) (spin 100000000)";

#[test]
fn a_cancelled_run_ends_at_its_next_pause() {
    let token = ragwort_common_core::CancelToken::new();
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    runtime.set_cancel_token(Some(token.clone()));
    // Not cancelled: the loop runs to its end.
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            assert_eq!(load_main(session, SPIN), Loaded::Ran(Value::fixnum(0).expect("a fixnum").to_bits()));
        })
        .expect("a step");
    // Cancelled: the load stops at the loop's first pause, as the end of the allowance stops it, and the runtime goes on.
    token.cancel();
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let name = kept_string(session, "main");
            let text = kept_string(session, SPIN);
            let result = call(session, Export::LoadModule, &[name, text, Value::FALSE.to_bits(), Value::FALSE.to_bits()]);
            assert_eq!(result, ERROR_SENTINEL);
        })
        .expect("a step");
    token.reset();
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            assert_eq!(load_main(session, "(rg/intr + 40 2)"), Loaded::Ran(Value::fixnum(42).expect("a fixnum").to_bits()));
        })
        .expect("a step");
}

#[test]
fn a_cancelled_program_run_by_the_host_ends_with_cancelled() {
    let (programs, slots) = Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, SPIN).expect("room for the source");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let loaded = ragwort_modules_core::load_with(mc, symbols, &source, &mut NoModules, &Wasm::<Wasmtime>::new()).expect("it compiles");
        let mut programs = Vec::new();
        for thunk in loaded.thunks {
            programs.push(ragwort_wasm_compiler::codegen::Compiled::from_value(mc, thunk).expect("a program value").expect("a program value"));
        }
        (programs, loaded.module.items(mc).len() as u32)
    });
    let engine = &test_engine().0;
    let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
    let module = runtime.make_module(slots).expect("a module");
    let mut loaded = Vec::new();
    for compiled in &programs {
        loaded.push(runtime.load(engine, compiled, &module).expect("the program loads"));
    }
    let token = ragwort_common_core::CancelToken::new();
    runtime.set_cancel_token(Some(token.clone()));
    token.cancel();
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let mut last = session.start(&loaded[0]);
            for program in &loaded[1..] {
                assert!(matches!(last, Ok(ragwort_common_front::Ran::Done(_))));
                last = session.start(program);
            }
            assert_eq!(last.err(), Some(ragwort_common_core::Fault::Cancelled));
        })
        .expect("a step");
}
