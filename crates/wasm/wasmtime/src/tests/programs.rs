//! Programs from source on the wasm back end. Each source goes through the module loader (`load_with`) with the wasm back
//! end and with the bytecode compiler, runs on wasmtime and on the VM, and the two must give the same result.

use ragwort_bytecode_vm::{MIN_SEGMENT, Machine, Outcome};
use ragwort_common_core::objects::{Condition, ConditionFields, ModuleFields};
use ragwort_common_front::{Backend, Callable, Ran};
use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_modules_core::{Error, Source, load, load_with};
use ragwort_wasm_compiler::codegen::Compiled;
use ragwort_wasm_host::{Export, HostDispatch, Wasm, WasmRuntime, WasmSession};

use super::*;

/// The fuel of each run, as hosts give it.
const FUEL: u64 = 10_000_000;

/// A result, the same on both back ends.
#[derive(Clone, Debug, PartialEq)]
enum Seen {
    Fixnum(i64),
    Boolean(bool),
    /// A value of another kind, by its bits on the VM or in the runtime, which differ.
    Other,
    /// A raise of an error object of this fault kind.
    Raised(&'static str),
}

/// Finds no module.
struct NoModules;

impl<'gc> ragwort_common_front::module::Resolver<'gc> for NoModules {
    fn resolve(&mut self, _: &Mutation<'gc>, _: &str, _: Value<'gc>) -> Option<ragwort_common_types::gc::Gc<'gc, ragwort_common_core::objects::Module>> {
        None
    }
}

fn seen_bits(bits: u64) -> Seen {
    if bits & 1 == 0 {
        return Seen::Fixnum(bits as i64 >> 1);
    }
    if bits == Value::TRUE.to_bits() || bits == Value::FALSE.to_bits() {
        return Seen::Boolean(bits == Value::TRUE.to_bits());
    }
    Seen::Other
}

/// Runs every form of `source` on the VM and returns the last form's result.
fn on_vm(source: &str) -> Seen {
    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let loaded = load(mc, symbols, &source, &mut NoModules).expect("the VM compiles it");
        let mut last = Seen::Other;
        for thunk in loaded.thunks {
            let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).expect("a machine");
            machine.set_fuel(FUEL);
            last = loop {
                match machine.run(mc).expect("a run") {
                    Outcome::Paused => {}
                    Outcome::Yielded(_) => panic!("the program yielded"),
                    Outcome::Done(value) => break seen_bits(value.to_bits()),
                    Outcome::Raised(raised) => {
                        let fault = raised.downcast::<Condition>(mc).expect("a condition").failure(mc).expect("a failure").fault;
                        break Seen::Raised(ragwort_common_core::Fault::KINDS[fault.kind()]);
                    }
                }
            };
        }
        last
    })
}

/// Compiles `source` with the wasm back end, and returns each form's program and the module's count of variables.
fn compile_wasm(source: &str) -> Result<(Vec<Compiled>, u32), Error> {
    compile_with(&Wasm::<Wasmtime>::new(), source)
}

/// Compiles `source` with `backend`, and returns each form's program and the module's count of variables.
fn compile_with(backend: &Wasm<Wasmtime>, source: &str) -> Result<(Vec<Compiled>, u32), Error> {
    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let loaded = load_with(mc, symbols, &source, &mut NoModules, backend).map_err(|located| located.error)?;
        let mut programs = Vec::new();
        for thunk in loaded.thunks {
            let compiled = Compiled::from_value(mc, thunk).map_err(Error::Compile)?.expect("a program value");
            programs.push(compiled);
        }
        Ok((programs, loaded.module.items(mc).len() as u32))
    })
}

/// How a run on wasmtime ended, read inside its last step.
fn ended(session: &mut WasmSession<'_, '_, Wasmtime>, ran: Ran<'_, Wasm<Wasmtime>>) -> Option<Seen> {
    match ran {
        Ran::Done(value) => Some(seen_bits(value.bits())),
        Ran::Raised(value) => {
            let mut results = [0];
            session.instance().call(Export::ErrorKind, &[value.bits()], &mut results).expect("gc_error_kind");
            Some(Seen::Raised(ragwort_common_core::Fault::KINDS[results[0] as usize]))
        }
        Ran::Paused => None,
        Ran::Yielded { .. } => panic!("the program yielded"),
    }
}

/// Runs every form of `source` on wasmtime and returns the last form's result and the count of pauses.
fn on_wasm(source: &str) -> (Seen, u32) {
    let (programs, slots) = compile_wasm(source).expect("the wasm back end compiles it");
    let engine = &test_engine().0;
    let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
    let module = runtime.make_module(slots).expect("a module");
    let mut loaded = Vec::new();
    for compiled in &programs {
        loaded.push(runtime.load(engine, compiled, &module).expect("the program loads"));
    }
    let mut last = Seen::Other;
    let mut pauses = 0;
    for program in &loaded {
        let mut outcome = runtime
            .step(|session| {
                Wasm::<Wasmtime>::set_fuel(session, FUEL);
                let ran = session.start(program).expect("the run starts");
                ended(session, ran)
            })
            .expect("a step");
        while outcome.is_none() {
            pauses += 1;
            outcome = runtime
                .step(|session| {
                    let ran = Wasm::<Wasmtime>::run(session).expect("the run goes on");
                    ended(session, ran)
                })
                .expect("a step");
        }
        if let Some(seen) = outcome {
            last = seen;
        }
    }
    (last, pauses)
}

/// Runs `source` on both back ends, checks that they agree, and returns the result and the wasm run's pauses.
fn agree(source: &str) -> (Seen, u32) {
    let expected = on_vm(source);
    let (seen, pauses) = on_wasm(source);
    assert_eq!(seen, expected, "{source}");
    assert_eq!(on_wasm_linked(source), expected, "linked: {source}");
    (seen, pauses)
}

/// Runs every form of `source` on wasmtime from one linked module, and returns the last form's result.
fn on_wasm_linked(source: &str) -> Seen {
    let backend = Wasm::<Wasmtime>::linking();
    let (programs, slots) = compile_with(&backend, source).expect("the wasm back end compiles it");
    let linked = backend.finish_module().expect("a linking back end");
    let engine = &test_engine().0;
    let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
    let module = runtime.make_module(slots).expect("a module");
    let loaded = runtime.load_linked(engine, &linked, &module).expect("the module loads");
    assert_eq!(loaded.len(), programs.len());
    let mut last = Seen::Other;
    for program in &loaded {
        last = run_wasm(&mut runtime, program);
    }
    last
}

#[test]
fn programs_from_source_run_on_wasmtime_as_on_the_vm() {
    assert_eq!(agree("(rg/intr + 40 2)").0, Seen::Fixnum(42));
    // Module variables, across forms.
    assert_eq!(agree("(define x 40) (define y (rg/intr + x 1)) (rg/intr + y 1)").0, Seen::Fixnum(42));
    assert_eq!(agree("(define v '#(1 2 3)) (rg/intr vector-ref v 2)").0, Seen::Fixnum(3));
    assert_eq!(agree("(if (rg/intr < 1 2) 'yes 'no)").0, Seen::Other);
    assert_eq!(agree("(rg/intr eq? (rg/intr car '(a b)) 'a)").0, Seen::Boolean(true));
    // A fault raises the same error on both.
    assert_eq!(agree("(rg/intr car 5)").0, Seen::Raised("wrong-type"));
}

#[test]
fn the_forms_of_a_file_link_into_one_module() {
    // Several forms with loops, closures, constants, table reads and module variables, each with its own functions,
    // table slots, globals and cells.
    let source = "(define t (rg/intr make-table)) (rg/intr table-set! t 'k 5)
        (define v '#(1 2 3))
        (define f (lambda (x) (rg/intr + x 1)))
        (define n (rg/loop l ((i 0) (acc 0)) (if (rg/intr = i 1000) (rg/break l acc) (rg/continue l (rg/intr + i 1) (rg/intr + acc (rg/intr table-ref t 'k 0))))))
        (rg/intr + n (rg/intr vector-ref v 2) (if (rg/intr procedure? f) 1 0))";
    assert_eq!(agree(source).0, Seen::Fixnum(5004));
}

#[test]
fn a_long_loop_pauses_and_goes_on() {
    let source = "(define n 300000) (rg/loop loop ((i n) (acc 0)) (if (rg/intr = i 0) (rg/break loop acc) (rg/continue loop (rg/intr - i 1) (rg/intr + acc i))))";
    let (seen, pauses) = agree(source);
    assert_eq!(seen, Seen::Fixnum(45_000_150_000));
    assert!(pauses > 0, "the loop never paused");
}

#[test]
fn calls_guards_and_debug_requests_compile() {
    let (seen, _) = agree("(define (f x) (rg/intr + x 1)) (f 2)");
    assert_eq!(seen, Seen::Fixnum(3));
    let (seen, _) = agree("(rg/guard e (rg/req raise 42) e)");
    assert_eq!(seen, Seen::Fixnum(42));
    // Every request compiles now: a debug request at level 0 is the request itself, line -1.
    let (seen, _) = agree("(rg/req debug-info 0 \"l\")");
    assert_eq!(seen, Seen::Fixnum(-1));
}

#[test]
fn a_run_out_of_fuel_fails_and_the_runtime_runs_the_next_program() {
    let (programs, slots) = compile_wasm("(rg/loop forever () 0) (rg/intr + 40 2)").expect("it compiles");
    let engine = &test_engine().0;
    let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
    let module = runtime.make_module(slots).expect("a module");
    let forever = runtime.load(engine, &programs[0], &module).expect("the loop loads");
    let answer = runtime.load(engine, &programs[1], &module).expect("the sum loads");
    let mut outcome = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1000);
            session.start(&forever).map(|ran| ended(session, ran))
        })
        .expect("a step");
    while let Ok(None) = outcome {
        outcome = runtime.step(|session| Wasm::<Wasmtime>::run(session).map(|ran| ended(session, ran))).expect("a step");
    }
    assert_eq!(outcome, Err(ragwort_common_core::Fault::OutOfFuel));
    let seen = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 1000);
            session.start(&answer).map(|ran| ended(session, ran))
        })
        .expect("a step");
    assert_eq!(seen, Ok(Some(Seen::Fixnum(42))));
}

/// Calls `procedure` with `args` through `gc_call`, an export that runs it from inside the runtime, and returns whether it
/// returned and what it returned or raised, or the export's status if it failed. The arguments are fixnums, and each call
/// holds the list it is given, so a collection inside the step frees nothing that this needs.
fn call_inside(session: &mut WasmSession<'_, '_, Wasmtime>, procedure: u64, args: &[u64]) -> Result<(bool, u64), i32> {
    let instance = session.instance();
    let mut result = [0];
    let mut list = Value::NULL.to_bits();
    for arg in args.iter().rev() {
        instance.call(Export::Cons, &[*arg, list], &mut result).expect("gc_cons");
        list = result[0];
    }
    instance.call(Export::LastErrorAddr, &[], &mut result).expect("gc_last_error_addr");
    let error_word = result[0] as u32;
    instance.call(Export::Call, &[procedure, list], &mut result).expect("gc_call");
    if result[0] == ragwort_wasm_layout::ERROR_SENTINEL {
        let mut status = [0; 4];
        instance.read(error_word, &mut status).expect("the last-error word");
        return Err(i32::from_le_bytes(status));
    }
    let pair = result[0];
    instance.call(Export::Car, &[pair], &mut result).expect("gc_car");
    let returned = result[0] == Value::TRUE.to_bits();
    instance.call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
    Ok((returned, result[0]))
}

#[test]
fn an_export_of_the_runtime_runs_compiled_procedures_inside_it() {
    let source = "(define (sum-and-pair x y) (rg/intr cons (rg/intr + x y) (rg/intr vector x y)))
                  (define (next x) (rg/intr + x 1))
                  (define (bad) (rg/intr car 5))
                  (define (count n) (rg/loop loop ((i n) (acc 0)) (if (rg/intr = i 0) (rg/break loop acc) (rg/continue loop (rg/intr - i 1) (rg/intr + acc i)))))
                  (rg/intr vector sum-and-pair next bad count)";
    let (programs, slots) = compile_wasm(source).expect("it compiles");
    let engine = &test_engine().0;
    let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
    let module = runtime.make_module(slots).expect("a module");
    let mut loaded = Vec::new();
    for compiled in &programs {
        loaded.push(runtime.load(engine, compiled, &module).expect("the program loads"));
    }
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let mut procedures = Value::VOID.to_bits();
            for program in &loaded {
                let Ok(Ran::Done(value)) = session.start(program) else { panic!("a form did not return") };
                procedures = value.bits();
            }
            let procedure = |session: &mut WasmSession<'_, '_, Wasmtime>, index: u64| {
                let mut result = [0];
                session.instance().call(Export::VectorRef, &[procedures, index], &mut result).expect("gc_vector_ref");
                result[0]
            };
            let fixnum = |value: i64| Value::fixnum(value).expect("a fixnum").to_bits();

            // Several arguments, and allocations of the procedure, which go through the runtime's exports.
            let sum_and_pair = procedure(session, 0);
            let (returned, pair) = call_inside(session, sum_and_pair, &[fixnum(40), fixnum(2)]).expect("the call ends");
            assert!(returned);
            let mut result = [0];
            session.instance().call(Export::Car, &[pair], &mut result).expect("gc_car");
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(42));
            session.instance().call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
            session.instance().call(Export::VectorRef, &[result[0], 1], &mut result).expect("gc_vector_ref");
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(2));
            // One argument.
            let next = procedure(session, 1);
            assert_eq!(call_inside(session, next, &[fixnum(41)]).map(|(returned, value)| (returned, seen_bits(value))), Ok((true, Seen::Fixnum(42))));
            // A raise comes back as the raised value.
            let bad = procedure(session, 2);
            let (returned, raised) = call_inside(session, bad, &[]).expect("the call ends");
            assert!(!returned);
            session.instance().call(Export::ErrorKind, &[raised], &mut result).expect("gc_error_kind");
            assert_eq!(ragwort_common_core::Fault::KINDS[result[0] as usize], "wrong-type");
            // A long run pauses inside the call and goes on.
            let count = procedure(session, 3);
            assert_eq!(call_inside(session, count, &[fixnum(300_000)]).map(|(_, value)| seen_bits(value)), Ok(Seen::Fixnum(45_000_150_000)));
            // A run that spends the allowance fails the export.
            Wasm::<Wasmtime>::set_fuel(session, 10);
            assert_eq!(call_inside(session, count, &[fixnum(300_000)]), Err(ragwort_wasm_layout::ERR_OUT_OF_WORK));
            // The runtime still runs procedures after it.
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            assert_eq!(call_inside(session, next, &[fixnum(1)]).map(|(_, value)| seen_bits(value)), Ok(Seen::Fixnum(2)));
        })
        .expect("a step");
    // The step ended, so the arena is the runtime's alone again: it collects.
    runtime.collect().expect("a collection");
}

/// Finds the one library `name`.
struct OneLibrary<'gc> {
    name: &'static str,
    module: ragwort_common_types::gc::Gc<'gc, ragwort_common_core::objects::Module>,
}

impl<'gc> ragwort_common_front::module::Resolver<'gc> for OneLibrary<'gc> {
    fn resolve(&mut self, _: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<ragwort_common_types::gc::Gc<'gc, ragwort_common_core::objects::Module>> {
        if name == self.name {
            Some(self.module)
        } else {
            None
        }
    }
}

/// Runs `program` on wasmtime to its end and returns how it ended.
fn run_wasm(runtime: &mut WasmRuntime<Wasmtime>, program: &ragwort_wasm_host::WasmProgram<Wasmtime>) -> Seen {
    let mut outcome = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let ran = session.start(program).expect("the run starts");
            ended(session, ran)
        })
        .expect("a step");
    while outcome.is_none() {
        outcome = runtime
            .step(|session| {
                let ran = Wasm::<Wasmtime>::run(session).expect("the run goes on");
                ended(session, ran)
            })
            .expect("a step");
    }
    outcome.unwrap_or(Seen::Other)
}

/// Runs `thunk` on the VM to its end.
fn run_vm<'gc>(mc: &Mutation<'gc>, thunk: Value<'gc>) -> Seen {
    let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).expect("a machine");
    machine.set_fuel(FUEL);
    loop {
        match machine.run(mc).expect("a run") {
            Outcome::Paused => {}
            Outcome::Yielded(_) => panic!("the program yielded"),
            Outcome::Done(value) => return seen_bits(value.to_bits()),
            Outcome::Raised(raised) => {
                let fault = raised.downcast::<Condition>(mc).expect("a condition").failure(mc).expect("a failure").fault;
                return Seen::Raised(ragwort_common_core::Fault::KINDS[fault.kind()]);
            }
        }
    }
}

/// Reads each form's program value of a wasm load.
fn programs_of<'gc>(mc: &Mutation<'gc>, thunks: &[Value<'gc>]) -> Vec<Compiled> {
    let mut programs = Vec::new();
    for thunk in thunks {
        programs.push(Compiled::from_value(mc, *thunk).expect("a program value").expect("a program value"));
    }
    programs
}

#[test]
fn a_program_reads_the_variables_of_a_library_that_ran_on_the_vm() {
    let library = "(provide (all-defined-out)) (define base 40) (define counter 1) (set! counter 2) (define label \"text\") (define (f) 0) (set! f f)";
    // `base` and `label` are immutable, so they come in as constants; `counter` is assigned, so it is read from the
    // library's vector. `f` is a procedure, which the image cannot copy, so reading it on wasm raises `unbound`.
    let programs = [
        ("(require \"lib\") (rg/intr + base counter)", Seen::Fixnum(42)),
        ("(require \"lib\") (rg/intr string-length label)", Seen::Fixnum(4)),
        ("(require \"lib\") (rg/intr procedure? f)", Seen::Raised("unbound")),
    ];
    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, library).expect("room for the source");
        let files = [&session];
        let source = Source { name: "lib", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let lib = load(mc, symbols, &source, &mut NoModules).expect("the library compiles");
        for thunk in lib.thunks {
            run_vm(mc, thunk);
        }

        let engine = &test_engine().0;
        let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
        let image = ragwort_wasm_compiler::codegen::library_image(mc, lib.module).expect("an image");
        runtime.add_library(&image).expect("the library's vector");

        for (text, wanted) in programs {
            let session = SyntaxSession::new(mc, text).expect("room for the source");
            let files = [&session];
            let source = Source { name: "main", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
            let on_vm = load(mc, symbols, &source, &mut OneLibrary { name: "lib", module: lib.module }).expect("the VM compiles it");
            let mut expected = Seen::Other;
            for thunk in on_vm.thunks {
                expected = run_vm(mc, thunk);
            }
            let backend = Wasm::<Wasmtime>::new();
            let resolver = &mut OneLibrary { name: "lib", module: lib.module };
            let compiled = load_with(mc, symbols, &source, resolver, &backend).map_err(|located| located.error).expect("it compiles");
            let module = runtime.make_module(compiled.module.items(mc).len() as u32).expect("a module");
            let mut seen = Seen::Other;
            for program in programs_of(mc, &compiled.thunks) {
                let loaded = runtime.load(engine, &program, &module).expect("the program loads");
                seen = run_wasm(&mut runtime, &loaded);
            }
            if wanted != Seen::Raised("unbound") {
                assert_eq!(seen, expected, "{text}");
            }
            assert_eq!(seen, wanted, "{text}");
        }
    });
}

/// An arena that the library's 20,000 strings nearly fill.
const HEAP: u32 = 4 << 20;

#[test]
fn a_library_loaded_under_memory_pressure_keeps_what_it_makes() {
    // A table of 20,000 different strings, whose constants nearly fill the arena: whatever collects inside the loader's step
    // must leave the values that the loader holds between its export calls.
    let library = "(provide (all-defined-out))
        (define (fill table count)
          (if (rg/intr = count 0)
              table
              (begin (rg/intr table-set! table count (rg/intr string-append (rg/intr number->string count) \"-a-string-of-forty-characters-or-so\")) (fill table (rg/intr - count 1)))))
        (define big (fill (rg/intr make-table) 20000))";
    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, library).expect("room for the source");
        let files = [&session];
        let source = Source { name: "lib", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let lib = load(mc, symbols, &source, &mut NoModules).expect("the library compiles");
        for thunk in lib.thunks {
            run_vm(mc, thunk);
        }
        let engine = &test_engine().0;
        let mut runtime = test_runtime(HEAP, HostDispatch::NONE);
        let image = ragwort_wasm_compiler::codegen::library_image(mc, lib.module).expect("an image");
        runtime.add_library(&image).expect("the library's vector");

        let text = "(require \"lib\") (rg/intr + (rg/intr table-length big) (rg/intr string-length (rg/intr table-ref big 777 #f)))";
        let session = SyntaxSession::new(mc, text).expect("room for the source");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let backend = Wasm::<Wasmtime>::new();
        let resolver = &mut OneLibrary { name: "lib", module: lib.module };
        let compiled = load_with(mc, symbols, &source, resolver, &backend).map_err(|located| located.error).expect("it compiles");
        let module = runtime.make_module(compiled.module.items(mc).len() as u32).expect("a module");
        let mut seen = Seen::Other;
        for program in programs_of(mc, &compiled.thunks) {
            let loaded = runtime.load(engine, &program, &module).expect("the program loads");
            seen = run_wasm(&mut runtime, &loaded);
        }
        // 20,000 entries, and "777-a-string-of-forty-characters-or-so" has 38 characters.
    assert_eq!(seen, Seen::Fixnum(20_038));
    });
}

#[test]
fn cyclic_constants_of_a_library_that_ran_on_the_vm_keep_their_identity() {
    // Each value holds itself, or holds something that holds it: tables (one frozen), a table and a vector, an ephemeron
    // table, and a struct whose mutable field holds it. A struct type's metadata is a frozen copy taken when the type is
    // defined, so source cannot make it hold an instance.
    let library = "(provide (all-defined-out))
        (define t (rg/intr make-table)) (rg/intr table-set! t 'self t)
        (define ft (rg/intr make-table)) (rg/intr table-set! ft 'me ft) (rg/intr table-freeze! ft)
        (define m (rg/intr make-table)) (define v (rg/intr make-vector 1 #f)) (rg/intr table-set! m 'v v) (rg/intr vector-set! v 0 m)
        (define e (rg/intr make-ephemeron-table)) (rg/intr ephemeron-table-set! e 'self e)
        (struct node ([next #:mutable]))
        (define n (node #f)) (set-node-next! n n)";
    let main = "(require \"lib\")
        (define (one x) (if x 1 0))
        (rg/intr + (one (rg/intr eq? (rg/intr table-ref t 'self #f) t))
          (rg/intr + (one (rg/intr eq? (rg/intr table-ref ft 'me #f) ft))
            (rg/intr + (one (rg/intr eq? (rg/intr vector-ref (rg/intr table-ref m 'v #f) 0) m))
              (rg/intr + (one (rg/intr eq? (rg/intr ephemeron-table-ref e 'self #f) e))
                (rg/intr + (one (rg/intr eq? (rg/dot n next) n))
                  (one (rg/guard x (begin (rg/intr table-set! ft 'x 1) #f) (rg/intr eq? (rg/intr error-object-kind x) 'immutable))))))))";
    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, library).expect("room for the source");
        let files = [&session];
        let source = Source { name: "lib", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let lib = load(mc, symbols, &source, &mut NoModules).expect("the library compiles");
        for thunk in lib.thunks {
            run_vm(mc, thunk);
        }
        let engine = &test_engine().0;
        let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
        let image = ragwort_wasm_compiler::codegen::library_image(mc, lib.module).expect("an image");
        runtime.add_library(&image).expect("the library's vector");

        let session = SyntaxSession::new(mc, main).expect("room for the source");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let on_vm = load(mc, symbols, &source, &mut OneLibrary { name: "lib", module: lib.module }).expect("the VM compiles it");
        let mut expected = Seen::Other;
        for thunk in on_vm.thunks {
            expected = run_vm(mc, thunk);
        }
        let backend = Wasm::<Wasmtime>::new();
        let resolver = &mut OneLibrary { name: "lib", module: lib.module };
        let compiled = load_with(mc, symbols, &source, resolver, &backend).map_err(|located| located.error).expect("it compiles");
        let module = runtime.make_module(compiled.module.items(mc).len() as u32).expect("a module");
        let mut seen = Seen::Other;
        for program in programs_of(mc, &compiled.thunks) {
            let loaded = runtime.load(engine, &program, &module).expect("the program loads");
            seen = run_wasm(&mut runtime, &loaded);
        }
        assert_eq!(expected, Seen::Fixnum(6));
        assert_eq!(seen, expected);
    });
}

#[test]
fn a_mutable_import_sees_the_library_s_later_stores() {
    let library = "(provide counter) (define counter 1) (set! counter (rg/intr + counter 1))";
    let main = "(require \"lib\") counter";
    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let backend = Wasm::<Wasmtime>::new();
        let session = SyntaxSession::new(mc, library).expect("room for the source");
        let files = [&session];
        let source = Source { name: "lib", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let lib = load_with(mc, symbols, &source, &mut NoModules, &backend).map_err(|located| located.error).expect("the library compiles");
        let session = SyntaxSession::new(mc, main).expect("room for the source");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let resolver = &mut OneLibrary { name: "lib", module: lib.module };
        let compiled = load_with(mc, symbols, &source, resolver, &backend).map_err(|located| located.error).expect("the program compiles");

        // Both run on wasmtime: the library's forms store into its vector, and the program reads it.
        let engine = &test_engine().0;
        let mut runtime = test_runtime(32 << 20, HostDispatch::NONE);
        let library_module = runtime.make_module(lib.module.items(mc).len() as u32).expect("a module");
        runtime.register_library("lib", &library_module);
        let mut library_programs = Vec::new();
        for program in programs_of(mc, &lib.thunks) {
            let loaded = runtime.load(engine, &program, &library_module).expect("the library loads");
            run_wasm(&mut runtime, &loaded);
            library_programs.push(loaded);
        }
        let module = runtime.make_module(compiled.module.items(mc).len() as u32).expect("a module");
        let mut reads = Vec::new();
        for program in programs_of(mc, &compiled.thunks) {
            reads.push(runtime.load(engine, &program, &module).expect("the program loads"));
        }
        let read = reads.last().expect("a read");
        assert_eq!(run_wasm(&mut runtime, read), Seen::Fixnum(2));
        // The library's `set!` runs again; the program sees its store.
        run_wasm(&mut runtime, library_programs.last().expect("the store"));
        assert_eq!(run_wasm(&mut runtime, read), Seen::Fixnum(3));

        // A program that imports a library the runtime does not know is refused.
        let mut fresh = test_runtime(32 << 20, HostDispatch::NONE);
        let module = fresh.make_module(compiled.module.items(mc).len() as u32).expect("a module");
        let program = programs_of(mc, &compiled.thunks).pop().expect("a program");
        assert_eq!(fresh.load(engine, &program, &module).err(), Some(ragwort_wasm_host::LoadError::UnknownLibrary("lib".to_string())));
    });
}

#[test]
fn guards_dynamic_wind_continuations_and_coroutines_agree_with_the_vm() {
    // Dynamic-wind implemented exactly as in `prelude/dynamic-wind.rg`: winders run on raise and on call/cc escape + re-entry.
    let dynamic_wind = "
        (define (dynamic-wind before thunk after)
          (let* ((_ (before))
                 (outside (rg/intr winders))
                 (_ (rg/intr set-winders! (rg/intr cons (rg/intr make-winder before after) outside)))
                 (results (rg/req collect thunk))
                 (_ (rg/intr set-winders! outside)))
            (after)
            (rg/intr/apply values results)))
    ";

    // Guard catches raise across dynamic-wind, running `after` before the handler runs.
    let (seen, _) = agree(&format!(
        "{dynamic_wind}
         (define log 0)
         (define (note n) (set! log (rg/intr + (rg/intr * log 10) n)))
         (let ((caught
                 (rg/guard e
                   (dynamic-wind
                     (lambda () (note 1))
                     (lambda () (note 2) (rg/req raise 9))
                     (lambda () (note 3)))
                   (begin (note 4) e))))
           (rg/intr + (rg/intr * log 10) caught))"
    ));
    assert_eq!(seen, Seen::Fixnum(12349));

    // Multi-shot `call/cc` escaping and re-entering a `dynamic-wind` runs `after` then `before` then `after`.
    let (seen, _) = agree(&format!(
        "{dynamic_wind}
         (define log 0)
         (define saved #f)
         (define (note n) (set! log (rg/intr + (rg/intr * log 10) n)))
         (define (enter)
           (dynamic-wind
             (lambda () (note 1))
             (lambda ()
               (let ((v (rg/req call/cc (lambda (k) (set! saved k) 2))))
                 (note v)))
             (lambda () (note 3))))
         ((lambda ()
            (enter)
            (let ((k saved))
              (if k (begin (set! saved #f) (k 5)) log))))"
    ));
    assert_eq!(seen, Seen::Fixnum(123153));

    // Escape continuation `call/ec` used after return raises `continuation-used`, caught by guard.
    let (seen, _) = agree(
        "(define saved #f)
         (rg/req call/ec (lambda (k) (set! saved k) 1))
         (rg/guard e (saved 2) (rg/intr eq? (rg/intr error-object-kind e) 'continuation-used))",
    );
    assert_eq!(seen, Seen::Boolean(true));

    // Coroutine yielding multiple times, raising unhandled error -> state becomes error (3), re-raised in resumer.
    let (seen, _) = agree(
        "(define co
           (rg/intr make-coroutine
             (lambda (x)
               (let ((y (rg/req co/yield (rg/intr + x 1))))
                 (rg/req raise (rg/intr + x y))))))
         (define a (rg/req co/resume co 10))
         (define b (rg/guard e (rg/req co/resume co 20) e))
         (define st (rg/intr coroutine-state co))
         (rg/intr + (rg/intr * st 1000) (rg/intr + a b))",
    );
    assert_eq!(seen, Seen::Fixnum(3041));

    // `(co/running)` is a running coroutine both on the main stack and inside a coroutine.
    let (seen, _) = agree(
        "(define inner (rg/intr make-coroutine (lambda () (rg/intr eq? (rg/intr co/running) inner))))
         (let ((top (rg/intr co/running)))
           (if (rg/intr coroutine? top)
             (if (rg/intr eq? top (rg/intr co/running))
               (if (rg/intr = (rg/intr coroutine-state top) 1)
                 (rg/req co/resume inner)
                 #f)
               #f)
             #f))",
    );
    assert_eq!(seen, Seen::Boolean(true));

    // Nested guards with `set!` on an outer variable + `set-winders!` validation.
    let (seen, _) = agree(
        "(let ((x 1))
           (rg/guard outer
             (begin
               (set! x 2)
               (rg/guard inner
                 (begin
                   (set! x 3)
                   (rg/intr set-winders! 99))
                 (begin
                   (set! x (rg/intr + x 10))
                   (rg/req raise (rg/intr error-object-kind inner)))))
             (if (rg/intr eq? outer 'wrong-type) x 0)))",
    );
    assert_eq!(seen, Seen::Fixnum(13));

    // `set-winders!` inline push/pop fast paths and slow-path validation of invalid pairs.
    let (seen, _) = agree(
        "(define w (rg/intr make-winder (lambda () 0) (lambda () 0)))
         (define a (rg/guard e (rg/intr set-winders! (rg/intr cons 1 '())) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 1 0)))
         (define b (rg/guard e (rg/intr set-winders! (rg/intr cons w 5)) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 1 0)))
         (rg/intr set-winders! (rg/intr cons w (rg/intr winders)))
         (rg/intr set-winders! (rg/intr cons w (rg/intr winders)))
         (rg/intr set-winders! (rg/intr cdr (rg/intr winders)))
         (rg/intr set-winders! '())
         (rg/intr + a b)",
    );
    assert_eq!(seen, Seen::Fixnum(2));

    // `error-object-irritants`, `error-object-who`, `error-object-traceback` on a condition and on a non-condition.
    let (seen, _) = agree(
        "(define err (rg/intr/apply make-error \"boom\" '(10 20)))
         (define a (rg/intr car (rg/intr error-object-irritants err)))
         (define b (if (rg/intr error-object-who err) 0 1))
         (define c (if (rg/intr null? (rg/intr error-object-traceback err)) 1 0))
         (define d (rg/guard e (rg/intr error-object-irritants 5) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 1 0)))
         (rg/intr + a (rg/intr + b (rg/intr + c d)))",
    );
    assert_eq!(seen, Seen::Fixnum(13));
}

#[test]
fn optional_parameters_and_case_lambda_agree_with_the_vm() {
    // Optional parameters with dependent defaults, rest args, `apply`, and arity checks.
    let (seen, _) = agree(
        "(define f (lambda (a (b (rg/intr + a 10)) (c (rg/intr + b 100))) (rg/intr + a (rg/intr + b c))))
         (define g (lambda (a (b 5) . r) (rg/intr + a (rg/intr + b (rg/intr length r)))))
         (define err0 (rg/guard e (f) (if (rg/intr eq? (rg/intr error-object-kind e) 'arity) 1 0)))
         (define err4 (rg/guard e (f 1 2 3 4) (if (rg/intr eq? (rg/intr error-object-kind e) 'arity) 1 0)))
         (rg/intr +
           (rg/intr + (f 1) (f 1 2))
           (rg/intr + (f 1 2 3)
             (rg/intr + (rg/req apply f '(1 2))
               (rg/intr + (g 10) (rg/intr + (g 10 20 1 2 3) (rg/intr + err0 err4))))))",
    );
    // f(1)=1+11+111=123, f(1,2)=1+2+102=105, f(1,2,3)=6, apply f '(1 2)=105, g(10)=15, g(10,20,1,2,3)=33, err0=1, err4=1
    assert_eq!(seen, Seen::Fixnum(123 + 105 + 6 + 105 + 15 + 33 + 1 + 1));

    // Optional parameters past `PARAMS_MAX` (7 positional parameters with 2 trailing optionals + rest).
    let (seen, _) = agree(
        "(define wide (lambda (a b c d e (f 10) (g 20) . r)
                        (rg/intr + a (rg/intr + b (rg/intr + c (rg/intr + d (rg/intr + e (rg/intr + f (rg/intr + g (rg/intr length r))))))))))
         (rg/intr + (wide 1 2 3 4 5)
           (rg/intr + (wide 1 2 3 4 5 6)
             (wide 1 2 3 4 5 6 7 8 9)))",
    );
    // (1+2+3+4+5+10+20+0)=45, (1+2+3+4+5+6+20+0)=41, (1+2+3+4+5+6+7+2)=30 => 116
    assert_eq!(seen, Seen::Fixnum(116));

    // `case-lambda` with shared captured upvalues, rest clause, `apply`, and empty `(case-lambda)`.
    let (seen, _) = agree(
        "(define (make-adder base)
           (case-lambda
             (() base)
             ((x) (rg/intr + base x))
             ((x y) (rg/intr + base (rg/intr + x y)))
             ((x y . r) (rg/intr + base (rg/intr + x (rg/intr + y (rg/intr length r)))))))
         (define add10 (make-adder 10))
         (define empty (case-lambda))
         (define e1 (rg/guard e (empty) (if (rg/intr eq? (rg/intr error-object-kind e) 'arity) 1 0)))
         (define e2 (rg/guard e (empty 1) (if (rg/intr eq? (rg/intr error-object-kind e) 'arity) 1 0)))
         (rg/intr +
           (rg/intr + (add10) (add10 5))
           (rg/intr + (add10 5 6)
             (rg/intr + (add10 5 6 1 2 3)
               (rg/intr + (rg/req apply add10 '(5 6))
                 (rg/intr + e1 e2)))))",
    );
    // 10 + 15 + 21 + 24 + 21 + 1 + 1 = 93
    assert_eq!(seen, Seen::Fixnum(93));
}

/// Syntax objects, and the patterns and templates of `syntax-case`, are constants of compiled code, and the syntax operations run
/// on them as on the VM.
#[test]
fn syntax_at_run_time_agrees_with_the_vm() {
    // Quoted syntax keeps its datum and its scopes. A form's syntax of a list is read back as the list.
    let (seen, _) = agree(
        "(define s (quote-syntax (a b c)))
         (define d (rg/intr syntax->datum s))
         (if (rg/intr eq? (rg/intr car d) 'a) (rg/intr length d) 0)",
    );
    assert_eq!(seen, Seen::Fixnum(3));
    // `syntax-case` matches at run time: pattern variables, ellipses, a literal and a fender.
    let (seen, _) = agree(
        "(define (swap stx) (syntax-case stx () ((_ x y) (syntax (y x)))))
         (define (count stx) (syntax-case stx (to) ((_ to n ...) (rg/intr length (rg/intr syntax->datum (syntax (n ...))))) (_ 0)))
         (define (small stx) (syntax-case stx () ((_ n) (rg/intr < (rg/intr syntax->datum (syntax n)) 10) 1) (_ 2)))
         (define r (rg/intr syntax->datum (swap (quote-syntax (f 1 2)))))
         (rg/intr + (rg/intr car r)
           (rg/intr + (rg/intr * 10 (rg/intr car (rg/intr cdr r)))
             (rg/intr + (rg/intr * 100 (count (quote-syntax (g to 1 2 3))))
               (rg/intr + (rg/intr * 1000 (count (quote-syntax (g from 1))))
                 (rg/intr * 10000 (rg/intr + (small (quote-syntax (h 3))) (small (quote-syntax (h 30)))))))))",
    );
    assert_eq!(seen, Seen::Fixnum(2 + 10 + 300 + 30000));
    // Identifiers: their scopes, their bindings, and new syntax in their context. Forms of a module share their scopes.
    let (seen, _) = agree(
        "(define y 1)
         (define a (quote-syntax x))
         (define b (quote-syntax y))
         (define same-form (rg/intr bound-identifier=? a (quote-syntax x)))
         (define other-form (rg/intr bound-identifier=? a (quote-syntax x)))
         (define same-binding (rg/intr free-identifier=? b (quote-syntax y)))
         (define other-binding (rg/intr free-identifier=? a b))
         (define made (rg/intr datum->syntax a 'z))
         (define list-is-identifier (rg/intr identifier? (quote-syntax (x))))
         (and same-form other-form same-binding (if other-binding #f #t) (rg/intr identifier? made)
              (rg/intr eq? (rg/intr syntax->datum made) 'z) (if list-is-identifier #f #t))",
    );
    assert_eq!(seen, Seen::Boolean(true));
    // Input that no clause matches raises a syntax error.
    let (seen, _) = agree("(define (one stx) (syntax-case stx () ((_ x) 1))) (one (quote-syntax (f 1 2)))");
    assert_eq!(seen, Seen::Raised("syntax"));
}

#[test]
fn coroutine_resume_error_close_and_reset_agree_with_the_vm() {
    // `co/resume-error`: caught inside coroutine, uncaught failing coroutine + running winders, and unstarted coroutine.
    let (seen, _) = agree(
        "(define (dw before thunk after)
           (let ((outside (rg/intr winders))
                 (w (rg/intr make-winder before after)))
             (before)
             (rg/intr set-winders! (rg/intr cons w outside))
             (let ((res (thunk)))
               (rg/intr set-winders! outside)
               (after)
               res)))
         (define co1 (rg/intr make-coroutine
                       (lambda ()
                         (rg/guard e (rg/req co/yield 10) (rg/intr + e 100)))))
         (define a (rg/req co/resume co1))
         (define b (rg/req co/resume-error co1 7))
         (define st1 (rg/intr coroutine-state co1))

         (define log 0)
         (define co2 (rg/intr make-coroutine
                       (lambda ()
                         (dw (lambda () (set! log (rg/intr + log 1)))
                             (lambda () (rg/req co/yield 20))
                             (lambda () (set! log (rg/intr + log 10)))))))
         (define c (rg/req co/resume co2))
         (define d (rg/guard e (rg/req co/resume-error co2 9) e))
         (define st2 (rg/intr coroutine-state co2))

         (define co3 (rg/intr make-coroutine (lambda () (set! log (rg/intr + log 1000)))))
         (define e3 (rg/guard e (rg/req co/resume-error co3 5) e))
         (define st3 (rg/intr coroutine-state co3))

         (rg/intr + a (rg/intr + b (rg/intr + (rg/intr * st1 1000)
           (rg/intr + c (rg/intr + d (rg/intr + (rg/intr * st2 10000)
             (rg/intr + e3 (rg/intr + (rg/intr * st3 100000) log))))))))",
    );
    // a=10, b=107, st1=2 (dead), c=20, d=9, st2=3 (error), e3=5, st3=3 (error), log=11
    assert_eq!(seen, Seen::Fixnum(10 + 107 + 2000 + 20 + 9 + 30000 + 5 + 300000 + 11));

    // `co/close` and `co/reset`: nested winders innermost-first, `co/yield` refused during close,
    // `after` raising uncaught still resets on `co/reset`, and invalid thunk leaves coroutine untouched.
    let (seen, _) = agree(
        "(define (dw before thunk after)
           (let ((outside (rg/intr winders))
                 (w (rg/intr make-winder before after)))
             (before)
             (rg/intr set-winders! (rg/intr cons w outside))
             (let ((res (thunk)))
               (rg/intr set-winders! outside)
               (after)
               res)))
         (define trace 0)
         (define (push-digit d) (set! trace (rg/intr + (rg/intr * trace 10) d)))
         (define co
           (rg/intr make-coroutine
             (lambda ()
               (dw (lambda () (push-digit 1))
                   (lambda ()
                     (dw (lambda () (push-digit 2))
                         (lambda () (rg/req co/yield 99))
                         (lambda ()
                           (if (rg/intr = (rg/intr coroutine-state co) 4) (push-digit 3) 0)
                           (rg/guard e (rg/req co/yield 0)
                             (if (rg/intr eq? (rg/intr error-object-kind e) 'not-pending) (push-digit 4) 0)))))
                   (lambda () (push-digit 5))))))
         (define y (rg/req co/resume co))
         (define closed (rg/req co/close co))
         (define st_dead (rg/intr coroutine-state co))
         (define e_resume (rg/guard e (rg/req co/resume co) (if (rg/intr eq? (rg/intr error-object-kind e) 'not-pending) 1 0)))

         ;; Reset a dead coroutine and run it, then test failing `after` during `co/reset`.
         (define same (if (rg/intr eq? (rg/req co/reset co (lambda (x) (rg/intr + x 1))) co) 1 0))
         (define r_val (rg/req co/resume co 41))
         (define bad_reset (rg/guard e (rg/req co/reset co 5) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 1 0)))

         (define co_fail
           (rg/intr make-coroutine
             (lambda ()
               (dw (lambda () 0)
                   (lambda () (rg/req co/yield 1))
                   (lambda () (rg/req raise 77))))))
         (rg/req co/resume co_fail)
         (define caught_reset (rg/guard e (rg/req co/reset co_fail (lambda () 88)) e))
         (define after_reset (rg/req co/resume co_fail))

         ;; Loop 100 resets to exercise segment reuse without leaks.
         (define loop_sum
           (let ((c (rg/intr make-coroutine (lambda () 0))))
             (rg/loop go ((i 0) (acc 0))
               (if (rg/intr = i 100)
                 (rg/break go acc)
                 (begin
                   (rg/req co/reset c (lambda () i))
                   (rg/continue go (rg/intr + i 1) (rg/intr + acc (rg/req co/resume c))))))))

         (rg/intr + trace
           (rg/intr + (rg/intr * y 1000000)
             (rg/intr + (rg/intr * st_dead 100)
               (rg/intr + e_resume
                 (rg/intr + same
                   (rg/intr + r_val
                     (rg/intr + bad_reset
                       (rg/intr + caught_reset
                         (rg/intr + after_reset loop_sum)))))))))",
    );
    // trace = 12345, y = 99, st_dead = 2, e_resume = 1, same = 1, r_val = 42, bad_reset = 1,
    // caught_reset = 77, after_reset = 88, loop_sum = 4950
    assert_eq!(seen, Seen::Fixnum(12345 + 99_000_000 + 200 + 1 + 1 + 42 + 1 + 77 + 88 + 4950));
}

// ---------------------------------------------------------------------------
// Phase 4d: Host calls, remaining constants, host yields, and scheme/base prelude
// ---------------------------------------------------------------------------

mod phase4d_hosts {
    use ragwort_common_core::{ExpectedArity, Fault};
    use ragwort_common_core::host::{HostCall, HostCx, HostDef, HostFlags, HostLibrary, Reply, host_call};
    use ragwort_common_types::num::NumError;

    #[host_call(crate = ragwort_common_core::host, name = "p4d/shout", flags = DISCARD | REORDER)]
    fn shout(text: String) -> String {
        text.to_uppercase()
    }

    #[host_call(crate = ragwort_common_core::host, name = "p4d/add2")]
    fn add2(a: i64, b: i64) -> i64 {
        a + b
    }

    #[host_call(crate = ragwort_common_core::host, name = "p4d/call-with")]
    fn call_with<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value, arg: C::Value) -> Result<Reply<C::Value>, Fault> {
        let args = cx.list(&[arg])?;
        Ok(Reply::Call(procedure, args))
    }

    #[host_call(crate = ragwort_common_core::host, name = "p4d/raise-it")]
    fn raise_it<'gc, C: HostCx<'gc>>(_cx: &mut C, value: C::Value) -> Reply<C::Value> {
        Reply::Raise(value)
    }

    #[host_call(crate = ragwort_common_core::host, name = "p4d/checked-div")]
    fn checked_div(a: i64, b: i64) -> Result<i64, Fault> {
        if b == 0 {
            return Err(Fault::Num(NumError::DivideByZero));
        }
        Ok(a / b)
    }

    #[host_call(crate = ragwort_common_core::host, name = "p4d/wait-host")]
    fn wait_host<'gc, C: HostCx<'gc>>(cx: &mut C, value: C::Value) -> Result<Reply<C::Value>, Fault> {
        Ok(Reply::HostYield(cx.list(&[value])?))
    }

    pub struct SumAll;

    impl HostCall for SumAll {
        const DEF: HostDef = HostDef { name: "p4d/sum-all", arity: ExpectedArity::AtLeast(0), flags: HostFlags::empty() };

        fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault> {
            let mut total = 0i64;
            for index in 0..cx.len() {
                let val = cx.arg(index).ok_or(Fault::Arity)?;
                let n = cx.as_integer(val).ok_or(Fault::WrongType)?;
                total = total.checked_add(n).ok_or(Fault::OutOfRange)?;
            }
            Ok(Reply::Value(cx.integer(total)?))
        }
    }

    #[host_call(crate = ragwort_common_core::host, name = "p4d/sum9")]
    #[allow(clippy::too_many_arguments)]
    fn sum9(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64, i: i64) -> i64 {
        a + b + c + d + e + f + g + h + i
    }

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_common_core::host)]
    pub enum Lib {
        #[host(Shout)]
        Shout,
        #[host(Add2)]
        Add2,
        #[host(CallWith)]
        CallWith,
        #[host(RaiseIt)]
        RaiseIt,
        #[host(CheckedDiv)]
        CheckedDiv,
        #[host(WaitHost)]
        WaitHost,
        #[host(SumAll)]
        SumAll,
        #[host(Sum9)]
        Sum9,
    }
}

/// Runs `source` with `phase4d_hosts::Lib` on both the VM and Wasm (single-form and linked) and checks agreement.
fn agree_hosted(source: &str) -> Seen {
    use ragwort_bytecode_vm::host::HostLib;
    use ragwort_common_core::host::HostLibrary;
    use ragwort_wasm_host::WasmHostLib;

    static DEFS: &[&[ragwort_common_core::host::HostDef]] = &[phase4d_hosts::Lib::DEFS];
    static WASM_LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<phase4d_hosts::Lib>()];
    const WASM_HOSTS: HostDispatch = HostDispatch { libs: &WASM_LIBS };
    static VM_LIBS: [HostLib; 1] = [HostLib::of::<phase4d_hosts::Lib>()];
    let callable = Callable::new(DEFS);

    let vm_seen = Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let src = Source { name: "main", callable, printer: None, files: &files, implicit: &[] };
        let loaded = load(mc, symbols, &src, &mut NoModules).expect("the VM compiles it");
        let mut last = Seen::Other;
        for thunk in loaded.thunks {
            let mut machine = Machine::start(mc, MIN_SEGMENT, thunk, &[]).expect("a machine");
            machine.set_hosts(&VM_LIBS);
            machine.set_fuel(FUEL);
            last = loop {
                match machine.run(mc).expect("a run") {
                    Outcome::Paused => {}
                    Outcome::Yielded(_) => panic!("the program yielded"),
                    Outcome::Done(value) => break seen_bits(value.to_bits()),
                    Outcome::Raised(raised) => {
                        let fault = raised.downcast::<Condition>(mc).expect("a condition").failure(mc).expect("a failure").fault;
                        break Seen::Raised(ragwort_common_core::Fault::KINDS[fault.kind()]);
                    }
                }
            };
        }
        last
    });

    // Single-form Wasm compile (uses selective typed `ragwort.host/<name>` imports + `ragwort.host_call`).
    let (programs, slots) = Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let src = Source { name: "main", callable, printer: None, files: &files, implicit: &[] };
        let backend = Wasm::<Wasmtime>::new();
        let loaded = load_with(mc, symbols, &src, &mut NoModules, &backend).expect("wasm compiles it");
        let programs = programs_of(mc, &loaded.thunks);
        (programs, loaded.module.items(mc).len() as u32)
    });
    let engine = &test_engine().0;
    let mut runtime = test_runtime(32 << 20, WASM_HOSTS);
    let module = runtime.make_module(slots).expect("a module");
    let mut wasm_seen = Seen::Other;
    for compiled in &programs {
        let loaded = runtime.load(engine, compiled, &module).expect("the program loads");
        wasm_seen = run_wasm(&mut runtime, &loaded);
    }
    assert_eq!(wasm_seen, vm_seen, "single: {source}");

    // Linked Wasm compile (one module for all forms, typed host imports declared across the module).
    let (linked, linked_slots) = Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let src = Source { name: "main", callable, printer: None, files: &files, implicit: &[] };
        let backend = Wasm::<Wasmtime>::linking();
        let loaded = load_with(mc, symbols, &src, &mut NoModules, &backend).expect("wasm links it");
        (backend.finish_module().expect("linked module"), loaded.module.items(mc).len() as u32)
    });
    let mut linked_rt = test_runtime(32 << 20, WASM_HOSTS);
    let linked_mod = linked_rt.make_module(linked_slots).expect("a module");
    let loaded = linked_rt.load_linked(engine, &linked, &linked_mod).expect("the linked module loads");
    let mut linked_seen = Seen::Other;
    for program in &loaded {
        linked_seen = run_wasm(&mut linked_rt, program);
    }
    assert_eq!(linked_seen, vm_seen, "linked: {source}");
    wasm_seen
}

#[test]
fn compiled_host_calls_agree_with_the_vm() {
    // Fixed-arity typed imports (tail & non-tail), variadic `host_call`, >8-arg `host_call`, and spread `rg/intr/apply`.
    let seen = agree_hosted(
        "(define s (rg/intr p4d/shout \"hello\"))
         (define a (rg/intr p4d/add2 10 32))
         (define v (rg/intr p4d/sum-all 1 2 3 4 5))
         (define n9 (rg/intr p4d/sum9 1 2 3 4 5 6 7 8 9))
         (define sp1 (rg/intr/apply p4d/add2 '(20 22)))
         (define sp2 (rg/intr/apply p4d/sum-all 10 20 '(30 40)))
         (rg/intr + (if (rg/intr string=? s \"HELLO\") 1 0)
           (rg/intr + a (rg/intr + v (rg/intr + n9 (rg/intr + sp1 sp2)))))",
    );
    assert_eq!(seen, Seen::Fixnum(1 + 42 + 15 + 45 + 42 + 100));

    // Tail host call (`Reply::Value` and `Reply::Call`).
    assert_eq!(agree_hosted("(define (f x) (rg/intr p4d/add2 x 5)) (f 37)"), Seen::Fixnum(42));
    assert_eq!(
        agree_hosted(
            "(define (double x) (rg/intr * x 2))
             (define a (rg/intr p4d/call-with double 21))
             (define (tail-call x) (rg/intr p4d/call-with double x))
             (rg/intr + a (tail-call 10))",
        ),
        Seen::Fixnum(62),
    );

    // `Reply::Raise` and catchable host faults (`divide-by-zero`, `wrong-type`, `improper-list`, `no-coroutine`) caught by guards.
    let seen = agree_hosted(
        "(define r1 (rg/guard e (rg/intr p4d/raise-it 100) e))
         (define r2 (rg/guard e (rg/intr p4d/checked-div 10 0) (if (rg/intr eq? (rg/intr error-object-kind e) 'divide-by-zero) 20 0)))
         (define r3 (rg/guard e (rg/intr p4d/add2 #t 1) (if (rg/intr eq? (rg/intr error-object-kind e) 'wrong-type) 3 0)))
         (define r4 (rg/guard e (rg/intr/apply p4d/sum-all #t) (if (rg/intr eq? (rg/intr error-object-kind e) 'improper-list) 4 0)))
         (define r5 (rg/guard e (rg/intr p4d/wait-host 1) (if (rg/intr eq? (rg/intr error-object-kind e) 'no-coroutine) 5 0)))
         (rg/intr + r1 (rg/intr + r2 (rg/intr + r3 (rg/intr + r4 r5))))",
    );
    assert_eq!(seen, Seen::Fixnum(132));

    // Uncaught host fault propagates with the same fault kind on both back ends.
    assert_eq!(agree_hosted("(rg/intr p4d/checked-div 10 0)"), Seen::Raised("divide-by-zero"));
    assert_eq!(agree_hosted("(rg/intr p4d/add2 #f 1)"), Seen::Raised("wrong-type"));
}

#[test]
fn remaining_constant_kinds_agree_with_the_vm() {
    // Bytevector literal, immutability check, exact bignum, exact rational, exact & inexact complex numbers.
    let (seen, _) = agree(
        "(define bv '#u8(10 20 255))
         (define imm (rg/guard e (rg/intr bytevector-int-set! bv 0 1 #f 1) (if (rg/intr eq? (rg/intr error-object-kind e) 'immutable) 1 0)))
         (define big 1000000000000000000000000000000)
         (define big_ok (if (rg/intr = (rg/intr - (rg/intr + big 42) big) 42) 10 0))
         (define neg_big -1000000000000000000000000000000)
         (define neg_ok (if (rg/intr = (rg/intr + big neg_big) 0) 20 0))
         (define rat 3/7)
         (define rat_ok (if (rg/intr = (rg/intr * rat 14) 6) 30 0))
         (define c1 3+4i)
         (define c2 1-2i)
         (define c_ok (if (rg/intr = (rg/intr + c1 c2) 4+2i) 40 0))
         (define c3 1.5+2.5i)
         (define c3_ok (if (rg/intr = (rg/intr imag-part c3) 2.5) 50 0))
         (rg/intr + (rg/intr bytevector-int-ref bv 2 #f 1)
           (rg/intr + imm (rg/intr + big_ok (rg/intr + neg_ok (rg/intr + rat_ok (rg/intr + c_ok c3_ok))))))",
    );
    assert_eq!(seen, Seen::Fixnum(255 + 1 + 10 + 20 + 30 + 40 + 50));

    // Frozen table constant (produced by cp0 folding an immutable table / shape) and uninterned symbol constant.
    let (seen, _) = agree(
        "(define t (rg/intr table 'a 10 'b 32))
         (rg/intr + (rg/intr table-ref t 'a 0) (rg/intr table-ref t 'b 0))",
    );
    assert_eq!(seen, Seen::Fixnum(42));
}

#[test]
fn host_yields_and_backend_coroutines_work_end_to_end() {
    use ragwort_common_core::host::{HostCx, HostLibrary};
    use ragwort_wasm_host::WasmHostLib;

    static DEFS: &[&[ragwort_common_core::host::HostDef]] = &[phase4d_hosts::Lib::DEFS];
    static WASM_LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<phase4d_hosts::Lib>()];
    const WASM_HOSTS: HostDispatch = HostDispatch { libs: &WASM_LIBS };
    let callable = Callable::new(DEFS);

    // Program returns a vector of 4 coroutines exercising:
    //   0: `co/yield` to host + multi-value resume from host
    //   1: `Reply::HostYield` (`CORO_WAITING`) + resume with answer
    //   2: nested coroutine calling `Reply::HostYield` inside `outer`
    //   3: coroutine with `dynamic-wind` that yields (for `raise_in` and `close`)
    let source = "
        (define trace 0)
        (define (dw before thunk after)
          (let ((outside (rg/intr winders))
                (w (rg/intr make-winder before after)))
            (before)
            (rg/intr set-winders! (rg/intr cons w outside))
            (let ((res (thunk)))
              (rg/intr set-winders! outside)
              (after)
              res)))
        (define c0
          (rg/intr make-coroutine
            (lambda ()
              (let ((got (rg/req collect (lambda () (rg/req co/yield 11 22)))))
                (rg/intr + (rg/intr car got) (rg/intr car (rg/intr cdr got)))))))
        (define c1
          (rg/intr make-coroutine
            (lambda ()
              (let ((ans (rg/intr p4d/wait-host 99)))
                (rg/intr + ans 1)))))
        (define inner
          (rg/intr make-coroutine
            (lambda ()
              (let ((ans (rg/intr p4d/wait-host 77)))
                (rg/intr * ans 2)))))
        (define c2
          (rg/intr make-coroutine
            (lambda ()
              (rg/intr + 100 (rg/req co/resume inner)))))
        (define c3
          (rg/intr make-coroutine
            (lambda ()
              (dw (lambda () (set! trace (rg/intr + trace 1)))
                  (lambda () (rg/guard e (rg/intr p4d/wait-host 55) (rg/intr + e 1000)))
                  (lambda () (set! trace (rg/intr + trace 10)))))))
        (define c4
          (rg/intr make-coroutine
            (lambda ()
              (dw (lambda () (set! trace (rg/intr + trace 100)))
                  (lambda () (rg/intr p4d/wait-host 66))
                  (lambda () (set! trace (rg/intr + trace 1000)))))))
        (define (get-trace) trace)
        (define (status-of co) (rg/intr coroutine-state co))
        (rg/intr vector c0 c1 c2 c3 c4 get-trace status-of inner)
    ";
    let (programs, slots) = Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let src = Source { name: "main", callable, printer: None, files: &files, implicit: &[] };
        let backend = Wasm::<Wasmtime>::new();
        let loaded = load_with(mc, symbols, &src, &mut NoModules, &backend).expect("wasm compiles it");
        (programs_of(mc, &loaded.thunks), loaded.module.items(mc).len() as u32)
    });

    let engine = &test_engine().0;
    let mut runtime = test_runtime(32 << 20, WASM_HOSTS);
    let module = runtime.make_module(slots).expect("a module");
    let mut loaded = Vec::new();
    for compiled in &programs {
        loaded.push(runtime.load(engine, compiled, &module).expect("loads"));
    }
    let mut vec_handle = None;
    for (idx, program) in loaded.iter().enumerate() {
        let is_last = idx + 1 == loaded.len();
        runtime
            .step(|session| {
                Wasm::<Wasmtime>::set_fuel(session, FUEL);
                let mut ran = session.start(program).expect("starts");
                while matches!(ran, Ran::Paused) {
                    ran = Wasm::<Wasmtime>::run(session).expect("continues");
                }
                let Ran::Done(val) = ran else { panic!("expected Done") };
                if is_last {
                    vec_handle = Some(Wasm::<Wasmtime>::handle(session, val).expect("handle"));
                }
            })
            .expect("step");
    }
    let vec_handle = vec_handle.expect("vector handle");

    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            let vec_val = Wasm::<Wasmtime>::value(session, &vec_handle).expect("vec");
            let items = session
                .with_cx(|cx| {
                    let v = cx.as_vector(vec_val).ok_or(ragwort_common_core::Fault::WrongType)?;
                    cx.vector_items(v)
                })
                .expect("items");
            let (c0, c1, c2, c3, c4) = (items[0], items[1], items[2], items[3], items[4]);
            let inner = items[7];

            // 1. `co/yield` to host (`host == false`), then multi-value resume from host.
            let Ran::Yielded { values, host } = Wasm::<Wasmtime>::resume(session, c0, &[]).expect("resume c0") else {
                panic!("expected c0 yield");
            };
            assert!(!host);
            let yielded = session.with_cx(|cx| cx.list_items(values)).expect("list").expect("proper list");
            assert_eq!(yielded.iter().map(|v| seen_bits(v.bits())).collect::<Vec<_>>(), vec![Seen::Fixnum(11), Seen::Fixnum(22)]);
            let (a, b) = session.with_cx(|cx| (cx.integer(20).unwrap(), cx.integer(22).unwrap()));
            let Ran::Done(done) = Wasm::<Wasmtime>::resume(session, c0, &[a, b]).expect("resume c0 again") else {
                panic!("expected c0 done");
            };
            assert_eq!(seen_bits(done.bits()), Seen::Fixnum(42));

            // 2. `Reply::HostYield` (`host == true`), status is `CORO_WAITING` (6), then resume with answer.
            let Ran::Yielded { values, host } = Wasm::<Wasmtime>::resume(session, c1, &[]).expect("resume c1") else {
                panic!("expected c1 host yield");
            };
            assert!(host);
            let yielded = session.with_cx(|cx| cx.list_items(values)).expect("list").expect("proper list");
            assert_eq!(yielded.iter().map(|v| seen_bits(v.bits())).collect::<Vec<_>>(), vec![Seen::Fixnum(99)]);
            let mut st = [0];
            session.instance().call(Export::CoroutineCurrent, &[], &mut st).expect("current");
            assert_eq!(st[0], Value::FALSE.to_bits());
            let ans = session.with_cx(|cx| cx.integer(41).unwrap());
            let Ran::Done(done) = Wasm::<Wasmtime>::resume(session, c1, &[ans]).expect("resume c1 with answer") else {
                panic!("expected c1 done");
            };
            assert_eq!(seen_bits(done.bits()), Seen::Fixnum(42));

            // 3. Nested coroutine host yield (`c2` -> `inner` -> `wait-host`).
            let Ran::Yielded { values, host } = Wasm::<Wasmtime>::resume(session, c2, &[]).expect("resume c2") else {
                panic!("expected c2 nested host yield");
            };
            assert!(host);
            let yielded = session.with_cx(|cx| cx.list_items(values)).expect("list").expect("proper list");
            assert_eq!(yielded.iter().map(|v| seen_bits(v.bits())).collect::<Vec<_>>(), vec![Seen::Fixnum(77)]);
            let ans = session.with_cx(|cx| cx.integer(21).unwrap());
            let Ran::Done(done) = Wasm::<Wasmtime>::resume(session, c2, &[ans]).expect("resume c2 with answer") else {
                panic!("expected c2 done");
            };
            assert_eq!(seen_bits(done.bits()), Seen::Fixnum(142));
            let _ = inner;

            // 4. `Backend::raise_in` on a `CORO_WAITING` coroutine catches inside its `rg/guard` and runs its `after` winder.
            let Ran::Yielded { host, .. } = Wasm::<Wasmtime>::resume(session, c3, &[]).expect("resume c3") else {
                panic!("expected c3 host yield");
            };
            assert!(host);
            let err_val = session.with_cx(|cx| cx.integer(7).unwrap());
            let Ran::Done(done) = Wasm::<Wasmtime>::raise_in(session, c3, err_val).expect("raise_in c3") else {
                panic!("expected c3 caught raise");
            };
            assert_eq!(seen_bits(done.bits()), Seen::Fixnum(1007));

            // 5. `Backend::close` on a `CORO_WAITING` coroutine runs its `after` winder and marks it dead.
            let Ran::Yielded { host, .. } = Wasm::<Wasmtime>::resume(session, c4, &[]).expect("resume c4") else {
                panic!("expected c4 host yield");
            };
            assert!(host);
            let Ran::Done(done) = Wasm::<Wasmtime>::close(session, c4).expect("close c4") else {
                panic!("expected c4 closed");
            };
            assert_eq!(done.bits(), Value::VOID.to_bits());
            // Resuming a closed coroutine raises `not-pending`.
            let Ran::Raised(raised) = Wasm::<Wasmtime>::resume(session, c4, &[]).expect("resume dead c4") else {
                panic!("expected not-pending raise");
            };
            let mut kind = [0];
            session.instance().call(Export::ErrorKind, &[raised.bits()], &mut kind).expect("error kind");
            assert_eq!(ragwort_common_core::Fault::KINDS[kind[0] as usize], "not-pending");

            // Verify `get-trace` recorded c3 before (1) + after (10) + c4 before (100) + after (1000) = 1111.
            let get_trace = items[5];
            let trace_co = Wasm::<Wasmtime>::make_coroutine(session, get_trace).expect("trace coro");
            let Ran::Done(traced) = Wasm::<Wasmtime>::resume(session, trace_co, &[]).expect("run get-trace") else {
                panic!("expected trace result");
            };
            assert_eq!(seen_bits(traced.bits()), Seen::Fixnum(1111));
        })
        .expect("step");
}

#[test]
fn scheme_base_prelude_compiles_and_runs_on_wasm_as_on_the_vm() {
    use std::collections::HashMap;
    use ragwort_common_types::gc::Gc;
    use ragwort_common_core::objects::Module;

    // Every runtime prelude library except `scheme/debug` (debug requests) and `scheme/syntax` / `scheme/datatype` (macro-only).
    const PRELUDE: &[&str] = &[
        "scheme/core",
        "scheme/list",
        "scheme/number",
        "scheme/fixnum",
        "scheme/string",
        "scheme/vector",
        "scheme/bytevector",
        "scheme/table",
        "scheme/error",
        "scheme/cont",
        "scheme/dynamic-wind",
        "scheme/coro",
        "scheme/weak",
    ];

    struct MapResolver<'gc>(HashMap<&'static str, Gc<'gc, Module>>);
    impl<'gc> ragwort_common_front::module::Resolver<'gc> for MapResolver<'gc> {
        fn resolve(&mut self, _: &Mutation<'gc>, name: &str, _: Value<'gc>) -> Option<Gc<'gc, Module>> {
            self.0.get(name).copied()
        }
    }

    let program_src = r#"
        (require "scheme/core" "scheme/list" "scheme/number" "scheme/fixnum"
                 "scheme/string" "scheme/vector" "scheme/bytevector" "scheme/table"
                 "scheme/error" "scheme/cont" "scheme/dynamic-wind" "scheme/coro" "scheme/weak")

        ;; Higher-order list ops, foldl, map, filter
        (define xs (map (lambda (x) (* x x)) '(1 2 3 4 5)))
        (define sum-sq (foldl + 0 xs))

        ;; Dynamic-wind + call/cc + guard
        (define dw-log 0)
        (define caught
          (guard (e ((error-object? e) 100))
            (dynamic-wind
              (lambda () (set! dw-log (+ dw-log 1)))
              (lambda () (error "boom" 1 2))
              (lambda () (set! dw-log (+ dw-log 10))))))

        ;; Coroutines with co/status, co/resume, co/yield, co/close
        (define co (make-coroutine (lambda (x) (co/yield (+ x 1)) (+ x 2))))
        (define st0 (if (eq? (co/status co) 'pending) 1 0))
        (define y1 (co/resume co 10))
        (define st1 (if (eq? (co/status co) 'pending) 1 0))
        (define y2 (co/resume co))
        (define st2 (if (eq? (co/status co) 'dead) 1 0))

        ;; Structs & enums with match
        (struct point (x y))
        (enum Opt None (Some v))
        (define p (point 12 30))
        (define o (Opt:Some (+ (point-x p) (point-y p))))
        (define matched (match o [(Opt:None) 0] [(Opt:Some n) n]))

        ;; Optional parameters & case-lambda
        (define (opt-fn a [s 2] [off 0]) (+ (* a s) off))
        (define kv (+ (opt-fn 5) (opt-fn 5 3 1)))
        (define cl (case-lambda [(x) x] [(x y) (+ x y)]))
        (define clv (+ (cl 3) (cl 4 5)))

        ;; Exact rationals, bytevectors, tables, strings
        (define num-ok (if (= (+ 1/3 1/6) 1/2) 1 0))
        (define bv (make-bytevector 4 7))
        (define bv-sum (+ (bytevector-u8-ref bv 0) (bytevector-length bv)))
        (define t (table 'k 8))
        (define tv (table-ref t 'k 0))
        (define sv (string-length (string-append "rag" "wort")))

        (+ sum-sq dw-log caught st0 y1 st1 y2 st2 matched kv clv num-ok bv-sum tv sv)
    "#;

    let mut vm_result = Seen::Other;
    Arena::new(1 << 27, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let mut vm_mods = MapResolver(HashMap::new());

        for &name in PRELUDE {
            let text = ragwort_scheme::MODULES
                .iter()
                .find(|&&(n, _)| n == name)
                .map(|&(_, s)| s)
                .unwrap_or_else(|| panic!("missing prelude library {name}"));

            let session = SyntaxSession::new(mc, text).expect("syntax");
            let files = [&session];
            let src = Source { name, callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
            let vm_loaded = load(mc, symbols, &src, &mut vm_mods).unwrap_or_else(|e| panic!("VM failed on {name}: {e:?}"));
            for thunk in vm_loaded.thunks {
                run_vm(mc, thunk);
            }
            vm_mods.0.insert(name, vm_loaded.module);
        }

        let session = SyntaxSession::new(mc, program_src).expect("syntax");
        let files = [&session];
        let src = Source { name: "main", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let vm_main = load(mc, symbols, &src, &mut vm_mods).expect("VM compiles main");
        for thunk in vm_main.thunks {
            vm_result = run_vm(mc, thunk);
        }
    });

    // Compile & run the full 13-library prelude (including procedural `let/tbl` in `scheme/table`) and `main`
    // directly inside `ragwort_wasm_gc.wasm` via `gc_load_module` (zero VM involvement).
    let mut runtime = test_runtime(64 << 20, HostDispatch::NONE);
    let wasm_result = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 200_000_000);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Every call below may collect, so the table goes to a root slot at once. Nothing moves inside the step, so its
            // bits stay right while the handle holds it.
            let libraries = result[0];
            let _held = rooted(session, libraries);

            for &name in PRELUDE {
                let text = ragwort_scheme::MODULES
                    .iter()
                    .find(|&&(n, _)| n == name)
                    .map(|&(_, s)| s)
                    .unwrap_or_else(|| panic!("missing prelude library {name}"));
                // The key is made before the load: from the load's result to the table write nothing else allocates.
                let key = kept_string(session, name);
                let (ok, pair) = load_module_in(session, name, text, libraries)
                    .unwrap_or_else(|status| panic!("Wasm gc_load_module failed on {name} with status {status}"));
                assert!(ok, "Wasm prelude {name} raised during init");
                session.instance().call(Export::VectorRef, &[pair, 0], &mut result).expect("gc_vector_ref");
                let module = result[0];
                session.instance().call(Export::TableSet, &[libraries, key, module], &mut result).expect("gc_table_set");
            }

            let (ok, pair) = load_module_in(session, "main", program_src, libraries).expect("Wasm compiles main");
            assert!(ok, "Wasm main raised");
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            seen_bits(result[0])
        })
        .expect("a step");

    // sum-sq=55, dw-log=11, caught=100, st0=1, y1=11, st1=1, y2=12, st2=1,
    // matched=42, kv=10+16=26, clv=3+9=12, num-ok=1, bv-sum=11, tv=8, sv=7
    let expected = Seen::Fixnum(55 + 11 + 100 + 1 + 11 + 1 + 12 + 1 + 42 + 26 + 12 + 1 + 11 + 8 + 7);
    assert_eq!(vm_result, expected);
    assert_eq!(wasm_result, vm_result);
}

/// Proves that `Interface::by_slot` keeps `Export::inline` intact so `cp0` inlines cross-module calls to
/// Wasm-compiled prelude libraries (such as `+`, `-`, `*`, `<`, `car`, `cdr`, `cons`, `null?`, `map`), leaving
/// zero `module-ref` references to those libraries when all calls are direct, while still supporting first-class
/// use of those same imports via `module-ref`.
#[test]
fn wasm_inlines_cross_module_prelude_calls() {
    use std::collections::HashMap;

    use ragwort_wasm_compiler::codegen::Constant;

    struct MapResolver<'gc>(HashMap<&'static str, ragwort_common_types::gc::Gc<'gc, ragwort_common_core::objects::Module>>);
    impl<'gc> ragwort_common_front::module::Resolver<'gc> for MapResolver<'gc> {
        fn resolve(
            &mut self,
            _mc: &Mutation<'gc>,
            name: &str,
            _from: Value<'gc>,
        ) -> Option<ragwort_common_types::gc::Gc<'gc, ragwort_common_core::objects::Module>> {
            self.0.get(name).copied()
        }
    }

    const LIBS: &[&str] = &["scheme/core", "scheme/number", "scheme/list"];

    // All calls to scheme/number and scheme/list here are direct and should inline completely.
    let direct_src = r#"
        (require "scheme/core")
        (require "scheme/number")
        (require "scheme/list")

        (define (build n acc)
          (if (= n 0) acc (build (- n 1) (cons (* n n) acc))))

        (define (sum-list xs acc)
          (if (null? xs) acc (sum-list (cdr xs) (+ acc (car xs)))))

        (sum-list (build 10 '()) 0)
    "#;

    // Passing `+` as a first-class value to `foldl` still works via `module-ref`.
    let first_class_src = r#"
        (require "scheme/core")
        (require "scheme/number")
        (require "scheme/list")

        (define (apply-op op xs) (foldl op 0 xs))
        (apply-op + (list 1 2 3 4 5 6 7 8 9 10))
    "#;

    let engine = &test_engine().0;
    let mut runtime = test_runtime(64 << 20, HostDispatch::NONE);

    Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let mut wasm_mods = MapResolver(HashMap::new());

        for &name in LIBS {
            let text = ragwort_scheme::MODULES.iter().find(|&&(n, _)| n == name).map(|&(_, s)| s).expect("prelude library");
            let session = SyntaxSession::new(mc, text).expect("syntax");
            let files = [&session];
            let src = Source { name, callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
            let backend = Wasm::<Wasmtime>::linking();
            let wasm_loaded = load_with(mc, symbols, &src, &mut wasm_mods, &backend).expect("Wasm compiles library");
            let linked = backend.finish_module().expect("linked library");
            let wasm_mod = runtime.make_module(wasm_loaded.module.items(mc).len() as u32).expect("wasm module");
            runtime.register_library(name, &wasm_mod);
            let loaded = runtime.load_linked(engine, &linked, &wasm_mod).expect("library loads");
            for prog in &loaded {
                let res = run_wasm(&mut runtime, prog);
                assert!(!matches!(res, Seen::Raised(_)), "library {name} raised: {res:?}");
            }
            wasm_mods.0.insert(name, wasm_loaded.module);
        }

        // Direct calls: zero `Constant::Module("scheme/number" | "scheme/list")` should remain!
        let session = SyntaxSession::new(mc, direct_src).expect("syntax");
        let files = [&session];
        let src = Source { name: "direct", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let backend = Wasm::<Wasmtime>::linking();
        let loaded_mod = load_with(mc, symbols, &src, &mut wasm_mods, &backend).expect("Wasm compiles direct");
        let linked = backend.finish_module().expect("linked direct");
        for (i, form) in linked.forms.iter().enumerate() {
            for constant in &form.constants {
                if let Constant::Module(name) = constant {
                    assert!(
                        name != "scheme/number" && name != "scheme/list",
                        "direct form {i} unexpectedly kept a module-ref to {name:?}: {:?}",
                        form.constants
                    );
                }
            }
        }
        let wasm_mod = runtime.make_module(loaded_mod.module.items(mc).len() as u32).expect("direct module");
        let loaded = runtime.load_linked(engine, &linked, &wasm_mod).expect("direct loads");
        let mut out = Seen::Other;
        for prog in &loaded {
            out = run_wasm(&mut runtime, prog);
        }
        assert_eq!(out, Seen::Fixnum(385));

        // First-class import value (`+` passed to a higher-order function) still works via `module-ref`.
        let session = SyntaxSession::new(mc, first_class_src).expect("syntax");
        let files = [&session];
        let src = Source { name: "first-class", callable: Callable::NONE, printer: None, files: &files, implicit: &[] };
        let backend = Wasm::<Wasmtime>::linking();
        let loaded_mod = load_with(mc, symbols, &src, &mut wasm_mods, &backend).expect("Wasm compiles first-class");
        let linked = backend.finish_module().expect("linked first-class");
        let wasm_mod = runtime.make_module(loaded_mod.module.items(mc).len() as u32).expect("first-class module");
        let loaded = runtime.load_linked(engine, &linked, &wasm_mod).expect("first-class loads");
        let mut out = Seen::Other;
        for prog in &loaded {
            out = run_wasm(&mut runtime, prog);
        }
        assert_eq!(out, Seen::Fixnum(55));
    });
}

/// Holds `bits` in a root slot until the handle drops.
fn rooted(session: &mut WasmSession<'_, '_, Wasmtime>, bits: u64) -> ragwort_wasm_host::WasmHandle {
    session.with_cx(|cx| ragwort_common_core::host::HostCx::root(cx, cx.value_from_bits(bits))).expect("a root slot")
}

/// Makes a string of `text` that the scope keeps until the step ends.
fn kept_string(session: &mut WasmSession<'_, '_, Wasmtime>, text: &str) -> u64 {
    session
        .with_cx(|cx| {
            let string = ragwort_common_core::host::HostCx::string(cx, text)?;
            Ok::<u64, ragwort_common_core::Fault>(ragwort_common_core::host::HostCx::str_value(cx, string).bits())
        })
        .expect("the string is made")
}

fn load_module_in(
    session: &mut WasmSession<'_, '_, Wasmtime>,
    name: &str,
    source: &str,
    libraries: u64,
) -> Result<(bool, u64), i32> {
    // The scope keeps the strings until the step ends, so a collection inside it keeps them.
    let name_val = kept_string(session, name);
    let src_val = kept_string(session, source);
    let instance = session.instance();
    let mut result = [0];
    instance.call(Export::LastErrorAddr, &[], &mut result).expect("gc_last_error_addr");
    let error_word = result[0] as u32;
    instance.call(Export::LoadModule, &[name_val, src_val, libraries, Value::FALSE.to_bits()], &mut result).expect("gc_load_module");
    if result[0] == ragwort_wasm_layout::ERROR_SENTINEL {
        let mut status = [0; 4];
        instance.read(error_word, &mut status).expect("last_error");
        return Err(i32::from_le_bytes(status));
    }
    let pair = result[0];
    instance.call(Export::Car, &[pair], &mut result).expect("gc_car");
    let ok = result[0] == Value::TRUE.to_bits();
    instance.call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
    Ok((ok, result[0]))
}

#[test]
fn in_runtime_compilation_runs_procedural_macros_on_wasm() {
    let mut runtime = test_runtime(64 << 20, HostDispatch::NONE);

    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 50_000_000);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Every call below may collect, so the table goes to a root slot at once.
            let libraries = result[0];
            let _held = rooted(session, libraries);

            // Load prelude libraries (including `scheme/table` which defines procedural `let/tbl` with `define-for-syntax`!)
            for &name in &["scheme/core", "scheme/number", "scheme/list", "scheme/table"] {
                let source = ragwort_scheme::MODULES
                    .iter()
                    .find(|&&(n, _)| n == name)
                    .map(|&(_, s)| s)
                    .expect("prelude library");
                // The key is made before the load: from the load's result to the table write nothing else allocates.
                let key = kept_string(session, name);
                let (ok, pair) = load_module_in(session, name, source, libraries)
                    .unwrap_or_else(|status| panic!("gc_load_module failed on {name} with status {status}"));
                assert!(ok, "prelude {name} raised during init");
                session.instance().call(Export::VectorRef, &[pair, 0], &mut result).expect("gc_vector_ref");
                let module = result[0];
                session.instance().call(Export::TableSet, &[libraries, key, module], &mut result).expect("gc_table_set");
            }

            // Now compile & run a user module that uses BOTH:
            // 1. Cross-module procedural macro `let/tbl` from `scheme/table`
            // 2. Its own `define-for-syntax` helper + `define-syntax` (`syntax-case` + `quasisyntax` + `datum->syntax`)
            let user_src = r#"
                (require "scheme/core")
                (require "scheme/number")
                (require "scheme/list")
                (require "scheme/table")

                (define-for-syntax (double-datum stx)
                  (let ((n (rg/intr syntax->datum stx)))
                    (rg/intr datum->syntax stx (* n 2))))

                (define-syntax add-doubled
                  (lambda (stx)
                    (syntax-case stx ()
                      ((_ a b)
                       #`(+ #,(double-datum #'a) #,(double-datum #'b))))))

                (define opts {'width 6 'height 7})
                (let/tbl [(w 'width 1) (h 'height 1) (extra 'missing 10)] opts
                  (+ (* w h) extra (add-doubled 4 5)))
            "#;

            let (ok, pair) = load_module_in(session, "user", user_src, libraries).expect("user module compiles and runs");
            assert!(ok, "user module raised");
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            // 6*7 + 10 + (4*2 + 5*2) = 42 + 10 + 18 = 70
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(70));

            // Macro infinite loop cleanly stops with `ERR_OUT_OF_WORK`.
            Wasm::<Wasmtime>::set_fuel(session, 50_000);
            let spin_src = r#"
                (define-syntax spin
                  (lambda (stx)
                    (let loop () (loop))))
                (spin)
            "#;
            let failed = load_module_in(session, "spin", spin_src, libraries);
            assert_eq!(failed, Err(ragwort_wasm_layout::ERR_OUT_OF_WORK));
        })
        .expect("a step");
}

#[test]
fn wasmtime_fuel_and_epoch_limits_stop_compilation() {
    let engine = Wasmtime::with_limits(true, true).expect("engine with limits");
    let bytes = crate::runtime_asset();
    let module = engine.load(&bytes).expect("runtime compiles");

    // 1. Compilation succeeds with fuel and measurably consumes wasmtime fuel, then traps with `OutOfFuel` on a tight budget.
    let mut runtime = WasmRuntime::with_module(&engine, &module, 1 << 24, HostDispatch::NONE).expect("runtime starts");
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 50_000_000);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Every call below may collect, so the table goes to a root slot at once.
            let libraries = result[0];
            let _held = rooted(session, libraries);

            let before = session.instance().fuel().expect("fuel before");
            let (ok, pair) = load_module_in(session, "ok", "(rg/intr + 10 32)", libraries).expect("compiles with fuel");
            assert!(ok);
            assert!(session.instance().fuel().expect("fuel after") < before, "compilation consumed wasmtime fuel");
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(42));

            let name = kept_string(session, "limited");
            let source = kept_string(session, "(+ 1 2)");
            session.instance().set_fuel(1_000).expect("set fuel");
            let err = session.instance().call(Export::LoadModule, &[name, source, libraries, Value::FALSE.to_bits()], &mut result).unwrap_err();
            assert_eq!(err.kind, ragwort_wasm_host::TrapKind::OutOfFuel, "unexpected trap: {err}");
            assert_eq!(session.instance().fuel().expect("read fuel"), 0);
        })
        .expect("a step");

    // 2. A fresh instance from the same compiled module runs after `clear_epoch_deadline`, and traps with `Interrupted`
    //    once its epoch deadline is reached.
    let mut runtime = WasmRuntime::with_module(&engine, &module, 1 << 24, HostDispatch::NONE).expect("fresh runtime");
    runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, 50_000_000);
            let mut result = [0];
            session.instance().call(Export::MakeTable, &[], &mut result).expect("gc_make_table");
            // Every call below may collect, so the table goes to a root slot at once.
            let libraries = result[0];
            let _held = rooted(session, libraries);

            session.instance().set_epoch_deadline(1);
            session.instance().clear_epoch_deadline();
            engine.increment_epoch();
            let (ok, pair) = load_module_in(session, "ok2", "(rg/intr * 6 7)", libraries).expect("compiles with cleared epoch");
            assert!(ok);
            session.instance().call(Export::VectorRef, &[pair, 1], &mut result).expect("gc_vector_ref");
            assert_eq!(seen_bits(result[0]), Seen::Fixnum(42));

            let name = kept_string(session, "interrupted");
            let source = kept_string(session, "(+ 3 4)");
            session.instance().set_epoch_deadline(1);
            engine.increment_epoch();
            let err = session.instance().call(Export::LoadModule, &[name, source, libraries, Value::FALSE.to_bits()], &mut result).unwrap_err();
            assert_eq!(err.kind, ragwort_wasm_host::TrapKind::Interrupted, "unexpected trap: {err}");
        })
        .expect("a step");
}

