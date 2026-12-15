//! Programs from source on the wasm back end. Each source goes through the module loader (`load_with`) with the wasm back
//! end and with the bytecode compiler, runs on wasmtime and on the VM, and the two must give the same result.

use ragwort_bytecode_vm::{MIN_SEGMENT, Machine, Outcome};
use ragwort_common_core::objects::{Condition, ConditionFields, ModuleFields};
use ragwort_common_front::{Backend, Callable, CompileError, Ran};
use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_modules_core::{Error, Source, load, load_with};
use ragwort_wasm_compiler::codegen::Compiled;
use ragwort_wasm_host::{Export, HostDispatch, Wasm, WasmRuntime, WasmSession};

use super::*;

const RUNTIME: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");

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
    let engine = Wasmtime::new().expect("an engine");
    let bytes = std::fs::read(RUNTIME).expect("the runtime asset");
    let mut runtime = WasmRuntime::new(&engine, &bytes, 32 << 20, HostDispatch::NONE).expect("the runtime starts");
    let module = runtime.make_module(slots).expect("a module");
    let mut loaded = Vec::new();
    for compiled in &programs {
        loaded.push(runtime.load(&engine, compiled, &module).expect("the program loads"));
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
    let engine = Wasmtime::new().expect("an engine");
    let bytes = std::fs::read(RUNTIME).expect("the runtime asset");
    let mut runtime = WasmRuntime::new(&engine, &bytes, 32 << 20, HostDispatch::NONE).expect("the runtime starts");
    let module = runtime.make_module(slots).expect("a module");
    let loaded = runtime.load_linked(&engine, &linked, &module).expect("the module loads");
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
fn what_the_code_generator_cannot_compile_yet_is_refused_by_name() {
    let (seen, _) = agree("(define (f x) (rg/intr + x 1)) (f 2)");
    assert_eq!(seen, Seen::Fixnum(3));
    let (seen, _) = agree("(rg/guard e (rg/req raise 42) e)");
    assert_eq!(seen, Seen::Fixnum(42));
    let refused = compile_wasm("(rg/req debug-info 1 2)").map(drop);
    assert_eq!(refused, Err(Error::Compile(CompileError::NotYet("a request"))));
}

#[test]
fn a_run_out_of_fuel_fails_and_the_runtime_runs_the_next_program() {
    let (programs, slots) = compile_wasm("(rg/loop forever () 0) (rg/intr + 40 2)").expect("it compiles");
    let engine = Wasmtime::new().expect("an engine");
    let bytes = std::fs::read(RUNTIME).expect("the runtime asset");
    let mut runtime = WasmRuntime::new(&engine, &bytes, 32 << 20, HostDispatch::NONE).expect("the runtime starts");
    let module = runtime.make_module(slots).expect("a module");
    let forever = runtime.load(&engine, &programs[0], &module).expect("the loop loads");
    let answer = runtime.load(&engine, &programs[1], &module).expect("the sum loads");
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

        let engine = Wasmtime::new().expect("an engine");
        let bytes = std::fs::read(RUNTIME).expect("the runtime asset");
        let mut runtime = WasmRuntime::new(&engine, &bytes, 32 << 20, HostDispatch::NONE).expect("the runtime starts");
        let image = ragwort_wasm_compiler::codegen::library_image(mc, Value::object(mc, lib.module)).expect("an image");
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
                let loaded = runtime.load(&engine, &program, &module).expect("the program loads");
                seen = run_wasm(&mut runtime, &loaded);
            }
            if wanted != Seen::Raised("unbound") {
                assert_eq!(seen, expected, "{text}");
            }
            assert_eq!(seen, wanted, "{text}");
        }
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
        let engine = Wasmtime::new().expect("an engine");
        let bytes = std::fs::read(RUNTIME).expect("the runtime asset");
        let mut runtime = WasmRuntime::new(&engine, &bytes, 32 << 20, HostDispatch::NONE).expect("the runtime starts");
        let library_module = runtime.make_module(lib.module.items(mc).len() as u32).expect("a module");
        runtime.register_library("lib", &library_module);
        let mut library_programs = Vec::new();
        for program in programs_of(mc, &lib.thunks) {
            let loaded = runtime.load(&engine, &program, &library_module).expect("the library loads");
            run_wasm(&mut runtime, &loaded);
            library_programs.push(loaded);
        }
        let module = runtime.make_module(compiled.module.items(mc).len() as u32).expect("a module");
        let mut reads = Vec::new();
        for program in programs_of(mc, &compiled.thunks) {
            reads.push(runtime.load(&engine, &program, &module).expect("the program loads"));
        }
        let read = reads.last().expect("a read");
        assert_eq!(run_wasm(&mut runtime, read), Seen::Fixnum(2));
        // The library's `set!` runs again; the program sees its store.
        run_wasm(&mut runtime, library_programs.last().expect("the store"));
        assert_eq!(run_wasm(&mut runtime, read), Seen::Fixnum(3));

        // A program that imports a library the runtime does not know is refused.
        let mut fresh = WasmRuntime::new(&engine, &bytes, 32 << 20, HostDispatch::NONE).expect("the runtime starts");
        let module = fresh.make_module(compiled.module.items(mc).len() as u32).expect("a module");
        let program = programs_of(mc, &compiled.thunks).pop().expect("a program");
        assert_eq!(fresh.load(&engine, &program, &module).err(), Some(ragwort_wasm_host::LoadError::UnknownLibrary("lib".to_string())));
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

#[test]
fn keyword_procedures_and_keyword_apply_agree_with_the_vm() {
    // Optional keywords, positional-only `plain` fast path, required keywords, `keyword-apply` (direct & spread), and faults.
    let (seen, _) = agree(
        "(define f (lambda (x #:a (a 10) #:b (b 20)) (rg/intr + x (rg/intr + a b))))
         (define req (lambda (x #:k k) (rg/intr + x k)))
         (define kw-apply (lambda (p kws vals . rest) (rg/req/apply keyword-apply p kws vals rest)))
         (define r1 (f 1))
         (define r2 (f 1 #:b 200 #:a 100))
         (define r3 (req 5 #:k 7))
         (define r4 (rg/req keyword-apply f '(#:a) '(50) 2 '()))
         (define r5 (kw-apply f '(#:b) '(60) 3 '()))
         (define r6 (rg/req keyword-apply (lambda (a b) (rg/intr + a b)) '() '() 4 '(5)))
         (define e_missing (rg/guard e (req 5) (if (rg/intr eq? (rg/intr error-object-kind e) 'keyword) 1 0)))
         (define e_unknown (rg/guard e (f 1 #:z 9) (if (rg/intr eq? (rg/intr error-object-kind e) 'keyword) 1 0)))
         (define e_arity (rg/guard e (f 1 2) (if (rg/intr eq? (rg/intr error-object-kind e) 'arity) 1 0)))
         (define e_nonkw (rg/guard e (rg/req keyword-apply (lambda (a) a) '(#:a) '(1) '(2)) (if (rg/intr eq? (rg/intr error-object-kind e) 'keyword) 1 0)))
         (define e_unsorted (rg/guard e (rg/req keyword-apply f '(#:b #:a) '(1 2) '(3)) (if (rg/intr eq? (rg/intr error-object-kind e) 'keyword) 1 0)))
         (rg/intr + r1 (rg/intr + r2 (rg/intr + r3 (rg/intr + r4 (rg/intr + r5 (rg/intr + r6
           (rg/intr + e_missing (rg/intr + e_unknown (rg/intr + e_arity (rg/intr + e_nonkw e_unsorted))))))))))",
    );
    // r1=31, r2=301, r3=12, r4=72, r5=73, r6=9, errors=5 => 503
    assert_eq!(seen, Seen::Fixnum(503));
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
