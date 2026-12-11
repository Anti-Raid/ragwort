use std::rc::Rc;

use crate::{Bundle, Error, Fault, Limits, ModuleBuilder, Ragwort, SCHEME, Value};

thread_local! {
    /// Scheme's prebuilt modules, built once for the tests of a thread.
    static BUNDLE: Rc<Bundle> = Rc::new(Ragwort::build_bundle(&[&SCHEME], 64 << 20).expect("Scheme's bundle builds"));
}

/// The limits of most tests.
const LIMITS: Limits = Limits { heap: 64 << 20, fuel: 10_000_000, cleanup_fuel: 100_000 };

fn ragwort(limits: Limits) -> Ragwort {
    Ragwort::new(BUNDLE.with(Rc::clone), limits).expect("a runtime starts")
}

/// A module `main` of one file.
fn main(text: &'static str) -> ModuleBuilder {
    ModuleBuilder::new("main").file("main.rg", text)
}

/// Runs `builder` and returns the value of its last form.
fn last_value(builder: ModuleBuilder, ragwort: &Ragwort) -> Result<Value, Error> {
    builder.run(ragwort).map(|(_, value)| value)
}

#[test]
fn run_returns_the_last_value() {
    let ragwort = ragwort(LIMITS);
    assert_eq!(last_value(main("(require scheme) (define x 20) (+ x 1) (* x 2)"), &ragwort).unwrap(), Value::Integer(40));
    assert_eq!(last_value(main("(require scheme) (define x 1)"), &ragwort).unwrap(), Value::Void);
}

#[test]
fn a_module_requires_another_by_name() {
    let ragwort = ragwort(LIMITS);
    let (util, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide twice) (define (twice x) (* 2 x))").run(&ragwort).unwrap();
    assert_eq!(util.name(), "util");
    let main = ModuleBuilder::new("main").file("main.rg", "(require util) (twice 21)").require(&util);
    assert_eq!(last_value(main, &ragwort).unwrap(), Value::Integer(42));
}

#[test]
fn a_module_imports_prebuilt_and_other_modules_implicitly() {
    let ragwort = ragwort(LIMITS);
    assert_eq!(last_value(ModuleBuilder::new("main").file("main.rg", "(+ 1 2)").implicit_prebuilt("scheme"), &ragwort).unwrap(), Value::Integer(3));
    let (util, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide answer) (define answer 42)").run(&ragwort).unwrap();
    assert_eq!(last_value(ModuleBuilder::new("main").file("main.rg", "answer").implicit(&util), &ragwort).unwrap(), Value::Integer(42));
    let missing = ModuleBuilder::new("main").file("main.rg", "1").implicit_prebuilt("no/such");
    assert!(matches!(missing.run(&ragwort), Err(Error::UnknownModule(name)) if name == "no/such"));
}

#[test]
fn a_module_uses_only_the_prebuilt_modules_it_is_allowed() {
    let ragwort = ragwort(LIMITS);
    let allowed = ModuleBuilder::new("main").file("main.rg", "(require scheme/number) (+ 1 2)").allow(["scheme/number"]);
    assert_eq!(last_value(allowed, &ragwort).unwrap(), Value::Integer(3));
    let refused = ModuleBuilder::new("main").file("main.rg", "(require scheme/list) 1").allow(["scheme/number"]);
    assert!(matches!(refused.run(&ragwort), Err(Error::Compile(_))));
    let refused = ModuleBuilder::new("main").file("main.rg", "1").implicit_prebuilt("scheme").allow(["scheme/number"]);
    assert!(matches!(refused.run(&ragwort), Err(Error::UnknownModule(name)) if name == "scheme"));
}

#[test]
fn a_compile_error_names_the_file_and_place() {
    let ragwort = ragwort(LIMITS);
    let failed = ModuleBuilder::new("main").file("a.rg", "(require scheme)").file("b.rg", "\n  (frobnicate 1)").run(&ragwort);
    let Err(Error::Compile(message)) = failed else { panic!("a compile error") };
    assert!(message.starts_with("b.rg:2:4: "), "{message}");
    // An unbound name of Scheme says which prebuilt module has it.
    let Err(Error::Compile(message)) = main("(car '(1))").run(&ragwort) else { panic!("a compile error") };
    assert!(message.starts_with("main.rg:1:2: ") && message.contains("`car` is in `scheme/"), "{message}");
}

#[test]
fn a_raised_value_is_reported() {
    let ragwort = ragwort(LIMITS);
    let failed = ModuleBuilder::new("main").file("main.rg", "(require scheme) (error \"boom\" 1)").run(&ragwort);
    let Err(Error::Raised { message, value }) = failed else { panic!("a raised value") };
    assert!(message.contains("boom"), "{message}");
    assert!(matches!(value, Value::Error(_)));
    // The runtime goes on.
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

#[test]
fn a_run_out_of_fuel_runs_its_exits() {
    let ragwort = ragwort(Limits { fuel: 100_000, ..LIMITS });
    let (flag, _) = ModuleBuilder::new("flag")
        .file(
            "flag.rg",
            "(require scheme) (provide flag spin) (define flag (box #f)) (define (spin) (dynamic-wind (lambda () #f) (lambda () (let loop () (loop))) (lambda () (set-box! flag #t))))",
        )
        .run(&ragwort)
        .unwrap();
    let spin = ModuleBuilder::new("main").file("main.rg", "(require flag) (spin)").require(&flag);
    assert!(matches!(spin.run(&ragwort), Err(Error::OutOfFuel)));
    let read = ModuleBuilder::new("main").file("main.rg", "(require scheme flag) (unbox flag)").require(&flag);
    assert_eq!(last_value(read, &ragwort).unwrap(), Value::Boolean(true));
}

#[test]
fn a_module_does_not_keep_its_runtime_alive() {
    let ragwort = ragwort(LIMITS);
    let (module, _) = ModuleBuilder::new("main").file("main.rg", "1").run(&ragwort).unwrap();
    assert!(module.ragwort().is_some());
    drop(ragwort);
    assert!(module.ragwort().is_none());
}

#[test]
fn a_module_of_another_runtime_is_refused() {
    let (first, second) = (ragwort(LIMITS), ragwort(LIMITS));
    let (util, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide one) (define one 1)").run(&first).unwrap();
    let main = ModuleBuilder::new("main").file("main.rg", "(require util) one").require(&util);
    assert!(matches!(main.run(&second), Err(Error::Foreign)));
}

#[test]
fn running_out_of_memory_poisons_the_runtime() {
    let ragwort = ragwort(Limits { heap: 4 << 20, ..LIMITS });
    let huge = main("(require scheme) (make-vector 10000000 0)");
    assert!(matches!(huge.run(&ragwort), Err(Error::OutOfMemory)));
    assert!(matches!(main("1").run(&ragwort), Err(Error::Poisoned)));
}

#[test]
fn a_top_level_that_yields_raises_an_error() {
    let ragwort = ragwort(LIMITS);
    let Err(Error::Raised { message, .. }) = main("(require scheme) (co/yield 1)").run(&ragwort) else { panic!("not raised") };
    assert!(message.contains("yield outside a coroutine"), "{message}");
    // A guard catches it, and the runtime goes on.
    assert_eq!(last_value(main("(require scheme) (guard (e (#t 7)) (co/yield 1))"), &ragwort).unwrap(), Value::Integer(7));
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

#[test]
fn a_coroutine_lives_across_runs() {
    let ragwort = ragwort(LIMITS);
    // Six counters, so some leave the idle list and are compacted.
    let source = "(require scheme) (provide counters)
        (define (counter) (make-coroutine (lambda () (let loop ([n 1]) (co/yield n) (loop (+ n 1))))))
        (define counters (vector (counter) (counter) (counter) (counter) (counter) (counter)))";
    let (counters, _) = ModuleBuilder::new("counters").file("counters.rg", source).run(&ragwort).unwrap();
    let total = "(require scheme counters) (let loop ([i 0] [sum 0]) (if (= i 6) sum (loop (+ i 1) (+ sum (co/resume (vector-ref counters i))))))";
    assert_eq!(last_value(main(total).require(&counters), &ragwort).unwrap(), Value::Integer(6));
    assert_eq!(last_value(main(total).require(&counters), &ragwort).unwrap(), Value::Integer(12));
    // A top level that yields fails with an error. The counters go on.
    assert!(matches!(main("(require scheme) (co/yield 1)").run(&ragwort), Err(Error::Raised { .. })));
    assert_eq!(last_value(main(total).require(&counters), &ragwort).unwrap(), Value::Integer(18));
}

#[test]
fn a_macro_that_loops_runs_out_of_its_budget() {
    let ragwort = ragwort(LIMITS);
    let source = "(require scheme) (define-syntax spin (lambda (stx) (let loop () (loop)))) (spin)";
    let Err(Error::Compile(message)) = main(source).run(&ragwort) else { panic!("not a compile error") };
    assert!(message.ends_with("macro transformer ran out of fuel"), "{message}");
    // The runtime still works.
    assert_eq!(last_value(main("(require scheme) (+ 1 2)"), &ragwort).unwrap(), Value::Integer(3));
}

#[test]
fn a_fault_names_its_message_and_code() {
    assert_eq!(Error::Fault(Fault::Malformed).to_string(), "the executor stopped: malformed bytecode (malformed)");
}

#[test]
fn a_module_given_again_by_name_replaces_the_first() {
    let ragwort = ragwort(LIMITS);
    let (first, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide which) (define which 1)").run(&ragwort).unwrap();
    let (second, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide which) (define which 2)").run(&ragwort).unwrap();
    let builder = main("(require scheme util) which").require(&first).require(&second);
    assert_eq!(last_value(builder, &ragwort).unwrap(), Value::Integer(2));
}
