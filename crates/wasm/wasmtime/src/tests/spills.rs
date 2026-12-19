//! Collections inside a step while compiled code runs. Compiled code holds values in Wasm locals, which no collection sees,
//! so it keeps the live ones below `sp` around each call that may collect (`docs/wasm-abi/compiled-programs-and-loading.md`, section 4.18). Each program holds a
//! value across such calls, with a weak reference to it, and checks that the value was not freed.

use ragwort_common_core::host::HostLibrary;
use ragwort_common_core::objects::ModuleFields;
use ragwort_common_front::{Backend, Callable, Ran};
use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_modules_core::{Source, load_with};
use ragwort_wasm_compiler::codegen::Compiled;
use ragwort_wasm_host::{HostDispatch, Wasm, WasmHostLib, WasmRuntime};

use super::*;

/// The arena of each run: far less than the programs allocate.
const HEAP: u32 = 8 << 20;

/// Enough fuel for every program, so that only the step's slices pause them.
const FUEL: u64 = 1 << 34;

mod hosts {
    use ragwort_common_core::Fault;
    use ragwort_common_core::host::{HostCx, HostLibrary, Reply, host_call};

    /// Makes `rounds` lists of 2048 pairs that it does not keep, each in a scope of its own, so a collection inside the call
    /// can free them.
    #[host_call(crate = ragwort_common_core::host, name = "p41/churn")]
    fn churn<'gc, C: HostCx<'gc>>(cx: &mut C, rounds: C::Value) -> Result<Reply<C::Value>, Fault> {
        let rounds = cx.as_integer(rounds).ok_or(Fault::WrongType)?;
        let mut length = 2048;
        for _ in 0..rounds {
            cx.scope(&mut length, &[], churn_round)?;
        }
        Ok(Reply::Value(cx.void()))
    }

    fn churn_round<'gc, C: HostCx<'gc>>(cx: &mut C, length: &mut usize, _: &[C::Value]) -> Result<C::Value, Fault> {
        let mut items = Vec::with_capacity(*length);
        for index in 0..*length {
            items.push(cx.integer(index as i64)?);
        }
        cx.list(&items)?;
        Ok(cx.void())
    }

    #[derive(HostLibrary)]
    #[host_library(crate = ragwort_common_core::host)]
    pub enum Lib {
        #[host(Churn)]
        Churn,
    }
}

/// Finds no module.
struct NoModules;

impl<'gc> ragwort_common_front::module::Resolver<'gc> for NoModules {
    fn resolve(&mut self, _: &Mutation<'gc>, _: &str, _: Value<'gc>) -> Option<ragwort_common_types::gc::Gc<'gc, ragwort_common_core::objects::Module>> {
        None
    }
}

/// Runs every form of `source` on wasmtime in an arena of [`HEAP`] bytes, with the hosts of [`hosts::Lib`], and returns the
/// last form's result as a fixnum, or `i64::MIN` for another value. `seed` is a variable that the program assigns, so the
/// compiler folds no pair of it into a constant, which no collection would free.
fn run(source: &str) -> i64 {
    static DEFS: &[&[ragwort_common_core::host::HostDef]] = &[hosts::Lib::DEFS];
    static LIBS: [WasmHostLib; 1] = [WasmHostLib::of::<hosts::Lib>()];
    let (programs, slots) = Arena::new(1 << 26, 0).mutate(|mc| {
        let symbols = Symbols::with_seed(mc, 1).expect("room for symbols");
        let session = SyntaxSession::new(mc, source).expect("room for the source");
        let files = [&session];
        let source = Source { name: "main", callable: Callable::new(DEFS), printer: None, files: &files, implicit: &[] };
        let loaded = load_with(mc, symbols, &source, &mut NoModules, &Wasm::<Wasmtime>::new()).expect("the wasm back end compiles it");
        let mut programs = Vec::new();
        for thunk in loaded.thunks {
            programs.push(Compiled::from_value(mc, thunk).expect("a program value").expect("a program value"));
        }
        (programs, loaded.module.items(mc).len() as u32)
    });
    let engine = &test_engine().0;
    let mut runtime = test_runtime(HEAP, HostDispatch { libs: &LIBS });
    let module = runtime.make_module(slots).expect("a module");
    let mut last = 0;
    for compiled in &programs {
        let program = runtime.load(engine, compiled, &module).expect("the program loads");
        last = run_program(&mut runtime, &program);
    }
    last
}

/// Runs `program` to its end and returns its fixnum result.
fn run_program(runtime: &mut WasmRuntime<Wasmtime>, program: &ragwort_wasm_host::WasmProgram<Wasmtime>) -> i64 {
    let mut outcome = runtime
        .step(|session| {
            Wasm::<Wasmtime>::set_fuel(session, FUEL);
            ended(session.start(program).expect("the run starts"))
        })
        .expect("a step");
    while outcome.is_none() {
        outcome = runtime.step(|session| ended(Wasm::<Wasmtime>::run(session).expect("the run goes on"))).expect("a step");
    }
    outcome.unwrap_or(i64::MIN)
}

/// Returns the fixnum that a run returned, `i64::MIN` for another value, or `None` if it paused.
fn ended(ran: Ran<'_, Wasm<Wasmtime>>) -> Option<i64> {
    match ran {
        Ran::Done(value) => {
            let bits = value.bits();
            if bits & 1 != 0 {
                return Some(i64::MIN);
            }
            Some(bits as i64 >> 1)
        }
        Ran::Raised(_) => panic!("the program raised"),
        Ran::Paused => None,
        Ran::Yielded { .. } => panic!("the program yielded"),
    }
}

/// The result of a program that checks its kept value `keep`, through its weak reference `w`, and the garbage that the weak
/// reference `g` names: 1 if `keep` is alive and the garbage was freed, 2 if `keep` was freed, 3 if nothing collected.
const VERDICT: &str = "(if (rg/intr eq? (rg/intr weak/upgrade w) keep)
                           (if (rg/intr eq? (rg/intr weak/upgrade g) #nil) 1 3)
                           2)";

#[test]
fn a_host_call_that_allocates_past_the_arena_collects_inside_the_step() {
    // About 64 MiB of pairs in an arena of 8 MiB: the call collects many times, and the value live across it stays.
    // `g` comes first; `a_call_record_keeps_no_stale_value_in_its_marks_slot` makes it last.
    let source = format!(
        "(define seed 0)
         (set! seed 1)
         (define (probe)
           (let* ((g (rg/intr make-weak (rg/intr cons seed 4)))
                  (keep (rg/intr cons seed 2))
                  (w (rg/intr make-weak keep)))
             (rg/intr p41/churn 1000)
             {VERDICT}))
         (probe)"
    );
    assert_eq!(run(&source), 1);
}

#[test]
fn a_call_record_keeps_no_stale_value_in_its_marks_slot() {
    // `g` is made last, by the runtime call just before the host call, so its pair may be left at `sp` where the call stop's
    // record writes its header. The record writes its marks slot, so no stale pair stays there.
    let source = format!(
        "(define seed 0)
         (set! seed 1)
         (define (probe)
           (let* ((keep (rg/intr cons seed 2))
                  (w (rg/intr make-weak keep))
                  (g (rg/intr make-weak (rg/intr cons seed 4))))
             (rg/intr p41/churn 1000)
             {VERDICT}))
         (probe)"
    );
    assert_eq!(run(&source), 1);
}

#[test]
fn values_live_across_allocating_intrinsics_survive_collections_inside_the_step() {
    // One region with no charge between the calls, so nothing pauses: every collection here runs inside the step, in a
    // call of `gc_intrinsic`, and only the values kept below `sp` keep `keep`, `w` and `g`.
    let mut lets = String::new();
    for index in 0..8 {
        lets.push_str(&format!("(s{index} (rg/intr string-length (rg/intr make-string 2000000 #\\a)))\n"));
    }
    let source = format!(
        "(define seed 0)
         (set! seed 1)
         (define (probe)
           (let* ((keep (rg/intr cons seed 2))
                  (w (rg/intr make-weak keep))
                  (g (rg/intr make-weak (rg/intr cons seed 4)))
                  {lets})
             (if (rg/intr = (rg/intr + s0 s7) 4000000) {VERDICT} 4)))
         (probe)"
    );
    assert_eq!(run(&source), 1);
}

#[test]
fn large_vectors_made_in_one_region_are_freed_inside_the_step() {
    // A hundred vectors of 160 KB, about 16 MB, in one region of an arena of 8 MiB: the vectors that nothing holds are
    // freed by collections inside the step, and `keep` stays.
    let mut lets = String::new();
    for index in 0..100 {
        lets.push_str(&format!("(v{index} (rg/intr vector-length (rg/intr make-vector 20000 0)))\n"));
    }
    let source = format!(
        "(define seed 0)
         (set! seed 1)
         (define (probe)
           (let* ((keep (rg/intr cons seed 2))
                  (w (rg/intr make-weak keep))
                  (g (rg/intr make-weak (rg/intr cons seed 4)))
                  {lets})
             (if (rg/intr = (rg/intr + v0 v99) 40000) {VERDICT} 4)))
         (probe)"
    );
    assert_eq!(run(&source), 1);
}

#[test]
fn a_long_allocating_loop_keeps_the_values_it_carries() {
    // Each round makes two strings of 1 MB and conses a fixnum onto `acc`: the list and `keep` live across every call.
    let source = "(define seed 0)
                  (set! seed 1)
                  (define (probe n)
                    (let* ((keep (rg/intr cons seed 2))
                           (w (rg/intr make-weak keep)))
                      (rg/loop l ((i 0) (acc '()))
                        (if (rg/intr = i n)
                            (rg/break l
                              (if (rg/intr eq? (rg/intr weak/upgrade w) keep)
                                  (rg/loop s ((xs acc) (total 0))
                                    (if (rg/intr null? xs)
                                        (rg/break s total)
                                        (rg/continue s (rg/intr cdr xs) (rg/intr + total (rg/intr car xs)))))
                                  -1))
                            (let* ((a (rg/intr string-length (rg/intr make-string 1000000 #\\a)))
                                   (b (rg/intr string-length (rg/intr make-string 1000000 #\\b))))
                              (rg/continue l (rg/intr + i 1) (rg/intr cons (rg/intr - (rg/intr + a i) b) acc)))))))
                  (probe 60)";
    // The sum of 0 .. 59.
    assert_eq!(run(source), 1770);
}
