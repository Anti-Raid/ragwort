//! The runtime compiled ahead of time.
#![allow(unsafe_code)]

use ragwort_wasm_host_old::{Access, Engine, EngineError, Export, HostDispatch, Loaded, WasmRuntime};

use super::{EngineOptions, MEMO_BYTES, Memo, Module, Wasmtime, read_code, runtime_asset};

const OPTIONS: EngineOptions = EngineOptions { inlining: false, ..EngineOptions::DEFAULT };

/// Loads `bytes` in a new engine with `options`.
fn load(bytes: &[u8], options: EngineOptions) -> Result<(Wasmtime, Module), EngineError> {
    let engine = Wasmtime::with_options(options)?;
    // SAFETY: every test passes the unchanged output of `precompile_runtime`.
    let module = unsafe { engine.load_precompiled_runtime(bytes) }?;
    Ok((engine, module))
}

#[test]
fn a_precompiled_runtime_runs_in_another_engine() {
    let bytes = Wasmtime::with_options(OPTIONS).and_then(|engine| engine.precompile_runtime(&runtime_asset())).expect("the runtime compiles");
    // How the compiler ran does not change the code.
    for parallel_compilation in [true, false] {
        let (engine, module) = load(&bytes, EngineOptions { parallel_compilation, ..OPTIONS }).expect("the bytes load");
        let mut runtime = WasmRuntime::with_module(&engine, &module, 16 << 20, HostDispatch::NONE).expect("the runtime starts");
        let mut result = [0];
        runtime
            .step(|session| {
                session.instance().call(Export::Cons, &[2, 4], &mut result).expect("gc_cons");
                let pair = result[0];
                session.instance().call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
            })
            .expect("a step");
        assert_eq!(result[0], 4);
    }
    // Code with fuel checks is other code.
    let refused = load(&bytes, EngineOptions { hard_fuel: true, ..OPTIONS });
    assert!(matches!(refused, Err(EngineError::Module(_))));
}

/// Loads `source` in a new runtime of `engine`.
fn run(engine: &Wasmtime, module: &Module, source: &str) {
    let mut runtime = WasmRuntime::with_module(engine, module, 16 << 20, HostDispatch::NONE).expect("the runtime starts");
    let libraries = runtime.make_libraries().expect("a table of libraries");
    let loaded = runtime.load_source("main", &[("main", source)], &libraries, &[], 1 << 32).expect("the load runs");
    assert!(matches!(loaded, Loaded::Ran { .. }), "{source}");
}

#[test]
fn precompiled_code_is_used_for_the_same_module_only() {
    let source = "(define (twice x) (rg/intr * 2 x)) (twice 21)";
    let first = Wasmtime::with_options(OPTIONS).expect("an engine");
    let module = first.load(&runtime_asset()).expect("the runtime compiles");
    run(&first, &module, source);
    let bytes = first.precompiled_code().expect("the code");
    let compiled = first.compiled_modules();
    assert!(compiled > 0);

    let second = Wasmtime::with_options(OPTIONS).expect("an engine");
    let module = second.load(&runtime_asset()).expect("the runtime compiles");
    // SAFETY: the unchanged output of `precompiled_code`.
    unsafe { second.load_precompiled_code(&bytes) }.expect("the code loads");
    assert_eq!(second.compiled_modules(), compiled);
    run(&second, &module, source);
    assert_eq!(second.compiled_modules(), compiled, "nothing was compiled again");
    assert_eq!(second.precompiled_code().expect("the code"), bytes);
    run(&second, &module, "(define (twice x) (rg/intr * 3 x)) (twice 21)");
    assert!(second.compiled_modules() > compiled, "another module is compiled");

    // Untrusted loads that fill the memo drop what they compiled, not what was loaded ahead of time.
    second.memo.lock().expect("the memo").bytes = MEMO_BYTES;
    Memo::module(&second.memo, second.engine(), b"\0asm\x01\0\0\0").expect("an empty module");
    assert_eq!(second.compiled_modules(), compiled + 1);

    // Every cut is noticed before any code is read.
    assert_eq!(read_code(&bytes).map(|modules| modules.len()), Some(compiled));
    for cut in [0, 7, 12, bytes.len() / 2, bytes.len() - 1] {
        assert!(read_code(&bytes[..cut]).is_none(), "{cut}");
    }
}
