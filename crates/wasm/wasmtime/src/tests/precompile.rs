//! The runtime compiled ahead of time.
#![allow(unsafe_code)]

use ragwort_wasm_engine::{Access, Engine, EngineError, Export};

use super::support::{asset, context, instance};
use super::{EngineOptions, MEMO_BYTES, Memo, Module, Wasmtime, read_code};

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
    let bytes = Wasmtime::with_options(OPTIONS).and_then(|engine| engine.precompile_runtime(&asset())).expect("the runtime compiles");
    // How the compiler ran does not change the code.
    for parallel_compilation in [true, false] {
        let (engine, module) = load(&bytes, EngineOptions { parallel_compilation, ..OPTIONS }).expect("the bytes load");
        let mut instance = instance(&engine, &module, &[]);
        let mut result = [0];
        for (export, args) in [(Export::Init, &[16 << 20, 64][..]), (Export::BeginStep, &[]), (Export::Cons, &[2, 4])] {
            instance.call(export, args, &mut result).expect("the export returns");
        }
        let pair = result[0];
        instance.call(Export::Cdr, &[pair], &mut result).expect("gc_cdr");
        assert_eq!(result[0], 4);
    }
    // Code with fuel checks is other code.
    let refused = load(&bytes, EngineOptions { hard_fuel: true, ..OPTIONS });
    assert!(matches!(refused, Err(EngineError::Module(_))));
}

/// Returns the support module, as every load of source links it first.
fn support_module(engine: &Wasmtime, runtime: &Module) -> Vec<u8> {
    let mut instance = instance(engine, runtime, &[]);
    let (mut start, mut len) = ([0], [0]);
    instance.call(Export::Init, &[16 << 20, 64], &mut [0]).expect("gc_init");
    instance.call(Export::SupportModule, &[], &mut start).expect("gc_support_module");
    instance.call(Export::SupportModuleLen, &[], &mut len).expect("gc_support_module_len");
    let mut bytes = vec![0; len[0] as usize];
    instance.read(start[0] as u32, &mut bytes).expect("the support module");
    bytes
}

/// Loads `code` in a new runtime of `engine`.
fn load_code(engine: &Wasmtime, runtime: &Module, code: &[u8]) {
    let mut instance = instance(engine, runtime, &[]);
    Wasmtime::load_code(&mut context(&mut instance), code).expect("the code loads");
}

#[test]
fn precompiled_code_is_used_for_the_same_module_only() {
    // An empty module, and one with an empty custom section.
    const EMPTY: &[u8] = b"\0asm\x01\0\0\0";
    const OTHER: &[u8] = b"\0asm\x01\0\0\0\0\x02\x01x";
    let first = Wasmtime::with_options(OPTIONS).expect("an engine");
    let runtime = first.load(&asset()).expect("the runtime compiles");
    let support = support_module(&first, &runtime);
    load_code(&first, &runtime, &support);
    let bytes = first.precompiled_code().expect("the code");
    let compiled = first.compiled_modules();
    assert!(compiled > 0);

    let second = Wasmtime::with_options(OPTIONS).expect("an engine");
    let runtime = second.load(&asset()).expect("the runtime compiles");
    // SAFETY: the unchanged output of `precompiled_code`.
    unsafe { second.load_precompiled_code(&bytes) }.expect("the code loads");
    assert_eq!(second.compiled_modules(), compiled);
    load_code(&second, &runtime, &support);
    assert_eq!(second.compiled_modules(), compiled, "nothing was compiled again");
    assert_eq!(second.precompiled_code().expect("the code"), bytes);
    load_code(&second, &runtime, OTHER);
    assert!(second.compiled_modules() > compiled, "another module is compiled");

    // Untrusted loads that fill the memo drop what they compiled, not what was loaded ahead of time.
    second.memo.lock().expect("the memo").bytes = MEMO_BYTES;
    Memo::module(&second.memo, second.engine(), EMPTY).expect("an empty module");
    assert_eq!(second.compiled_modules(), compiled + 1);

    // Every cut is noticed before any code is read.
    assert_eq!(read_code(&bytes).map(|modules| modules.len()), Some(compiled));
    for cut in [0, 7, 12, bytes.len() / 2, bytes.len() - 1] {
        assert!(read_code(&bytes[..cut]).is_none(), "{cut}");
    }
}
