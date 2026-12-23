//! What the tests of this crate share.

use std::rc::Rc;

use ragwort_wasm_engine::{Engine, Imports, TypedImport};

use super::{Module, Wasmtime, WasmtimeInstance};

/// A host whose answers show what it was given.
struct Echo {
    typed: Vec<TypedImport>,
}

impl Imports<Wasmtime> for Echo {
    fn typed(&self) -> &[TypedImport] {
        &self.typed
    }

    /// Returns the position and the number of arguments in one number, and the sum of the arguments. Each argument has its own weight, so arguments in another
    /// order give another sum.
    fn typed_call(&self, _runtime: &mut <Wasmtime as Engine>::Cx<'_>, position: usize, args: &[u64]) -> (i32, i64) {
        let mut sum = 0;
        for (weight, arg) in (1..).zip(args) {
            sum += weight * *arg as i64;
        }
        (10 * position as i32 + args.len() as i32, sum)
    }

    fn host_call(&self, _runtime: &mut <Wasmtime as Engine>::Cx<'_>, index: i32, base: i32, count: i32) -> i32 {
        100 * index + 10 * base + count
    }

    fn host_object(&self, _memory: &mut [u8], _op: i32, _handle: i64, _exchange: i32) -> i64 {
        -1
    }

    fn host_code(&self, _runtime: &mut <Wasmtime as Engine>::Cx<'_>, _op: u32, _a: u64, _b: u64, _exchange: u32) -> i32 {
        -1
    }
}

/// Reads the runtime that the tests run: the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names, such as the stress
/// build that `scripts/build-wasm-gc.sh --stress` writes.
pub fn asset() -> Vec<u8> {
    let shipped = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");
    let path = std::env::var_os("RAGWORT_TEST_RUNTIME").unwrap_or_else(|| shipped.into());
    std::fs::read(&path).unwrap_or_else(|error| panic!("the runtime asset {path:?}: {error}"))
}

/// Instantiates `runtime` with a host that has a typed import for each name and number of arguments of `typed`.
pub fn instance(engine: &Wasmtime, runtime: &Module, typed: &[(&str, u32)]) -> WasmtimeInstance {
    let mut imports = Vec::new();
    for (name, arity) in typed {
        imports.push(TypedImport { name: (*name).to_string(), arity: *arity });
    }
    engine.instantiate(runtime, Rc::new(Echo { typed: imports })).expect("the runtime is instantiated")
}

/// Returns the store of `instance`, as a call from the host sees it.
#[cfg(feature = "precompile")]
pub fn context(instance: &mut WasmtimeInstance) -> <Wasmtime as Engine>::Cx<'_> {
    super::Context(wasmtime::AsContextMut::as_context_mut(&mut instance.store))
}
