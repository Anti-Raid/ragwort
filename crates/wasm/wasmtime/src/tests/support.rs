//! What the tests of this crate share.

use std::rc::Rc;

use ragwort_wasm_engine::{Engine, HostCallbacks};

use super::{Module, Wasmtime, WasmtimeInstance};

/// A host whose answers show what it was given.
struct Echo;

/// Returns the position and the number of arguments in one number, and the sum of the arguments. Each argument has its own weight, so arguments in another
/// order give another sum.
fn echo(position: i32, args: &[u64]) -> (i32, i64) {
    let mut sum = 0;
    for (weight, arg) in (1..).zip(args) {
        sum += weight * *arg as i64;
    }
    (10 * position + args.len() as i32, sum)
}

impl HostCallbacks<Wasmtime> for Echo {
    fn host_import(&self, _runtime: &mut <Wasmtime as Engine>::Cx<'_>, number: u32, args: &[u64]) -> (i32, i64) {
        echo(number as i32, args)
    }

    fn host_call(&self, _runtime: &mut <Wasmtime as Engine>::Cx<'_>, index: i32, base: i32, count: i32) -> i32 {
        100 * index + 10 * base + count
    }

    fn host_link(&self, _runtime: &mut <Wasmtime as Engine>::Cx<'_>, _program: u64, _module: u64) -> i32 {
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
    let mut instance = engine.instantiate(runtime, Rc::new(Echo)).expect("the runtime is instantiated");
    define(&mut instance, typed);
    instance
}

/// Gives `instance` a typed import for each name and number of arguments of `typed`.
pub fn define(instance: &mut WasmtimeInstance, typed: &[(&str, u32)]) {
    for (number, (name, arity)) in (0..).zip(typed) {
        Wasmtime::define(instance, name, *arity, number).expect("a new name");
    }
}

/// Returns the store of `instance`, as a call from the host sees it.
pub fn context(instance: &mut WasmtimeInstance) -> <Wasmtime as Engine>::Cx<'_> {
    super::Context(wasmtime::AsContextMut::as_context_mut(&mut instance.store))
}
