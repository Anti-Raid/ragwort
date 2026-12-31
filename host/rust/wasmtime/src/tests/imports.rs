//! The host-call imports of compiled code: arguments as parameters and the reply as results. See
//! `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9. A module built here stands in for compiled code.

use wasm_encoder::{CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection, Module, TypeSection, ValType};
use wasmtime::Val;

use super::support::{asset, define, instance};
use super::*;

/// The typed imports of the host, one for each number of arguments that can have one.
const TYPED: [(&str, u32); 9] =
    [("take0", 0), ("take1", 1), ("take2", 2), ("take3", 3), ("take4", 4), ("take5", 5), ("take6", 6), ("take7", 7), ("take8", 8)];

/// Builds a module that imports `imports` from `ragwort.host`, each as `arity` `i64`s to `(i32, i64)`, and exports each
/// under its own name as a function that passes its parameters on: what compiled code does for a host call. It also imports
/// `ragwort.host_call` and exports it as `host_call`.
fn caller(imports: &[(&str, u32)]) -> Vec<u8> {
    let mut types = TypeSection::new();
    let mut imported = ImportSection::new();
    let mut functions = FunctionSection::new();
    let mut exports = ExportSection::new();
    let mut code = CodeSection::new();
    let count = imports.len() as u32;
    for (index, (name, arity)) in (0..).zip(imports) {
        types.ty().function(vec![ValType::I64; *arity as usize], [ValType::I32, ValType::I64]);
        imported.import(HOST_MODULE, name, EntityType::Function(index));
    }
    types.ty().function([ValType::I32, ValType::I32, ValType::I32], [ValType::I32]);
    imported.import("ragwort", "host_call", EntityType::Function(count));
    for (index, (name, arity)) in (0..).zip(imports) {
        functions.function(index);
        let mut function = Function::new([]);
        let mut body = function.instructions();
        for param in 0..*arity {
            body.local_get(param);
        }
        body.call(index).end();
        code.function(&function);
        exports.export(name, ExportKind::Func, count + 1 + index);
    }
    exports.export("host_call", ExportKind::Func, count);
    let mut module = Module::new();
    module.section(&types).section(&imported).section(&functions).section(&exports).section(&code);
    module.finish()
}

#[test]
fn compiled_code_calls_the_host_and_gets_its_answers() {
    let engine = Wasmtime::new().expect("the engine starts");
    let runtime = engine.load(&asset()).expect("the runtime compiles");
    let mut instance = instance(&engine, &runtime, &TYPED);

    let module = engine.load(&caller(&TYPED)).expect("the caller module is valid");
    let linked = instance.link(&module).expect("the caller links");
    for (position, (name, arity)) in (0..).zip(TYPED) {
        let mut args = Vec::new();
        let mut expected = 0;
        for number in 1..=i64::from(arity) {
            args.push(Val::I64(number));
            expected += number * number;
        }
        let mut results = [Val::I32(0), Val::I64(0)];
        let func = linked.get_func(&mut instance.store, name).expect(name);
        func.call(&mut instance.store, &args, &mut results).expect("the call returns");
        let results = (results[0].unwrap_i32(), results[1].unwrap_i64());
        assert_eq!(results, (10 * position + arity as i32, expected), "{name}");
    }
    let host_call = linked.get_typed_func::<(i32, i32, i32), i32>(&mut instance.store, "host_call").expect("host_call");
    assert_eq!(host_call.call(&mut instance.store, (3, 2, 1)).expect("the call returns"), 321);

    // The host has no such import, or one with another number of arguments.
    for (name, arity) in [("nope", 1), ("take2", 3)] {
        let module = engine.load(&caller(&[(name, arity)])).expect("the caller module is valid");
        assert_eq!(instance.link(&module).err(), Some(EngineError::UnknownHost(name.to_string())));
    }
}

/// A host whose functions run code that traps, and return as if nothing had happened.
struct Hides;

impl Hides {
    /// Calls the export `boom` of a module that traps.
    fn trap(runtime: &mut <Wasmtime as Engine>::Cx<'_>) {
        let mut types = TypeSection::new();
        types.ty().function([], []);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut exports = ExportSection::new();
        exports.export("boom", ExportKind::Func, 0);
        let mut boom = Function::new([]);
        boom.instructions().unreachable().end();
        let mut code = CodeSection::new();
        code.function(&boom);
        let mut module = Module::new();
        module.section(&types).section(&functions).section(&exports).section(&code);
        let module = Wasmtime::load_code(runtime, &module.finish()).expect("the module is valid");
        let base = Wasmtime::table_size(runtime).expect("the table");
        let linked = Wasmtime::link_code(runtime, &module, base, 0).expect("the module links");
        Wasmtime::call_code(runtime, &linked, "boom", &[]).expect_err("the code traps");
    }
}

impl HostCallbacks<Wasmtime> for Hides {
    fn host_import(&self, runtime: &mut <Wasmtime as Engine>::Cx<'_>, _number: u32, _args: &[u64]) -> (i32, i64) {
        Self::trap(runtime);
        (0, 7)
    }

    fn host_call(&self, runtime: &mut <Wasmtime as Engine>::Cx<'_>, _index: i32, _base: i32, _count: i32) -> i32 {
        Self::trap(runtime);
        0
    }

    fn host_link(&self, _runtime: &mut <Wasmtime as Engine>::Cx<'_>, _program: u64, _module: u64) -> i32 {
        -1
    }
}

#[test]
fn code_does_not_go_on_after_a_trap_that_a_host_function_hides() {
    let engine = Wasmtime::new().expect("the engine starts");
    let runtime = engine.load(&asset()).expect("the runtime compiles");
    let module = engine.load(&caller(&[("take1", 1)])).expect("the caller module is valid");
    for typed in [true, false] {
        let mut instance = engine.instantiate(&runtime, Rc::new(Hides)).expect("the runtime is instantiated");
        define(&mut instance, &[("take1", 1)]);
        let linked = instance.link(&module).expect("the caller links");
        let ended = if typed {
            let take = linked.get_typed_func::<i64, (i32, i64)>(&mut instance.store, "take1").expect("take1");
            take.call(&mut instance.store, 1).err()
        } else {
            let host_call = linked.get_typed_func::<(i32, i32, i32), i32>(&mut instance.store, "host_call").expect("host_call");
            host_call.call(&mut instance.store, (0, 0, 0)).err()
        };
        assert!(ended.is_some(), "typed: {typed}");
        assert!(instance.trapped().is_some(), "typed: {typed}");
    }
}
