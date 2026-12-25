//! Copies of a running instance: see [`Engine::copy`].

use ragwort_wasm_engine::{Access, Engine, EngineError, Export, Trap};

use super::support::{asset, context, instance};
use super::{COPIED_CHUNK, EngineOptions, Wasmtime, WasmtimeInstance, memory_of, record_trap};

/// Returns a module with nothing but a custom section named `name`.
fn named(name: u8) -> [u8; 12] {
    [0, b'a', b's', b'm', 1, 0, 0, 0, 0, 2, 1, name]
}

/// Adds `pages` to the memory of `instance`, and returns the address of the first new byte.
fn grow(instance: &mut WasmtimeInstance, pages: u64) -> u32 {
    let memory = memory_of(&instance.store).expect("the memory");
    let end = memory.data_size(&instance.store) as u32;
    memory.grow(&mut instance.store, pages).expect("room for the pages");
    end
}

fn byte(instance: &WasmtimeInstance, address: u32) -> u8 {
    let mut byte = [0];
    instance.read(address, &mut byte).expect("an address in the memory");
    byte[0]
}

#[test]
fn a_copy_has_the_same_memory_and_then_goes_its_own_way() {
    let engine = Wasmtime::new().expect("an engine");
    let runtime = engine.load(&asset()).expect("the runtime compiles");
    let mut first = instance(&engine, &runtime, &[]);
    // A chunk of the runtime's static data, which a new instance starts with, is all 0 here.
    let data = 1 << 20;
    assert_ne!(byte(&first, data), 0);
    first.write(data, &[0; COPIED_CHUNK]).expect("an address in the memory");
    let end = grow(&mut first, 3);
    // One byte in a page that is zero otherwise, and the last byte of the memory.
    let last = end + (3 << 16) - 1;
    first.write(end + 5000, &[7]).expect("an address in the memory");
    first.write(last, &[9]).expect("an address in the memory");
    let mut second = Wasmtime::copy(&first, &[], &[]).expect("a copy");
    assert!(first.memory().expect("the memory") == second.memory().expect("the memory"));
    assert_eq!([byte(&second, data), byte(&second, end + 5000), byte(&second, last)], [0, 7, 9]);
    second.write(last, &[1]).expect("an address in the memory");
    assert_eq!(byte(&first, last), 9);
    // Its exports run on its own memory.
    let mut results = [0];
    second.call(Export::LayoutStamp, &[], &mut results).expect("the call");
    assert_ne!(results[0], 0);
}

#[test]
fn a_copy_leaves_out_the_unused_parts_of_the_memory() {
    let engine = Wasmtime::new().expect("an engine");
    let runtime = engine.load(&asset()).expect("the runtime compiles");
    let mut first = instance(&engine, &runtime, &[]);
    let end = grow(&mut first, 2);
    // The parts are not read, so what the test writes to them does not arrive. The bytes on both sides of them do.
    let unused = [end + 100..end + 9_000, end + 20_000..end + 20_001];
    for (index, address) in [99, 100, 8_999, 9_000, 19_999, 20_000, 20_001].into_iter().enumerate() {
        first.write(end + address, &[index as u8 + 1]).expect("an address in the memory");
    }
    let copy = Wasmtime::copy(&first, &[], &unused).expect("a copy");
    let found = [99, 100, 8_999, 9_000, 19_999, 20_000, 20_001].map(|address| byte(&copy, end + address));
    assert_eq!(found, [1, 0, 0, 4, 5, 0, 7]);
    // Parts out of order, and one past the end of the memory.
    let [low, high] = unused;
    let past = end + (2 << 16);
    for wrong in [[high, low.clone()], [low, past..past + 1]] {
        assert!(matches!(Wasmtime::copy(&first, &[], &wrong), Err(EngineError::Module(_))), "{wrong:?}");
    }
}

#[test]
fn a_copy_keeps_only_the_modules_that_it_is_given() {
    let engine = Wasmtime::new().expect("an engine");
    let runtime = engine.load(&asset()).expect("the runtime compiles");
    let mut first = instance(&engine, &runtime, &[]);
    let mut modules = Vec::new();
    for name in *b"ab" {
        modules.push(Wasmtime::load_code(&mut context(&mut first), &named(name)).expect("the code loads"));
    }
    let copy = Wasmtime::copy(&first, &[&modules[1]], &[]).expect("a copy");
    assert_eq!(copy.store.data().claims.held.len(), 1);
    drop(first);
    let mut memo = engine.memo.lock().expect("the memo");
    memo.drop_unused(0);
    assert!(memo.modules.contains_key(&named(b'b')[..]) && memo.modules.len() == 1);
}

#[test]
fn a_copy_has_the_fuel_that_was_left() {
    let engine = Wasmtime::with_options(EngineOptions { hard_fuel: true, ..EngineOptions::DEFAULT }).expect("an engine");
    let runtime = engine.load(&asset()).expect("the runtime compiles");
    let mut first = instance(&engine, &runtime, &[]);
    first.set_fuel(12_345).expect("fuel metering is on");
    assert_eq!(Wasmtime::copy(&first, &[], &[]).expect("a copy").fuel(), Ok(12_345));
}

#[test]
fn an_instance_that_trapped_is_not_copied() {
    let engine = Wasmtime::new().expect("an engine");
    let runtime = engine.load(&asset()).expect("the runtime compiles");
    let mut first = instance(&engine, &runtime, &[]);
    record_trap(&mut first.store, Trap::other("a trap"));
    assert!(matches!(Wasmtime::copy(&first, &[], &[]), Err(EngineError::Trap(_))));
}
