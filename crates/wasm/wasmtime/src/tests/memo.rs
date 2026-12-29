//! Which compiled modules an engine keeps.

use std::sync::Mutex;

use ragwort_wasm_engine::Engine;

use super::support::{asset, context, instance};
use super::{Memo, UNUSED_BYTES, Wasmtime};

/// Returns a module with nothing but a custom section named `name`.
fn named(name: u8) -> [u8; 12] {
    [0, b'a', b's', b'm', 1, 0, 0, 0, 0, 2, 1, name]
}

/// Returns the names of the modules of [`named`] that `memo` keeps, in order.
fn names(memo: &Mutex<Memo>) -> String {
    let memo = memo.lock().expect("the memo");
    let mut names: Vec<char> = memo.modules.keys().map(|bytes| char::from(bytes[11])).collect();
    names.sort_unstable();
    names.into_iter().collect()
}

#[test]
fn unused_modules_go_by_their_last_load() {
    let engine = wasmtime::Engine::default();
    let memo = Mutex::new(Memo::default());
    let mut held = Vec::new();
    for name in *b"abcda" {
        Memo::module(&memo, &engine, &named(name), &mut held).expect("a module");
    }
    assert_eq!(held.len(), 4, "the second load of `a` adds no claim");
    // Holds `c`, whose load was the third.
    let used = held.swap_remove(2);
    held.clear();
    let mut size = 0;
    for compiled in memo.lock().expect("the memo").modules.values_mut() {
        compiled.bytes = 100;
        size += compiled.bytes;
    }
    assert_eq!(size, 400);
    memo.lock().expect("the memo").drop_unused(300);
    assert_eq!(names(&memo), "abcd", "the unused ones fit");
    memo.lock().expect("the memo").drop_unused(299);
    assert_eq!(names(&memo), "acd", "`a` was loaded again after `b`");
    memo.lock().expect("the memo").drop_unused(0);
    assert_eq!(names(&memo), "c", "one is in use");
    drop(used);
    memo.lock().expect("the memo").drop_unused(0);
    assert_eq!(names(&memo), "");
}

/// The modules of an instance stay however large they are, and go with the last instance that uses them.
#[test]
fn a_dropped_instance_gives_its_modules_back() {
    let engine = Wasmtime::new().expect("an engine");
    let runtime = engine.load(&asset()).expect("the runtime compiles");
    let mut first = instance(&engine, &runtime, &[]);
    let mut second = instance(&engine, &runtime, &[]);
    for name in *b"ab" {
        Wasmtime::load_code(&mut context(&mut first), &named(name)).expect("the code loads");
    }
    Wasmtime::load_code(&mut context(&mut second), &named(b'b')).expect("the code loads");
    for compiled in engine.memo.lock().expect("the memo").modules.values_mut() {
        assert!(compiled.bytes >= named(b'a').len());
        compiled.bytes = UNUSED_BYTES + 1;
    }
    Wasmtime::load_code(&mut context(&mut second), &named(b'c')).expect("the code loads");
    assert_eq!(names(&engine.memo), "abc");
    drop(first);
    assert_eq!(names(&engine.memo), "bc", "the second instance uses `b`");
    drop(second);
    assert_eq!(names(&engine.memo), "c", "`c` is small enough to keep");
}

#[test]
fn a_load_finds_what_another_thread_prepared() {
    let engine = Wasmtime::new().expect("an engine");
    let runtime = engine.load(&asset()).expect("the runtime compiles");
    let mut user = instance(&engine, &runtime, &[]);
    let other = engine.clone();
    std::thread::spawn(move || other.prepare_code(&named(b'a'))).join().expect("the thread").expect("the code compiles");
    let prepared = engine.memo.lock().expect("the memo").modules[&named(b'a')[..]].module.clone();
    let loaded = Wasmtime::load_code(&mut context(&mut user), &named(b'a')).expect("the code loads");
    assert!(wasmtime::Module::same(&prepared, &loaded));
    assert!(engine.prepare_code(b"no module").is_err());
    assert_eq!(names(&engine.memo), "a");
}
