//! Loads in a native build, which has no host: a load that compiles stops with `ERR_NOT_INITIALIZED` when its first form
//! would run, so these tests see what the compile part of a load does.

use ragwort_common_types::gc::Value;
use ragwort_common_types::string::{self, Strings};

use super::load_module;
use crate::abi::{gc_collect, gc_init};
use crate::{ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, ERROR_SENTINEL, OK, last_error, with_arena_mut};

/// Makes a string of `text` in the arena.
fn string_value(text: &str) -> u64 {
    with_arena_mut(0, |rt| {
        rt.arena.mutate(|mc| string::from_str(&Strings::new(mc), text).map(|made| made.value().to_bits()).unwrap_or(0))
    })
}

/// A module of `functions` procedures, each with a body long enough that its code outweighs its source.
fn wide_source(functions: usize) -> String {
    let mut source = String::new();
    for index in 0..functions {
        source.push_str(&format!(
            "(define f{index} (lambda (a b c) (if (rg/intr < a b) (rg/intr + a (rg/intr * b c) {index}) (if (rg/intr < b c) (rg/intr - c (rg/intr * a b)) (rg/intr + (rg/intr * a c) (rg/intr - b {index}))))))\n"
        ));
    }
    source
}

/// Starts a runtime whose outside limit is `outside`.
fn start(outside: usize) {
    assert_eq!(gc_init(64 << 20, 4), OK);
    with_arena_mut((), |rt| rt.arena.set_outside_limit(outside));
}

/// Loads `source` as `main` and returns the status of the load.
fn load(source: &str) -> u32 {
    let name = string_value("main");
    let text = string_value(source);
    let result = load_module(name, text, Value::FALSE.to_bits(), Value::FALSE.to_bits());
    if result != ERROR_SENTINEL {
        return u32::MAX;
    }
    last_error()
}

/// An outside limit between what the load needs without its open module (about 6.21 MB) and with it (about 6.51 MB).
const BETWEEN: usize = 6_360_000;
/// An outside limit with little room to spare for the load: a charge of 150 KB left behind would make it fail.
const ROOM: usize = 6_650_000;

#[test]
fn the_open_module_of_a_load_is_charged_against_the_outside_limit() {
    let source = wide_source(2000);
    // With the open module counted, the compile does not fit and the load fails cleanly.
    start(BETWEEN);
    assert_eq!(load(&source), ERR_OUT_OF_MEMORY as u32);
    // With room for it, the compile finishes, and the load stops only where a native build cannot run the first form. Each
    // load refunds its charge, the failed one too, so later loads in the same runtime find the same room.
    with_arena_mut((), |rt| rt.arena.set_outside_limit(ROOM));
    for _ in 0..3 {
        assert_eq!(load(&source), ERR_NOT_INITIALIZED as u32);
    }
}

#[test]
fn a_load_that_fails_to_compile_refunds_its_open_module() {
    // The forms fill part of one open module, then the last form fails to expand, so the load ends without finishing it.
    let source = format!("{}(no-such-procedure)\n", wide_source(800));
    start(ROOM);
    for _ in 0..30 {
        // `u32::MAX`: the load returned its error object, not a status, so its compile ran to the bad form every time.
        assert_eq!(load(&source), u32::MAX);
        // The load's garbage goes, so only a charge left behind could add up.
        assert_eq!(gc_collect(), OK);
    }
}
