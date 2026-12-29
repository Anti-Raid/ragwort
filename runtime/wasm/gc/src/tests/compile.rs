//! Loads in a native build, which has no host: a load that compiles stops with `ERR_NOT_INITIALIZED` when its first form
//! would run, so these tests see what the compile part of a load does.

use ragwort_common_types::gc::Value;
use ragwort_common_types::string::{self, Strings};

use super::{OPTIONS, OptionsRecord, load_module};
use crate::abi::{gch_collect, gch_init};
use crate::{ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, ERROR_SENTINEL, OK, last_error, with_arena_mut};
use ragwort_compiler::wasm::{CompilerOptions, Cp0Passes, Passes};
use ragwort_wasm_layout::OWN_INLINE_NO_LIMIT;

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
    assert_eq!(gch_init(64 << 20, 4, 1), OK);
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
        assert_eq!(gch_collect(), OK);
    }
}

/// Returns the options that the next load compiles with.
fn options() -> Result<CompilerOptions, i32> {
    OPTIONS.with(OptionsRecord::options)
}

/// Writes the record's words as a host would.
fn write_record(passes: u32, cp0: u32, flags: u32, own_inline_limit: u32) {
    OPTIONS.with(|record| {
        record.passes.set(passes);
        record.cp0.set(cp0);
        record.flags.set(flags);
        record.own_inline_limit.set(own_inline_limit);
    });
}

#[test]
fn the_compiler_options_record_holds_what_loads_compile_with() {
    assert_eq!(gch_init(1 << 24, 16, 1), OK);
    assert_eq!(options(), Ok(CompilerOptions::DEFAULT));
    let all_passes = u32::from(Passes::all().bits());
    let all_cp0 = u32::from(Cp0Passes::all().bits());
    write_record(all_passes, all_cp0 - u32::from(Cp0Passes::OWN.bits()), 1, 7);
    let expected = CompilerOptions {
        passes: Passes::all(),
        cp0: Cp0Passes::all() - Cp0Passes::OWN,
        abort_trials: true,
        own_inline_limit: Some(7),
        call_loops: false,
    };
    assert_eq!(options(), Ok(expected));
    write_record(0, 0, 0, 0);
    let none = CompilerOptions { passes: Passes::empty(), cp0: Cp0Passes::empty(), abort_trials: false, own_inline_limit: Some(0), call_loops: false };
    assert_eq!(options(), Ok(none));
    // A bit that names nothing fails the load, in each word.
    let unknown = [(all_passes << 1, all_cp0, 0), (all_passes, all_cp0 << 1, 0), (all_passes, all_cp0, 4)];
    for (passes, cp0, flags) in unknown {
        write_record(passes, cp0, flags, OWN_INLINE_NO_LIMIT);
        assert_eq!(options(), Err(ERR_INVALID_ARG));
        let name = string_value("m");
        assert_eq!(load_module(name, Value::NULL.to_bits(), Value::NULL.to_bits(), Value::NULL.to_bits()), ERROR_SENTINEL);
        assert_eq!(last_error(), ERR_INVALID_ARG as u32);
    }
    // `gch_init` writes the defaults again.
    assert_eq!(gch_init(1 << 24, 16, 1), OK);
    assert_eq!(options(), Ok(CompilerOptions::DEFAULT));
}

/// Returns `bits` with owned names, to compare with the compiler's.
fn owned(bits: &[(&str, u32)]) -> Vec<(String, u32)> {
    let mut named = Vec::new();
    for &(name, bit) in bits {
        named.push((name.to_string(), bit));
    }
    named
}

#[test]
fn the_layout_names_every_pass_bit_of_the_compiler() {
    let mut passes = Vec::new();
    for (name, pass) in Passes::all().iter_names() {
        passes.push((name.to_lowercase(), u32::from(pass.bits())));
    }
    assert_eq!(owned(ragwort_wasm_layout::PASS_BITS), passes);
    let mut parts = Vec::new();
    for (name, part) in Cp0Passes::all().iter_names() {
        parts.push((name.to_lowercase(), u32::from(part.bits())));
    }
    assert_eq!(owned(ragwort_wasm_layout::CP0_BITS), parts);
}
