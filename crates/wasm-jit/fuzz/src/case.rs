//! A fuzz case: a module from wasm-smith, the arena it runs on, and the arguments of its exports.
//!
//! Everything comes from the case's bytes, so a saved input replays exactly.

use std::ops::Range;

use arbitrary::Unstructured;
use ragwort_wasm_memory::wasmtime::{Engine, ExternType, Module, ValType};
use ragwort_wasm_memory::{PAGE_BYTES, PAGE_WORDS};
use wasm_smith::Config;

use crate::rng::Rng;

/// Small arenas keep cases cheap and put the end of memory within reach of random offsets.
const MAX_PAGES: usize = 3;

/// wasm-smith takes each available import with a coin flip, so a module can leave out the arena.
const ATTEMPTS: usize = 8;

/// Canary words before the plain arena slice.
const MAX_HEAD_WORDS: usize = 64;

/// One call of an exported function.
pub struct Call {
    pub name: String,
    /// `None` if a parameter has no value the fuzzer can make, such as a non-nullable reference.
    pub arguments: Option<Vec<Argument>>,
}

/// An argument, kept apart from any engine so each configuration builds its own `Val`.
#[derive(Clone, Copy)]
pub enum Argument {
    I32(i32),
    I64(i64),
    F32(u32),
    F64(u64),
    V128(u128),
    /// The null reference of the parameter's type.
    Null,
}

pub struct Case {
    pub wasm: Vec<u8>,
    /// The module compiled for the reference engine.
    pub module: Module,
    pub pages: u32,
    /// Canary words before the plain arena slice.
    pub head_words: usize,
    /// Canary words after the plain arena slice. They stay under one page, so the store rounds them away.
    pub tail_words: usize,
    /// The arena's words before the first round.
    pub initial: Vec<u64>,
    /// The words given back to the system between the two rounds.
    pub release: Range<usize>,
    pub calls: Vec<Call>,
}

impl Case {
    /// Makes a case from `bytes`, or says why none of the attempts gave a module that imports the arena and compiles.
    pub fn new(bytes: &[u8], reference: &Engine) -> Result<Case, &'static str> {
        let mut rng = Rng::of_bytes(bytes);
        let pages = 1 + rng.below(MAX_PAGES);
        let words = pages * PAGE_WORDS;
        let head_words = rng.below(MAX_HEAD_WORDS + 1);
        let tail_words = rng.below(PAGE_WORDS);
        let mut initial = Vec::with_capacity(words);
        for _ in 0..words {
            let word = if rng.one_in(8) {
                rng.number()
            } else {
                0
            };
            initial.push(word);
        }
        let release_start = rng.below(words + 1);
        let release_end = release_start + rng.below(words + 1 - release_start);
        let release = release_start..release_end;

        let imports = Self::imports(pages as u32).ok_or("the imports did not parse")?;
        let mut unstructured = Unstructured::new(bytes);
        let mut chosen = Err("wasm-smith ran out of input");
        for _ in 0..ATTEMPTS {
            let Ok(generated) = wasm_smith::Module::new(Self::config(imports.clone()), &mut unstructured) else {
                break;
            };
            let wasm = generated.to_bytes();
            let Ok(module) = Module::new(reference, &wasm) else {
                chosen = Err("the reference engine rejected the module");
                continue;
            };
            if Self::imports_arena(&module) {
                chosen = Ok((wasm, module));
                break;
            }
            chosen = Err("the module did not import the arena");
        }
        let (wasm, module) = chosen?;
        let calls = Self::calls(&module, pages * PAGE_BYTES, &mut rng);
        Ok(Case { wasm, module, pages: pages as u32, head_words, tail_words, initial, release, calls })
    }

    /// The imports a module may use: the arena memory at its exact size, and the host functions of `run`.
    fn imports(pages: u32) -> Option<Vec<u8>> {
        let text = format!(
            r#"(module
                (import "env" "memory" (memory {pages} {pages}))
                (import "env" "add" (func (param i32 i32) (result i32)))
                (import "env" "load" (func (param i32) (result i64)))
                (import "env" "store" (func (param i32 i64)))
                (import "env" "reenter" (func (param i32) (result i32)))
                (import "env" "fail" (func (param i32)))
                (import "env" "panic" (func (param i32))))"#
        );
        wat::parse_str(text).ok()
    }

    /// Features follow what the memory crate supports: one 32-bit unshared memory, no GC.
    ///
    /// Reference types are off because `externref` needs Wasmtime's `gc` feature, which the memory crate leaves out.
    fn config(imports: Vec<u8>) -> Config {
        Config {
            available_imports: Some(imports),
            export_everything: true,
            max_memories: 1,
            max_funcs: 16,
            max_instructions: 200,
            max_data_segments: 8,
            max_element_segments: 8,
            max_table_elements: 1_000,
            max_tables: 2,
            memory64_enabled: false,
            threads_enabled: false,
            shared_everything_threads_enabled: false,
            custom_page_sizes_enabled: false,
            gc_enabled: false,
            reference_types_enabled: false,
            exceptions_enabled: false,
            relaxed_simd_enabled: false,
            wide_arithmetic_enabled: false,
            compact_imports_enabled: false,
            custom_descriptors_enabled: false,
            ..Config::default()
        }
    }

    fn imports_arena(module: &Module) -> bool {
        for import in module.imports() {
            if import.module() == "env" && import.name() == "memory" && matches!(import.ty(), ExternType::Memory(_)) {
                return true;
            }
        }
        false
    }

    fn calls(module: &Module, byte_len: usize, rng: &mut Rng) -> Vec<Call> {
        let mut calls = Vec::new();
        for export in module.exports() {
            let ExternType::Func(function) = export.ty() else {
                continue;
            };
            let mut arguments = Some(Vec::new());
            for param in function.params() {
                let argument = Self::argument(&param, byte_len, rng);
                match (&mut arguments, argument) {
                    (Some(list), Some(argument)) => list.push(argument),
                    _ => arguments = None,
                }
            }
            calls.push(Call { name: export.name().to_owned(), arguments });
        }
        calls
    }

    fn argument(param: &ValType, byte_len: usize, rng: &mut Rng) -> Option<Argument> {
        let argument = match param {
            ValType::I32 => Argument::I32(Self::address(byte_len, rng) as i32),
            ValType::I64 => Argument::I64(i64::from(Self::address(byte_len, rng) as i32)),
            ValType::F32 => Argument::F32(rng.number() as u32),
            ValType::F64 => Argument::F64(rng.number()),
            ValType::V128 => Argument::V128(u128::from(rng.number()) << 64 | u128::from(rng.number())),
            ValType::Ref(reference) => {
                if !reference.is_nullable() {
                    return None;
                }
                Argument::Null
            }
        };
        Some(argument)
    }

    /// Mostly addresses near zero and near the end of the arena, where bounds checks decide.
    fn address(byte_len: usize, rng: &mut Rng) -> u32 {
        let end = byte_len as u32;
        match rng.below(8) {
            0 => rng.below(16) as u32,
            1 => end.wrapping_sub(1 + rng.below(16) as u32),
            2 => end.wrapping_add(rng.below(16) as u32),
            3 => u32::MAX - rng.below(16) as u32,
            4 => (rng.number() as u32) % end.max(1),
            5 => end.wrapping_sub(PAGE_BYTES as u32).wrapping_add(rng.below(8) as u32),
            _ => rng.number() as u32,
        }
    }
}
