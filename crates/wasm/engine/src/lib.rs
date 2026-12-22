//! What a host of the wasm runtime (`ragwort_wasm_gc.wasm`) needs of a wasm engine.
//!
//! - [`Engine`] loads modules and links them, and [`Access`] reaches the memory and exports of one instance of the runtime.
//!   `ragwort-wasm-wasmtime` implements them on wasmtime.
//! - [`Export`] lists the runtime's exports that a host calls.
//! - [`layout`] holds the runtime's layout facts, which `build.rs` reads from the layout JSON next to the asset.

#![cfg_attr(not(feature = "precompile"), forbid(unsafe_code))]

mod engine;
pub mod layout;

pub use engine::{Access, Engine, EngineError, Export, RUNTIME_MODULE, TABLE_MODULE, Trap, TrapKind, Ty};
