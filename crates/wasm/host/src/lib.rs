//! Host calls and coroutine control for code that runs on the wasm runtime (`ragwort_wasm_gc.wasm`).
//!
//! The host runs the runtime in a wasm engine and calls into it through the [`Engine`] and [`Access`] traits, so the same host
//! calls run on any engine. `ragwort-wasm-wasmtime` implements them on wasmtime.
//!
//! - [`WasmCx`] is the context of a host call: the `#[host_call]` functions run here.
//!   Immediates are decoded from their bits, and everything else is a call of the runtime's exports.
//! - [`HostDispatch`] runs the import `ragwort.host_call` that compiled code calls. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9. It also runs
//!   the typed imports `ragwort.host` / `<name>`.
//! - [`Wasm`] drives runs. The runtime compiles source itself (`gc_load_module`, [`WasmRuntime::load_source`]), and the host
//!   links the code that it makes: the host generates no wasm.
//! - [`layout`] holds the runtime's layout facts, which `build.rs` reads from the layout JSON next to the asset.

#![cfg_attr(not(feature = "precompile"), forbid(unsafe_code))]

mod backend;
mod calls;
mod cx;
mod direct;
mod dispatch;
mod encoding;
mod engine;
mod hosted;
pub mod layout;
mod options;
mod program;
mod source;
mod state;

pub use backend::{Ran, Wasm, WasmRuntime, WasmSession};
pub use calls::{call_procedure, host_code};
pub use program::{Links, LoadError, SLICE};
pub use source::{Loaded, PRINT_LIMIT};
pub use options::{CompilerOptions, Cp0Passes, Passes};
pub use cx::{WasmCx, WasmShape, WasmStr, WasmSymbol, WasmTable, WasmValue, WasmVector};
pub use dispatch::{HOST_CALL, HOST_FAULT, HOST_MODULE, HOST_RAISE, HOST_VALUE, HOST_YIELD, HostDispatch, HostEntry, MAX_FLAT_HOST, WasmHostLib};
pub use hosted::{HostObjects, host_object};
pub use engine::{Access, Engine, EngineError, Export, RUNTIME_MODULE, TABLE_MODULE, Trap, TrapKind, Ty};
pub use state::{HOST_EXTERNAL_KIND, HostState, MAX_NESTED, WasmHandle};
