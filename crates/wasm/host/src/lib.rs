//! Host calls and coroutine control for code that runs on the wasm runtime (`ragwort_wasm_gc.wasm`).
//!
//! The host runs the runtime in a wasm engine and calls into it through the [`Engine`] and [`Access`] traits, so the same host
//! calls run on any engine. `ragwort-wasm-wasmtime` implements them on wasmtime.
//!
//! - [`WasmCx`] is the context of a host call: the `#[host_call]` functions that run on the bytecode VM run here unchanged.
//!   Immediates are decoded from their bits, and everything else is a call of the runtime's exports.
//! - [`HostDispatch`] runs the import `ragwort.host_call` that compiled code calls. See `ABI.md`, section 4.9. It also runs
//!   the typed imports `ragwort.host` / `<name>`.
//! - [`Wasm`] is the back end as a [`ragwort_common_front::Backend`]. It cannot compile or run code until the wasm compiler exists:
//!   [`ragwort_common_front::CompileError::NoCompiler`] and [`ragwort_common_core::Fault::NotPending`].

mod backend;
mod cx;
mod direct;
mod dispatch;
mod engine;
mod hosted;
mod state;

pub use backend::{Wasm, WasmRuntime, WasmSession};
pub use cx::{WasmCx, WasmShape, WasmStr, WasmSymbol, WasmTable, WasmValue, WasmVector};
pub use dispatch::{HOST_CALL, HOST_FAULT, HOST_MODULE, HOST_RAISE, HOST_VALUE, HostDispatch, HostEntry, MAX_FLAT_HOST, WasmHostLib};
pub use hosted::{HostObjects, host_object};
pub use engine::{Access, Engine, EngineError, Export, Trap, Ty};
pub use state::{HOST_EXTERNAL_KIND, HostState, WasmHandle};
