//! High-level API for embedding Ragwort in a Rust application.
//!
//! Code runs on the wasm runtime (`ragwort_wasm_gc.wasm`) in wasmtime. Modules compile inside the runtime, so procedural macros
//! work and errors come back with their file, line and column.
//!
//! # Core Types
//!
//! - [`Bundle`]: what a process shares between its runtimes: the engine, the compiled runtime, the host calls, and the
//!   prebuilt modules (like [`SCHEME`]). Compiling the runtime takes a second or more, so a process builds one bundle and
//!   shares it with `Rc`.
//! - [`Ragwort`]: A self-contained runtime: an instance of the compiled runtime with its own arena, into which it loads the
//!   bundle's modules from source when it starts. It carries no lifetime parameter.
//! - [`ModuleBuilder`]: Configures a module's source files, dependencies on other [`Module`]s, and
//!   available prebuilt modules.
//! - [`Module`]: A compiled, evaluated module produced by [`ModuleBuilder::run`]. A `Module` only
//!   exists after its top-level code has finished running.
//! - [`Shown`]: a value that a run gave: an immediate as a [`Value`], and anything else as the text that `write` gives it.
//!   Handles of objects come later.
//!
//! # Example
//!
//! ```
//! use ragwort::{Bundle, EngineOptions, Limits, ModuleBuilder, Ragwort, SCHEME, Shown, Value};
//!
//! // Build once per process; multiple `Ragwort` instances can share the bundle via `Rc`.
//! let bundle = Bundle::build(&[&SCHEME], EngineOptions::DEFAULT).unwrap();
//! let limits = Limits {
//!     heap: 16 << 20,
//!     fuel: 10_000_000,
//!     compile_fuel: 10_000_000,
//!     depth: Limits::DEPTH,
//! };
//! let ragwort = Ragwort::new(bundle, limits).unwrap();
//!
//! let (util, _) = ModuleBuilder::new("util")
//!     .file("util.rg", "(require scheme) (provide twice) (define (twice x) (* 2 x))")
//!     .run(&ragwort)
//!     .unwrap();
//!
//! let (_main, value) = ModuleBuilder::new("main")
//!     .file("main.rg", "(require util) (twice 21)")
//!     .require(&util)
//!     .run(&ragwort)
//!     .unwrap();
//!
//! assert_eq!(value, Shown::Value(Value::Integer(42)));
//! ```
//!
//! # Ownership and Re-entrancy
//!
//! Both [`Ragwort`] and [`Module`] are cheaply cloneable, reference-counted handles, and a
//! [`Module`] holds only a weak reference to its [`Ragwort`].
//!
//! All methods take `&self`, using interior mutability. A host call runs script code again through
//! [`HostCx::call`](host::HostCx::call), at most [`Limits::depth`] deep. A call of the API while the runtime runs, such as from
//! a host call, fails with [`Error::Busy`].

#![cfg_attr(not(feature = "precompile"), forbid(unsafe_code))]

mod error;
mod module;
mod ragwort;
mod value;

#[cfg(test)]
#[path = "tests/ragwort.rs"]
mod tests;

pub use error::Error;
pub use module::{Module, ModuleBuilder};
pub use ragwort::{Bundle, Hosts, Limits, RUNTIME, Ragwort};
pub use ragwort_embedding_host::{CancelToken, Expected, Fault};
pub use ragwort_embedding_modules::bundle::{ModuleFile, PrebuiltModule, SCHEME};
pub use ragwort_wasm_host_old::{CompilerOptions, Cp0Passes, Passes};
pub use ragwort_wasm_wasmtime::{EngineOptions, Pooling};
pub use value::{Shown, Value};

/// Host calls: Rust functions that the runtime's code calls by name with `rg/intr`. See [`Bundle::build_with_hosts`].
///
/// ```
/// use ragwort::host::{HostLibrary, host_call};
/// use ragwort::{Bundle, EngineOptions, Limits, ModuleBuilder, Ragwort, SCHEME, Shown};
///
/// #[host_call(name = "shout")]
/// fn shout(text: String) -> String {
///     text.to_uppercase()
/// }
///
/// #[derive(HostLibrary)]
/// enum Text {
///     Shout,
/// }
///
/// let bundle = Bundle::build_with_hosts(&[&SCHEME], EngineOptions::DEFAULT, ragwort::hosts!(Text)).unwrap();
/// let limits = Limits { heap: 16 << 20, fuel: 1_000_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };
/// let ragwort = Ragwort::new(bundle, limits).unwrap();
/// let (_, value) = ModuleBuilder::new("main").file("main.rg", r#"(rg/intr shout "hi")"#).run(&ragwort).unwrap();
/// assert_eq!(value, Shown::Written("\"HI\"".to_string()));
/// ```
pub mod host {
    pub use ragwort_embedding_host::host::*;
    pub use ragwort_wasm_host_old::WasmHostLib;
}

/// Makes the [`Hosts`] of the host library types given, in order.
#[macro_export]
macro_rules! hosts {
    ($($library:ty),* $(,)?) => {
        // A constant keeps the tables for the whole program.
        const {
            $crate::Hosts {
                wasm: &[$($crate::host::WasmHostLib::of::<$library>()),*],
                defs: &[$(<$library as $crate::host::HostLibrary>::DEFS),*],
            }
        }
    };
}
