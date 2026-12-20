//! High-level API for embedding Ragwort in a Rust application.
//!
//! # Core Types
//!
//! - [`Ragwort`]: A self-contained runtime owning a garbage-collected arena and VM. It carries no
//!   lifetime parameter—values cross the boundary as [`Value`]s, and heap-allocated objects as
//!   typed handles (such as [`RagwortString`] and [`Table`]).
//! - [`Bundle`]: Precompiled standard/prebuilt modules (like [`SCHEME`]) that can be built once
//!   via [`Ragwort::build_bundle`] and shared across multiple [`Ragwort`] instances via `Rc`.
//! - [`ModuleBuilder`]: Configures a module's source files, dependencies on other [`Module`]s, and
//!   available prebuilt modules.
//! - [`Module`]: A compiled, evaluated module produced by [`ModuleBuilder::run`]. A `Module` only
//!   exists after its top-level code has finished running.
//! - [`wasm`]: the wasm back end, as a preview: a [`wasm::WasmBundle`] shares the engine and the compiled runtime within a
//!   process, and a [`wasm::WasmRagwort`] runs modules on it. The bytecode VM stays the back end of [`Ragwort`] for now.
//!
//! # Example
//!
//! ```
//! use ragwort::{Limits, ModuleBuilder, Ragwort, SCHEME, Value};
//!
//! // Build once per process; multiple `Ragwort` instances can share the bundle via `Rc`.
//! let bundle = Ragwort::build_bundle(&[&SCHEME], 64 << 20).unwrap();
//! let limits = Limits {
//!     heap: 16 << 20,
//!     fuel: 10_000_000,
//!     cleanup_fuel: 100_000,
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
//! assert_eq!(value, Value::Integer(42));
//! ```
//!
//! # Ownership and Re-entrancy
//!
//! Both [`Ragwort`] and [`Module`] are cheaply cloneable, reference-counted handles, and a
//! [`Module`] holds only a weak reference to its [`Ragwort`]. Avoid storing a [`Ragwort`] handle
//! inside Rust data placed in the arena as an external value—doing so creates a reference cycle
//! that prevents the arena from ever being freed.
//!
//! All methods take `&self`, using interior mutability. A re-entrant call into a [`Ragwort`] that
//! is already executing code (for example, from a host function invoked via an external value)
//! starts a nested run. A nested run draws on the fuel of the run around it, and the arena is not
//! collected until it returns. More than [`Limits::depth`] nested runs fail with
//! [`Error::TooDeep`].

mod conversion;
mod conversion_impls;
mod error;
mod module;
mod ragwort;
pub mod static_types;
pub mod wasm;

#[cfg(test)]
#[path = "tests/ragwort.rs"]
mod tests;

#[cfg(test)]
#[path = "tests/wasm.rs"]
mod wasm_tests;

pub use conversion::{Chargeable, Charged, Compared, ConversionContext, ConversionError, FromValue, IntoValue};
pub use error::Error;
pub use module::{Module, ModuleBuilder};
pub use ragwort::{Hosts, Limits, Ragwort};
pub use ragwort_common_front::bundle::Bundle;
pub use ragwort_modules_core::bundle::{BundleError, ModuleFile, PrebuiltModule, SCHEME};
pub use ragwort_modules_core::image::ImageError;
pub use ragwort_common_core::{CancelToken, Expected, Fault, PrinterDef};
/// The values and handles of [`static_types`]. Its `Error` is [`HandleError`] here.
pub use static_types::*;
/// The error of a handle: no room in the arena, or an object of another arena.
pub use static_types::Error as HandleError;

pub mod gc {
    pub use ragwort_common_types::gc::{Gc, Mutation, Value};
}

pub mod vm {
    pub use ragwort_bytecode_vm::objects::Task;
    // `BuiltinStruct` is the derive. It is written with `crate = ragwort::vm`.
    pub use ragwort_bytecode_vm::{Argument, BuiltinStruct, Fuel, HostArgs, HostContext, Operands, Reply, Traits, intrinsics};
    /// For the code of the derives.
    #[doc(hidden)]
    pub use ragwort_bytecode_vm::{Fault, gc, kind, objects, structs};
    pub use ragwort_bytecode_vm::ValueFns;
}

/// Host calls: Rust functions that the runtime's code calls by name with `rg/intr`. See [`Ragwort::with_hosts`].
///
/// ```
/// use ragwort::host::{HostLibrary, host_call};
/// use ragwort::{FromValue, Limits, ModuleBuilder, Ragwort, SCHEME};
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
/// let bundle = Ragwort::build_bundle(&[&SCHEME], 64 << 20).unwrap();
/// let limits = Limits { heap: 16 << 20, fuel: 1_000_000, cleanup_fuel: 10_000, compile_fuel: 10_000_000, depth: Limits::DEPTH };
/// let ragwort = Ragwort::with_hosts(bundle, ragwort::hosts!(Text), limits).unwrap();
/// let (_, value) = ModuleBuilder::new("main").file("main.rg", r#"(rg/intr shout "hi")"#).run(&ragwort).unwrap();
/// assert_eq!(String::from_value(value, &ragwort).unwrap(), "HI");
/// ```
pub mod host {
    pub use ragwort_bytecode_vm::host::*;
    pub use ragwort_wasm_host::WasmHostLib;
}

/// Makes the [`Hosts`] of the host library types given, in order.
#[macro_export]
macro_rules! hosts {
    ($($library:ty),* $(,)?) => {
        // A constant keeps the tables for the whole program.
        const {
            $crate::Hosts {
                libs: &[$($crate::host::HostLib::of::<$library>()),*],
                wasm: &[$($crate::host::WasmHostLib::of::<$library>()),*],
                defs: &[$(<$library as $crate::host::HostLibrary>::DEFS),*],
            }
        }
    };
}

