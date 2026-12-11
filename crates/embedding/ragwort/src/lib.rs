//! The high-level API for embedding Ragwort in a Rust program.
//!
//! - [`Ragwort`] owns an arena and the machine that runs its code. It has no lifetime: values leave it as a [`Value`], and objects
//!   as handles such as [`RagwortString`] and [`Table`].
//! - [`ModuleBuilder`] describes a module: its files, the modules it may require, and the prebuilt modules it may use.
//! - [`ModuleBuilder::run`] compiles the module and runs its top level. A [`Module`] exists only once its top level has run.
//!
//! # Example
//!
//! ```
//! use ragwort::{Limits, ModuleBuilder, Ragwort, SCHEME, Value};
//!
//! // Once for the process. Many `Ragwort`s can share the bundle through an `Rc`.
//! let bundle = Ragwort::build_bundle(&[&SCHEME], 64 << 20).unwrap();
//! let ragwort = Ragwort::new(bundle, Limits { heap: 16 << 20, fuel: 10_000_000, cleanup_fuel: 100_000, compile_fuel: 10_000_000 }).unwrap();
//!
//! let (util, _) = ModuleBuilder::new("util").file("util.rg", "(require scheme) (provide twice) (define (twice x) (* 2 x))").run(&ragwort).unwrap();
//! let (_main, value) = ModuleBuilder::new("main").file("main.rg", "(require util) (twice 21)").require(&util).run(&ragwort).unwrap();
//! assert_eq!(value, Value::Integer(42));
//! ```
//!
//! # Sharing
//!
//! A [`Ragwort`] is a reference-counted handle, and so is a [`Module`]. A module refers to its `Ragwort` weakly. Rust data stored in
//! the arena as an external value should not hold a `Ragwort`, or the arena is never freed.
//!
//! Every method takes `&self`. A `Ragwort` that is already running code, for example because a host function reached it through an
//! external value, fails with [`Error::Busy`].

mod error;
mod module;
mod ragwort;

#[cfg(test)]
#[path = "tests/ragwort.rs"]
mod tests;

pub use error::Error;
pub use module::{Module, ModuleBuilder};
pub use ragwort::{Limits, Ragwort};
pub use ragwort_front::bundle::Bundle;
pub use ragwort_modules_core::bundle::{BundleError, ModuleFile, PrebuiltModule, SCHEME};
pub use ragwort_vm::{Fault, Groups, IntrinsicTable, PrinterDef};
/// The values and handles of [`ragwort_static_types`]. Its `Error` is [`HandleError`] here.
pub use ragwort_static_types::*;
/// The error of a handle: no room in the arena, or an object of another arena.
pub use ragwort_static_types::Error as HandleError;
