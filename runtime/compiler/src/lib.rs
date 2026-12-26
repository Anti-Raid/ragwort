//! The compiler of ragwort: core forms in, WebAssembly out. It runs inside the runtime, which compiles the code that it loads.
//!
//! - [`front`]: the core form ([`front::Core`]) that the expander of a language makes, the builder of modules, and the lowering of a
//!   form to `L0`.
//! - `passes`: the optimizing passes, from `L0` to `L5`, the SSA form.
//! - [`wasm`]: the code generator, which turns `L5` into modules, and the calling convention of compiled code.
//! - [`lite`]: the back end of the lite tier, which turns `L4` into a small bytecode.
//!
//! [`Compiler`] runs them all on the forms of one load.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

mod compiler;
pub mod front;
pub mod lite;
mod passes;
pub mod wasm;

pub use compiler::{Called, Compiler, RuntimeAccess, WasmCompiler};
