//! The embedding API of Ragwort.
//!
//! - [`host`] is the low-level interface to the Wasm runtime, which the rest will be built on.
//! - [`modules`] has the sources of Scheme's libraries.

pub mod host;
pub mod modules;
