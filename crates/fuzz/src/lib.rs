//! A small fuzzer for the runtime. It depends only on the `ragwort` crate.
//!
//! It makes a program from a seed, runs it as an embedder would, with a heap limit and fuel, and reports a run that breaks a rule:
//!
//! - it panics,
//! - it takes far longer than its fuel allows,
//! - it stops with a fault that is not an error of the program,
//! - it leaves the runtime unusable without running out of memory or fuel.
//!
//! A case depends only on its seed and its generator, so a finding can be run again:
//!
//! ```text
//! cargo run --release -p ragwort-fuzz -- --cases 20000
//! cargo run --release -p ragwort-fuzz -- --seed 1234 --cases 1 --generator control --print
//! cargo run --release -p ragwort-fuzz -- --file fuzz-out/panic-control-1234.rg
//! ```
//!
//! The command writes each case to `current.rg` in its output folder before it runs the case. So a run that aborts the process,
//! which cannot be caught, leaves its case there. Findings are kept as `<rule>-<generator>-<seed>.rg`.
//!
//! The generators:
//!
//! - [`generate::Generator::Calls`] calls the procedures and the raw primitives of Scheme's libraries with hostile arguments.
//! - [`generate::Generator::Control`] nests the control operations: continuations, prompts, coroutines, `dynamic-wind`, errors.
//! - [`generate::Generator::Text`] writes text that is mostly not a program, for the reader, the expander and the compiler.
//! - [`generate::Generator::Mutate`] changes a few tokens of a file of a corpus.

pub mod generate;
pub mod names;
pub mod rng;
pub mod run;
pub mod tokens;

#[cfg(test)]
#[path = "tests/fuzz.rs"]
mod tests;
