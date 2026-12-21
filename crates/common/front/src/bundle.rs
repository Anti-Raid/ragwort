//! Modules declared ahead of time, such as the libraries of a language.
//!
//! A [`PrebuiltModule`] declares a module statically: its name, source files, and the prebuilt modules it requires. A runtime
//! loads them from source when it starts.

use ragwort_common_core::PrinterDef;

/// A module declared ahead of time. `F` describes a source file.
///
/// - `name`: Module name used in `require` (e.g. `std/queue`).
/// - `implicit`: Prebuilt modules imported without a `require`, in order (later exports shadow earlier ones); loaded first.
/// - `files`: Source files in compilation order, sharing one top-level body.
/// - `printer`: Value printer for interpolated strings.
/// - `requires`: Prebuilt modules that this module's code requires; loaded first.
#[derive(Debug)]
pub struct PrebuiltModule<F: 'static> {
    pub name: &'static str,
    pub implicit: &'static [&'static PrebuiltModule<F>],
    pub files: &'static [F],
    pub printer: Option<&'static PrinterDef>,
    pub requires: &'static [&'static PrebuiltModule<F>],
}

impl<F: 'static> Clone for PrebuiltModule<F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F: 'static> Copy for PrebuiltModule<F> {}
