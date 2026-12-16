//! Saves loaded modules as an image, and loads it in a later run. These are the functions of [`ragwort_common_front::image`] for this build:
//! each passes [`BUILD`].
//!
//! ```text
//! let bytes = arena.mutate(|mc| image::save(mc, CALLABLE, &[symbols, scheme, library]))?;
//! // In another arena, or another run of the program:
//! let roots = arena.mutate(|mc| image::load(mc, CALLABLE, &bytes, PRINTERS.iter().copied()))?;
//! // For many arenas:
//! let template = image::Template::new(image::BUILD, &bytes, HOSTS.iter(), PRINTERS.iter().copied())?;
//! ```

use ragwort_common_types::gc::image::SaveError;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_bytecode_compiler::Compiler;
use ragwort_common_core::PrinterDef;

pub use ragwort_common_front::Callable;
pub use ragwort_common_front::image::{ImageError, Template};

/// A string that identifies this build of ragwort. The build script computes it as a hash of the
/// source of every ragwort crate, the crate version and the target's pointer width. It does not name the target, so builds of one source for
/// two targets with the same pointer width read each other's images.
///
/// This crate computes it, and not `ragwort-common-front`, because the build script runs again after every change to any source. The crate
/// that holds the string is rebuilt then, and every crate that depends on it.
pub const BUILD: &str = env!("RAGWORT_BUILD");

/// Returns the stamp that identifies the images of this build. See [`ragwort_common_front::image::stamp`].
pub fn stamp() -> u64 {
    ragwort_common_front::image::stamp(&Compiler::image_types(), BUILD)
}

/// Serializes every object reachable from `roots` into bytes that [`load`] accepts. See [`ragwort_common_front::image::save`].
///
/// `callable` is what the modules were compiled with. A load must name the same host calls.
pub fn save<'gc>(mc: &Mutation<'gc>, callable: Callable, roots: &[Value<'gc>]) -> Result<Vec<u8>, SaveError> {
    ragwort_common_front::image::save(mc, &Compiler::image_types(), BUILD, callable, roots)
}

/// Deserializes the image in `bytes` into the arena and returns the roots that the image was saved with. See
/// [`ragwort_common_front::image::load`].
pub fn load<'gc>(
    mc: &Mutation<'gc>,
    callable: Callable,
    bytes: &[u8],
    printers: impl IntoIterator<Item = &'static PrinterDef>,
) -> Result<Vec<Value<'gc>>, ImageError> {
    ragwort_common_front::image::load(mc, &Compiler::image_types(), BUILD, callable, bytes, printers)
}
