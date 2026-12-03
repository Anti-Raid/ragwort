//! Saves loaded modules as an image, so that a later run can load them without compiling or running them again.
//!
//! An image holds a set of root values and every object reachable from them. For modules that have run, that includes their code
//! and the values of their variables. Loading an image into a new arena reproduces the state of the arena that
//! saved it. Code loaded afterwards is compiled against the image's modules exactly as it would be
//! against newly built modules.
//!
//! Every function takes the build that the image belongs to: a string that identifies the source of this build of ragwort. See
//! [`stamp`]. This crate does not compute it, because it would have to be rebuilt after every change to any source.
//! `ragwort-modules-core` computes it and passes it on.
//!
//! ```text
//! let bytes = arena.mutate(|mc| image::save(mc, BUILD, &[symbols, scheme, library]))?;
//! // In another arena, or another run of the program:
//! let roots = arena.mutate(|mc| image::load(mc, BUILD, &bytes, HOSTS.iter(), PRINTERS.iter().copied()))?;
//! ```
//!
//! # Many arenas
//!
//! A program that makes many arenas with the same modules makes a [`Template`] of the image once, and loads the template into each arena.
//! The arenas then share the instructions and the other read-only data of the modules, and each holds only its own objects.
//!
//! ```text
//! let template = image::Template::new(BUILD, &bytes, HOSTS.iter(), PRINTERS.iter().copied())?;
//! let roots = arena.mutate(|mc| template.load(mc))?;
//! ```
//!
//! # What an image is good for
//!
//! - A module in an image does not run again when the image is loaded. Its variables hold the values that they
//!   held when the image was saved. Effects that the module had outside the arena while it ran,
//!   such as calls of host functions, are not repeated either.
//! - An image is valid only for the build that saved it. [`load`] rejects an image from another build. A build is identified by its source. See
//!   [`stamp`].
//! - An image must be one that the program itself wrote, because an image is trusted. See [`ragwort_types::gc::image`].

use crate::module::INTERFACE;
use ragwort_types::gc::image::{self, Exports, Kind, Known, LoadError, Loaded, SaveError, Saved};
use ragwort_types::gc::{Desc, Mutation, Value};
use ragwort_types::wire::{mix, shape_of};
use ragwort_vm::{HostDef, PrinterDef};
use ragwort_vm::image::Hosts;

/// The reason an image could not be loaded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImageError {
    Load(LoadError),
    /// The image's code calls a host function with this name, and that function is not among the host functions given to [`load`].
    Host(String),
    /// The image's code uses the printer with this name, and that printer is not among the printers given to [`load`].
    Printer(String),
    /// Two different host functions given to [`load`] have this same [`HostDef::path`],
    /// so an image could not identify which of them it means.
    SameHost(&'static str),
}

fn descs() -> Vec<&'static Desc> {
    let mut descs = image::descs();
    descs.extend(ragwort_vm::image::descs());
    descs
}

fn kinds() -> Vec<Kind> {
    let mut kinds = image::KINDS.to_vec();
    kinds.extend(ragwort_vm::image::kinds());
    kinds.push(INTERFACE);
    kinds
}

/// Returns the stamp that identifies the images of a build. It combines `build` with the shape of every type that an image saves.
/// `build` identifies the source of the build, as `ragwort_modules_core::image::BUILD` does.
///
/// The shapes alone are not enough. Two builds can lay out saved data in the same way and still differ in what an image means.
/// `build` does not cover the program that ragwort is built into. If that program changes what its host functions do,
/// it must keep its old and new images apart itself.
pub fn stamp(build: &str) -> u64 {
    let shape = mix(image::shape(&descs(), &kinds()), ragwort_vm::image::SHAPE);
    mix(shape, shape_of(build))
}

/// Serializes every object reachable from `roots` into bytes that [`load`] accepts. Run a collection first, so that dead objects are not saved.
/// `build` identifies the build. See [`stamp`].
pub fn save<'gc>(mc: &Mutation<'gc>, build: &str, roots: &[Value<'gc>]) -> Result<Vec<u8>, SaveError> {
    image::save(mc, stamp(build), roots, &kinds())
}

/// Works like [`save`], for an image that builds on images saved earlier. See [`image::save_linked`].
pub fn save_linked<'gc>(mc: &Mutation<'gc>, build: &str, roots: &[Value<'gc>], known: &Known) -> Result<Saved<'gc>, SaveError> {
    image::save_linked(mc, stamp(build), roots, &kinds(), known)
}

/// Deserializes the image in `bytes` into the arena and returns the roots that the image was
/// saved with. `build` identifies the build. See [`stamp`]. `hosts` are the host functions that the image's code can call. `printers` are
/// the printers that its interpolated strings use.
///
/// The arena hashes with its own seed, which is random in a new arena. The image holds no seed, so two arenas that load one image do
/// not share one.
pub fn load<'gc>(
    mc: &Mutation<'gc>,
    build: &str,
    bytes: &[u8],
    hosts: impl IntoIterator<Item = &'static HostDef>,
    printers: impl IntoIterator<Item = &'static PrinterDef>,
) -> Result<Vec<Value<'gc>>, ImageError> {
    let hosts = Hosts::new(hosts).map_err(ImageError::SameHost)?.with_printers(printers);
    image::load(mc, stamp(build), bytes, &descs(), &kinds(), &hosts).map_err(|error| missing(&hosts, error))
}

/// Returns the error for a load that failed with `error`. It names the host function or printer that `hosts` lacked, if one was missing.
fn missing(hosts: &Hosts, error: LoadError) -> ImageError {
    if let Some(name) = hosts.missing() {
        return ImageError::Host(name);
    }
    if let Some(name) = hosts.missing_printer() {
        return ImageError::Printer(name);
    }
    ImageError::Load(error)
}

/// An image that is ready to be loaded into many arenas of one thread. The arenas share the frozen values of the image, such as the
/// instructions of its code. See [`ragwort_types::gc::image::Template`].
pub struct Template(image::Template);

impl Template {
    /// Reads the image in `bytes`, which [`save`] wrote. `build` identifies the build. See [`stamp`]. `hosts` are the host functions that
    /// the image's code can call. `printers` are the printers that its interpolated strings use.
    pub fn new(build: &str, bytes: &[u8], hosts: impl IntoIterator<Item = &'static HostDef>, printers: impl IntoIterator<Item = &'static PrinterDef>) -> Result<Self, ImageError> {
        let hosts = Hosts::new(hosts).map_err(ImageError::SameHost)?.with_printers(printers);
        match image::Template::new(stamp(build), bytes, &kinds(), &hosts) {
            Ok(template) => Ok(Self(template)),
            Err(error) => Err(missing(&hosts, error)),
        }
    }

    /// Rebuilds the image's objects in the arena and returns the roots that the image was saved with. The arena must be new: a load into
    /// an arena that holds frozen values already fails. Each arena gets a hash seed of its own, as with [`load`].
    pub fn load<'gc>(&self, mc: &Mutation<'gc>) -> Result<Vec<Value<'gc>>, ImageError> {
        self.0.load(mc, &descs()).map_err(ImageError::Load)
    }

    /// Works like [`Template::load`], for an image that [`save_linked`] wrote. See [`image::Template::load_linked`].
    pub fn load_linked<'gc>(&self, mc: &Mutation<'gc>, links: &[Option<Exports<'_, 'gc>>], wanted: &[u32]) -> Result<Loaded<'gc>, ImageError> {
        self.0.load_linked(mc, &descs(), links, wanted).map_err(ImageError::Load)
    }

    /// Returns the number of frozen values that the arenas loading the template share.
    pub fn frozen_values(&self) -> usize {
        self.0.frozen_values()
    }
}

