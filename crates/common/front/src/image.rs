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
//! Every function also takes the object types of the back end that made the image ([`Types`]).
//!
//! ```text
//! let bytes = arena.mutate(|mc| image::save(mc, &types, BUILD, &[symbols, scheme, library]))?;
//! // In another arena, or another run of the program:
//! let roots = arena.mutate(|mc| image::load(mc, &types, BUILD, &bytes, PRINTERS.iter().copied()))?;
//! ```
//!
//! # Many arenas
//!
//! A program that makes many arenas with the same modules makes a [`Template`] of the image once, and loads the template into each arena.
//! The arenas then share the instructions and the other read-only data of the modules, and each holds only its own objects.
//!
//! ```text
//! let template = image::Template::new(&types, BUILD, CALLABLE, &bytes, PRINTERS.iter().copied())?;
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
//! - An image's code calls intrinsics by their numbers. The stamp covers their names, so an image loads only in a build with the same
//!   intrinsics. See [`stamp`].
//! - An image must be one that the program itself wrote, because an image is trusted. See [`ragwort_common_types::gc::image`].

use crate::Callable;
use crate::module::INTERFACE;
use ragwort_common_types::gc::image::{self, Exports, Kind, Known, LoadError, Loaded, SaveError, Saved};
use ragwort_common_types::gc::{Desc, Mutation, Value};
use ragwort_common_types::wire::{mix, shape_of};
use ragwort_common_core::PrinterDef;
use ragwort_common_core::image::Registry;
use ragwort_common_core::objects::Common;

/// The reason an image could not be loaded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImageError {
    Load(LoadError),
    /// The image's code uses the printer with this name, and that printer is not among the printers given to [`load`].
    Printer(String),
    /// The image's code calls host calls that the runtime lacks. The runtime's host calls must start with the image's, in the
    /// same order.
    Hosts,
}

/// The names of the host calls that an image's code calls, which the image holds before its objects. Code numbers its host
/// calls by position, so a runtime whose host calls start with these runs it.
struct HostNames<'a> {
    names: Vec<&'a str>,
    /// The image after the names.
    image: &'a [u8],
}

impl<'a> HostNames<'a> {
    /// Returns `image` with the names of the host calls of `callable` before it.
    fn write(callable: Callable, image: Vec<u8>) -> Vec<u8> {
        let names = callable.names();
        let mut bytes = Vec::with_capacity(image.len() + 4 + 8 * names.len());
        bytes.extend_from_slice(&(names.len() as u32).to_le_bytes());
        for name in names {
            bytes.extend_from_slice(&(name.len() as u32).to_le_bytes());
            bytes.extend_from_slice(name.as_bytes());
        }
        bytes.extend_from_slice(&image);
        bytes
    }

    /// Reads the names at the start of `bytes`, which [`HostNames::write`] wrote.
    fn read(bytes: &'a [u8]) -> Result<Self, ImageError> {
        let malformed = ImageError::Load(LoadError::Malformed);
        let mut rest = bytes;
        let count = HostNames::length(&mut rest).ok_or(malformed.clone())?;
        // Each name takes at least its length, so a count past that is malformed and reserves nothing.
        let mut names = Vec::with_capacity(count.min(rest.len() / 4));
        for _ in 0..count {
            let length = HostNames::length(&mut rest).ok_or(malformed.clone())?;
            let (name, after) = rest.split_at_checked(length).ok_or(malformed.clone())?;
            names.push(std::str::from_utf8(name).map_err(|_| malformed.clone())?);
            rest = after;
        }
        Ok(HostNames { names, image: rest })
    }

    /// Reads a length from the start of `rest`, and moves past it.
    fn length(rest: &mut &'a [u8]) -> Option<usize> {
        let (length, after) = rest.split_first_chunk::<4>()?;
        *rest = after;
        usize::try_from(u32::from_le_bytes(*length)).ok()
    }

    /// Checks that a runtime with the host calls `callable` runs the image's code.
    fn check(&self, callable: Callable) -> Result<(), ImageError> {
        if callable.starts_with(&self.names) {
            Ok(())
        } else {
            Err(ImageError::Hosts)
        }
    }
}

/// The object types of a back end that its images hold, besides the types that every back end shares. See
/// [`BackendCompile::image_types`](crate::BackendCompile::image_types).
#[derive(Clone, Default)]
pub struct Types {
    /// The collector's descriptors of the back end's own object types.
    pub descs: Vec<&'static Desc>,
    /// The kinds of the frozen values in those objects.
    pub kinds: Vec<Kind>,
    /// A hash of the wire shapes of the back end's saved data, such as its instructions.
    pub shape: u64,
}

impl Types {
    /// Returns the descriptors of every type that an image of the back end holds.
    fn descs(&self) -> Vec<&'static Desc> {
        let mut descs = image::descs();
        descs.extend(Common::descs());
        descs.extend(&self.descs);
        descs
    }

    /// Returns the kinds of every frozen value that an image of the back end holds.
    fn kinds(&self) -> Vec<Kind> {
        let mut kinds = image::KINDS.to_vec();
        kinds.extend(Common::kinds());
        kinds.extend(self.kinds.iter().copied());
        kinds.push(INTERFACE);
        kinds
    }
}

/// Returns the stamp that identifies the images of a build. It combines `build` with the shape of every type that an image saves,
/// and the names of the intrinsics in order. `build` identifies the source of the build, as `ragwort_modules_core::image::BUILD` does.
/// `types` are the back end's own types.
///
/// The shapes alone are not enough. Two builds can lay out saved data in the same way and still differ in what an image means.
/// `build` does not cover the program that ragwort is built into. If that program changes what its host functions do,
/// it must keep its old and new images apart itself.
pub fn stamp(types: &Types, build: &str) -> u64 {
    let shape = mix(image::shape(&types.descs(), &types.kinds()), types.shape);
    mix(mix(shape, ragwort_common_intrinsics::stamp()), shape_of(build))
}

/// Serializes every object reachable from `roots` into bytes that [`load`] accepts. Run a collection first, so that dead objects are not saved.
/// `build` identifies the build, and `callable` the host calls that its code calls. The image holds their names, in order: it
/// loads beside host calls that start with them.
pub fn save<'gc>(mc: &Mutation<'gc>, types: &Types, build: &str, callable: Callable, roots: &[Value<'gc>]) -> Result<Vec<u8>, SaveError> {
    Ok(HostNames::write(callable, image::save(mc, stamp(types, build), roots, &types.kinds())?))
}

/// Works like [`save`], for an image that builds on images saved earlier. See [`image::save_linked`].
pub fn save_linked<'gc>(mc: &Mutation<'gc>, types: &Types, build: &str, callable: Callable, roots: &[Value<'gc>], known: &Known) -> Result<Saved<'gc>, SaveError> {
    let mut saved = image::save_linked(mc, stamp(types, build), roots, &types.kinds(), known)?;
    saved.bytes = HostNames::write(callable, saved.bytes);
    Ok(saved)
}

/// Deserializes the image in `bytes` into the arena and returns the roots that the image was
/// saved with. `build` identifies the build, and `callable` the host calls of the runtime. They must start with the host calls
/// that the image was saved with. `printers` are the printers that its interpolated strings use.
///
/// The arena hashes with its own seed, which is random in a new arena. The image holds no seed, so two arenas that load one image do
/// not share one.
pub fn load<'gc>(
    mc: &Mutation<'gc>,
    types: &Types,
    build: &str,
    callable: Callable,
    bytes: &[u8],
    printers: impl IntoIterator<Item = &'static PrinterDef>,
) -> Result<Vec<Value<'gc>>, ImageError> {
    let hosts = HostNames::read(bytes)?;
    hosts.check(callable)?;
    let registry = Registry::new().with_printers(printers);
    let opened = match image::open(stamp(types, build), hosts.image, &types.kinds(), &registry) {
        Ok(opened) => opened,
        Err(error) => return Err(missing(&registry, error)),
    };
    unnamed(opened.named())?;
    opened.load(mc, &types.descs()).map_err(|error| missing(&registry, error))
}

/// Checks that the image names no builtin struct. An image holds the type of a builtin struct as its id. No struct is declared
/// until host calls replace intrinsic groups, so an image that holds one does not load.
fn unnamed(named: &[u64]) -> Result<(), ImageError> {
    if named.is_empty() {
        Ok(())
    } else {
        Err(ImageError::Load(LoadError::Unnamed))
    }
}

/// Returns the error for a load that failed with `error`. It names the printer that `registry` lacked, if one was missing.
fn missing(registry: &Registry, error: LoadError) -> ImageError {
    if let Some(name) = registry.missing_printer() {
        return ImageError::Printer(name);
    }
    ImageError::Load(error)
}

/// An image that is ready to be loaded into many arenas of one thread. The arenas share the frozen values of the image, such as the
/// instructions of its code. See [`ragwort_common_types::gc::image::Template`].
pub struct Template {
    image: image::Template,
    /// The descriptors of the types that the image holds.
    descs: Vec<&'static Desc>,
}

impl Template {
    /// Reads the image in `bytes`, which [`save`] wrote. `build` identifies the build. See [`stamp`].
    /// `callable` are the host calls of the runtime, as for [`load`].
    /// `printers` are the printers that its interpolated strings use.
    pub fn new(types: &Types, build: &str, callable: Callable, bytes: &[u8], printers: impl IntoIterator<Item = &'static PrinterDef>) -> Result<Self, ImageError> {
        let hosts = HostNames::read(bytes)?;
        hosts.check(callable)?;
        let registry = Registry::new().with_printers(printers);
        match image::Template::new(stamp(types, build), hosts.image, &types.kinds(), &registry) {
            Ok(image) => {
                unnamed(image.named())?;
                Ok(Self { image, descs: types.descs() })
            }
            Err(error) => Err(missing(&registry, error)),
        }
    }

    /// Rebuilds the image's objects in the arena and returns the roots that the image was saved with. The arena must be new: a load into
    /// an arena that holds frozen values already fails. Each arena gets a hash seed of its own, as with [`load`].
    pub fn load<'gc>(&self, mc: &Mutation<'gc>) -> Result<Vec<Value<'gc>>, ImageError> {
        self.image.load(mc, &self.descs).map_err(ImageError::Load)
    }

    /// Works like [`Template::load`], for an image that [`save_linked`] wrote. See [`image::Template::load_linked`].
    pub fn load_linked<'gc>(&self, mc: &Mutation<'gc>, links: &[Option<Exports<'_, 'gc>>], wanted: &[u32]) -> Result<Loaded<'gc>, ImageError> {
        self.image.load_linked(mc, &self.descs, links, wanted).map_err(ImageError::Load)
    }

    /// Returns the number of frozen values that the arenas loading the template share.
    pub fn frozen_values(&self) -> usize {
        self.image.frozen_values()
    }
}
