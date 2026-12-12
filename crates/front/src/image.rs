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
//! let bytes = arena.mutate(|mc| image::save(mc, BUILD, GROUPS, &[symbols, scheme, library]))?;
//! // In another arena, or another run of the program:
//! let roots = arena.mutate(|mc| image::load(mc, BUILD, GROUPS, &bytes, PRINTERS.iter().copied()))?;
//! ```
//!
//! # Many arenas
//!
//! A program that makes many arenas with the same modules makes a [`Template`] of the image once, and loads the template into each arena.
//! The arenas then share the instructions and the other read-only data of the modules, and each holds only its own objects.
//!
//! ```text
//! let template = image::Template::new(BUILD, GROUPS, &bytes, PRINTERS.iter().copied())?;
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
//! - An image's code calls the operations of intrinsic groups by their numbers. An image loads only for a machine whose first groups are
//!   the groups it was saved for. See [`stamp_for`].
//! - An image must be one that the program itself wrote, because an image is trusted. See [`ragwort_types::gc::image`].

use crate::module::INTERFACE;
use ragwort_types::gc::image::{self, Exports, Kind, Known, LoadError, Loaded, SaveError, Saved};
use ragwort_types::gc::{Desc, Mutation, Value};
use ragwort_types::wire::{mix, shape_of};
use ragwort_vm_core::{Fault, IntrinsicTable, Groups, PrinterDef};
use ragwort_vm_core::structs::{BuiltinStruct, Structs};
use ragwort_vm_core::image::Registry;

/// The reason an image could not be loaded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImageError {
    Load(LoadError),
    /// The image's code calls an intrinsic operation, named `group/name`, that is not in the groups given to [`load`].
    Intrinsic(String),
    /// The image's code uses the printer with this name, and that printer is not among the printers given to [`load`].
    Printer(String),
}

fn descs() -> Vec<&'static Desc> {
    let mut descs = image::descs();
    descs.extend(ragwort_vm_core::objects::Vm::descs());
    descs
}

fn kinds() -> Vec<Kind> {
    let mut kinds = image::KINDS.to_vec();
    kinds.extend(ragwort_vm_core::objects::Vm::kinds());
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
    let shape = mix(image::shape(&descs(), &kinds()), ragwort_vm_core::image::SHAPE);
    mix(shape, shape_of(build))
}

/// Returns the stamp of the images of a build whose code runs in machines with the intrinsic groups `groups`. It adds the name of each
/// group and the names, arities and kinds of its operations to [`stamp`]. It also adds the number of a group that declares
/// structs, and their names, flags and fields: compiled code holds the positions of the fields. Without groups, it is the stamp
/// of the build.
pub fn stamp_for(build: &str, groups: Groups) -> u64 {
    let mut stamp = stamp(build);
    for table in groups.iter() {
        stamp = with_group(stamp, table);
    }
    stamp
}

/// Adds the group of `table` to `stamp`.
fn with_group(stamp: u64, table: &IntrinsicTable) -> u64 {
    let mut stamp = mix(stamp, shape_of(table.name));
    for op in table.ops {
        stamp = mix(mix(stamp, shape_of(op.name)), mix(op.arity as u64, u64::from(op.calls())));
    }
    for declared in table.structs {
        stamp = mix(mix(stamp, declared.id()), mix(shape_of(declared.name), u64::from(declared.flags.bits())));
        // Compiled code calls the constructor of a struct by its index.
        if let Some(op) = declared.constructor() {
            stamp = mix(stamp, u64::from(op) + 1);
        }
        for field in declared.fields {
            stamp = mix(stamp, mix(shape_of(field.name), u64::from(field.flags.bits())));
        }
    }
    stamp
}

/// Returns the stamp that the image in `bytes` is loaded with, for a machine with the groups `groups`. It is the stamp for the first
/// groups of `groups` that the image was saved for. If no first groups match, it is the stamp for all of them, and the load fails.
fn stamp_in(build: &str, groups: Groups, bytes: &[u8]) -> u64 {
    let found = image::stamp_of(bytes);
    let mut stamp = stamp(build);
    for table in groups.iter() {
        if found == Some(stamp) {
            return stamp;
        }
        stamp = with_group(stamp, table);
    }
    stamp
}

/// Serializes every object reachable from `roots` into bytes that [`load`] accepts. Run a collection first, so that dead objects are not saved.
/// `build` identifies the build. `groups` are the intrinsic groups of the machines that run its code. See [`stamp_for`].
pub fn save<'gc>(mc: &Mutation<'gc>, build: &str, groups: Groups, roots: &[Value<'gc>]) -> Result<Vec<u8>, SaveError> {
    image::save(mc, stamp_for(build, groups), roots, &kinds())
}

/// Works like [`save`], for an image that builds on images saved earlier. See [`image::save_linked`].
pub fn save_linked<'gc>(mc: &Mutation<'gc>, build: &str, groups: Groups, roots: &[Value<'gc>], known: &Known) -> Result<Saved<'gc>, SaveError> {
    image::save_linked(mc, stamp_for(build, groups), roots, &kinds(), known)
}

/// Deserializes the image in `bytes` into the arena and returns the roots that the image was
/// saved with. `build` identifies the build. See [`stamp`]. `groups` are the intrinsic groups of the machines that run the image's code.
/// `printers` are the printers that its interpolated strings use.
///
/// The arena hashes with its own seed, which is random in a new arena. The image holds no seed, so two arenas that load one image do
/// not share one.
pub fn load<'gc>(
    mc: &Mutation<'gc>,
    build: &str,
    groups: Groups,
    bytes: &[u8],
    printers: impl IntoIterator<Item = &'static PrinterDef>,
) -> Result<Vec<Value<'gc>>, ImageError> {
    let registry = Registry::new(groups).with_printers(printers);
    // The image is checked before the arena gets the types of its builtin structs.
    let opened = match image::open(stamp_in(build, groups, bytes), bytes, &kinds(), &registry) {
        Ok(opened) => opened,
        Err(error) => return Err(missing(&registry, error)),
    };
    declare(mc, groups, opened.named())?;
    opened.load(mc, &descs()).map_err(|error| missing(&registry, error))
}

/// Makes the arena's type objects of the builtin structs with the ids `named`, where the arena has none yet. An image holds the
/// type of a builtin struct as its id, and the loader looks the type up in the arena.
fn declare(mc: &Mutation<'_>, groups: Groups, named: &[u64]) -> Result<(), ImageError> {
    for &id in named {
        let declared = declared_by(groups, id)?;
        match Structs(mc).builtin(declared) {
            Ok(_) => {}
            Err(Fault::OutOfMemory) => return Err(ImageError::Load(LoadError::OutOfMemory)),
            Err(_) => return Err(ImageError::Load(LoadError::Unnamed)),
        }
    }
    Ok(())
}

/// Returns the builtin struct with the id `id` that a group of `groups` declares.
fn declared_by(groups: Groups, id: u64) -> Result<&'static BuiltinStruct, ImageError> {
    for table in groups.iter() {
        for declared in table.structs {
            if declared.id() == id {
                return Ok(declared);
            }
        }
    }
    Err(ImageError::Load(LoadError::Unnamed))
}

/// Returns the error for a load that failed with `error`. It names the intrinsic operation or printer that `registry` lacked, if one was
/// missing.
fn missing(registry: &Registry, error: LoadError) -> ImageError {
    if let Some(name) = registry.missing() {
        return ImageError::Intrinsic(name);
    }
    if let Some(name) = registry.missing_printer() {
        return ImageError::Printer(name);
    }
    ImageError::Load(error)
}

/// An image that is ready to be loaded into many arenas of one thread. The arenas share the frozen values of the image, such as the
/// instructions of its code. See [`ragwort_types::gc::image::Template`].
pub struct Template {
    image: image::Template,
    /// The groups that declare the builtin structs of the image.
    groups: Groups,
}

impl Template {
    /// Reads the image in `bytes`, which [`save`] wrote. `build` identifies the build. See [`stamp`]. `groups` are the intrinsic groups of
    /// the machines that run the image's code. `printers` are the printers that its interpolated strings use.
    pub fn new(build: &str, groups: Groups, bytes: &[u8], printers: impl IntoIterator<Item = &'static PrinterDef>) -> Result<Self, ImageError> {
        let registry = Registry::new(groups).with_printers(printers);
        match image::Template::new(stamp_in(build, groups, bytes), bytes, &kinds(), &registry) {
            Ok(image) => {
                // A struct that no group declares fails here, and not in each load.
                for &id in image.named() {
                    declared_by(groups, id)?;
                }
                Ok(Self { image, groups })
            }
            Err(error) => Err(missing(&registry, error)),
        }
    }

    /// Rebuilds the image's objects in the arena and returns the roots that the image was saved with. The arena must be new: a load into
    /// an arena that holds frozen values already fails. Each arena gets a hash seed of its own, as with [`load`].
    pub fn load<'gc>(&self, mc: &Mutation<'gc>) -> Result<Vec<Value<'gc>>, ImageError> {
        declare(mc, self.groups, self.image.named())?;
        self.image.load(mc, &descs()).map_err(ImageError::Load)
    }

    /// Works like [`Template::load`], for an image that [`save_linked`] wrote. See [`image::Template::load_linked`].
    pub fn load_linked<'gc>(&self, mc: &Mutation<'gc>, links: &[Option<Exports<'_, 'gc>>], wanted: &[u32]) -> Result<Loaded<'gc>, ImageError> {
        declare(mc, self.groups, self.image.named())?;
        self.image.load_linked(mc, &descs(), links, wanted).map_err(ImageError::Load)
    }

    /// Returns the number of frozen values that the arenas loading the template share.
    pub fn frozen_values(&self) -> usize {
        self.image.frozen_values()
    }
}

