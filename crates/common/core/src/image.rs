//! Defines the metadata and registries required to serialize and deserialize VM objects in heap images (see [`ragwort_common_types::gc::image`]).
//!
//! - [`Common::descs`] and [`Common::kinds`]: the garbage collector descriptors and the frozen value types of the objects that
//!   every back end uses. The bytecode back end's own are in `ragwort_bytecode_core::image`.
//! - [`Registry`]: the printers that code in a loaded image refers to. An image names each by its name, and the loader finds it
//!   again in the registry. An instruction holds an intrinsic by its number, so the stamp of an image covers the intrinsics.

use std::cell::RefCell;

use ragwort_common_types::gc::Desc;
use ragwort_common_types::gc::image::Kind;
use ragwort_common_types::wire::{Malformed, Reader, Wire, Writer, shape_of};

use crate::objects::Common;
use crate::syntax_case::{PatternShape, TemplateShape};
use crate::failure::Failure;
use crate::PrinterDef;

/// What the code of a loaded image may refer to: the printers of its interpolated strings. The image [`Reader`] resolves
/// references by name against it.
pub struct Registry {
    printers: Vec<&'static PrinterDef>,
    missing_printer: RefCell<Option<String>>,
}

impl Default for Registry {
    fn default() -> Self {
        Self::new()
    }
}

impl Registry {
    /// Creates a registry with no printer.
    pub fn new() -> Self {
        Self { printers: Vec::new(), missing_printer: RefCell::new(None) }
    }

    /// Adds `printers` to the registry. Code in the image can use them for interpolated strings. If two have the same name, the first is used.
    pub fn with_printers(mut self, printers: impl IntoIterator<Item = &'static PrinterDef>) -> Self {
        self.printers.extend(printers);
        self
    }

    /// Returns the name of the printer that the image's code uses and the registry lacks, if there is one.
    pub fn missing_printer(&self) -> Option<String> {
        self.missing_printer.borrow().clone()
    }
}

/// Serializes a printer by its name. When deserialized, the name must match a printer registered in [`Registry`].
impl Wire for &'static PrinterDef {
    const SHAPE: u64 = shape_of("PrinterDef name");

    fn write(&self, out: &mut Writer) {
        out.bytes(self.name.as_bytes());
    }

    fn read(input: &mut Reader<'_>) -> Result<Self, Malformed> {
        let name = std::str::from_utf8(input.bytes()?).map_err(|_| Malformed)?;
        let registry = input.context::<Registry>()?;
        let found = registry.printers.iter().find(|printer| printer.name == name).copied();
        if found.is_none() {
            registry.missing_printer.borrow_mut().get_or_insert_with(|| name.to_string());
        }
        found.ok_or(Malformed)
    }
}

impl Common<'_> {
    /// Returns the garbage collector descriptors ([`Desc`]) of the [`Common`] object types.
    pub fn descs() -> &'static [&'static Desc] {
        Common::DESCS
    }

    /// Returns the [`Kind`] registrations of the frozen value types stored inside [`Common`] objects.
    pub fn kinds() -> Vec<Kind> {
        vec![
            Kind::of::<&'static PrinterDef>(),
            Kind::of::<Failure>(),
            Kind::of::<Box<PatternShape>>(),
            Kind::of::<Box<TemplateShape>>(),
        ]
    }
}
