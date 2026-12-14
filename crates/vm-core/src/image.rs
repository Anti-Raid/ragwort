//! Defines the metadata and registries required to serialize and deserialize VM objects in heap images (see [`ragwort_types::gc::image`]).
//!
//! - [`Vm::descs`]: Garbage collector descriptors for all VM object types.
//! - [`Vm::kinds`]: Registrations for frozen value types embedded within VM objects (such as compiled instruction buffers).
//! - [`Registry`]: the printers that code in a loaded image refers to. An image names each by its name, and the loader finds it
//!   again in the registry. An instruction holds an intrinsic by its number, so the stamp of an image covers the intrinsics.

use std::cell::RefCell;

use ragwort_types::gc::Desc;
use ragwort_types::gc::image::Kind;
use ragwort_types::wire::{Malformed, Reader, Wire, Writer, mix, shape_of};

use crate::objects::Vm;
use crate::syntax_case::{Item, Pattern, PatternShape, Repeat, Template, TemplateShape};
use crate::failure::Failure;
use crate::positions::Table;
use crate::{Capture, Clauses, GuardRange, MachineOp, Op, PrinterDef, Request};

/// A combined hash of the serialized layout (wire shape) of all VM structures, used as a schema stamp to validate image compatibility upon loading.
pub const SHAPE: u64 = {
    let shapes = [
        Op::SHAPE,
        MachineOp::SHAPE,
        Request::SHAPE,
        Capture::SHAPE,
        GuardRange::SHAPE,
        Clauses::SHAPE,
        Failure::SHAPE,
        Table::SHAPE,
        <&'static PrinterDef>::SHAPE,
        PatternShape::SHAPE,
        Pattern::SHAPE,
        Repeat::SHAPE,
        TemplateShape::SHAPE,
        Template::SHAPE,
        Item::SHAPE,
    ];
    let (mut shape, mut i) = (0, 0);
    while i < shapes.len() {
        shape = mix(shape, shapes[i]);
        i += 1;
    }
    shape
};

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

impl Vm<'_> {
    /// Returns the slice of garbage collector descriptors ([`Desc`]) for all VM object types.
    pub fn descs() -> &'static [&'static Desc] {
        Vm::DESCS
    }

    /// Returns the list of [`Kind`] registrations for all frozen value types stored inside VM objects, excluding the module interface (which is defined by the compiler).
    pub fn kinds() -> Vec<Kind> {
        vec![
            Kind::of::<Box<[Op]>>(),
            Kind::of::<Box<[Capture]>>(),
            Kind::of::<Box<[GuardRange]>>(),
            Kind::of::<Clauses>(),
            Kind::of::<&'static PrinterDef>(),
            Kind::of::<Failure>(),
            Kind::of::<Table>(),
            Kind::of::<Box<PatternShape>>(),
            Kind::of::<Box<TemplateShape>>(),
        ]
    }
}
