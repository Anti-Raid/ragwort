//! The image metadata of the bytecode back end's objects. See [`ragwort_common_core::image`] for the objects that every back end
//! uses.
//!
//! - [`Vm::descs`]: Garbage collector descriptors for all VM object types.
//! - [`Vm::kinds`]: Registrations for frozen value types embedded within VM objects (such as compiled instruction buffers).
//! - [`SHAPE`]: the stamp of the wire shapes of the data in bytecode images.

use ragwort_common_types::gc::Desc;
use ragwort_common_types::gc::image::Kind;
use ragwort_common_types::wire::{Wire, mix};
use ragwort_common_core::failure::Failure;
use ragwort_common_core::syntax_case::{Item, Pattern, PatternShape, Repeat, Template, TemplateShape};
use ragwort_common_core::{MachineOp, PrinterDef, Request};

use crate::objects::Vm;
use crate::positions::Table;
use crate::{Capture, Clauses, GuardRange, Op};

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

impl Vm<'_> {
    /// Returns the slice of garbage collector descriptors ([`Desc`]) for all VM object types.
    /// They are the bytecode back end's own types: [`Common::descs`](ragwort_common_core::objects::Common::descs) has the others.
    pub fn descs() -> &'static [&'static Desc] {
        Vm::DESCS
    }

    /// Returns the list of [`Kind`] registrations for all frozen value types stored inside VM objects, excluding the module interface (which is defined by the compiler).
    /// They are the bytecode back end's own: [`Common::kinds`](ragwort_common_core::objects::Common::kinds) has the others.
    pub fn kinds() -> Vec<Kind> {
        vec![
            Kind::of::<Box<[Op]>>(),
            Kind::of::<Box<[Capture]>>(),
            Kind::of::<Box<[GuardRange]>>(),
            Kind::of::<Clauses>(),
            Kind::of::<Table>(),
        ]
    }
}
