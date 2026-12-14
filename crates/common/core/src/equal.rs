use ragwort_common_types::equal::{Content, Equality as Shared};
use ragwort_common_types::gc::{Mutation, Value};

use crate::Fault;
use crate::objects::{self, BoxFields, StructFields};
use crate::structs::{Structs, TypeFlags};

/// The number of value comparisons performed by `equal?` per unit of VM fuel consumed.
pub const PER_FUEL: u64 = 1024;

/// The units of work that one step of a walk over a task's prompts, marks, winders or frames counts as. A script decides how
/// long those lists are, so eight steps cost one unit of fuel. See [`Mutation::spend_work`].
pub const STEP_WORK: u64 = PER_FUEL / 8;

/// The VM's objects that `equal?` compares by content: boxes, and structs whose type is not an identity type.
#[derive(Clone, Copy)]
pub struct VmContent;

impl Content for VmContent {
    fn shape<'gc>(self, mc: &Mutation<'gc>, value: Value<'gc>) -> Option<(u64, usize)> {
        // Struct instances belonging to an identity type compare `equal?` strictly by pointer identity (`eq?`).
        if let Some(made) = value.downcast::<objects::Struct>(mc) {
            let kind = made.kind(mc)?;
            if Structs(mc).type_flags(kind).contains(TypeFlags::IDENTITY) {
                return None;
            }
            return Some((Value::object(mc, kind).to_bits(), made.items(mc).len()));
        }
        value.downcast::<objects::Box>(mc)?;
        Some((0, 1))
    }

    fn item<'gc>(self, mc: &Mutation<'gc>, value: Value<'gc>, index: usize) -> Value<'gc> {
        if let Some(made) = value.downcast::<objects::Struct>(mc) {
            return made.items(mc).get(index);
        }
        match value.downcast::<objects::Box>(mc) {
            Some(cell) => cell.value(mc),
            None => value,
        }
    }
}

/// The `eqv?` and `equal?` comparisons: `Equality(mc).eqv(left, right)`.
#[derive(Clone, Copy)]
pub struct Equality<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Equality<'_, 'gc> {
    /// Implements Scheme `eqv?`: returns `true` if `left` and `right` are identical values/objects, or numbers with equal value and identical exactness.
    #[inline]
    pub fn eqv(self, left: Value<'gc>, right: Value<'gc>) -> bool {
        Shared(self.0).eqv(left, right)
    }

    /// Compares as [`Equality::eqv`] does, and counts the digits of bignums it reads as work. Fails with
    /// [`Fault::OutOfFuel`] when the work allowance is spent. See [`Mutation::spend_work`].
    #[inline]
    pub fn eqv_charged(self, left: Value<'gc>, right: Value<'gc>) -> Result<bool, Fault> {
        Ok(Shared(self.0).eqv_charged(left, right)?)
    }

    /// Implements Scheme `equal?` with cycle detection and bounded fuel consumption. See
    /// [`ragwort_common_types::equal::Equality::equal`]; boxes and non-identity structs compare by content.
    ///
    /// Raises [`Fault::OutOfFuel`] if comparison steps exceed `most`.
    pub fn equal(self, left: Value<'gc>, right: Value<'gc>, most: u64) -> Result<(bool, u64), Fault> {
        Ok(Shared(self.0).equal(VmContent, left, right, most)?)
    }
}
