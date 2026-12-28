use ragwort_common_types::equal::{Content, Equality as Shared};
use ragwort_common_types::gc::{Mutation, Value};

use crate::Fault;
use crate::objects::{self, BoxFields};

/// The number of value comparisons performed by `equal?` per unit of VM fuel consumed.
pub const PER_FUEL: u64 = 1024;

/// The units of work that one step of a walk over a task's prompts, marks, winders or frames counts as. A script decides how
/// long those lists are, so eight steps cost one unit of fuel. See [`Mutation::spend_work`].
pub const STEP_WORK: u64 = PER_FUEL / 8;

/// The VM's objects that `equal?` compares by content: boxes.
#[derive(Clone, Copy)]
pub struct VmContent;

impl Content for VmContent {
    fn shape<'gc>(self, mc: &Mutation<'gc>, value: Value<'gc>) -> Option<(u64, usize)> {
        value.downcast::<objects::Box>(mc)?;
        Some((0, 1))
    }

    fn item<'gc>(self, mc: &Mutation<'gc>, value: Value<'gc>, _index: usize) -> Value<'gc> {
        match value.downcast::<objects::Box>(mc) {
            Some(cell) => cell.value(mc),
            None => value,
        }
    }
}

/// The `eqv?` and `equal?` comparisons: `Equality(mc).eqv_charged(left, right)`.
#[derive(Clone, Copy)]
pub struct Equality<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Equality<'_, 'gc> {
    /// Compares as [`eqv`](ragwort_common_types::equal::Equality::eqv) does, and counts the digits of bignums it reads as work. Fails with
    /// [`Fault::OutOfFuel`] when the work allowance is spent. See [`Mutation::spend_work`].
    #[inline]
    pub fn eqv_charged(self, left: Value<'gc>, right: Value<'gc>) -> Result<bool, Fault> {
        Ok(Shared(self.0).eqv_charged(left, right)?)
    }

    /// See [`ragwort_common_types::equal::Equality::by_word`].
    #[inline]
    pub fn by_word(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool> {
        Shared(self.0).by_word(left, right)
    }

    /// Implements Scheme `equal?` with cycle detection and bounded fuel consumption. See
    /// [`ragwort_common_types::equal::Equality::equal`]; boxes compare by content.
    ///
    /// Raises [`Fault::OutOfFuel`] if comparison steps exceed `most`.
    pub fn equal(self, left: Value<'gc>, right: Value<'gc>, most: u64) -> Result<(bool, u64), Fault> {
        Ok(Shared(self.0).equal(VmContent, left, right, most)?)
    }
}
