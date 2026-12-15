//! The layout facts of the bytecode back end: the kinds of its objects.

use ragwort_common_core::kind::Kind;
use ragwort_common_core::layout::kind_of_type_in;

use crate::kind::BYTECODE_KINDS;
use crate::objects;

#[cfg(test)]
#[path = "tests/layout.rs"]
mod tests;

/// Every type number from this one up has this one's kind: the VM's own types end below it.
pub const KIND_TYPES: u16 = objects::Vm::END;

/// Returns the kind of an object of type `number`.
pub fn kind_of_type(number: u16) -> Kind {
    kind_of_type_in(number, &BYTECODE_KINDS)
}
