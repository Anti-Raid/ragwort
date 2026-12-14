//! The kinds of the bytecode back end's values. See [`kind_of`].

use ragwort_common_types::gc::Value;
use ragwort_common_core::kind::Kind;
use ragwort_common_core::objects::Common;

use crate::objects::{self, Vm};

/// The kinds of the bytecode back end's object types, from [`Common::BASE`] to [`Vm::END`].
pub static BYTECODE_KINDS: [Kind; (Vm::END - Common::BASE) as usize] = bytecode_table();

/// Returns the kind of `value` in the bytecode back end, whose object kinds are [`BYTECODE_KINDS`].
#[inline]
pub fn kind_of(value: Value<'_>) -> Kind {
    Kind::of_in(value, &BYTECODE_KINDS)
}

/// Returns the kinds of the bytecode back end's object types.
const fn bytecode_table<const N: usize>() -> [Kind; N] {
    let mut table = Kind::object_table::<N>();
    table = Kind::set_object::<objects::Closure, N>(table, Kind::Procedure);
    table = Kind::set_object::<objects::Continuation, N>(table, Kind::Procedure);
    table = Kind::set_object::<objects::Task, N>(table, Kind::Coroutine);
    table
}
