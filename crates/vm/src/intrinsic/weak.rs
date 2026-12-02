//! Weak references and ephemeron tables. Neither keeps what it refers to alive.
//!
//! - A weak reference holds one value. `weak/upgrade` returns it, or `#nil` once a collection has freed it.
//! - An ephemeron table maps keys to values, comparing keys by identity. An entry stays while its key is alive. Its value does not
//!   keep the key alive, even if the value refers to the key.
//! - A value that is not an object, such as a fixnum, never dies. So a weak reference to it always upgrades, and an entry with it as
//!   its key stays until it is deleted.
//!
//! The entries of an ephemeron table are in no particular order. `ephemeron-table->vector` lists the entries alive when it is
//! called. The vector holds them, so they stay alive while it is used.

use ragwort_types::gc::table::{Ephemerons, Table};
use ragwort_types::gc::{Mutation, Value};
use ragwort_types::vector::Vectors;

use crate::objects::{self, EphemeronTableFields, WeakRefFields};
use crate::op::Fuel;
use crate::{Fault, equal};

use super::{Intrinsic, Operands, boolean, made};

impl Intrinsic {
    /// Evaluates a weak reference or ephemeron table intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn weak<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            Intrinsic::MakeWeak => made(mc, fuel, make_weak(mc, operands.get(0))?),
            Intrinsic::WeakUpgrade => upgrade(mc, operands.get(0))?,
            Intrinsic::MakeEphemeronTable => {
                let table = Table::<Ephemerons>::new_eq(mc)?;
                made(mc, fuel, Value::object(mc, objects::EphemeronTable::new(mc, Some(table.head()))?))
            }
            Intrinsic::EphemeronTableRef => table_of(mc, operands.get(0))?.get_eq(mc, operands.get(1))?.unwrap_or(operands.get(2)),
            Intrinsic::EphemeronTableSet => {
                table_of(mc, operands.get(0))?.insert_eq(mc, operands.get(1), operands.get(2))?;
                made(mc, fuel, Value::VOID)
            }
            Intrinsic::EphemeronTableDelete => boolean(table_of(mc, operands.get(0))?.remove_eq(mc, operands.get(1))?.is_some()),
            Intrinsic::EphemeronTableHas => boolean(table_of(mc, operands.get(0))?.get_eq(mc, operands.get(1))?.is_some()),
            Intrinsic::EphemeronTableLength => {
                // Counting reads every slot.
                let table = table_of(mc, operands.get(0))?;
                fuel.spend(table.capacity(mc) as u64 / equal::PER_FUEL)?;
                Value::fixnum(table.count(mc) as i64).expect("lengths are fixnums")
            }
            Intrinsic::EphemeronTableToVector => {
                let table = table_of(mc, operands.get(0))?;
                fuel.spend(table.capacity(mc) as u64 / equal::PER_FUEL)?;
                let count = table.count(mc);
                let vector = Vectors::new(mc).make(2 * count, Value::VOID)?;
                let items = vector.items(mc);
                for (position, (key, value)) in table.entries(mc).take(count).enumerate() {
                    items.set(mc, 2 * position, key);
                    items.set(mc, 2 * position + 1, value);
                }
                made(mc, fuel, vector.value(mc))
            }
            _ => unreachable!("{self:?} isn't a weak reference or ephemeron table procedure"),
        })
    }
}

/// Returns a new weak reference to `value`. An object is held weakly. Any other value never dies, so it is held as it is.
fn make_weak<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let weak = if value.object_parts().is_some() {
        objects::WeakRef::new(mc, (Some(value), objects::HELD), Value::FALSE)?
    } else {
        objects::WeakRef::new(mc, (None, 0), value)?
    };
    Ok(Value::object(mc, weak))
}

/// Returns the value of the weak reference `weak`, or `#nil` if it held an object that has died.
fn upgrade<'gc>(mc: &Mutation<'gc>, weak: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let weak = weak.downcast::<objects::WeakRef>(mc).ok_or(Fault::WrongType)?;
    Ok(match weak.target(mc) {
        (Some(target), _) => target,
        (None, objects::HELD) => Value::NIL,
        (None, _) => weak.value(mc),
    })
}

/// Returns the table of the ephemeron table `value`.
fn table_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Table<'gc, Ephemerons>, Fault> {
    let table = value.downcast::<objects::EphemeronTable>(mc).ok_or(Fault::WrongType)?;
    table.table(mc).map(Table::of).ok_or(Fault::Malformed)
}
