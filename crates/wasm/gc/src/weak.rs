//! Weak references and ephemeron tables, as in the VM's `scheme/weak` library.

use ragwort_common_types::gc::table::{Ephemerons, Table};
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::vector::Vectors;
use ragwort_common_core::objects::{self, EphemeronTableFields, WeakRefFields};

use crate::control::type_tag_of;
use crate::{
    ERR_NOT_FOUND, ERR_OUT_OF_BOUNDS, ERR_TYPE, OK, SMALL, code, room, with_mutation_i32,
    with_mutation_u64,
};

/// Returns the type tag of weak references.
pub fn tag_weak() -> i32 {
    type_tag_of::<objects::WeakRef>()
}

/// Returns the type tag of ephemeron tables.
pub fn tag_ephemeron_table() -> i32 {
    type_tag_of::<objects::EphemeronTable>()
}

/// Returns a weak reference to `target`. An object is held weakly. Any other value never dies, so it is held as it is.
pub fn make_weak(target: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let target = Value::from_bits(target);
        let weak = if target.object_parts().is_some() {
            objects::WeakRef::new(mc, (Some(target), objects::HELD), Value::FALSE).map_err(code)?
        } else {
            objects::WeakRef::new(mc, (None, 0), target).map_err(code)?
        };
        Ok(Value::object(mc, weak))
    })
}

/// Returns the value of the weak reference `weak`, or `#nil` once the object it held has died.
pub fn weak_get(weak: u64) -> u64 {
    with_mutation_u64(|mc| {
        let weak = Value::from_bits(weak).downcast::<objects::WeakRef>(mc).ok_or(ERR_TYPE)?;
        Ok(match weak.target(mc) {
            (Some(target), _) => target,
            (None, objects::HELD) => Value::NIL,
            (None, _) => weak.value(mc),
        })
    })
}

/// Returns a new ephemeron table: its keys compare with `eq?`, and an entry lives only while its key does.
pub fn make_ephemeron_table() -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let table = Table::<Ephemerons>::new_eq(mc).map_err(code)?;
        Ok(Value::object(mc, objects::EphemeronTable::new(mc, Some(table.head())).map_err(code)?))
    })
}

/// Returns the table of the ephemeron table `table`.
fn table_of<'gc>(mc: &Mutation<'gc>, table: u64) -> Result<Table<'gc, Ephemerons>, i32> {
    let table = Value::from_bits(table).downcast::<objects::EphemeronTable>(mc).ok_or(ERR_TYPE)?;
    table.table(mc).map(Table::of).ok_or(ERR_TYPE)
}

/// Returns the value of `key`, or fails with [`ERR_NOT_FOUND`].
pub fn ephemeron_get(table: u64, key: u64) -> u64 {
    with_mutation_u64(|mc| table_of(mc, table)?.get_eq(mc, Value::from_bits(key)).map_err(code)?.ok_or(ERR_NOT_FOUND))
}

/// Returns `1` if `key` has an entry, `0` if not.
pub fn ephemeron_has(table: u64, key: u64) -> i32 {
    with_mutation_i32(|mc| {
        let found = table_of(mc, table)?.get_eq(mc, Value::from_bits(key)).map_err(code)?;
        Ok(i32::from(found.is_some()))
    })
}

/// Sets the value of `key` to `val`.
pub fn ephemeron_set(table: u64, key: u64, val: u64) -> i32 {
    with_mutation_i32(|mc| {
        let ephemerons = table_of(mc, table)?;
        // Growing may copy every entry into a table twice the size.
        room(mc, ephemerons.capacity(mc).saturating_mul(32) + SMALL)?;
        ephemerons.insert_eq(mc, Value::from_bits(key), Value::from_bits(val)).map_err(code)?;
        Ok(OK)
    })
}

/// Removes the entry of `key`. Returns `1` if there was one, `0` if not.
pub fn ephemeron_delete(table: u64, key: u64) -> i32 {
    with_mutation_i32(|mc| {
        let removed = table_of(mc, table)?.remove_eq(mc, Value::from_bits(key)).map_err(code)?;
        Ok(i32::from(removed.is_some()))
    })
}

/// Returns the number of live entries.
pub fn ephemeron_len(table: u64) -> i32 {
    with_mutation_i32(|mc| {
        let ephemerons = table_of(mc, table)?;
        // Counting reads every slot.
        mc.spend_work(ephemerons.capacity(mc) as u64).map_err(code)?;
        i32::try_from(ephemerons.count(mc)).map_err(|_| ERR_OUT_OF_BOUNDS)
    })
}

/// Returns a new vector of the live entries' keys and values, alternating: key, value, key, value.
pub fn ephemeron_entries(table: u64) -> u64 {
    with_mutation_u64(|mc| {
        let ephemerons = table_of(mc, table)?;
        room(mc, ephemerons.count(mc).saturating_mul(16) + SMALL)?;
        mc.spend_work(ephemerons.capacity(mc) as u64).map_err(code)?;
        let count = ephemerons.count(mc);
        let vector = Vectors::new(mc).make(2 * count, Value::VOID).map_err(code)?;
        let items = vector.items(mc);
        for (position, (key, value)) in ephemerons.entries(mc).take(count).enumerate() {
            items.set(mc, 2 * position, key);
            items.set(mc, 2 * position + 1, value);
        }
        Ok(vector.value(mc))
    })
}
