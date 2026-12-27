//! Shapes: tables that a host makes in one piece, because their keys are known in advance.

use ragwort_wasm_engine::layout::{INDEX_SHIFT, TABLE_RECORD_OWN_OFFSET, TABLE_RECORD_SHAPE_OFFSET};

use super::base::{Export, Slot, Word, objects};
use super::{Fault, Host, MAX_INLINE_ITEMS, Root};

#[cfg(test)]
#[path = "tests/shapes.rs"]
mod tests;

// `Host::push_shaped_table` lists the fields of a table in this order.
const _: () = assert!(TABLE_RECORD_SHAPE_OFFSET == 8 && TABLE_RECORD_OWN_OFFSET == 16);

/// The keys of tables that a host makes many of. Made once by [`Host::new_shape`], and used by [`Host::push_shaped_table`].
///
/// It belongs to one runtime, and keeps the keys alive there as a [`Root`] does. A clone costs the runtime nothing.
#[derive(Clone, Debug)]
pub struct Shape {
    root: Root,
    keys: usize,
}

impl Host<'_> {
    /// Returns the shape of tables whose keys are the symbols `keys`, in this order. May collect.
    ///
    /// Each key must be listed once. Fails with [`Fault::OutOfRange`] for more than 64 keys.
    pub fn new_shape(&mut self, keys: &[&str]) -> Result<Shape, Fault> {
        let len = self.base.write_scratch_texts(keys)?;
        let shape = self.base.call_value(Export::ShapeFromScratch, &[keys.len() as u64, u64::from(len)])?.word();
        Ok(Shape { root: self.root_word(shape)?, keys: keys.len() })
    }

    /// Returns the shape with the keys of `shape` in which those at `positions` are read-only: programs can read them, but not change or delete
    /// them. May collect. Making a table of it costs the same as one of `shape`.
    ///
    /// Fails with [`Fault::OutOfRange`] if `shape` has no key at one of the positions.
    ///
    /// ```
    /// use ragwort::host::{Fault, Host, Shape};
    ///
    /// /// Returns the shape of a user whose `id` programs cannot change.
    /// fn user_shape(host: &mut Host<'_>) -> Result<Shape, Fault> {
    ///     let user = host.new_shape(&["id", "name"])?;
    ///     host.freeze_shape_keys(&user, &[0])
    /// }
    /// ```
    pub fn freeze_shape_keys(&mut self, shape: &Shape, positions: &[usize]) -> Result<Shape, Fault> {
        let mut keys = 0;
        for &position in positions {
            if position >= shape.keys {
                return Err(Fault::OutOfRange);
            }
            keys |= 1_u64 << position;
        }
        let plain = self.read_root(&shape.root)?.word().bits();
        let made = self.base.call_value(Export::ShapeFreezeKeys, &[plain, keys])?.word();
        Ok(Shape { root: self.root_word(made)?, keys: shape.keys })
    }

    /// Pushes a new table with the keys of `shape` and the values at `values`, in the order of the keys. Returns its slot. May
    /// collect.
    ///
    /// Programs use it like any other table, and can add keys to it. Fails with [`Fault::OutOfRange`] unless there is one value for
    /// each key, and with [`Fault::WrongType`] if `shape` belongs to another runtime.
    ///
    /// Calls the runtime for more than 16 keys, and when [`Host::push_cons`] would call its export.
    ///
    /// ```
    /// use ragwort::host::base::Slot;
    /// use ragwort::host::{Fault, Host, Shape};
    ///
    /// /// Pushes a table with the fields `id` and `name`. `user` is `host.new_shape(&["id", "name"])?`, made once.
    /// fn push_user(host: &mut Host<'_>, user: &Shape, id: i64, name: &str) -> Result<Slot, Fault> {
    ///     let id = host.push_integer(id)?;
    ///     let name = host.push_string(name)?;
    ///     host.push_shaped_table(user, &[id, name])
    /// }
    /// ```
    pub fn push_shaped_table(&mut self, shape: &Shape, values: &[Slot]) -> Result<Slot, Fault> {
        if values.len() != shape.keys {
            return Err(Fault::OutOfRange);
        }
        let shape = self.read_root(&shape.root)?.word().bits();
        let mut few = [Word::from_u32(0); MAX_INLINE_ITEMS];
        if let Some(words) = few.get_mut(..values.len()) {
            let mut stack = self.base.stack()?;
            stack.read_slots(values, words)?;
            let index = shape >> INDEX_SHIFT;
            // At most `MAX_INLINE_ITEMS`, so it fits.
            let live = values.len() as u32;
            if let Some(table) = stack.push_object::<objects::TableRecord>([live], &[index.to_le_bytes(), [0; 8]], words)? {
                return Ok(table);
            }
        }
        self.base.push_slots(values)?;
        // The export pops the values, also if it fails.
        self.base.call_push(Export::ShapedTable, &[shape, values.len() as u64])
    }

    /// Makes the table at `table` read-only for good. May collect. Tables and vectors inside it can still change.
    ///
    /// Fails with [`Fault::WrongType`] if it is no table.
    pub fn freeze_table(&mut self, table: Slot) -> Result<(), Fault> {
        let table = self.base.slot(table)?.word();
        self.base.call_status(Export::TableFreeze, &[table.bits()])?;
        Ok(())
    }
}
