//! Shapes: tables that a host makes in one piece, because their keys are known in advance.

use ragwort_wasm_engine::layout::{INDEX_SHIFT, TABLE_RECORD_LIVE_OFFSET, TABLE_RECORD_OWN_OFFSET, TABLE_RECORD_SHAPE_OFFSET};

use super::base::{Export, GcRef, Slot, Word, objects};
use super::{Fault, Host, MAX_INLINE_ITEMS, Root};

#[cfg(test)]
#[path = "tests/shapes.rs"]
mod tests;

// `Host::make_shaped_table` lists the fields of a table in this order.
const _: () = assert!(TABLE_RECORD_SHAPE_OFFSET == 8 && TABLE_RECORD_OWN_OFFSET == 16 && TABLE_RECORD_LIVE_OFFSET == 24);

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

    /// Returns a new table with the keys of `shape` and the values `values`, in the order of the keys. May collect. The table is not
    /// rooted: see [`BaseHost::call_value`](crate::host::base::BaseHost::call_value).
    ///
    /// Programs use it like any other table, and can add keys to it. Fails with [`Fault::OutOfRange`] unless there is one value for
    /// each key, and with [`Fault::WrongType`] if `shape` belongs to another runtime.
    ///
    /// Calls the runtime for more than 16 keys, and when [`Host::cons`] would call its export.
    pub fn make_shaped_table(&mut self, shape: &Shape, values: &[Word]) -> Result<GcRef<'_>, Fault> {
        if values.len() != shape.keys {
            return Err(Fault::OutOfRange);
        }
        let shape = self.read_root(&shape.root)?.word();
        if values.len() <= MAX_INLINE_ITEMS && self.base.has_room::<objects::TableRecord>(self.base.view()?, values.len())? {
            let index = shape.bits() >> INDEX_SHIFT;
            let fields = [index.to_le_bytes(), [0; 8], (values.len() as u64).to_le_bytes()];
            return self.base.allocate::<objects::TableRecord>([], &fields, values);
        }
        self.base.push_args(values)?;
        // The export pops the values, also if it fails.
        self.base.call_value(Export::ShapedTable, &[shape.bits(), values.len() as u64])
    }

    /// Pushes a new table with the keys of `shape` and the values at `values`, and returns its slot. Otherwise like
    /// [`Host::make_shaped_table`].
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
        let mut few = [Word::from_u32(0); MAX_INLINE_ITEMS];
        let mut many = Vec::new();
        let words = match few.get_mut(..values.len()) {
            Some(few) => few,
            None => {
                many.resize(values.len(), Word::from_u32(0));
                many.as_mut_slice()
            }
        };
        self.base.read_slots(values, words)?;
        let table = self.make_shaped_table(shape, words)?.word();
        self.base.push_args(&[table])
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
