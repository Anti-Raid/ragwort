//! Shapes: tables that a host makes in one piece, because their keys are known in advance. A table type is a shape too.

use ragwort_wasm_engine::layout::{INDEX_SHIFT, SHAPE_TYPED, TABLE_RECORD_OWN_OFFSET, TABLE_RECORD_SHAPE_OFFSET, VALUE_FALSE};

use super::base::{Cells, Export, GcRef, Slot, Word, objects};
use super::{Fault, Host, MAX_INLINE_ITEMS, Root};

#[cfg(test)]
#[path = "tests/shapes.rs"]
mod tests;

// `Host::push_shaped_table` lists the fields of a table in this order.
const _: () = assert!(TABLE_RECORD_SHAPE_OFFSET == 8 && TABLE_RECORD_OWN_OFFSET == 16);

/// The keys of tables that a host makes many of. Made once by [`Host::new_shape`] or [`Host::new_table_type`], and used by [`Host::push_shaped_table`].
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
    /// Fails with [`Fault::Duplicate`] if a key is listed twice, and with [`Fault::OutOfRange`] for more than 64 keys.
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
        let keys = Self::key_bits(positions, shape.keys)?;
        let plain = self.read_root(&shape.root)?.word().bits();
        let made = self.base.call_value(Export::ShapeFreezeKeys, &[plain, keys])?.word();
        Ok(Shape { root: self.root_word(made)?, keys: shape.keys })
    }

    /// Returns a new table type, as `make-table-type` makes it: its tables have exactly the keys `fields`, and programs can change only those at the
    /// positions `mutable`. `meta` is the slot of the meta table that all of them have, if any. May collect.
    ///
    /// Two calls give two types, also with the same name and keys, so make a type once for each runtime. Programs know the type if
    /// the host gives them a module that has it ([`Host::new_type_module`]) or passes it as a value ([`Host::push_table_type`]). Only with a module can they
    /// call it and use it in `match`. A program can also define the type itself, and the host reads it with [`Host::table_type`].
    ///
    /// Fails with [`Fault::OutOfRange`] for more than 64 keys or a position without a key, with [`Fault::Duplicate`] if two keys are the same, and with
    /// [`Fault::WrongType`] if `meta` is no table.
    ///
    /// ```
    /// use ragwort::host::base::Slot;
    /// use ragwort::host::{Fault, Host, Shape};
    ///
    /// /// Returns the type of a message whose `content` programs can change.
    /// fn message_type(host: &mut Host<'_>) -> Result<Shape, Fault> {
    ///     host.new_table_type("message", &["id", "content"], &[1], None)
    /// }
    ///
    /// fn push_message(host: &mut Host<'_>, message: &Shape, id: i64, content: &str) -> Result<Slot, Fault> {
    ///     let id = host.push_integer(id)?;
    ///     let content = host.push_string(content)?;
    ///     host.push_shaped_table(message, &[id, content])
    /// }
    /// ```
    pub fn new_table_type(&mut self, name: &str, fields: &[&str], mutable: &[usize], meta: Option<Slot>) -> Result<Shape, Fault> {
        let changing = Self::key_bits(mutable, fields.len())?;
        let mut names = Vec::with_capacity(fields.len() + 1);
        names.push(name);
        names.extend(fields);
        let len = self.base.write_scratch_texts(&names)?;
        let meta = match meta {
            Some(meta) => self.base.slot(meta)?.word().bits(),
            None => VALUE_FALSE,
        };
        let made = self.base.call_value(Export::TableType, &[names.len() as u64, u64::from(len), changing, meta])?.word();
        Ok(Shape { root: self.root_word(made)?, keys: fields.len() })
    }

    /// Returns the table type at `slot`, such as one that a module defines, or `None` if the value is no type.
    pub fn table_type(&mut self, slot: Slot) -> Result<Option<Shape>, Fault> {
        let value = self.base.slot(slot)?;
        let Some(shape) = value.view_cells::<objects::Shape>()? else { return Ok(None) };
        if shape.props() & SHAPE_TYPED == 0 {
            return Ok(None);
        }
        let keys = usize::try_from(shape.count()).map_err(|_| Fault::Malformed)?;
        let word = value.word();
        Ok(Some(Shape { root: self.root_word(word)?, keys }))
    }

    /// Returns a new module `name` that defines and provides each of `types` as a `define-table-type` form does. For a type called `message` it has the constructor
    /// `message`, the predicate `message?`, the type `message-type`, and the pattern `(message id content)`. May collect.
    ///
    /// The module is ready for use. `name` appears in reports. Programs require the module by the name that it has in the table of libraries of
    /// [`Host::load`], and see it without a `require` if it is one of the implicit modules.
    ///
    /// Fails with [`Fault::WrongType`] if one of `types` is a shape of [`Host::new_shape`], and with [`Fault::Duplicate`] if two have the same name.
    ///
    /// ```
    /// use ragwort::host::base::Slot;
    /// use ragwort::host::{Fault, Host, Shape};
    ///
    /// /// Lets the programs that are loaded with `libraries` write `(require bot/events)`.
    /// fn add_events(host: &mut Host<'_>, libraries: Slot) -> Result<Shape, Fault> {
    ///     let message = host.new_table_type("message", &["id", "content"], &[1], None)?;
    ///     let events = host.new_type_module("bot/events", &[&message])?;
    ///     let name = host.push_string("bot/events")?;
    ///     let module = host.push_root(&events)?;
    ///     host.table_set(libraries, name, module)?;
    ///     Ok(message)
    /// }
    /// ```
    pub fn new_type_module(&mut self, name: &str, types: &[&Shape]) -> Result<Root, Fault> {
        self.check_depth()?;
        let top = self.base.stack_top()?;
        let made = self.type_module_above(name, types);
        let popped = self.base.pop_to(top);
        let made = made?;
        popped?;
        Ok(made)
    }

    /// Does the work of [`Host::new_type_module`], and leaves what it pushed on the stack.
    fn type_module_above(&mut self, name: &str, types: &[&Shape]) -> Result<Root, Fault> {
        let name = self.push_string(name)?;
        for kind in types {
            self.push_root(&kind.root)?;
        }
        let name = self.base.slot(name)?.word().bits();
        let module = self.call_running(Export::TypeModule, &[name, types.len() as u64])?;
        self.root_slot(module)
    }

    /// Pushes `shape`, which a program can use if it is a table type. Returns its slot.
    pub fn push_table_type(&mut self, shape: &Shape) -> Result<Slot, Fault> {
        self.push_root(&shape.root)
    }

    /// Returns whether the value at `slot` is a table that was made as one of the type `kind`, as `table-of-type?` does. A frozen table still is.
    /// Only reads memory.
    pub fn is_of_type(&self, slot: Slot, kind: &Shape) -> Result<bool, Fault> {
        let kind = self.read_root(&kind.root)?;
        let Some(kind) = kind.view_cells::<objects::Shape>()? else { return Err(Fault::Malformed) };
        if kind.props() & SHAPE_TYPED == 0 {
            return Ok(false);
        }
        let Some(shape) = Self::shape_of(self.base.slot(slot)?)? else { return Ok(false) };
        // A frozen table has a twin of its shape, and one with keys of its own that are read-only a twin of the type.
        let shape = shape.thawed()?.unwrap_or(shape);
        let shape = shape.plain()?.unwrap_or(shape);
        // The key of a type is a symbol that no other shape has.
        Ok(shape.key().word() == kind.key().word())
    }

    /// Returns the shape of the table `value`, or `None` if it has none or is no table.
    fn shape_of(value: GcRef<'_>) -> Result<Option<Cells<'_, objects::Shape>>, Fault> {
        if let Some(record) = value.view_cells::<objects::TableRecord>()? {
            return match record.own()? {
                Some(own) => own.shape(),
                None => record.shape(),
            };
        }
        match value.view_cells::<objects::Table>()? {
            Some(table) => table.shape(),
            None => Ok(None),
        }
    }

    /// Returns a word with the bit of each of `positions` set, or [`Fault::OutOfRange`] if one is not below `keys`.
    fn key_bits(positions: &[usize], keys: usize) -> Result<u64, Fault> {
        let mut bits = 0;
        for &position in positions {
            if position >= keys.min(64) {
                return Err(Fault::OutOfRange);
            }
            bits |= 1_u64 << position;
        }
        Ok(bits)
    }

    /// Pushes a new table with the keys of `shape` and the values at `values`, in the order of the keys. Returns its slot. May
    /// collect.
    ///
    /// Programs use it like any other table, and can add keys to it unless `shape` is a table type. Fails with [`Fault::OutOfRange`] unless there is one value for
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
