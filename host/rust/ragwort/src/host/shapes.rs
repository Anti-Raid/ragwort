//! Shapes: tables that a host makes in one piece, because their keys are known in advance. A table type is a shape too.

use std::rc::Rc;

use ragwort_wasm_engine::layout::{INDEX_SHIFT, SHAPE_CHECKED, SHAPE_TYPED, TABLE_RECORD_OWN_OFFSET, TABLE_RECORD_SHAPE_OFFSET, VALUE_FALSE};

use super::base::{Cells, Export, GcRef, Slot, Word, objects};
use super::{Fault, Host, MAX_INLINE_ITEMS, Root};

#[cfg(test)]
#[path = "tests/shapes.rs"]
mod tests;

// `Host::push_shaped_table` lists the fields of a table in this order.
const _: () = assert!(TABLE_RECORD_SHAPE_OFFSET == 8 && TABLE_RECORD_OWN_OFFSET == 16);

/// The keys of tables that a host makes many of. Made once by [`Host::new_shape`], [`Host::new_table_type`] or [`Host::new_enum`], and used by [`Host::push_shaped_table`].
///
/// It belongs to one runtime, and keeps the keys alive there as a [`Root`] does. A clone costs the runtime nothing.
#[derive(Clone, Debug)]
pub struct Shape {
    root: Root,
    keys: usize,
    /// The type belongs to typed code, which relies on what the fields hold. The host makes no tables of it.
    checked: bool,
    /// The variants, for an enum of [`Host::new_enum`].
    variants: Rc<[Shape]>,
}

/// Whether a module of [`Host::new_type_module`] defines constructors for its types.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Constructors {
    /// Programs can make tables of the types, with `(message 7 "hello")`.
    Provide,
    /// Programs get the tables from the host, and only read and match them. The name of a type, such as `message`, is the type itself, as with the option
    /// `#:no-constructor` of `define-table-type`. A variant without fields, such as `Event:Ready`, still is a table.
    Omit,
}

impl Shape {
    fn new(root: Root, keys: usize) -> Self {
        Self { root, keys, checked: false, variants: Rc::default() }
    }

    /// Returns the types of the variants of an enum that [`Host::new_enum`] made, in order. Any other shape has none.
    pub fn variants(&self) -> &[Shape] {
        &self.variants
    }
}

impl Host<'_> {
    /// Returns the shape of tables whose keys are the symbols `keys`, in this order. May collect.
    ///
    /// Fails with [`Fault::Duplicate`] if a key is listed twice, and with [`Fault::OutOfRange`] for more than 64 keys.
    pub fn new_shape(&mut self, keys: &[&str]) -> Result<Shape, Fault> {
        let len = self.base.write_scratch_texts(keys)?;
        let shape = self.base.call_value(Export::ShapeFromScratch, &[keys.len() as u64, u64::from(len)])?.word();
        Ok(Shape::new(self.root_word(shape)?, keys.len()))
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
        Ok(Shape { checked: shape.checked, ..Shape::new(self.root_word(made)?, shape.keys) })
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
        let meta = self.meta_bits(meta)?;
        let made = self.base.call_value(Export::TableType, &[names.len() as u64, u64::from(len), changing, meta])?.word();
        Ok(Shape::new(self.root_word(made)?, fields.len()))
    }

    /// Returns a new enum, as an `enum` form makes it. `variants` has the name of each variant and its fields, which programs cannot change. `meta` is the slot of the meta
    /// table that all tables of the variants have, if any. May collect.
    ///
    /// Each of [`Shape::variants`] is a table type, and the host makes tables of it with [`Host::push_shaped_table`]. No table is made of the enum itself, but
    /// [`Host::is_of_type`] tells whether a table is of one of its variants. Give the enum to programs with [`Host::new_type_module`]: a `match` that forgets a variant is
    /// then an error when the program is loaded. As with [`Host::new_table_type`], make it once for each runtime.
    ///
    /// Fails with [`Fault::NoVariants`] if `variants` is empty, with [`Fault::OutOfRange`] for a variant with more than 64 fields, with [`Fault::Duplicate`] if two fields
    /// of one variant are the same, and with [`Fault::WrongType`] if `meta` is no table.
    ///
    /// ```
    /// use ragwort::host::{Constructors, Fault, Host, Shape};
    ///
    /// /// Lets the programs that are loaded with this module write `(match event [(Event:Message id content) ...] [Event:Ready ...])`.
    /// fn events(host: &mut Host<'_>) -> Result<(Shape, ragwort::host::Root), Fault> {
    ///     let event = host.new_enum("Event", &[("Message", &["id", "content"]), ("Ready", &[])], None)?;
    ///     let module = host.new_type_module("bot/events", &[&event], Constructors::Omit)?;
    ///     let id = host.push_integer(7)?;
    ///     let content = host.push_string("hello")?;
    ///     host.push_shaped_table(&event.variants()[0], &[id, content])?;
    ///     Ok((event, module))
    /// }
    /// ```
    pub fn new_enum(&mut self, name: &str, variants: &[(&str, &[&str])], meta: Option<Slot>) -> Result<Shape, Fault> {
        if variants.is_empty() {
            return Err(Fault::NoVariants);
        }
        let top = self.base.stack_top()?;
        let made = self.enum_above(name, meta);
        let popped = self.base.pop_to(top);
        let root = made?;
        popped?;
        let mut kinds = Vec::with_capacity(variants.len());
        for &(variant, fields) in variants {
            let full = format!("{name}:{variant}");
            let mut names = Vec::with_capacity(fields.len() + 1);
            names.push(full.as_str());
            names.extend(fields);
            let len = self.base.write_scratch_texts(&names)?;
            let whole = self.read_root(&root)?.word().bits();
            let made = self.base.call_value(Export::VariantType, &[whole, names.len() as u64, u64::from(len)])?.word();
            kinds.push(Shape::new(self.root_word(made)?, fields.len()));
        }
        Ok(Shape { root, keys: 0, checked: false, variants: kinds.into() })
    }

    /// Makes the enum of [`Host::new_enum`], still without variants, and leaves its name on the stack.
    fn enum_above(&mut self, name: &str, meta: Option<Slot>) -> Result<Root, Fault> {
        let name = self.push_string(name)?;
        let name = self.base.slot(name)?.word().bits();
        let meta = self.meta_bits(meta)?;
        let made = self.base.call_value(Export::EnumType, &[name, meta])?.word();
        self.root_word(made)
    }

    /// Returns the word of the meta table at `meta`, or of `#f`.
    fn meta_bits(&self, meta: Option<Slot>) -> Result<u64, Fault> {
        match meta {
            Some(meta) => Ok(self.base.slot(meta)?.word().bits()),
            None => Ok(VALUE_FALSE),
        }
    }

    /// Returns the table type at `slot`, such as one that a module defines, or `None` if the value is no type. An enum of a module comes without its variants: read the
    /// type of each, such as `Event:Message-type`.
    pub fn table_type(&mut self, slot: Slot) -> Result<Option<Shape>, Fault> {
        let value = self.base.slot(slot)?;
        let Some(shape) = value.view_cells::<objects::Shape>()? else { return Ok(None) };
        if shape.props() & SHAPE_TYPED == 0 {
            return Ok(None);
        }
        let keys = usize::try_from(shape.count()).map_err(|_| Fault::Malformed)?;
        let (word, checked) = (value.word(), shape.props() & SHAPE_CHECKED != 0);
        Ok(Some(Shape { checked, ..Shape::new(self.root_word(word)?, keys) }))
    }

    /// Returns a new module `name` that defines and provides each of `types` as a `define-table-type` form does. For a type called `message` it has the constructor
    /// `message`, the predicate `message?`, the type `message-type`, and the pattern `(message id content)`. An enum of [`Host::new_enum`] is defined with all its variants, as
    /// an `enum` form does. With [`Constructors::Omit`] the types have no constructors. May collect.
    ///
    /// The module is ready for use. `name` appears in reports. Programs require the module by the name that it has in the table of libraries of
    /// [`Host::load`], and see it without a `require` if it is one of the implicit modules.
    ///
    /// Fails with [`Fault::WrongType`] if one of `types` is a shape of [`Host::new_shape`], a variant without its enum, or an enum that another module defines, and with
    /// [`Fault::Duplicate`] if two types or variants have the same name.
    ///
    /// ```
    /// use ragwort::host::base::Slot;
    /// use ragwort::host::{Constructors, Fault, Host, Shape};
    ///
    /// /// Lets the programs that are loaded with `libraries` write `(require bot/events)`.
    /// fn add_events(host: &mut Host<'_>, libraries: Slot) -> Result<Shape, Fault> {
    ///     let message = host.new_table_type("message", &["id", "content"], &[1], None)?;
    ///     let events = host.new_type_module("bot/events", &[&message], Constructors::Provide)?;
    ///     let name = host.push_string("bot/events")?;
    ///     let module = host.push_root(&events)?;
    ///     host.table_set(libraries, name, module)?;
    ///     Ok(message)
    /// }
    /// ```
    pub fn new_type_module(&mut self, name: &str, types: &[&Shape], constructors: Constructors) -> Result<Root, Fault> {
        self.check_depth()?;
        let top = self.base.stack_top()?;
        let made = self.type_module_above(name, types, constructors);
        let popped = self.base.pop_to(top);
        let made = made?;
        popped?;
        Ok(made)
    }

    /// Does the work of [`Host::new_type_module`], and leaves what it pushed on the stack.
    fn type_module_above(&mut self, name: &str, types: &[&Shape], constructors: Constructors) -> Result<Root, Fault> {
        let name = self.push_string(name)?;
        let mut count = 0;
        for kind in types {
            self.push_root(&kind.root)?;
            for variant in kind.variants() {
                self.push_root(&variant.root)?;
            }
            count += 1 + kind.variants().len() as u64;
        }
        let name = self.base.slot(name)?.word().bits();
        let module = self.call_running(Export::TypeModule, &[name, count, u64::from(constructors == Constructors::Provide)])?;
        self.root_slot(module)
    }

    /// Pushes `shape`, which a program can use if it is a table type. Returns its slot.
    pub fn push_table_type(&mut self, shape: &Shape) -> Result<Slot, Fault> {
        self.push_root(&shape.root)
    }

    /// Returns whether the value at `slot` is a table that was made as one of the type `kind`, as `table-of-type?` does. A frozen table still is.
    /// If `kind` is an enum, a table of one of its variants is. Only reads memory.
    pub fn is_of_type(&self, slot: Slot, kind: &Shape) -> Result<bool, Fault> {
        let kind = self.read_root(&kind.root)?;
        let Some(kind) = kind.view_cells::<objects::Shape>()? else { return Err(Fault::Malformed) };
        if kind.props() & SHAPE_TYPED == 0 {
            return Ok(false);
        }
        let Some(shape) = Self::shape_of(self.base.slot(slot)?)? else { return Ok(false) };
        // The key of a type is a symbol that only the type and its twins have. A frozen table and one with read-only keys of its own have a twin.
        let key = kind.key().word();
        if shape.key().word() == key {
            return Ok(true);
        }
        // The parent of a variant's type is its enum.
        Ok(shape.parent()?.is_some_and(|parent| parent.key().word() == key))
    }

    /// Returns the shape of the table `value`, or `None` if it has none or is no table.
    pub(super) fn shape_of(value: GcRef<'_>) -> Result<Option<Cells<'_, objects::Shape>>, Fault> {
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
    /// each key, and with [`Fault::WrongType`] if `shape` belongs to another runtime or is a type of typed code, whose values nothing would check.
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
        if shape.checked {
            return Err(Fault::WrongType);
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
