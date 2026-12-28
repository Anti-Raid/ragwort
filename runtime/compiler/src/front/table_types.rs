//! Generates the bindings of a top-level `define-table-type` or `enum` declaration. The types themselves are in [`ragwort_common_types::table`].
//!
//! `(define-table-type point (x (y #:mutable)))` defines the type `point-type`, the constructor `point` and the predicate `point?`.
//!
//! `(enum Shape (Circle radius) Empty)` defines the enum `Shape` and the predicate `Shape?`. Each variant is a type with the bindings of a table type,
//! under names such as `Shape:Circle`. For a variant without fields, `Shape:Empty` is no procedure but the one table of the type.
//!
//! The types are made during declaration, before the module's code is compiled. So the generated operations hold them as constants, and `match` knows
//! their fields. Known calls of the constructor and of the predicate expand to their operations, also from other modules.
//!
//! When a call may run before the declaration's code, the expansion first reads the procedure's variable with a check. So it fails as an ordinary call of an
//! undefined variable does.

use std::rc::Rc;

use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::string::{Strings, to_string};
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_types::table::{Shape, ShapeError, Tables};

use crate::Compiler;
use crate::front::module::{Form, Loaded, Locals, ModuleBuilder, ModuleError, TypeDef};
use crate::front::template::{Inline, Operand};
use crate::front::{CompileError, Core, Lambda, Place, Prim};

/// A binding that a declaration generates.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Member {
    Type,
    /// The type under the name of the form, for an enum and for a type without a constructor. A pattern and `table-type-out` take that name.
    Name,
    /// The constructor. For a variant without fields, the one table of the type.
    Make,
    Is,
}

impl Member {
    /// Returns the direct-call operation of the member for a type with `fields` fields in module slot `kind`, or `None` for a type, which is no
    /// procedure.
    fn inline(self, kind: u32, fields: u32) -> Option<Inline> {
        let kind = Operand::Slot(kind);
        match self {
            Member::Type | Member::Name => None,
            Member::Make => {
                let mut operands = vec![kind];
                for field in 0..fields {
                    operands.push(Operand::Param(field));
                }
                Some(Inline::of_call(Intrinsic::MakeShapedTable, fields, &operands))
            }
            Member::Is => Some(Inline::of_call(Intrinsic::IsTableOfType, 1, &[Operand::Param(0), kind])),
        }
    }

    /// Builds the value of the member: the type `kind`, or a procedure.
    fn value<'gc>(self, kind: Value<'gc>, fields: u32, fresh: &mut Locals<'gc>) -> Core<'gc> {
        let kind = Core::Quote(kind);
        let (count, operation) = match self {
            Member::Type | Member::Name => return kind,
            Member::Make => (fields, Intrinsic::MakeShapedTable),
            Member::Is => (1, Intrinsic::IsTableOfType),
        };
        let (mut params, mut args) = (Vec::new(), Vec::new());
        for _ in 0..count {
            let param = fresh.fresh();
            params.push(param);
            args.push(Core::Ref(Place::Local(param)));
        }
        if self == Member::Make {
            args.insert(0, kind);
        } else {
            args.push(kind);
        }
        let body = Box::new(Core::Intrinsic(Prim::Intrinsic(operation), args, None));
        Core::Lambda(Lambda { id: fresh.lambda(), optional: 0, params, rest: None, body, name: None, at: None })
    }
}

/// The inline expansion of a call of a generated procedure.
pub struct Call<'gc> {
    inline: Inline,
    kind: Value<'gc>,
    check: Option<Place>,
}

impl<'gc> Call<'gc> {
    /// Creates the expansion of template `inline` for the type `kind`.
    ///
    /// `check` is the procedure's variable if that variable may be undefined when the call runs. The expansion then reads the variable first, so the call fails
    /// the same way an ordinary call would.
    pub(crate) fn new(inline: Inline, kind: Value<'gc>, check: Option<Place>) -> Self {
        Self { inline, kind, check }
    }

    /// Returns whether the procedure accepts `count` arguments. A call with a different number of arguments is not expanded and stays an ordinary call.
    pub(crate) fn takes(&self, count: usize) -> bool {
        self.inline.takes(count)
    }

    /// Returns the three parts of the expansion: the procedure's template, the type, and the variable to read first (see `Call::new`).
    pub fn parts(self) -> (Inline, Value<'gc>, Option<Place>) {
        (self.inline, self.kind, self.check)
    }
}

/// A field of a declaration: its symbol, and whether it can change.
#[derive(Clone, Copy)]
pub struct Declaration<'gc> {
    pub name: Value<'gc>,
    pub mutable: bool,
}

/// A type of a declaration.
struct Made<'gc> {
    kind: Value<'gc>,
    fields: Vec<Box<str>>,
    /// The one table of an enum's variant without fields.
    unit: Option<Value<'gc>>,
}

/// The types of a declaration and their bindings, before the module has variables for them. The caller makes a variable for each entry of `members`, in
/// order, and calls [`Planned::declare`].
pub struct Planned<'gc> {
    /// The type, or an enum and its variants in order.
    types: Vec<Made<'gc>>,
    /// The bindings: the name, the number of the type in the declaration, and what is bound.
    pub members: Vec<(String, usize, Member)>,
}

impl<'gc> Planned<'gc> {
    /// Makes the type named by the symbol `name` with `fields`, and lists the bindings to define. Without a `constructor`, `name` is bound to the type.
    pub fn new(mc: &Mutation<'gc>, name: Value<'gc>, fields: &[Declaration<'gc>], constructor: bool) -> Result<Self, ModuleError> {
        let name = Symbol::of(name).ok_or(ModuleError::Type)?;
        let (mut keys, mut mutable) = (Vec::new(), 0);
        for (position, field) in fields.iter().enumerate() {
            keys.push(field.name);
            if field.mutable && position < 64 {
                mutable |= 1 << position;
            }
        }
        Self::of(mc, Tables::new(mc).make_type(name.name(mc), &keys, mutable, None)?, constructor)
    }

    /// Makes the enum named by the symbol `name` and its `variants`, each with the symbol of its full name and the symbols of its fields. Lists the bindings
    /// to define. Without a `constructor`, the name of a variant with fields is bound to its type.
    pub fn enumeration(mc: &Mutation<'gc>, name: Value<'gc>, variants: &[(Value<'gc>, Vec<Value<'gc>>)], constructor: bool) -> Result<Self, ModuleError> {
        let tables = Tables::new(mc);
        let whole = tables.make_enum(Symbol::of(name).ok_or(ModuleError::Type)?.name(mc), None)?;
        let mut made = Vec::with_capacity(variants.len());
        for (name, fields) in variants {
            made.push(tables.make_variant(whole, Symbol::of(*name).ok_or(ModuleError::Type)?.name(mc), fields)?);
        }
        Self::of_enum(mc, whole, &made, constructor)
    }

    /// Lists the bindings to define for the enum `whole`, which exists already. `variants` must be all its variants, in order.
    fn of_enum(mc: &Mutation<'gc>, whole: Shape<'gc>, variants: &[Shape<'gc>], constructor: bool) -> Result<Self, ModuleError> {
        let text = to_string(&Strings::new(mc), whole.name(mc).ok_or(ModuleError::Type)?.name(mc));
        let mut planned = Self { types: vec![Made { kind: whole.value(mc), fields: Vec::new(), unit: None }], members: vec![(text.clone(), 0, Member::Name), (format!("{text}?"), 0, Member::Is)] };
        for (&kind, position) in variants.iter().zip(0..) {
            if kind.variant_in(mc, whole) != Some(position) {
                return Err(ModuleError::Type);
            }
            planned.add(mc, kind, constructor)?;
        }
        Ok(planned)
    }

    /// Lists the bindings to define for the first of `types`, and returns how many of `types` that takes: an enum is followed by its variants.
    fn first_of(mc: &Mutation<'gc>, types: &[Shape<'gc>], constructor: bool) -> Result<Option<(Self, usize)>, ModuleError> {
        let Some((&kind, rest)) = types.split_first() else { return Ok(None) };
        if kind.is_enum(mc) {
            let variants = rest.get(..kind.variant_count(mc)).ok_or(ModuleError::Type)?;
            return Ok(Some((Self::of_enum(mc, kind, variants, constructor)?, 1 + variants.len())));
        }
        // `match` could not tell which variants are missing.
        if kind.enum_of(mc).is_some() {
            return Err(ModuleError::Type);
        }
        Ok(Some((Self::of(mc, kind, constructor)?, 1)))
    }

    /// Lists the bindings to define for the type `kind`, which exists already.
    pub fn of(mc: &Mutation<'gc>, kind: Shape<'gc>, constructor: bool) -> Result<Self, ModuleError> {
        let mut planned = Self { types: Vec::new(), members: Vec::new() };
        planned.add(mc, kind, constructor)?;
        Ok(planned)
    }

    /// Adds the type `kind` with its bindings.
    fn add(&mut self, mc: &Mutation<'gc>, kind: Shape<'gc>, constructor: bool) -> Result<(), ModuleError> {
        let strings = Strings::new(mc);
        let mut names = Vec::with_capacity(kind.len(mc));
        for position in 0..kind.len(mc) {
            let field = kind.key(mc, position).and_then(Symbol::of).ok_or(ModuleError::Type)?;
            names.push(to_string(&strings, field.name(mc)).into_boxed_str());
        }
        let text = to_string(&strings, kind.name(mc).ok_or(ModuleError::Type)?.name(mc));
        let unit = if kind.enum_of(mc).is_some() && names.is_empty() {
            Some(Tables::new(mc).shaped(kind, std::iter::empty()).map_err(|_| ModuleError::OutOfMemory)?.value(mc))
        } else {
            None
        };
        let number = self.types.len();
        // The one table of a variant without fields exists already.
        let named = if constructor || unit.is_some() {
            Member::Make
        } else {
            Member::Name
        };
        self.members.extend([(format!("{text}-type"), number, Member::Type), (text.clone(), number, named), (format!("{text}?"), number, Member::Is)]);
        self.types.push(Made { kind: kind.value(mc), fields: names, unit });
        Ok(())
    }

    /// Returns how many fields the types have together.
    fn fields(&self) -> usize {
        let mut count = 0;
        for made in &self.types {
            count += made.fields.len();
        }
        count
    }

    /// Registers the declaration with `builder`. `slots` holds the slot of each entry of [`Planned::members`], in the same order.
    pub fn declare(self, builder: &mut ModuleBuilder<'_, 'gc>, slots: Vec<u32>) -> Declared<'gc> {
        let mut holders = vec![0; self.types.len()];
        // The first variable with the type counts.
        for (&slot, &(_, number, member)) in slots.iter().zip(&self.members).rev() {
            if matches!(member, Member::Type | Member::Name) {
                builder.hold_type(slot, self.types[number].kind);
                holders[number] = slot;
            }
        }
        // A single type has no variants.
        let variants: Rc<[u32]> = holders[1..].into();
        let mut members = Vec::with_capacity(slots.len());
        for (slot, (_, number, member)) in slots.into_iter().zip(self.members) {
            let made = &self.types[number];
            // At most 64 fields, or the type could not be made.
            let count = made.fields.len() as u32;
            let def = if matches!(member, Member::Make | Member::Name) {
                Some(TypeDef { kind: holders[number], fields: made.fields.clone().into(), variants: variants.clone() })
            } else {
                None
            };
            let (procedure, value) = match made.unit {
                Some(unit) if member == Member::Make => {
                    builder.hold_type(slot, unit);
                    (None, Core::Quote(unit))
                }
                _ => (member.inline(holders[number], count), member.value(made.kind, count, builder.locals())),
            };
            if let Some(inline) = procedure {
                builder.type_procedure(slot, inline, made.kind);
            }
            builder.define_member(slot, def);
            members.push((slot, value));
        }
        let mut kinds = Vec::with_capacity(self.types.len());
        for made in self.types {
            kinds.push(made.kind);
        }
        Declared { kinds, members }
    }
}

/// The types of a declaration, and the variables that it defines with their values.
pub struct Declared<'gc> {
    kinds: Vec<Value<'gc>>,
    members: Vec<(u32, Core<'gc>)>,
}

impl<'gc> Declared<'gc> {
    /// Builds the code that sets the declaration's variables. `meta` is the code of the meta table that all tables of the types share, if there is one. It
    /// runs before the constructors are defined.
    pub fn define(self, builder: &mut ModuleBuilder<'_, 'gc>, meta: Option<Core<'gc>>) -> Core<'gc> {
        let mut binds = Vec::new();
        let meta = meta.map(|meta| (builder.locals().fresh(), meta));
        if let Some((shared, _)) = meta {
            for kind in self.kinds {
                let set = Core::Intrinsic(Prim::Intrinsic(Intrinsic::SetTypeMeta), vec![Core::Quote(kind), Core::Ref(Place::Local(shared))], None);
                binds.push((builder.locals().fresh(), set));
            }
        }
        for (slot, value) in self.members {
            binds.push((builder.locals().fresh(), Core::Set(Place::Slot { slot, checked: false }, Box::new(value))));
        }
        let define = Core::Let(binds, Box::new(Core::Quote(Value::VOID)));
        match meta {
            Some(meta) => Core::Let(vec![meta], Box::new(define)),
            None => define,
        }
    }
}

impl From<ShapeError> for ModuleError {
    fn from(error: ShapeError) -> Self {
        match error {
            ShapeError::Arena(_) => Self::OutOfMemory,
            _ => Self::Type,
        }
    }
}

/// Why [`Loaded::of_types`] made no module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypesError {
    Module(ModuleError),
    Compile(CompileError),
}

impl From<ModuleError> for TypesError {
    fn from(error: ModuleError) -> Self {
        Self::Module(error)
    }
}

impl From<CompileError> for TypesError {
    fn from(error: CompileError) -> Self {
        Self::Compile(error)
    }
}

impl<'gc> Loaded<'gc> {
    /// Builds the module `name`, which defines and provides each of `types` as a `define-table-type` form does. The types exist already, so the module
    /// has them as they are, with their meta tables. An enum is defined as an `enum` form does, and all its variants must follow it in order. Two types of one
    /// name are an error. Without a `constructor`, the forms are those with `#:no-constructor`.
    pub fn of_types(mc: &Mutation<'gc>, symbols: Symbols<'gc>, name: Symbol<'gc>, types: &[Shape<'gc>], constructor: bool, compiler: &Compiler<'_>) -> Result<Self, TypesError> {
        let strings = Strings::new(mc);
        let mut builder = ModuleBuilder::new(mc, name, compiler);
        let mut declared = Vec::with_capacity(types.len());
        let (mut left, mut form) = (types, 0);
        while let Some((planned, taken)) = Planned::first_of(mc, left, constructor)? {
            left = &left[taken..];
            mc.spend_work((planned.members.len() + planned.fields()) as u64).map_err(|_| CompileError::OutOfFuel)?;
            // The constructor of a type, or the variable of an enum.
            let (mut slots, mut named) = (Vec::with_capacity(planned.members.len()), None);
            for (text, _, member) in &planned.members {
                let symbol = symbols.intern_str(&strings, text).map_err(|_| ModuleError::OutOfMemory)?;
                let slot = builder.define(symbol.value(mc), form)?;
                slots.push(slot);
                if named.is_none() && matches!(member, Member::Make | Member::Name) {
                    named = Some(slot);
                }
            }
            declared.push(planned.declare(&mut builder, slots));
            builder.provide_type(mc, named.ok_or(ModuleError::NotDefined)?)?;
            form += 1;
        }
        builder.settle();
        builder.start(mc).map_err(ModuleError::from)?;
        let mut thunks = Vec::with_capacity(declared.len());
        for (declared, form) in declared.into_iter().zip(0..) {
            let core = declared.define(&mut builder, None);
            thunks.push(builder.compile(mc, form, Form::Expr(core))?);
        }
        Ok(Self { module: builder.finish(mc).map_err(ModuleError::from)?, thunks, warnings: Vec::new() })
    }
}
