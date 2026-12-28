//! Generates the bindings of a top-level `define-table-type` declaration. The types themselves are in [`ragwort_common_types::table`].
//!
//! `(define-table-type point (x (y #:mutable)))` defines the type `point-type`, the constructor `point` and the predicate `point?`.
//!
//! The type is made during declaration, before the module's code is compiled. So the generated operations hold it as a constant, and `match` knows its
//! fields. Known calls of the constructor and of the predicate expand to their operations, also from other modules.
//!
//! When a call may run before the declaration's code, the expansion first reads the procedure's variable with a check. So it fails as an ordinary call of an
//! undefined variable does.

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
    Make,
    Is,
}

impl Member {
    /// Returns the direct-call operation of the member for a type with `fields` fields in module slot `kind`, or `None` for the type, which is no
    /// procedure.
    fn inline(self, kind: u32, fields: u32) -> Option<Inline> {
        let kind = Operand::Slot(kind);
        match self {
            Member::Type => None,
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
            Member::Type => return kind,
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

/// A declared type and its bindings, before the module has variables for them. The caller makes a variable for each entry of `members`, in order,
/// and calls [`Planned::declare`].
pub struct Planned<'gc> {
    kind: Value<'gc>,
    fields: Vec<Box<str>>,
    /// The bindings and their names: the type, the constructor and the predicate.
    pub members: Vec<(String, Member)>,
}

impl<'gc> Planned<'gc> {
    /// Makes the type named by the symbol `name` with `fields`, and lists the bindings to define.
    pub fn new(mc: &Mutation<'gc>, name: Value<'gc>, fields: &[Declaration<'gc>]) -> Result<Self, ModuleError> {
        let name = Symbol::of(name).ok_or(ModuleError::Type)?;
        let (mut keys, mut mutable) = (Vec::new(), 0);
        for (position, field) in fields.iter().enumerate() {
            keys.push(field.name);
            if field.mutable && position < 64 {
                mutable |= 1 << position;
            }
        }
        let kind = Tables::new(mc).make_type(name.name(mc), &keys, mutable, None).map_err(|error| match error {
            ShapeError::Arena(_) => ModuleError::OutOfMemory,
            _ => ModuleError::Type,
        })?;
        Self::of(mc, kind)
    }

    /// Lists the bindings to define for the type `kind`, which exists already.
    pub fn of(mc: &Mutation<'gc>, kind: Shape<'gc>) -> Result<Self, ModuleError> {
        let strings = Strings::new(mc);
        let mut names = Vec::with_capacity(kind.len(mc));
        for position in 0..kind.len(mc) {
            let field = kind.key(mc, position).and_then(Symbol::of).ok_or(ModuleError::Type)?;
            names.push(to_string(&strings, field.name(mc)).into_boxed_str());
        }
        let text = to_string(&strings, kind.name(mc).ok_or(ModuleError::Type)?.name(mc));
        let members = vec![(format!("{text}-type"), Member::Type), (text.clone(), Member::Make), (format!("{text}?"), Member::Is)];
        Ok(Self { kind: kind.value(mc), fields: names, members })
    }

    /// Registers the declaration with `builder`. `slots` holds the slot of each entry of [`Planned::members`], in the same order.
    pub fn declare(self, builder: &mut ModuleBuilder<'_, 'gc>, slots: Vec<u32>) -> Declared<'gc> {
        // At most 64 fields, or the type could not be made.
        let fields = self.fields.len() as u32;
        let holder = slots[0];
        let mut members = Vec::with_capacity(slots.len());
        for (slot, (_, member)) in slots.into_iter().zip(self.members) {
            if let Some(inline) = member.inline(holder, fields) {
                builder.type_procedure(slot, inline, self.kind);
            }
            members.push((slot, member));
        }
        builder.define_type(TypeDef { kind: holder, fields: self.fields.into() }, self.kind, &members);
        Declared { kind: self.kind, members, fields }
    }
}

/// The slots of a declared type.
pub struct Declared<'gc> {
    pub kind: Value<'gc>,
    members: Vec<(u32, Member)>,
    fields: u32,
}

impl<'gc> Declared<'gc> {
    /// Builds the code that sets the declaration's variables. `meta` is the code of the meta table that all tables of the type share, if it has one. It runs
    /// before the constructor is defined.
    pub fn define(self, builder: &mut ModuleBuilder<'_, 'gc>, meta: Option<Core<'gc>>) -> Core<'gc> {
        let mut binds = Vec::new();
        if let Some(meta) = meta {
            let set = Core::Intrinsic(Prim::Intrinsic(Intrinsic::SetTypeMeta), vec![Core::Quote(self.kind), meta], None);
            binds.push((builder.locals().fresh(), set));
        }
        for (slot, member) in self.members {
            let value = member.value(self.kind, self.fields, builder.locals());
            binds.push((builder.locals().fresh(), Core::Set(Place::Slot { slot, checked: false }, Box::new(value))));
        }
        Core::Let(binds, Box::new(Core::Quote(Value::VOID)))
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
    /// has them as they are, with their meta tables. Two types of one name are an error.
    pub fn of_types(mc: &Mutation<'gc>, symbols: Symbols<'gc>, name: Symbol<'gc>, types: &[Shape<'gc>], compiler: &Compiler<'_>) -> Result<Self, TypesError> {
        let strings = Strings::new(mc);
        let mut builder = ModuleBuilder::new(mc, name, compiler);
        let mut declared = Vec::with_capacity(types.len());
        for (&kind, form) in types.iter().zip(0..) {
            let planned = Planned::of(mc, kind)?;
            mc.spend_work(planned.fields.len() as u64).map_err(|_| CompileError::OutOfFuel)?;
            let (mut slots, mut constructor) = (Vec::with_capacity(planned.members.len()), None);
            for (text, member) in &planned.members {
                let symbol = symbols.intern_str(&strings, text).map_err(|_| ModuleError::OutOfMemory)?;
                let slot = builder.define(symbol.value(mc), form)?;
                slots.push(slot);
                if *member == Member::Make {
                    constructor = Some(slot);
                }
            }
            declared.push(planned.declare(&mut builder, slots));
            builder.provide_type(mc, constructor.ok_or(ModuleError::NotDefined)?)?;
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
