//! A module after its macros are expanded, as Rust types.
//!
//! [`Host::expand`](super::Host::expand) gives the code of a module as ragwort lists, which `docs/EXPANDED-MODULES.md` describes. [`Module::read`] turns them into the types here, whose
//! parts have the names of that document.
//!
//! Expressions and data are stored flat and refer to each other by number, so deeply nested code needs no recursion to read or to drop. Code that visits them still has to mind the depth itself.
//!
//! ```
//! use ragwort::host::base::Slot;
//! use ragwort::host::{Expanded, Fault, Host};
//! use ragwort::host::expanded::{Expression, Form, Module, ReadError};
//!
//! /// Returns how many top-level definitions of `source` are constants.
//! fn constants(host: &mut Host<'_>, libraries: Slot, source: &str) -> Result<usize, ReadError> {
//!     let Expanded::Data(data) = host.expand("main", &[("main.rg", source)], libraries, &[])? else {
//!         return Ok(0);
//!     };
//!     let module = Module::read(host, &data, &[])?;
//!     let mut count = 0;
//!     for form in &module.forms {
//!         if let Form::Define(_, value) = form
//!             && matches!(module.expression(*value), Expression::Quote(_))
//!         {
//!             count += 1;
//!         }
//!     }
//!     Ok(count)
//! }
//! ```

mod read;

use std::fmt;

use super::Fault;
use super::base::Kind;

/// An expression of a [`Module`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExpressionId(u32);

/// A constant of a [`Module`], or a part of one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DatumId(u32);

/// A local variable. Its number is unique in the module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalId(pub u32);

/// A variable of a module, by its position in [`Module::variables`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VariableSlot(pub u32);

/// The target of [`Expression::Break`] and [`Expression::Continue`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Label(pub u32);

/// Where code stands: a position in [`Module::files`], and the bytes where the code starts and ends. A procedure knows only where it starts, so its `end` is its `start`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub file: u32,
    pub start: u32,
    pub end: u32,
}

/// A constant. Two parts of a constant can be the same [`DatumId`], but no constant contains itself.
#[derive(Clone, Debug, PartialEq)]
pub enum Datum {
    /// An integer that fits an `i64`.
    Integer(i64),
    /// Any other exact number, or a complex one, as it is written.
    Number(String),
    Real(f64),
    Boolean(bool),
    Char(char),
    String(String),
    Symbol(String),
    /// The name of a keyword, without `#:`.
    Keyword(String),
    /// `()`
    Null,
    Nil,
    None,
    Void,
    /// At least one item, and the tail of an improper list.
    List(Vec<DatumId>, Option<DatumId>),
    Vector(Vec<DatumId>),
    /// A type of tables. Two types can have the same name, so it has a number: see [`Module::table_type`].
    TableType(TableTypeId),
    /// A table without fields that has this type, such as the one table of a variant without fields.
    Table(TableTypeId),
    /// A value that has no written form, such as a procedure, or one that this does not read, such as a bytevector.
    Other(Kind),
}

/// What the code says about itself: `(key)` or `(key datum)`.
#[derive(Clone, Debug, PartialEq)]
pub struct Property {
    pub key: String,
    pub datum: Option<DatumId>,
}

/// A name in the datum of a property, which means something in the program. A name that means nothing there is a [`Datum::Symbol`]. See [`Module::name`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Name<'m> {
    pub name: &'m str,
    pub means: Meaning<'m>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Meaning<'m> {
    /// A variable of this module.
    Variable(VariableSlot),
    /// A variable of another module.
    Import { module: &'m str, slot: VariableSlot },
    /// Anything else that the program binds, such as a local variable or a macro.
    Other,
}

/// A local variable where it is bound.
#[derive(Clone, Debug, PartialEq)]
pub struct Binder {
    pub local: LocalId,
    /// The name in the source, if it has one.
    pub name: Option<String>,
    /// Outermost first.
    pub properties: Vec<Property>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Binding {
    pub binder: Binder,
    pub value: ExpressionId,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Parameter {
    pub binder: Binder,
    /// The value if a call omits the argument.
    pub default: Option<ExpressionId>,
}

/// One way to call a procedure.
#[derive(Clone, Debug, PartialEq)]
pub struct Clause {
    pub id: u32,
    pub parameters: Vec<Parameter>,
    pub rest: Option<Binder>,
    pub body: ExpressionId,
}

/// Where an operation of [`Expression::Primitive`] is from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Library {
    Intrinsic,
    Request,
    Machine,
    /// A function of the host.
    Host,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Expression {
    Quote(DatumId),
    /// No value yet. It is only the value of a `Letrec` binding of a `define-values`, whose `SetLocal` comes in a later binding. Reading the variable before is an error.
    Undefined,
    Local(LocalId),
    Variable(VariableSlot),
    /// A variable of another module, which calls it `name`.
    Import { module: String, slot: VariableSlot, name: Option<String> },
    If { test: ExpressionId, then: ExpressionId, other: ExpressionId },
    /// Evaluates the arm with the number `index`, or `other` if there is none.
    Switch { index: ExpressionId, arms: Vec<ExpressionId>, other: ExpressionId },
    Let(Vec<Binding>, ExpressionId),
    /// As by `letrec*`.
    Letrec(Vec<Binding>, ExpressionId),
    SetLocal(LocalId, ExpressionId),
    SetVariable(VariableSlot, ExpressionId),
    Call(ExpressionId, Vec<ExpressionId>),
    /// An operation of the runtime. If `spread` is set, the last argument is a list with the remaining arguments.
    Primitive { library: Library, name: String, arguments: Vec<ExpressionId>, spread: bool },
    Lambda(Clause),
    CaseLambda(Vec<Clause>),
    /// Runs `body` again until a `Break`. The end of `body` starts the next round with the same values.
    Loop { label: Label, bindings: Vec<Binding>, body: ExpressionId },
    Block(Label, ExpressionId),
    Break(Label, ExpressionId),
    /// Starts the next round. Without values, the variables keep theirs.
    Continue(Label, Vec<ExpressionId>),
    Receive { binders: Vec<Binder>, producer: ExpressionId, body: ExpressionId },
    Guard { binder: Binder, body: ExpressionId, handler: ExpressionId },
    Property(Property, ExpressionId),
}

impl Expression {
    /// Returns the expressions that this one is made of, in the order in which the data has them.
    pub fn parts(&self) -> Vec<ExpressionId> {
        match self {
            Self::Quote(_) | Self::Undefined | Self::Local(_) | Self::Variable(_) | Self::Import { .. } => Vec::new(),
            Self::If { test, then, other } => vec![*test, *then, *other],
            Self::Switch { index, arms, other } => {
                let mut parts = vec![*index];
                parts.extend(arms);
                parts.push(*other);
                parts
            }
            Self::Let(bindings, body) | Self::Letrec(bindings, body) | Self::Loop { bindings, body, .. } => {
                let mut parts = Vec::with_capacity(bindings.len() + 1);
                for binding in bindings {
                    parts.push(binding.value);
                }
                parts.push(*body);
                parts
            }
            Self::SetLocal(_, value) | Self::SetVariable(_, value) | Self::Block(_, value) | Self::Break(_, value) | Self::Property(_, value) => vec![*value],
            Self::Call(procedure, arguments) => {
                let mut parts = vec![*procedure];
                parts.extend(arguments);
                parts
            }
            Self::Primitive { arguments, .. } | Self::Continue(_, arguments) => arguments.clone(),
            Self::Lambda(clause) => clause.parts(),
            Self::CaseLambda(clauses) => {
                let mut parts = Vec::new();
                for clause in clauses {
                    parts.extend(clause.parts());
                }
                parts
            }
            Self::Receive { producer, body, .. } => vec![*producer, *body],
            Self::Guard { body, handler, .. } => vec![*body, *handler],
        }
    }
}

impl Clause {
    /// Returns the defaults of the parameters, and the body.
    fn parts(&self) -> Vec<ExpressionId> {
        let mut parts = Vec::with_capacity(self.parameters.len() + 1);
        for parameter in &self.parameters {
            parts.extend(parameter.default);
        }
        parts.push(self.body);
        parts
    }
}

/// A variable of the module.
#[derive(Clone, Debug, PartialEq)]
pub struct Variable {
    pub name: String,
    /// Outermost first.
    pub properties: Vec<Property>,
    /// Whether a `set!` changes it.
    pub assigned: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeKind {
    Table,
    /// Its variants follow it in [`Module::types`].
    Enum,
    Variant,
}

/// The number of a type of tables, which is the same wherever the module has the type as a constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TableTypeId(pub u32);

/// A table type or an enum that the module defines.
#[derive(Clone, Debug, PartialEq)]
pub struct TypeDeclaration {
    pub kind: TypeKind,
    pub name: String,
    /// The variable with the name of the form. It holds the constructor, or the type itself if `constructor` is not set.
    pub slot: VariableSlot,
    /// The variable that holds the type.
    pub type_slot: VariableSlot,
    /// The variable that holds the test.
    pub test: VariableSlot,
    pub constructor: bool,
    pub fields: Vec<Field>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Field {
    pub name: String,
    pub properties: Vec<Property>,
    pub mutable: bool,
}

/// Something that the module provides under `name`.
#[derive(Clone, Debug, PartialEq)]
pub struct Provided {
    pub name: String,
    pub what: ProvidedKind,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ProvidedKind {
    Variable(VariableSlot),
    /// A macro, or a variable for code that runs during expansion.
    Syntax,
    /// A variable of another module, which calls it `original`.
    Import { module: String, slot: VariableSlot, original: Option<String> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    Define(VariableSlot, ExpressionId),
    Expression(ExpressionId),
    /// The code that a form like `struct` expands to. [`Module::types`] says what it defines.
    DefineTypes(ExpressionId),
}

#[derive(Clone, Debug)]
struct Node {
    expression: Expression,
    place: Option<Place>,
}

/// An expanded module.
#[derive(Clone, Debug, Default)]
pub struct Module {
    pub name: String,
    /// The names of the files that places are in.
    pub files: Vec<String>,
    pub variables: Vec<Variable>,
    pub types: Vec<TypeDeclaration>,
    pub provides: Vec<Provided>,
    pub forms: Vec<Form>,
    nodes: Vec<Node>,
    data: Vec<Datum>,
    /// The names of the table types.
    table_types: Vec<String>,
}

impl Module {
    /// The version of the format that this crate reads.
    pub const VERSION: i64 = 1;

    pub fn expression(&self, id: ExpressionId) -> &Expression {
        &self.nodes[id.0 as usize].expression
    }

    /// Returns where the expression stands, or `None` for code that comes from no source.
    pub fn place(&self, id: ExpressionId) -> Option<Place> {
        self.nodes[id.0 as usize].place
    }

    /// Returns the name of a type of tables, which its form gave it.
    pub fn table_type(&self, id: TableTypeId) -> &str {
        &self.table_types[id.0 as usize]
    }

    pub fn datum(&self, id: DatumId) -> &Datum {
        &self.data[id.0 as usize]
    }

    /// Returns all expressions of the module.
    pub fn expressions(&self) -> impl Iterator<Item = &Expression> {
        self.nodes.iter().map(|node| &node.expression)
    }

    /// Returns the name that `id`, a part of the datum of a property, stands for, if it means something in the program.
    ///
    /// The data has such a name as a vector of three items, so a vector like `#(a b 1)` in the source looks the same.
    pub fn name(&self, id: DatumId) -> Option<Name<'_>> {
        let Datum::Vector(items) = self.datum(id) else { return None };
        let [name, module, slot] = items.as_slice() else { return None };
        let Datum::Symbol(name) = self.datum(*name) else { return None };
        let means = match (self.datum(*module), self.datum(*slot)) {
            (Datum::Boolean(false), Datum::Boolean(false)) => Meaning::Other,
            (Datum::Boolean(true), Datum::Integer(slot)) => Meaning::Variable(VariableSlot(u32::try_from(*slot).ok()?)),
            (Datum::Symbol(module), Datum::Integer(slot)) => Meaning::Import { module, slot: VariableSlot(u32::try_from(*slot).ok()?) },
            _ => return None,
        };
        Some(Name { name, means })
    }
}

/// Why [`Module::read`] failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReadError {
    /// The runtime failed.
    Fault(Fault),
    /// The data has a version other than [`Module::VERSION`].
    Version(i64),
    /// The data does not have the form that this crate knows. The text names the part.
    Malformed(&'static str),
    /// A constant contains itself. Only a macro can make one.
    Cyclic,
    /// The module has more parts than [`Module::read`] reads.
    TooLarge,
}

impl From<Fault> for ReadError {
    fn from(fault: Fault) -> Self {
        Self::Fault(fault)
    }
}

impl fmt::Display for ReadError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fault(fault) => write!(formatter, "{fault}"),
            Self::Version(version) => write!(formatter, "the expanded module has version {version}, not {}", Module::VERSION),
            Self::Malformed(part) => write!(formatter, "malformed expanded module: {part}"),
            Self::Cyclic => write!(formatter, "a constant contains itself"),
            Self::TooLarge => write!(formatter, "the module is too large"),
        }
    }
}

impl std::error::Error for ReadError {}

