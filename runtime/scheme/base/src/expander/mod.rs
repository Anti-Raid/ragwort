//! The expander that ragwort's front ends share. It gives a language hygienic macros.
//!
//! A front end reads its source into the expander's tree of syntax, and expands the tree to the compiler's core forms. This module has
//! the parts of that work that do not depend on the language:
//!
//! - [`scope`]: sets of scopes. Hygiene uses them, as in Racket. A binding form adds a fresh scope to the identifiers that it binds and to
//!   its body. Each macro step flips a fresh scope on its input and on its output. An identifier refers to the binding of its name whose
//!   scope set is the largest subset of the identifier's own.
//! - [`tree`]: the syntax tree, with scope operations that stay pending until a node is taken apart.
//! - [`Engine`]: the state of one expansion. It binds identifiers and resolves them, converts between the tree and the arena's syntax
//!   objects, and creates and runs the transformers of macros.
//! - [`Expand`]: the operations that expand expressions of the language: `syntax-case`, and the transformer of a macro definition.
//! - [`forms`]: the core forms, which the keywords of every language map to. The expander of every language expands them.
//!
//! # How a front end uses it
//!
//! A front end has a type of its own that holds an [`Engine`] and dereferences to it. The type implements [`Host`]: it names the type of
//! the language's keywords, and it expands one expression. The front end's forms are methods of that type. They call the engine for
//! everything in the list above, and the engine calls [`Host::expand`] for the expressions inside the forms that it handles.
//!
//! The engine does not know the forms of a language, except the core forms. A keyword is a value of the front end's own type, bound to a name.
//!
//! # Macros across modules
//!
//! A module can provide a macro that it defines at the top level. The module keeps the macro's transformer in a variable slot, and its
//! export says which language the macro's output is in. A module keeps the transformer of a macro only if another module can reach the macro. See
//! [`ModuleBuilder::finish`](ragwort_compiler::front::module::ModuleBuilder::finish). See [`Export::transformer`](ragwort_compiler::front::module::Export::transformer).
//! Another module can use the macro if the output is made of core forms, or if both modules have the same language.
//!
//! The output of a macro refers to bindings of the macro's own module. This works as follows:
//!
//! - Each identifier in a syntax object carries a binding value. For a module-level name, the value names the module that binds it. See [`Engine::binding_value`].
//! - A module's own names get their module when the module is finished. See [`Engine::seal`]. The module also keeps the binding of each such name, even if it does not export it.
//! - A variable or a macro that a macro's output defined has no name in the module. Its binding value holds its slot instead, and the module keeps it by slot.
//! - When another module expands the macro's output, an identifier that the macro introduced lacks that module's own scope. The engine then resolves
//!   it by its binding value. See [`Engine::origin`].

mod case;
mod convert;
mod engine;
mod expand;
pub mod forms;
mod macros;
pub mod scope;
mod table;
pub mod tree;

use std::fmt;

use ragwort_common_types::gc::OutOfMemory;

pub use crate::expander::engine::{Binding, Engine};
pub(crate) use crate::expander::engine::internal_name;
pub use crate::expander::expand::{Call, Ex, Expand, Host};
pub use crate::expander::forms::{CoreForm, Forms};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExpandErrorKind {
    /// A form does not have the parts that its syntax requires, or a syntactic keyword such as `if` is used as a variable.
    BadSyntax,
    /// One binding form or body binds the same identifier twice. Also reported when one form gives the same keyword or field twice.
    Duplicate,
    /// A definition appears where only an expression is allowed, or a `define-table-type`, `require` or
    /// `provide` form is not at the top level.
    Definition,
    /// A body does not end with an expression.
    NoExpression,
    /// A `set!` assigns an import.
    Immutable,
    /// A name is not a local variable, a definition of the module or an import. Also reported for
    /// an import that its module has not defined yet.
    Unbound,
    /// The module both defines and requires a name, or requires the name as two different imports.
    Conflict,
    /// The resolver did not find a required module, or it returned a module that was not built by a
    /// [`ModuleBuilder`](ragwort_compiler::front::module::ModuleBuilder).
    Resolve,
    /// A `require` names something that the required module does not export.
    NotProvided,
    /// A `provide` names something that the module does not define.
    NotDefined,
    /// An identifier has two candidate bindings, and neither binding's scope set is a subset of the other's.
    Ambiguous,
    /// The expander does not support this syntax yet. Examples are a `syntax-rules` form with a
    /// custom ellipsis and a quasiquoted `match` pattern.
    Unsupported,
    /// A macro transformer failed: it raised an error or yielded to the host. Also
    /// reported when a transformer expression does not evaluate to a procedure.
    Transformer,
    /// A macro transformer produced a non-datum runtime value (3D syntax), such as a procedure, coroutine, box, table, or external object.
    ThreeDSyntax,
    /// The macro transformers of a load used up their shared fuel budget (`engine::MACRO_FUEL`).
    MacroOutOfFuel,
    /// A macro transformer refers to a variable of the surrounding code. The variable does not
    /// exist when the transformer runs, because the code is still being expanded.
    Phase,
    /// Run-time code refers to a binding that exists only during expansion: a `define-for-syntax` variable, or a name that the
    /// module requires only `for-syntax`.
    ForSyntax,
    /// An `rg/intr` or a form that applies it names something that is not an intrinsic available to the code.
    UnknownIntrinsic,
    /// An `rg/host` names a function that the host does not have.
    UnknownHost { name: Box<str> },
    /// An `rg/intr` names an unsafe intrinsic outside of `rg/unsafe`, or in its safe version.
    Unsafe,
    /// The safe version of an `rg/unsafe` has an `rg/unsafe` of its own.
    UnsafeFallback,
    /// An `rg/unsafe` has no safe version.
    NoFallback,
    /// An `rg/intr/apply` names a request that cannot be spread (see `Request::spreads`). `apply` of its procedure spreads it instead.
    NoSpread,
    /// An `rg/intr` or `rg/host` has a number of arguments that the primitive or the host function does not accept.
    Arity { expected: ragwort_common_core::ExpectedArity, got: u32 },
    /// A `break` or `continue` names a loop that is not around it.
    Label,
    /// A `break` or `continue` names a loop around a lambda that it is in. A jump cannot leave a procedure.
    LabelInLambda,
    /// The code uses a macro of another language. The macro's output is not made of core forms, so only its own language can expand it.
    Language,
    /// A `match` over the variants of an enum has no clause for some variants, and no clause that matches every value. `missing` names
    /// those variants, as in `` `Shape:Circle`, `Shape:Rect` ``.
    MissingVariant { missing: Box<str> },
    /// A form binds a dotted name, such as `a.b`. The reader makes such a name a read of the key `b`, so it names no variable.
    DottedName,
    /// A property is on a list such as `[name default]`, where a form binds the name in the list.
    MisplacedProperty,
    /// An arena operation that expansion needed failed, for example because the arena ran out of memory.
    Arena(ragwort_common_types::Error),
}

impl From<OutOfMemory> for ExpandErrorKind {
    fn from(error: OutOfMemory) -> Self {
        Self::Arena(error.into())
    }
}

impl From<ragwort_common_types::Error> for ExpandErrorKind {
    fn from(error: ragwort_common_types::Error) -> Self {
        Self::Arena(error)
    }
}

/// An expansion error: its kind, and the byte range `start..end` of the source text where it occurred.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpandError {
    pub kind: ExpandErrorKind,
    pub start: u32,
    pub end: u32,
}

impl From<OutOfMemory> for ExpandError {
    fn from(error: OutOfMemory) -> Self {
        Self { kind: error.into(), start: 0, end: 0 }
    }
}

impl From<ragwort_common_types::Error> for ExpandError {
    fn from(error: ragwort_common_types::Error) -> Self {
        Self { kind: error.into(), start: 0, end: 0 }
    }
}

impl fmt::Display for ExpandErrorKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let ExpandErrorKind::Arity { expected, got } = *self {
            return write!(formatter, "wrong number of arguments ({expected}, got {got})");
        }
        formatter.write_str(match self {
            ExpandErrorKind::BadSyntax => "bad syntax",
            ExpandErrorKind::MisplacedProperty => "misplaced property: write it right before the name",
            ExpandErrorKind::DottedName => "a name cannot contain a dot",
            ExpandErrorKind::Duplicate => "duplicate identifier",
            ExpandErrorKind::Definition => "definition not allowed in expression context",
            ExpandErrorKind::NoExpression => "body must end with an expression",
            ExpandErrorKind::Immutable => "cannot assign to imported binding",
            ExpandErrorKind::Unbound => "undefined identifier",
            ExpandErrorKind::Conflict => "identifier both defined and required",
            ExpandErrorKind::Resolve => "module not found",
            ExpandErrorKind::NotProvided => "identifier not provided by module",
            ExpandErrorKind::NotDefined => "cannot provide undefined identifier",
            ExpandErrorKind::Ambiguous => "ambiguous identifier binding",
            ExpandErrorKind::Unsupported => "unsupported syntax",
            ExpandErrorKind::Transformer => "macro transformer failed",
            ExpandErrorKind::ThreeDSyntax => "3D syntax is not allowed in macro output",
            ExpandErrorKind::MacroOutOfFuel => "macro transformer ran out of fuel",
            ExpandErrorKind::Phase => "macro transformer references runtime variable",
            ExpandErrorKind::ForSyntax => "for-syntax binding used in runtime code",
            ExpandErrorKind::UnknownIntrinsic => "unknown intrinsic",
            ExpandErrorKind::UnknownHost { name } => return write!(formatter, "no host function named {name}"),
            ExpandErrorKind::Unsafe => "unsafe intrinsic outside of rg/unsafe",
            ExpandErrorKind::UnsafeFallback => "the safe version in rg/unsafe cannot contain rg/unsafe",
            ExpandErrorKind::NoFallback => "rg/unsafe needs a safe version: (rg/unsafe fast safe)",
            ExpandErrorKind::NoSpread => "request cannot be spread: use apply",
            ExpandErrorKind::Arity { .. } => unreachable!(),
            ExpandErrorKind::Label => "break or continue outside enclosing loop",
            ExpandErrorKind::LabelInLambda => "break or continue inside a lambda within its loop",
            ExpandErrorKind::Language => "macro from incompatible language",
            ExpandErrorKind::MissingVariant { missing } => return write!(formatter, "match has no clause for {missing}: add one, or a `_` clause"),
            ExpandErrorKind::Arena(ragwort_common_types::Error::OutOfMemory) => "out of memory",
            ExpandErrorKind::Arena(other) => ragwort_common_core::Fault::from(*other).message(),
        })
    }
}

impl fmt::Display for ExpandError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.start == 0 && self.end == 0 && matches!(self.kind, ExpandErrorKind::Arena(_)) {
            write!(formatter, "{}", self.kind)
        } else {
            write!(formatter, "{} at bytes {}..{}", self.kind, self.start, self.end)
        }
    }
}

impl std::error::Error for ExpandError {}
