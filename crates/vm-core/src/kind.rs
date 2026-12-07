//! The kind of a value: what `type-of` returns the name of. It is read from the value's word alone, so finding it reads no memory
//! and takes the same time for every kind. See [`Kind::of`].
//!
//! The kinds do not overlap, and every value has one. So code that asks about several kinds in turn can ask once and branch on
//! the answer.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::kind::Basic;
use ragwort_types::string::Strings;
use ragwort_types::symbol::Symbols;
use ragwort_types::vector::{ImmutableVector, Vectors};

use crate::Fault;
use crate::objects::Vm;

/// Declares [`Kind`]: each kind and the name that `type-of` gives it.
macro_rules! kinds {
    ($($(#[$doc:meta])* $kind:ident = $name:literal,)*) => {
        /// The kind of a value. See the [module docs](self).
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        #[repr(u8)]
        pub enum Kind {
            $($(#[$doc])* $kind,)*
        }

        impl Kind {
            /// Every kind, in the order of their numbers.
            pub const ALL: &'static [Kind] = &[$(Kind::$kind),*];

            /// Returns the name of the kind, which `type-of` returns as a symbol.
            pub const fn name(self) -> &'static str {
                match self {
                    $(Kind::$kind => $name,)*
                }
            }
        }
    };
}

kinds! {
    Boolean = "boolean",
    /// The empty list.
    Null = "null",
    Nil = "nil",
    None = "none",
    Void = "void",
    /// Any number.
    Number = "number",
    Char = "char",
    String = "string",
    Symbol = "symbol",
    Keyword = "keyword",
    Pair = "pair",
    Vector = "vector",
    Bytevector = "bytevector",
    Table = "table",
    Box = "box",
    StringCursor = "string-cursor",
    StringBuilder = "string-builder",
    StringBuffer = "string-buffer",
    /// A procedure, also a continuation: `procedure?` is true for both.
    Procedure = "procedure",
    Coroutine = "coroutine",
    PromptTag = "prompt-tag",
    /// An error object.
    Error = "error",
    Syntax = "syntax",
    /// An instance of any struct type. `struct-type` gives the type.
    Struct = "struct",
    StructType = "struct-type",
    /// An external reference. `external-kind` gives its kind.
    External = "external",
    Weak = "weak",
    EphemeronTable = "ephemeron-table",
    /// A value of no other kind: an object that the VM uses for itself. A program does not get one in normal use.
    Object = "object",
}

impl Kind {
    /// Returns the kind of `value`.
    #[inline]
    pub fn of(value: Value<'_>) -> Kind {
        match Basic::of(value) {
            Basic::Boolean => Kind::Boolean,
            Basic::Null => Kind::Null,
            Basic::Nil => Kind::Nil,
            Basic::None => Kind::None,
            Basic::Void => Kind::Void,
            Basic::Number => Kind::Number,
            Basic::Char => Kind::Char,
            Basic::String => Kind::String,
            Basic::Symbol => Kind::Symbol,
            Basic::Keyword => Kind::Keyword,
            Basic::Pair => Kind::Pair,
            Basic::Vector => Kind::Vector,
            Basic::Bytevector => Kind::Bytevector,
            Basic::Table => Kind::Table,
            Basic::External => Kind::External,
            Basic::Syntax => Kind::Syntax,
            Basic::StringCursor => Kind::StringCursor,
            Basic::DefaultTag => Kind::PromptTag,
            Basic::Other => Kind::of_object(value),
        }
    }

    /// Returns the symbol of the kind's name, as `type-of` returns it. The arena keeps the symbols of all the kinds in one vector,
    /// which the first call makes. So a call looks no name up.
    #[inline]
    pub fn symbol<'gc>(self, mc: &Mutation<'gc>) -> Result<Value<'gc>, Fault> {
        let symbols = Symbols::of_arena(mc)?;
        if let Some(kept) = ImmutableVector::of(symbols.kept(mc))
            && let Some(symbol) = kept.get(mc, self as usize)
        {
            return Ok(symbol);
        }
        Self::keep(mc, symbols)?;
        self.symbol(mc)
    }

    /// Makes the vector of the symbols of all the kinds, and stores it with the intern table.
    #[cold]
    fn keep<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>) -> Result<(), Fault> {
        let strings = Strings::new(mc);
        let mut names = Vec::with_capacity(Kind::ALL.len());
        for kind in Kind::ALL {
            names.push(symbols.intern_str(&strings, kind.name())?.value(mc));
        }
        symbols.set_kept(mc, Vectors::new(mc).immutable_from_slice(&names)?.value(mc));
        Ok(())
    }

    /// Returns the kind of `value`, which is an object of no type of the types crate, or a constant that is no value of a program.
    fn of_object(value: Value<'_>) -> Kind {
        match Vm::of(value) {
            Some(Vm::Closure(_) | Vm::Continuation(_) | Vm::KeywordProcedure(_)) => Kind::Procedure,
            Some(Vm::Task(_)) => Kind::Coroutine,
            Some(Vm::Struct(_)) => Kind::Struct,
            Some(Vm::StructType(_)) => Kind::StructType,
            Some(Vm::Box(_)) => Kind::Box,
            Some(Vm::Tag(_)) => Kind::PromptTag,
            Some(Vm::Condition(_)) => Kind::Error,
            Some(Vm::StringBuilder(_)) => Kind::StringBuilder,
            Some(Vm::StringBuffer(_)) => Kind::StringBuffer,
            Some(Vm::WeakRef(_)) => Kind::Weak,
            Some(Vm::EphemeronTable(_)) => Kind::EphemeronTable,
            _ => Kind::Object,
        }
    }
}
