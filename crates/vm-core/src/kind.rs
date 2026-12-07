//! Runtime value kinds returned by `type-of`.
//!
//! [`Kind::of`] inspects only the value's tag word (no heap reads), and every value belongs to
//! exactly one disjoint kind, enabling O(1) jump-table dispatch over type predicates.

use ragwort_types::gc::{Mutation, Object, Value};
use ragwort_types::kind::Basic;
use ragwort_types::string::Strings;
use ragwort_types::symbol::Symbols;
use ragwort_types::vector::{ImmutableVector, Vectors};

use crate::objects::{self, Vm};
use crate::{CoreIntrinsic, Fault};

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

            /// Returns the kind named `name`, if there is one.
            pub fn named(name: &str) -> Option<Kind> {
                match name {
                    $($name => Some(Kind::$kind),)*
                    _ => None,
                }
            }
        }
    };
}

// The kinds that code tests most often come first. A switch on the kind has a table up to the last kind that it tests, so low
// numbers for those kinds keep the tables short.
kinds! {
    /// Any number.
    Number = "number",
    String = "string",
    Pair = "pair",
    /// The empty list.
    Null = "null",
    Symbol = "symbol",
    Boolean = "boolean",
    Table = "table",
    Vector = "vector",
    /// A procedure, also a continuation: `procedure?` is true for both.
    Procedure = "procedure",
    Keyword = "keyword",
    Char = "char",
    Void = "void",
    Nil = "nil",
    None = "none",
    /// An instance of any struct type. `struct-type` gives the type.
    Struct = "struct",
    Bytevector = "bytevector",
    /// An external reference. `external-kind` gives its kind.
    External = "external",
    /// An error object.
    Error = "error",
    Coroutine = "coroutine",
    Box = "box",
    StructType = "struct-type",
    StringCursor = "string-cursor",
    StringBuilder = "string-builder",
    StringBuffer = "string-buffer",
    PromptTag = "prompt-tag",
    Syntax = "syntax",
    Weak = "weak",
    EphemeronTable = "ephemeron-table",
    /// A value of no other kind: an object that the VM uses for itself. A program does not get one in normal use.
    Object = "object",
}

/// Bitset of [`Kind`] values, with bit `kind.number()` set for each member.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Kinds(u64);

// Passed as a fixnum in `CoreIntrinsic::IsKindIn`, so the count must fit in 60 bits.
const _: () = assert!(Kind::ALL.len() <= 60);

impl Kinds {
    pub const NONE: Kinds = Kinds(0);
    /// Bitset containing every [`Kind`].
    pub const ALL: Kinds = Kinds((1 << Kind::ALL.len()) - 1);

    /// Returns a singleton set containing `kind`.
    pub const fn of(kind: Kind) -> Kinds {
        Kinds(1 << kind.number())
    }

    /// Decodes a bitmask into a [`Kinds`] set, or `None` if any unknown bits are set.
    pub const fn from_bits(bits: i64) -> Option<Kinds> {
        if bits < 0 || bits as u64 & !Kinds::ALL.0 != 0 {
            return None;
        }
        Some(Kinds(bits as u64))
    }

    pub const fn bits(self) -> i64 {
        self.0 as i64
    }

    pub const fn has(self, kind: Kind) -> bool {
        self.0 & 1 << kind.number() != 0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns the union of `self` and `other`.
    pub const fn or(self, other: Kinds) -> Kinds {
        Kinds(self.0 | other.0)
    }

    /// Returns the complement of `self` within [`Kinds::ALL`].
    pub const fn not(self) -> Kinds {
        Kinds(!self.0 & Kinds::ALL.0)
    }

    /// Returns the set difference `self \ other`.
    pub const fn without(self, other: Kinds) -> Kinds {
        Kinds(self.0 & !other.0)
    }

    /// Returns the exact [`Kinds`] accepted by `predicate`, or `None` if it inspects more than the
    /// value's kind (e.g. `list?` or `integer?`).
    pub const fn tested_by(predicate: CoreIntrinsic) -> Option<Kinds> {
        let kind = match predicate {
            CoreIntrinsic::IsBoolean => Kind::Boolean,
            CoreIntrinsic::IsNull => Kind::Null,
            CoreIntrinsic::IsNil => Kind::Nil,
            CoreIntrinsic::IsNone => Kind::None,
            CoreIntrinsic::IsVoid => Kind::Void,
            CoreIntrinsic::IsNumber => Kind::Number,
            CoreIntrinsic::IsChar => Kind::Char,
            CoreIntrinsic::IsString => Kind::String,
            CoreIntrinsic::IsSymbol => Kind::Symbol,
            CoreIntrinsic::IsKeyword => Kind::Keyword,
            CoreIntrinsic::IsPair => Kind::Pair,
            CoreIntrinsic::IsVector => Kind::Vector,
            CoreIntrinsic::IsBytevector => Kind::Bytevector,
            CoreIntrinsic::IsTable => Kind::Table,
            CoreIntrinsic::IsBox => Kind::Box,
            CoreIntrinsic::IsStringCursor => Kind::StringCursor,
            CoreIntrinsic::IsStringBuilder => Kind::StringBuilder,
            CoreIntrinsic::IsStringBuffer => Kind::StringBuffer,
            CoreIntrinsic::IsProcedure => Kind::Procedure,
            CoreIntrinsic::IsCoroutine => Kind::Coroutine,
            CoreIntrinsic::IsErrorObject => Kind::Error,
            CoreIntrinsic::IsSyntax => Kind::Syntax,
            CoreIntrinsic::IsStruct => Kind::Struct,
            CoreIntrinsic::IsStructType => Kind::StructType,
            CoreIntrinsic::IsExternal => Kind::External,
            _ => return None,
        };
        Some(Kinds::of(kind))
    }

    /// Returns the single type predicate matching exactly `self`, if one exists.
    pub fn predicate(self) -> Option<CoreIntrinsic> {
        CoreIntrinsic::ALL.iter().copied().find(|&predicate| Kinds::tested_by(predicate) == Some(self))
    }
}

impl Kind {
    /// Returns the discriminant of this kind (unstable across versions; do not persist).
    pub const fn number(self) -> u8 {
        self as u8
    }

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

    /// Returns the interned symbol for this kind, lazily caching all kind symbols on the arena's `Symbols` table.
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

    /// Interns all kind names once and caches them on `symbols`.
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

    /// Maps a VM-specific heap object to its [`Kind`], falling back to [`Kind::Object`].
    #[inline]
    fn of_object(value: Value<'_>) -> Kind {
        let Some((ty, _)) = value.object_parts() else { return Kind::Object };
        match usize::from(ty).checked_sub(usize::from(Vm::BASE)) {
            Some(place) if place < OBJECTS.len() => OBJECTS[place],
            _ => Kind::Object,
        }
    }
}

/// Number of VM object types in [`Vm`].
const TYPES: usize = (Vm::END - Vm::BASE) as usize;

/// Lookup table mapping each [`Vm`] object type index to its [`Kind`].
static OBJECTS: [Kind; TYPES] = objects();

/// Records `kind` for object type `T` in `table`.
const fn set<T: Object>(mut table: [Kind; TYPES], kind: Kind) -> [Kind; TYPES] {
    if let Some(number) = T::DESC.number {
        table[(number - Vm::BASE) as usize] = kind;
    }
    table
}

const fn objects() -> [Kind; TYPES] {
    let mut table = [Kind::Object; TYPES];
    table = set::<objects::Closure>(table, Kind::Procedure);
    table = set::<objects::Continuation>(table, Kind::Procedure);
    table = set::<objects::KeywordProcedure>(table, Kind::Procedure);
    table = set::<objects::Task>(table, Kind::Coroutine);
    table = set::<objects::Struct>(table, Kind::Struct);
    table = set::<objects::StructType>(table, Kind::StructType);
    table = set::<objects::Box>(table, Kind::Box);
    table = set::<objects::Tag>(table, Kind::PromptTag);
    table = set::<objects::Condition>(table, Kind::Error);
    table = set::<objects::StringBuilder>(table, Kind::StringBuilder);
    table = set::<objects::StringBuffer>(table, Kind::StringBuffer);
    table = set::<objects::WeakRef>(table, Kind::Weak);
    table = set::<objects::EphemeronTable>(table, Kind::EphemeronTable);
    table
}
