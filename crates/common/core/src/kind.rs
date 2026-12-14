//! Runtime value kinds returned by `type-of`.
//!
//! [`Kind::of_in`] inspects only the value's tag word (no heap reads), and every value belongs to
//! exactly one disjoint kind, enabling O(1) jump-table dispatch over type predicates.

use ragwort_common_types::gc::{Mutation, Object, Value};
use ragwort_common_types::kind::Basic;
use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::vector::{ImmutableVector, Vectors};

use crate::objects::{self, Common};
use crate::Fault;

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

// Passed as a fixnum to `kind-in?`, so the count must fit in 60 bits.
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

    /// Returns the intersection of `self` and `other`.
    pub const fn and(self, other: Kinds) -> Kinds {
        Kinds(self.0 & other.0)
    }

    /// Returns the kind if `self` holds exactly one.
    pub fn single(self) -> Option<Kind> {
        if self.0.count_ones() != 1 {
            return None;
        }
        Kind::ALL.get(self.0.trailing_zeros() as usize).copied()
    }
}

impl Kind {
    /// Returns the one value of the kind, if it has one.
    pub fn sole_value<'gc>(self) -> Option<Value<'gc>> {
        match self {
            Kind::Null => Some(Value::NULL),
            Kind::Nil => Some(Value::NIL),
            Kind::None => Some(Value::NONE),
            Kind::Void => Some(Value::VOID),
            _ => None,
        }
    }

    /// Returns the discriminant of this kind (unstable across versions; do not persist).
    pub const fn number(self) -> u8 {
        self as u8
    }

    /// Returns the kind of `value` in a back end whose object types from [`Common::BASE`] up have the kinds in `objects`. A
    /// type number past the end of `objects` has kind [`Kind::Object`].
    #[inline]
    pub fn of_in(value: Value<'_>, objects: &[Kind]) -> Kind {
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
            Basic::Other => Kind::of_object(value, objects),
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
    fn of_object(value: Value<'_>, objects: &[Kind]) -> Kind {
        let Some((ty, _)) = value.object_parts() else { return Kind::Object };
        match usize::from(ty).checked_sub(usize::from(Common::BASE)) {
            Some(place) if place < objects.len() => objects[place],
            _ => Kind::Object,
        }
    }
}

impl Kind {
    /// Records `kind` for object type `T` in `table`, a table of object kinds from [`Common::BASE`] up. A back end builds its
    /// table from [`Kind::object_table`] with this.
    pub const fn set_object<T: Object, const N: usize>(mut table: [Kind; N], kind: Kind) -> [Kind; N] {
        if let Some(number) = T::DESC.number {
            table[(number - Common::BASE) as usize] = kind;
        }
        table
    }

    /// Returns a table of `N` object kinds from [`Common::BASE`] up, with the kinds of the [`Common`] types. Every other type
    /// has kind [`Kind::Object`].
    pub const fn object_table<const N: usize>() -> [Kind; N] {
        let mut table = [Kind::Object; N];
        table = Self::set_object::<objects::KeywordProcedure, N>(table, Kind::Procedure);
        table = Self::set_object::<objects::Struct, N>(table, Kind::Struct);
        table = Self::set_object::<objects::StructType, N>(table, Kind::StructType);
        table = Self::set_object::<objects::Box, N>(table, Kind::Box);
        table = Self::set_object::<objects::Tag, N>(table, Kind::PromptTag);
        table = Self::set_object::<objects::Condition, N>(table, Kind::Error);
        table = Self::set_object::<objects::StringBuilder, N>(table, Kind::StringBuilder);
        table = Self::set_object::<objects::StringBuffer, N>(table, Kind::StringBuffer);
        table = Self::set_object::<objects::WeakRef, N>(table, Kind::Weak);
        table = Self::set_object::<objects::EphemeronTable, N>(table, Kind::EphemeronTable);
        table
    }
}
