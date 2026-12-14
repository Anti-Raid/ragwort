//! The static value type and its conversions.

use std::fmt;

use ragwort_common_types::gc::{self, ForeignRoot, Mutation, OutOfMemory};
use ragwort_common_types::num::{Ints, Nums};
use ragwort_bytecode_vm::kind::{Kind, kind_of};
use ragwort_bytecode_vm::{Equality, Fault};

use super::handle::{
    BoxRef, Bytevector, Coroutine, EphemeronTable, ErrorObject, External, Keyword, Number, Other, Pair, Procedure, PromptTag, RagwortString, StringBuffer, StringBuilder, StringCursor,
    Struct, StructType, Symbol, Syntax, Table, Vector, WeakRef,
};

/// The error of a conversion to a value of the arena.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    /// The arena has no room for the value.
    OutOfMemory,
    /// The handle is of an object of another arena.
    Foreign,
    /// The fuel of the run cannot pay for the work, such as flattening a long rope.
    OutOfFuel,
    /// An operation of the VM stopped with a fault that is none of the above.
    Fault(Fault),
}

impl Error {
    /// Converts the error of an operation that fails only for lack of memory or of fuel.
    pub(crate) fn of(error: gc::Error) -> Self {
        match error {
            gc::Error::OutOfWork => Self::OutOfFuel,
            _ => Self::OutOfMemory,
        }
    }
}

impl Error {
    /// Converts the fault of an operation of the VM.
    fn of_fault(fault: Fault) -> Self {
        match fault {
            Fault::OutOfMemory => Self::OutOfMemory,
            Fault::OutOfFuel => Self::OutOfFuel,
            other => Self::Fault(other),
        }
    }
}

impl From<OutOfMemory> for Error {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<ForeignRoot> for Error {
    fn from(_: ForeignRoot) -> Self {
        Self::Foreign
    }
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutOfMemory => formatter.write_str("out of memory"),
            Self::Foreign => formatter.write_str("the value belongs to another arena"),
            Self::OutOfFuel => formatter.write_str("out of fuel"),
            Self::Fault(fault) => formatter.write_str(fault.message()),
        }
    }
}

impl std::error::Error for Error {}

/// A value with no lifetime.
///
/// A value that is not an object is held as plain Rust data. An object is held as a handle of its kind, which keeps the object alive.
/// [`Value::from_gc`] makes one inside a step, and [`Value::to_gc`] gives the arena's value back inside a later step.
///
/// Two values are equal if they are the same plain data, or handles of the same object.
/// [`Value::eqv`] and [`Value::equal`] compare two values as `eqv?` and `equal?` do.
#[derive(Clone, PartialEq, Debug)]
pub enum Value {
    /// `#t` or `#f`.
    Boolean(bool),
    /// The empty list.
    Null,
    /// `#nil`.
    Nil,
    /// `#none`.
    None,
    /// The value of an expression that has no useful value.
    Void,
    /// An integer that fits in an `i64`. A larger one is a [`Value::Number`].
    Integer(i64),
    /// A flonum.
    Float(f64),
    Char(char),
    String(RagwortString),
    Symbol(Symbol),
    Keyword(Keyword),
    /// A number that is neither a [`Value::Integer`] nor a [`Value::Float`]: a larger integer, a ratio or a complex number.
    Number(Number),
    Bytevector(Bytevector),
    Pair(Pair),
    Vector(Vector),
    Table(Table),
    Struct(Struct),
    Procedure(Procedure),
    Coroutine(Coroutine),
    External(External),
    Box(BoxRef),
    /// A position in the text of a string. It is plain data.
    StringCursor(StringCursor),
    StringBuilder(StringBuilder),
    StringBuffer(StringBuffer),
    PromptTag(PromptTag),
    /// An error object.
    Error(ErrorObject),
    Syntax(Syntax),
    StructType(StructType),
    /// A weak reference that a program made.
    WeakRef(WeakRef),
    EphemeronTable(EphemeronTable),
    /// A value of any other kind: an object that the VM uses for itself. A program does not get one in normal use.
    Other(Other),
}

impl Value {
    /// Returns `value` as a static value. An object gets a handle, which can fail for lack of memory.
    ///
    /// The kind of the value is found once, from its word, and chooses the variant. So every kind costs the same here.
    #[inline]
    pub fn from_gc<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<Self, OutOfMemory> {
        // A fixnum is the most common value, and one test of its word finds it. The rest is a function of its own, so that this
        // test runs before any of that function's setup.
        if let Some(integer) = value.as_fixnum() {
            return Ok(Self::Integer(integer));
        }
        Self::of_kind(mc, value)
    }

    /// Returns `value`, which is no fixnum, as a static value.
    fn of_kind<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<Self, OutOfMemory> {
        Ok(match kind_of(value) {
            Kind::Boolean => Self::Boolean(value == gc::Value::TRUE),
            Kind::Null => Self::Null,
            Kind::Nil => Self::Nil,
            Kind::None => Self::None,
            Kind::Void => Self::Void,
            Kind::Number => return Self::number(mc, value),
            Kind::Char => match value.as_char() {
                Some(character) => Self::Char(character),
                None => Self::Other(Other::known(mc, value)?),
            },
            Kind::String => Self::String(RagwortString::known(mc, value)?),
            Kind::Symbol => Self::Symbol(Symbol::known(mc, value)?),
            Kind::Keyword => Self::Keyword(Keyword::known(mc, value)?),
            Kind::Bytevector => Self::Bytevector(Bytevector::known(mc, value)?),
            Kind::Pair => Self::Pair(Pair::known(mc, value)?),
            Kind::Vector => Self::Vector(Vector::known(mc, value)?),
            Kind::Table => Self::Table(Table::known(mc, value)?),
            Kind::Struct => Self::Struct(Struct::known(mc, value)?),
            Kind::Procedure => Self::Procedure(Procedure::known(mc, value)?),
            Kind::Coroutine => Self::Coroutine(Coroutine::known(mc, value)?),
            Kind::External => Self::External(External::known(mc, value)?),
            Kind::Box => Self::Box(BoxRef::known(mc, value)?),
            Kind::StringCursor => match StringCursor::of(value) {
                Some(cursor) => Self::StringCursor(cursor),
                None => Self::Other(Other::known(mc, value)?),
            },
            Kind::StringBuilder => Self::StringBuilder(StringBuilder::known(mc, value)?),
            Kind::StringBuffer => Self::StringBuffer(StringBuffer::known(mc, value)?),
            Kind::PromptTag => Self::PromptTag(PromptTag::known(mc, value)?),
            Kind::Error => Self::Error(ErrorObject::known(mc, value)?),
            Kind::Syntax => Self::Syntax(Syntax::known(mc, value)?),
            Kind::StructType => Self::StructType(StructType::known(mc, value)?),
            Kind::Weak => Self::WeakRef(WeakRef::known(mc, value)?),
            Kind::EphemeronTable => Self::EphemeronTable(EphemeronTable::known(mc, value)?),
            Kind::Object => Self::Other(Other::known(mc, value)?),
        })
    }

    /// Returns the number `value` as a static value: an integer that fits in an `i64`, a flonum, or a handle of any other number.
    fn number<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<Self, OutOfMemory> {
        if let Some(integer) = value.as_fixnum() {
            return Ok(Self::Integer(integer));
        }
        if let Some(float) = value.as_flonum(mc) {
            return Ok(Self::Float(float));
        }
        let nums = Nums::new(mc);
        if let Some(integer) = nums.integer(value)
            && let Some(small) = Ints(&nums).to_i64(integer)
        {
            return Ok(Self::Integer(small));
        }
        Ok(Self::Number(Number::known(mc, value)?))
    }

    /// Returns the value as a value of the arena. Fails if a handle is of an object of another arena. An integer or a flonum that does not
    /// fit in a value word is allocated, which can fail for lack of memory.
    pub fn to_gc<'gc>(&self, mc: &Mutation<'gc>) -> Result<gc::Value<'gc>, Error> {
        Ok(match self {
            Self::Boolean(flag) => {
                if *flag {
                    gc::Value::TRUE
                } else {
                    gc::Value::FALSE
                }
            }
            Self::Null => gc::Value::NULL,
            Self::Nil => gc::Value::NIL,
            Self::None => gc::Value::NONE,
            Self::Void => gc::Value::VOID,
            Self::Integer(integer) => match gc::Value::fixnum(*integer) {
                Some(value) => value,
                // The only failure of making an integer is the lack of memory.
                None => Ints(&Nums::new(mc)).from_i64(*integer).map_err(Error::of)?.value(),
            },
            Self::Float(float) => gc::Value::flonum(mc, *float)?,
            Self::Char(character) => gc::Value::char(*character),
            Self::String(string) => string.value(mc)?,
            Self::Symbol(symbol) => symbol.value(mc)?,
            Self::Keyword(keyword) => keyword.value(mc)?,
            Self::Number(number) => number.value(mc)?,
            Self::Bytevector(bytevector) => bytevector.value(mc)?,
            Self::Pair(pair) => pair.value(mc)?,
            Self::Vector(vector) => vector.value(mc)?,
            Self::Table(table) => table.value(mc)?,
            Self::Struct(instance) => instance.value(mc)?,
            Self::Procedure(procedure) => procedure.value(mc)?,
            Self::Coroutine(coroutine) => coroutine.value(mc)?,
            Self::External(external) => external.value(mc)?,
            Self::Box(boxed) => boxed.value(mc)?,
            Self::StringCursor(cursor) => cursor.value(),
            Self::StringBuilder(builder) => builder.value(mc)?,
            Self::StringBuffer(buffer) => buffer.value(mc)?,
            Self::PromptTag(tag) => tag.value(mc)?,
            Self::Error(error) => error.value(mc)?,
            Self::Syntax(syntax) => syntax.value(mc)?,
            Self::StructType(kind) => kind.value(mc)?,
            Self::WeakRef(weak) => weak.value(mc)?,
            Self::EphemeronTable(table) => table.value(mc)?,
            Self::Other(other) => other.value(mc)?,
        })
    }

    /// Returns whether the two values are the same for `eqv?`: the same object, the same plain data, or numbers of the same
    /// value and exactness.
    ///
    /// Fails if a handle is of an object of another arena.
    pub fn eqv(&self, mc: &Mutation<'_>, other: &Self) -> Result<bool, Error> {
        // The comparison is work of the host. A run in progress does not pay for it.
        let outer = mc.begin_work(u64::MAX);
        let same = Comparison::Eqv.of(mc, self, other);
        mc.end_work(outer);
        same
    }

    /// Returns whether the two values are the same for `equal?`: the same for [`Value::eqv`], or strings, bytevectors, pairs,
    /// vectors, boxes, structs or tables with the same contents.
    ///
    /// The comparison takes time in proportion to the contents, and ends on data with cycles. It uses memory of the arena, so
    /// it can fail for lack of it. It also fails if a handle is of an object of another arena.
    pub fn equal(&self, mc: &Mutation<'_>, other: &Self) -> Result<bool, Error> {
        // The comparison is work of the host. A run in progress does not pay for it.
        let outer = mc.begin_work(u64::MAX);
        let same = Comparison::Equal.of(mc, self, other);
        mc.end_work(outer);
        same
    }

    /// Returns the name of the value's kind, for messages.
    pub fn type_name(&self) -> &'static str {
        match self {
            Self::Boolean(_) => "boolean",
            Self::Null => "empty list",
            Self::Nil => "nil",
            Self::None => "none",
            Self::Void => "void",
            Self::Integer(_) => "integer",
            Self::Float(_) => "float",
            Self::Char(_) => "character",
            Self::String(_) => "string",
            Self::Symbol(_) => "symbol",
            Self::Keyword(_) => "keyword",
            Self::Number(_) => "number",
            Self::Bytevector(_) => "bytevector",
            Self::Pair(_) => "pair",
            Self::Vector(_) => "vector",
            Self::Table(_) => "table",
            Self::Struct(_) => "struct",
            Self::Procedure(_) => "procedure",
            Self::Coroutine(_) => "coroutine",
            Self::External(_) => "external value",
            Self::Box(_) => "box",
            Self::StringCursor(_) => "string cursor",
            Self::StringBuilder(_) => "string builder",
            Self::StringBuffer(_) => "string buffer",
            Self::PromptTag(_) => "prompt tag",
            Self::Error(_) => "error object",
            Self::Syntax(_) => "syntax object",
            Self::StructType(_) => "struct type",
            Self::WeakRef(_) => "weak reference",
            Self::EphemeronTable(_) => "ephemeron table",
            Self::Other(_) => "value",
        }
    }
}

/// A comparison of two static values.
#[derive(Clone, Copy)]
enum Comparison {
    Eqv,
    Equal,
}

impl Comparison {
    /// Compares the two values as values of the arena.
    fn of(self, mc: &Mutation<'_>, left: &Value, right: &Value) -> Result<bool, Error> {
        let left = left.to_gc(mc)?;
        let right = right.to_gc(mc)?;
        match self {
            Self::Eqv => Ok(Equality(mc).eqv(left, right)),
            Self::Equal => match Equality(mc).equal(left, right, u64::MAX) {
                Ok((same, _)) => Ok(same),
                Err(fault) => Err(Error::of_fault(fault)),
            },
        }
    }
}

/// Defines the conversions from the type of a variant to a [`Value`].
macro_rules! from {
    ($($variant:ident($from:ty),)*) => {$(
        impl From<$from> for Value {
            fn from(value: $from) -> Self {
                Self::$variant(value)
            }
        }
    )*};
}

from! {
    Boolean(bool),
    Integer(i64),
    Float(f64),
    Char(char),
    String(RagwortString),
    Symbol(Symbol),
    Keyword(Keyword),
    Number(Number),
    Bytevector(Bytevector),
    Pair(Pair),
    Vector(Vector),
    Table(Table),
    Struct(Struct),
    Procedure(Procedure),
    Coroutine(Coroutine),
    External(External),
    Box(BoxRef),
    StringCursor(StringCursor),
    StringBuilder(StringBuilder),
    StringBuffer(StringBuffer),
    PromptTag(PromptTag),
    Error(ErrorObject),
    Syntax(Syntax),
    StructType(StructType),
    WeakRef(WeakRef),
    EphemeronTable(EphemeronTable),
    Other(Other),
}
