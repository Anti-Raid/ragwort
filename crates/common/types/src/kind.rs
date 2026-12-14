//! The kind of a value, as far as the types of this crate tell. It is read from the value's word alone: the tag, and for an object
//! its type number. So finding it reads no memory and takes the same time for every kind.
//!
//! The VM adds the kinds of its own objects on top. See `ragwort_common_core::kind`.

use crate::gc::{Object, Tagged, Value};
use crate::num::Numbers;
use crate::objects::{self, Data};
use crate::string::Text;

/// The kind of a value. [`Basic::Other`] is an object of a type that this crate does not define, and a constant that is no value
/// of a program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Basic {
    Boolean,
    /// The empty list.
    Null,
    Nil,
    None,
    Void,
    /// Any number: a fixnum, a flonum, a larger integer, a ratio or a complex number.
    Number,
    Char,
    String,
    Symbol,
    Keyword,
    Pair,
    /// A vector of the arena or of a host.
    Vector,
    Bytevector,
    /// A table of the arena or of a host.
    Table,
    /// An external reference.
    External,
    Syntax,
    StringCursor,
    /// The default prompt tag, which is a constant.
    DefaultTag,
    Other,
}

impl Basic {
    /// Returns the kind of `value`. It is one test of the word's tag and, for an object or a constant, one read of a table.
    #[inline]
    pub fn of(value: Value<'_>) -> Basic {
        match value.tagged() {
            Tagged::Fixnum | Tagged::Flonum => Basic::Number,
            Tagged::Char => Basic::Char,
            Tagged::InlineString => Basic::String,
            Tagged::Cursor => Basic::StringCursor,
            Tagged::Constant(id) => {
                let id = id as usize;
                if id < CONSTANTS.len() {
                    CONSTANTS[id]
                } else {
                    Basic::Other
                }
            }
            Tagged::Object(ty) => {
                let ty = usize::from(ty);
                if ty < OBJECTS.len() {
                    OBJECTS[ty]
                } else {
                    Basic::Other
                }
            }
        }
    }
}

/// The number of type numbers that this crate's object types take. An object with a higher number is of a type of another crate.
const TYPES: usize = Data::END as usize;

/// The kind of each object type of this crate, by type number.
static OBJECTS: [Basic; TYPES] = objects();

/// The kind of each constant, by its id.
static CONSTANTS: [Basic; 17] = constants();

const fn constants() -> [Basic; 17] {
    let mut table = [Basic::Other; 17];
    table[Value::FALSE.constant_id() as usize] = Basic::Boolean;
    table[Value::TRUE.constant_id() as usize] = Basic::Boolean;
    table[Value::NULL.constant_id() as usize] = Basic::Null;
    table[Value::VOID.constant_id() as usize] = Basic::Void;
    table[Value::NIL.constant_id() as usize] = Basic::Nil;
    table[Value::NONE.constant_id() as usize] = Basic::None;
    table[Value::DEFAULT_TAG.constant_id() as usize] = Basic::DefaultTag;
    table
}

/// Sets the kind of type `T` in `table`.
const fn set<T: Object>(mut table: [Basic; TYPES], kind: Basic) -> [Basic; TYPES] {
    if let Some(number) = T::DESC.number {
        table[number as usize] = kind;
    }
    table
}

const fn objects() -> [Basic; TYPES] {
    let mut table = [Basic::Other; TYPES];
    // A boxed flonum is type 0 in every arena.
    table[0] = Basic::Number;
    let mut ty = Text::BASE;
    while ty < Text::END {
        table[ty as usize] = Basic::String;
        ty += 1;
    }
    let mut ty = Numbers::BASE;
    while ty < Numbers::END {
        table[ty as usize] = Basic::Number;
        ty += 1;
    }
    table = set::<objects::Sym>(table, Basic::Symbol);
    table = set::<objects::Keyword>(table, Basic::Keyword);
    table = set::<objects::Pair>(table, Basic::Pair);
    table = set::<objects::Vector>(table, Basic::Vector);
    table = set::<objects::ImmutableVector>(table, Basic::Vector);
    table = set::<objects::ExternVector>(table, Basic::Vector);
    table = set::<objects::Bytevector>(table, Basic::Bytevector);
    table = set::<objects::ImmutableBytevector>(table, Basic::Bytevector);
    table = set::<objects::ExternBytevector>(table, Basic::Bytevector);
    table = set::<objects::ExternMutBytevector>(table, Basic::Bytevector);
    table = set::<objects::Table>(table, Basic::Table);
    table = set::<objects::TableRecord>(table, Basic::Table);
    table = set::<objects::ExternTable>(table, Basic::Table);
    table = set::<objects::External>(table, Basic::External);
    table = set::<objects::Syntax>(table, Basic::Syntax);
    table
}
