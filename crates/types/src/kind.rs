//! The kind of a value, as far as the types of this crate tell. It is read from the value's word alone: the tag, and for an object
//! its type number. So finding it reads no memory and takes the same time for every kind.
//!
//! The VM adds the kinds of its own objects on top. See `ragwort_vm_core::kind`.

use crate::gc::{Tagged, Value};
use crate::num::Numbers;
use crate::objects::Data;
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
    /// Returns the kind of `value`.
    #[inline]
    pub fn of(value: Value<'_>) -> Basic {
        match value.tagged() {
            Tagged::Fixnum | Tagged::Flonum => Basic::Number,
            Tagged::Char => Basic::Char,
            Tagged::InlineString => Basic::String,
            Tagged::Cursor => Basic::StringCursor,
            Tagged::Constant => constant(value),
            Tagged::Object(ty) => object(value, ty),
        }
    }
}

fn constant(value: Value<'_>) -> Basic {
    if value == Value::TRUE || value == Value::FALSE {
        Basic::Boolean
    } else if value == Value::NULL {
        Basic::Null
    } else if value == Value::VOID {
        Basic::Void
    } else if value == Value::NIL {
        Basic::Nil
    } else if value == Value::NONE {
        Basic::None
    } else if value == Value::DEFAULT_TAG {
        Basic::DefaultTag
    } else {
        Basic::Other
    }
}

/// Returns the kind of the object `value`, whose type number is `ty`.
#[inline]
fn object(value: Value<'_>, ty: u16) -> Basic {
    // A boxed flonum is type 0 in every arena.
    if ty == 0 || (Numbers::BASE..Numbers::END).contains(&ty) {
        return Basic::Number;
    }
    if (Text::BASE..Text::END).contains(&ty) {
        return Basic::String;
    }
    match Data::of(value) {
        Some(Data::Sym(_)) => Basic::Symbol,
        Some(Data::Keyword(_)) => Basic::Keyword,
        Some(Data::Pair(_)) => Basic::Pair,
        Some(Data::Vector(_) | Data::ImmutableVector(_) | Data::ExternVector(_)) => Basic::Vector,
        Some(Data::Bytevector(_) | Data::ImmutableBytevector(_) | Data::ExternBytevector(_) | Data::ExternMutBytevector(_)) => Basic::Bytevector,
        Some(Data::Table(_) | Data::TableRecord(_) | Data::ExternTable(_)) => Basic::Table,
        Some(Data::External(_)) => Basic::External,
        Some(Data::Syntax(_)) => Basic::Syntax,
        _ => Basic::Other,
    }
}
