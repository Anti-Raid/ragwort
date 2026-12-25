//! External references: opaque tokens that the host gives to a program.
//!
//! An [`ExternalRef`] holds a kind and a number, and only the host knows what they mean. A program can pass a reference around,
//! store it and hand it back to the host's functions, but it cannot make one.
//!
//! If the kind has the bit [`ExternalRef::INDEXED`], the number is an index in a list that the host keeps. A collection then tells
//! the host which indexes no reference names any more: see [`crate::gc::host_marks`].
//!
//! ```
//! use ragwort_common_types::external::ExternalRefs;
//! use ragwort_common_types::gc::Arena;
//!
//! let mut arena = Arena::new(1 << 20, 0);
//! arena.mutate(|mc| {
//!     let externals = ExternalRefs::new(mc);
//!     let ann = externals.make(1, 7).unwrap();
//!     let same = externals.make(1, 7).unwrap();
//!     assert!(ann != same && ann.same(mc, same));
//!     assert_eq!((ann.kind(mc), ann.number(mc)), (1, 7));
//! });
//! ```
//!
//! Two references with the same kind and number are `equal?` and the same key of a table. For `eq?` and `eqv?`, a reference is the
//! same as itself and nothing else.

use crate::gc::host_marks::INDEXED;
use crate::gc::{Arena, Gc, Mutation, OutOfMemory, Value};
use crate::objects::{self, Data, ExternalFields};

#[cfg(test)]
#[path = "tests/external.rs"]
mod tests;

/// A reference to something of the host.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExternalRef<'gc>(Gc<'gc, objects::External>);

impl<'gc> ExternalRef<'gc> {
    /// The bit of a kind which says that the number is an index in the host's list.
    pub const INDEXED: u32 = INDEXED;
    /// The highest kind, that bit included.
    pub const MAX_KIND: u32 = 2 * INDEXED - 1;

    #[inline]
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::External(external)) => Some(Self(external)),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        Value::object(mc, self.0)
    }

    pub fn kind(self, mc: &Mutation<'gc>) -> u32 {
        self.0.kind(mc)
    }

    pub fn number(self, mc: &Mutation<'gc>) -> u32 {
        self.0.number(mc)
    }

    /// Returns whether the two have the same kind and number.
    pub fn same(self, mc: &Mutation<'gc>, other: Self) -> bool {
        self == other || self.kind(mc) == other.kind(mc) && self.number(mc) == other.number(mc)
    }

    /// Returns a hash of the kind and the number.
    pub fn hash(self, mc: &Mutation<'gc>) -> u64 {
        u64::from(self.number(mc)) | u64::from(self.kind(mc)) << 32
    }
}

/// External reference operations for one mutation.
#[derive(Clone, Copy)]
pub struct ExternalRefs<'a, 'gc> {
    mc: &'a Mutation<'gc>,
}

impl<'a, 'gc> ExternalRefs<'a, 'gc> {
    /// Registers the internal external object descriptor on `arena` so that a host can write references before Rust makes one.
    pub fn register(arena: &mut Arena) -> Result<(), OutOfMemory> {
        arena.register::<objects::External>()
    }

    pub fn new(mc: &'a Mutation<'gc>) -> Self {
        Self { mc }
    }

    /// Creates a reference with the kind `kind`, at most [`ExternalRef::MAX_KIND`], and the number `number`. A number that is an index must have a bit already: see
    /// [`Mutation::grow_marks`].
    pub fn make(&self, kind: u32, number: u32) -> Result<ExternalRef<'gc>, OutOfMemory> {
        let made = objects::External::new(self.mc, kind, number)?;
        if kind & INDEXED != 0 {
            self.mc.mark_index(u64::from(number));
        }
        Ok(ExternalRef(made))
    }
}
