//! The hash of the intrinsics that the runtime's layout stamp covers: each operation, by its number, with what a compiler needs
//! to call it.
//!
//! The hashed bytes are little-endian: a `u32` count of operations, and then each operation in
//! order: its name, an `i64` arity (as in [`Def::arity`]), `u16` traits, the `i64` kinds that it returns, the `u8` number of
//! the kind it makes or 255, its needs (a `u8` tag 0 any, 1 first, 2 all, and the `i64` kinds), and its test (a `u8` tag 0
//! none, 1 some, then the `i64` sure and maybe kinds, a `u8` that is 1 if it is within a predicate, and then that predicate's
//! `u16` number). A name is a `u32` length and UTF-8 bytes.

use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_common_core::layout::hash;

use crate::{Def, Intrinsic, Needs};

#[cfg(test)]
#[path = "tests/intrinsic_index.rs"]
mod tests;

/// The kind number that stands for no kind.
const NO_KIND: u8 = 255;

impl Intrinsic {
    /// Returns the FNV-1a hash of the intrinsics and their facts, which the runtime's layout stamp covers.
    pub fn index_hash() -> u64 {
        let mut bytes = Vec::new();
        bytes.extend((Intrinsic::COUNT as u32).to_le_bytes());
        for intrinsic in Intrinsic::ALL {
            intrinsic.def().write(&mut bytes);
        }
        hash(&bytes)
    }
}

impl Def {
    /// Appends the bytes of this operation. See the module docs.
    fn write(&self, bytes: &mut Vec<u8>) {
        bytes.extend((self.name.len() as u32).to_le_bytes());
        bytes.extend(self.name.as_bytes());
        bytes.extend(self.arity.to_le_bytes());
        bytes.extend(self.traits.bits().to_le_bytes());
        bytes.extend(self.returns.bits().to_le_bytes());
        bytes.push(self.makes.map_or(NO_KIND, Kind::number));
        let (tag, kinds) = match self.needs {
            Needs::Any => (0, Kinds::NONE),
            Needs::First(kinds) => (1, kinds),
            Needs::All(kinds) => (2, kinds),
        };
        bytes.push(tag);
        bytes.extend(kinds.bits().to_le_bytes());
        let Some(test) = self.test else {
            bytes.push(0);
            return;
        };
        bytes.push(1);
        bytes.extend(test.sure.bits().to_le_bytes());
        bytes.extend(test.maybe.bits().to_le_bytes());
        match test.within {
            Some(within) => {
                bytes.push(1);
                bytes.extend(within.to_u16().to_le_bytes());
            }
            None => bytes.push(0),
        }
    }
}
