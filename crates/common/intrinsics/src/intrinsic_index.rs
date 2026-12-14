//! The index of a runtime's intrinsics: each operation, by its number, with what a compiler needs to call it. The runtime
//! publishes it in its [`SECTION`] custom section and in its memory, as it does the layout descriptor.
//!
//! The bytes are little-endian: the magic `rgin`, a `u32` format, a `u32` count of operations, and then each operation in
//! order: its name, an `i64` arity (as in [`Def::arity`]), `u16` traits, the `i64` kinds that it returns, the `u8` number of
//! the kind it makes or 255, its needs (a `u8` tag 0 any, 1 first, 2 all, and the `i64` kinds), and its test (a `u8` tag 0
//! none, 1 some, then the `i64` sure and maybe kinds, a `u8` that is 1 if it is within a predicate, and then that predicate's
//! `u16` number). A name is a `u32` length and UTF-8 bytes.

use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_common_core::layout::{Descriptor, append_custom_section, custom_section};

use crate::{Def, Intrinsic, Needs};

#[cfg(test)]
#[path = "tests/intrinsic_index.rs"]
mod tests;

/// Name of the custom section that carries the index in the runtime's module.
pub const SECTION: &str = "ragwort.intrinsics";
const MAGIC: [u8; 4] = *b"rgin";
/// Version of the byte format.
const FORMAT: u32 = 3;
/// The kind number that stands for no kind.
const NO_KIND: u8 = 255;

/// The intrinsics of a runtime. An operation's number in `gc_intrinsic` is its position.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct IntrinsicIndex {
    pub ops: Vec<IndexedOp>,
}

/// What an [`IndexedOp`] accepts, as a type predicate. See [`Test`](crate::Test).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndexedTest {
    pub sure: Kinds,
    pub maybe: Kinds,
    /// The number of the predicate that every value passing this one also passes.
    pub within: Option<u16>,
}

/// An operation of an [`IntrinsicIndex`], with the facts of its [`Def`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct IndexedOp {
    pub name: String,
    pub arity: i64,
    pub traits: u16,
    pub returns: Kinds,
    pub makes: Option<Kind>,
    pub needs: Needs,
    pub test: Option<IndexedTest>,
}

impl IntrinsicIndex {
    /// Returns the index of the intrinsics of this build, in the order of their numbers.
    pub fn current() -> Self {
        let mut ops = Vec::with_capacity(Intrinsic::COUNT);
        for intrinsic in Intrinsic::ALL {
            ops.push(IndexedOp::of(intrinsic.def()));
        }
        Self { ops }
    }

    /// Returns the number of the operation named `name`.
    pub fn find(&self, name: &str) -> Option<u16> {
        let position = self.ops.iter().position(|found| found.name == name)?;
        u16::try_from(position).ok()
    }

    /// Returns the bytes of the index. See the module docs.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend(MAGIC);
        bytes.extend(FORMAT.to_le_bytes());
        bytes.extend((self.ops.len() as u32).to_le_bytes());
        for op in &self.ops {
            op.write(&mut bytes);
        }
        bytes
    }

    /// Reads an index. Returns `None` for another magic or format, or bytes that do not parse.
    pub fn parse(bytes: &[u8]) -> Option<Self> {
        let mut reader = Reader { bytes };
        if reader.take(4)? != MAGIC || reader.u32()? != FORMAT {
            return None;
        }
        let count = reader.u32()?;
        let mut ops = Vec::new();
        for _ in 0..count {
            ops.push(IndexedOp::read(&mut reader)?);
        }
        if !reader.bytes.is_empty() {
            return None;
        }
        Some(Self { ops })
    }

    /// Returns the FNV-1a hash of the index's bytes, the value of [`Key::Intrinsics`](ragwort_common_core::layout::Key::Intrinsics).
    pub fn hash(&self) -> u64 {
        Descriptor::hash(&self.to_bytes())
    }

    /// Reads the index from the [`SECTION`] custom section of a Wasm module.
    pub fn from_module(module: &[u8]) -> Option<Self> {
        Self::parse(custom_section(module, SECTION)?)
    }

    /// Appends the index to a Wasm module as its [`SECTION`] custom section.
    pub fn append_to(&self, module: &mut Vec<u8>) {
        append_custom_section(module, SECTION, &self.to_bytes());
    }

    fn write_name(bytes: &mut Vec<u8>, name: &str) {
        bytes.extend((name.len() as u32).to_le_bytes());
        bytes.extend(name.as_bytes());
    }
}

impl IndexedOp {
    /// Returns the entry of `def`.
    fn of(def: &Def) -> Self {
        let mut test = None;
        if let Some(found) = def.test {
            test = Some(IndexedTest { sure: found.sure, maybe: found.maybe, within: found.within.map(Intrinsic::to_u16) });
        }
        Self { name: def.name.to_owned(), arity: def.arity, traits: def.traits.bits(), returns: def.returns, makes: def.makes, needs: def.needs, test }
    }

    fn write(&self, bytes: &mut Vec<u8>) {
        IntrinsicIndex::write_name(bytes, &self.name);
        bytes.extend(self.arity.to_le_bytes());
        bytes.extend(self.traits.to_le_bytes());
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
                bytes.extend(within.to_le_bytes());
            }
            None => bytes.push(0),
        }
    }

    fn read(reader: &mut Reader<'_>) -> Option<Self> {
        let name = reader.name()?;
        let arity = reader.i64()?;
        let traits = reader.u16()?;
        let returns = Kinds::from_bits(reader.i64()?)?;
        let makes = match reader.u8()? {
            NO_KIND => None,
            number => Some(*Kind::ALL.get(usize::from(number))?),
        };
        let tag = reader.u8()?;
        let kinds = Kinds::from_bits(reader.i64()?)?;
        let needs = match tag {
            0 => Needs::Any,
            1 => Needs::First(kinds),
            2 => Needs::All(kinds),
            _ => return None,
        };
        let test = match reader.u8()? {
            0 => None,
            1 => {
                let sure = Kinds::from_bits(reader.i64()?)?;
                let maybe = Kinds::from_bits(reader.i64()?)?;
                let within = match reader.u8()? {
                    0 => None,
                    1 => Some(reader.u16()?),
                    _ => return None,
                };
                Some(IndexedTest { sure, maybe, within })
            }
            _ => return None,
        };
        Some(Self { name, arity, traits, returns, makes, needs, test })
    }
}

/// Reads the fields of an index in order.
struct Reader<'a> {
    bytes: &'a [u8],
}

impl<'a> Reader<'a> {
    fn take(&mut self, count: usize) -> Option<&'a [u8]> {
        let (taken, rest) = self.bytes.split_at_checked(count)?;
        self.bytes = rest;
        Some(taken)
    }

    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    fn i64(&mut self) -> Option<i64> {
        Some(i64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }

    fn name(&mut self) -> Option<String> {
        let length = self.u32()?;
        let bytes = self.take(usize::try_from(length).ok()?)?;
        String::from_utf8(bytes.to_vec()).ok()
    }
}
