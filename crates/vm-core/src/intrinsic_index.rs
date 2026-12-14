//! The index of a runtime's intrinsics: each group's operations, by position, with what a compiler needs to call them.
//! The runtime publishes it in its [`SECTION`] custom section and in its memory, as it does the layout descriptor.
//!
//! The bytes are little-endian: the magic `rgin`, a `u32` format, a `u32` count of groups, and then each group in order:
//! its name and a `u32` count of operations, each with its name, an `i64` arity (as in [`IntrinsicOp::arity`]), `u16`
//! traits, a `u8` that is 1 for a reply operation, the `i64` kinds that it returns, the `u8` number of the kind it makes
//! or 255, its needs (a `u8` tag 0 any, 1 first, 2 all, and the `i64` kinds), and its test (a `u8` tag 0 none, 1 some,
//! then the `i64` sure and maybe kinds and the name of the predicate it is within, empty for none). A name is a `u32`
//! length and UTF-8 bytes.

use crate::core_intrinsic::{Needs, Test};
use crate::kind::{Kind, Kinds};
use crate::layout::{Descriptor, append_custom_section, custom_section};
use crate::{CoreIntrinsic, IntrinsicOp, IntrinsicTable};

#[cfg(test)]
#[path = "tests/intrinsic_index.rs"]
mod tests;

/// Name of the custom section that carries the index in the runtime's module.
pub const SECTION: &str = "ragwort.intrinsics";
const MAGIC: [u8; 4] = *b"rgin";
/// Version of the byte format.
const FORMAT: u32 = 1;
/// The kind number that stands for no kind.
const NO_KIND: u8 = 255;

/// The operations of a runtime's intrinsic groups. A group's number in `gc_intrinsic` is its position.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct IntrinsicIndex {
    pub groups: Vec<IndexedGroup>,
}

/// A group of an [`IntrinsicIndex`]. An operation's number in `gc_intrinsic` is its position.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct IndexedGroup {
    pub name: String,
    pub ops: Vec<IndexedOp>,
}

/// An operation of an [`IndexedGroup`], with the facts of its [`IntrinsicOp`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct IndexedOp {
    pub name: String,
    pub arity: i64,
    pub traits: u16,
    /// Whether it is a reply operation, which `gc_intrinsic` refuses.
    pub replies: bool,
    pub returns: Kinds,
    pub makes: Option<Kind>,
    pub needs: Needs,
    pub test: Option<Test>,
}

impl IntrinsicIndex {
    /// Returns the index of `tables`, in order.
    pub fn of(tables: &[&IntrinsicTable]) -> Self {
        let mut groups = Vec::with_capacity(tables.len());
        for table in tables {
            let mut ops = Vec::with_capacity(table.ops.len());
            for op in table.ops {
                ops.push(IndexedOp::of(op));
            }
            groups.push(IndexedGroup { name: table.name.to_owned(), ops });
        }
        Self { groups }
    }

    /// Returns the position of the group `group` and of its operation `op`.
    pub fn find(&self, group: &str, op: &str) -> Option<(u32, u32)> {
        let position = self.groups.iter().position(|found| found.name == group)?;
        let index = self.groups[position].ops.iter().position(|found| found.name == op)?;
        Some((u32::try_from(position).ok()?, u32::try_from(index).ok()?))
    }

    /// Returns the bytes of the index. See the module docs.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend(MAGIC);
        bytes.extend(FORMAT.to_le_bytes());
        bytes.extend((self.groups.len() as u32).to_le_bytes());
        for group in &self.groups {
            Self::write_name(&mut bytes, &group.name);
            bytes.extend((group.ops.len() as u32).to_le_bytes());
            for op in &group.ops {
                op.write(&mut bytes);
            }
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
        let mut groups = Vec::new();
        for _ in 0..count {
            let name = reader.name()?;
            let op_count = reader.u32()?;
            let mut ops = Vec::new();
            for _ in 0..op_count {
                ops.push(IndexedOp::read(&mut reader)?);
            }
            groups.push(IndexedGroup { name, ops });
        }
        if !reader.bytes.is_empty() {
            return None;
        }
        Some(Self { groups })
    }

    /// Returns the FNV-1a hash of the index's bytes, the value of [`Key::Intrinsics`](crate::layout::Key::Intrinsics).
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
    /// Returns the entry of `op`.
    fn of(op: &IntrinsicOp) -> Self {
        Self {
            name: op.name.to_owned(),
            arity: op.arity,
            traits: op.traits.bits(),
            replies: op.calls(),
            returns: op.returns,
            makes: op.makes,
            needs: op.needs,
            test: op.test,
        }
    }

    fn write(&self, bytes: &mut Vec<u8>) {
        IntrinsicIndex::write_name(bytes, &self.name);
        bytes.extend(self.arity.to_le_bytes());
        bytes.extend(self.traits.to_le_bytes());
        bytes.push(u8::from(self.replies));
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
        IntrinsicIndex::write_name(bytes, test.within.map_or("", |within| within.name()));
    }

    fn read(reader: &mut Reader<'_>) -> Option<Self> {
        let name = reader.name()?;
        let arity = reader.i64()?;
        let traits = u16::from_le_bytes(reader.take(2)?.try_into().ok()?);
        let replies = match reader.u8()? {
            0 => false,
            1 => true,
            _ => return None,
        };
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
                let within_name = reader.name()?;
                let within = if within_name.is_empty() {
                    None
                } else {
                    Some(*CoreIntrinsic::ALL.iter().find(|core| core.name() == within_name)?)
                };
                Some(Test { sure, maybe, within })
            }
            _ => return None,
        };
        Some(Self { name, arity, traits, replies, returns, makes, needs, test })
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
