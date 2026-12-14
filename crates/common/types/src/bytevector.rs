//! Fixed-length bytevectors. [`AnyBytevector`] provides read access across all three kinds:
//!
//! - [`Bytevector`]: mutable, backed by arena words (8 bytes/word) or a host-provided buffer.
//! - [`ImmutableBytevector`]: read-only, stored in the arena (e.g., literals).
//! - [`ExternalBytevector`]: read-only view over host-owned bytes.
//!
//! # External buffers
//!
//! Hosts pass [`ExternalBuffer`] (read-only) or [`ExternalBufferMut`] (mutable) buffers.
//! The arena relies on two unchecked invariants: the byte length never changes, and
//! [`ExternalBuffer`] contents never mutate.

use std::borrow::Cow;
use std::cell::{RefCell, RefMut};
use std::rc::Rc;
use std::sync::Arc;

use crate::gc::{FrozenRef, Gc, Mutation, OutOfMemory, Slots, Value, slot};
use crate::store::{STORE_MAX, Store, range_of, range_word};
use crate::objects::{self, BytevectorFields, Data, ExternBytevectorFields, ExternMutBytevectorFields, ImmutableBytevectorFields};

#[cfg(test)]
#[path = "tests/bytevector.rs"]
mod tests;

fn words(len: usize) -> usize {
    len.div_ceil(8)
}

/// Mutable bytevector backed by arena words or a host-provided buffer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bytevector<'gc>(Kept<'gc>);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kept<'gc> {
    Inside(Gc<'gc, objects::Bytevector>),
    Outside(Gc<'gc, objects::ExternMutBytevector>),
}

/// Borrows `bytevector`'s external buffer, clamped to its initial length.
fn outside<'gc>(mc: &Mutation<'gc>, bytevector: Gc<'gc, objects::ExternMutBytevector>) -> Option<RefMut<'gc, [u8]>> {
    let len = bytevector.bytes(mc) as usize;
    Some(RefMut::map(bytevector.buffer(mc)?.borrow_mut(), |buffer| {
        let bytes = (**buffer).as_mut();
        let len = len.min(bytes.len());
        &mut bytes[..len]
    }))
}

/// Packs up to 8 bytes starting at `index * 8` into a little-endian `u64` (zero-padded past `len`).
fn word_of(len: usize, index: usize, byte: impl Fn(usize) -> u8) -> u64 {
    let mut word = [0; 8];
    for (i, out) in word.iter_mut().enumerate().take(len.saturating_sub(index * 8)) {
        *out = byte(index * 8 + i);
    }
    u64::from_le_bytes(word)
}

impl<'gc> Bytevector<'gc> {
    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        match self.0 {
            Kept::Inside(bytevector) => Value::object(mc, bytevector),
            Kept::Outside(bytevector) => Value::object(mc, bytevector),
        }
    }

    /// Sets the byte at `index`. Returns `false` if `index` is out of range.
    pub fn set(self, mc: &Mutation<'gc>, index: usize, byte: u8) -> bool {
        let bytevector = match self.0 {
            Kept::Inside(bytevector) => bytevector,
            Kept::Outside(bytevector) => return outside(mc, bytevector).and_then(|mut bytes| bytes.get_mut(index).map(|out| *out = byte)).is_some(),
        };
        if index as u64 >= bytevector.bytes(mc) {
            return false;
        }
        let items = bytevector.items(mc);
        let shift = index % 8 * 8;
        let word = items.get(index / 8) & !(0xff << shift) | u64::from(byte) << shift;
        items.set(mc, index / 8, word);
        true
    }

    /// Writes the low `size` (1..=8) little-endian bytes of `value` at `index`. Returns `false` if out of range.
    pub fn set_uint(self, mc: &Mutation<'gc>, index: usize, size: usize, value: u64) -> bool {
        let bytevector = match self.0 {
            Kept::Inside(bytevector) => bytevector,
            Kept::Outside(bytevector) => {
                let Some(mut bytes) = outside(mc, bytevector) else { return false };
                let Some(to) = index.checked_add(size).and_then(|end| bytes.get_mut(index..end)) else { return false };
                to.copy_from_slice(&value.to_le_bytes()[..size]);
                return true;
            }
        };
        if index.checked_add(size).is_none_or(|end| end as u64 > bytevector.bytes(mc)) {
            return false;
        }
        let (items, at, shift, mask) = (bytevector.items(mc), index / 8, index % 8 * 8, low_bytes(size));
        let value = value & mask;
        items.set(mc, at, items.get(at) & !(mask << shift) | value << shift);
        if shift + size * 8 > 64 {
            let rest = 64 - shift;
            items.set(mc, at + 1, items.get(at + 1) & !(mask >> rest) | value >> rest);
        }
        true
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ImmutableBytevector<'gc>(Gc<'gc, objects::ImmutableBytevector>);

/// Host-owned immutable byte buffer for read-only external bytevectors.
///
/// Implementors guarantee that while alive, `as_ref` always returns the same slice with constant
/// length and contents (do not use for memory-mapped files or shared mutable buffers). Violating
/// this returns stale/wrong data, never memory unsafety (reads are clamped to the initial length).
///
/// Implemented for standard byte owners; wrap custom types (e.g., `bytes::Bytes`) in a newtype.
pub trait ExternalBuffer: AsRef<[u8]> + 'static {}

/// Host-owned mutable byte buffer transferred to the arena for a writable external bytevector.
///
/// Implementors guarantee that while alive, `as_mut` always returns the same slice with constant
/// length and no external mutation.
///
/// Implemented for standard mutable buffers; wrap custom types (e.g., `bytes::BytesMut`) in a newtype.
pub trait ExternalBufferMut: AsMut<[u8]> + 'static {}

impl ExternalBuffer for Vec<u8> {}
impl ExternalBuffer for Box<[u8]> {}
impl ExternalBuffer for Rc<[u8]> {}
impl ExternalBuffer for Arc<[u8]> {}
impl ExternalBuffer for &'static [u8] {}
impl<const N: usize> ExternalBuffer for [u8; N] {}
impl ExternalBuffer for String {}
impl ExternalBuffer for &'static str {}
impl ExternalBuffer for Cow<'static, [u8]> {}

impl ExternalBufferMut for Vec<u8> {}
impl ExternalBufferMut for Box<[u8]> {}
impl<const N: usize> ExternalBufferMut for [u8; N] {}

/// Buffers shorter than this are copied into the arena rather than held externally.
const COPY_EXTERNAL: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExternalBytevector<'gc>(Gc<'gc, objects::ExternBytevector>);

impl<'gc> ExternalBytevector<'gc> {
    /// Returns the slice of the backing store viewed by this bytevector.
    fn bytes(self, mc: &Mutation<'gc>) -> &'gc [u8] {
        let (start, len) = range_of(self.0.bytes(mc));
        self.0.owner(mc).and_then(|store| store.bytes().get(start..start + len)).unwrap_or(&[])
    }

    /// Returns `(store, start_offset, store_len)` for this view.
    pub(crate) fn store(self, mc: &Mutation<'gc>) -> Option<(FrozenRef<'gc, Store>, usize, usize)> {
        let store = self.0.frozen_ref(mc, objects::ExternBytevector::OWNER)?;
        Some((store, range_of(self.0.bytes(mc)).0, self.0.owner(mc)?.bytes().len()))
    }
}

/// Read-only view over any bytevector kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AnyBytevector<'gc> {
    Mutable(Bytevector<'gc>),
    Immutable(ImmutableBytevector<'gc>),
    External(ExternalBytevector<'gc>),
}

impl<'gc> AnyBytevector<'gc> {
    #[inline]
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::Bytevector(bytevector)) => Some(Self::Mutable(Bytevector(Kept::Inside(bytevector)))),
            Some(Data::ExternMutBytevector(bytevector)) => Some(Self::Mutable(Bytevector(Kept::Outside(bytevector)))),
            Some(Data::ImmutableBytevector(bytevector)) => Some(Self::Immutable(ImmutableBytevector(bytevector))),
            Some(Data::ExternBytevector(bytevector)) => Some(Self::External(ExternalBytevector(bytevector))),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        match self {
            Self::Mutable(bytevector) => bytevector.value(mc),
            Self::Immutable(bytevector) => Value::object(mc, bytevector.0),
            Self::External(bytevector) => Value::object(mc, bytevector.0),
        }
    }

    /// Returns whether the bytes are stored outside the arena.
    pub fn is_external(self) -> bool {
        matches!(self, Self::External(_) | Self::Mutable(Bytevector(Kept::Outside(_))))
    }

    pub fn is_mutable(self) -> bool {
        matches!(self, Self::Mutable(_))
    }

    pub fn len(self, mc: &Mutation<'gc>) -> usize {
        match self {
            Self::Mutable(Bytevector(Kept::Inside(bytevector))) => bytevector.bytes(mc) as usize,
            Self::Mutable(Bytevector(Kept::Outside(bytevector))) => bytevector.bytes(mc) as usize,
            Self::Immutable(bytevector) => bytevector.0.bytes(mc) as usize,
            Self::External(bytevector) => range_of(bytevector.0.bytes(mc)).1,
        }
    }

    pub fn is_empty(self, mc: &Mutation<'gc>) -> bool {
        self.len(mc) == 0
    }

    fn word(self, mc: &Mutation<'gc>, index: usize) -> u64 {
        match self {
            Self::Mutable(Bytevector(Kept::Inside(bytevector))) => bytevector.items(mc).get(index),
            Self::Mutable(Bytevector(Kept::Outside(bytevector))) => outside(mc, bytevector).map_or(0, |bytes| word_of(bytes.len(), index, |i| bytes[i])),
            Self::Immutable(bytevector) => bytevector.0.items(mc).get(index),
            Self::External(bytevector) => {
                let bytes = bytevector.bytes(mc);
                word_of(bytes.len(), index, |i| bytes[i])
            }
        }
    }

    /// Returns `(byte_len, packed_words)` for arena-backed bytevectors, or `None` if external.
    #[inline(always)]
    fn inside(self, mc: &Mutation<'gc>) -> Option<(usize, Slots<'gc, slot::u64>)> {
        match self {
            Self::Mutable(Bytevector(Kept::Inside(bytevector))) => Some((bytevector.bytes(mc) as usize, bytevector.items(mc))),
            Self::Immutable(bytevector) => Some((bytevector.0.bytes(mc) as usize, bytevector.0.items(mc))),
            _ => None,
        }
    }

    /// Out-of-line slow path reading external bytes so the arena fast path stays small.
    #[inline(never)]
    fn outside<R>(self, mc: &Mutation<'gc>, read: impl FnOnce(&[u8]) -> R) -> R {
        match self {
            Self::External(bytevector) => read(bytevector.bytes(mc)),
            Self::Mutable(Bytevector(Kept::Outside(bytevector))) => match outside(mc, bytevector) {
                Some(bytes) => read(&bytes),
                None => read(&[]),
            },
            _ => read(&[]),
        }
    }

    #[inline]
    pub fn get(self, mc: &Mutation<'gc>, index: usize) -> Option<u8> {
        let Some((len, words)) = self.inside(mc) else { return self.outside(mc, |bytes| bytes.get(index).copied()) };
        if index < len {
            Some((words.get(index / 8) >> (index % 8 * 8)) as u8)
        } else {
            None
        }
    }

    /// Reads `size` (1..=8) little-endian bytes from `index` as a `u64`, or `None` if out of range.
    #[inline]
    pub fn get_uint(self, mc: &Mutation<'gc>, index: usize, size: usize) -> Option<u64> {
        let Some((len, words)) = self.inside(mc) else {
            return self.outside(mc, |bytes| {
                let part = bytes.get(index..index.checked_add(size)?)?;
                // Read eight bytes at once if that many are left from `index`.
                Some(match bytes.get(index..index + 8).and_then(|eight| <[u8; 8]>::try_from(eight).ok()) {
                    Some(eight) => u64::from_le_bytes(eight) & low_bytes(size),
                    None => part.iter().rev().fold(0, |value, &byte| value << 8 | u64::from(byte)),
                })
            });
        };
        if index.checked_add(size)? > len {
            return None;
        }
        let (at, shift) = (index / 8, index % 8 * 8);
        let mut value = words.get(at) >> shift;
        if shift + size * 8 > 64 {
            value |= words.get(at + 1) << (64 - shift);
        }
        Some(value & low_bytes(size))
    }

    pub fn to_vec(self, mc: &Mutation<'gc>) -> Vec<u8> {
        self.bytes(mc, 0, self.len(mc)).into_owned()
    }

    /// Returns `start..end` (borrowing directly for read-only external bytevectors, copying otherwise).
    pub fn bytes(self, mc: &Mutation<'gc>, start: usize, end: usize) -> Cow<'gc, [u8]> {
        match self {
            Self::External(bytevector) => return Cow::Borrowed(&bytevector.bytes(mc)[start..end]),
            Self::Mutable(Bytevector(Kept::Outside(bytevector))) => return Cow::Owned(outside(mc, bytevector).map_or(Vec::new(), |bytes| bytes[start..end].to_vec())),
            _ => {}
        }
        let mut bytes: Vec<u8> = (start / 8..words(end)).flat_map(|i| self.word(mc, i).to_le_bytes()).collect();
        bytes.truncate(end - start / 8 * 8);
        bytes.drain(..start % 8);
        Cow::Owned(bytes)
    }

    /// Compares two bytevectors for byte-for-byte equality (word-at-a-time for arena-backed ones).
    pub fn same_bytes(self, mc: &Mutation<'gc>, other: Self) -> bool {
        let len = self.len(mc);
        if len != other.len(mc) {
            return false;
        }
        // Compare external buffers as slices to avoid repeated host borrows per word.
        if self.is_external() || other.is_external() {
            return self.bytes(mc, 0, len) == other.bytes(mc, 0, len);
        }
        (0..words(len)).all(|i| self.word(mc, i) == other.word(mc, i))
    }
}

/// Scoped bytevector operations for an arena step.
#[derive(Clone, Copy)]
pub struct Bytevectors<'a, 'gc> {
    mc: &'a Mutation<'gc>,
}

impl<'a, 'gc> Bytevectors<'a, 'gc> {
    /// Returns the bytes that a new bytevector of `len` bytes takes from the budget.
    pub const fn room(len: usize) -> usize {
        // A header and the length, then the bytes packed into words.
        crate::gc::room_for_words(len.div_ceil(8).saturating_add(2))
    }

    pub fn new(mc: &'a Mutation<'gc>) -> Self {
        Self { mc }
    }

    pub fn bytevector(&self, value: Value<'gc>) -> Option<AnyBytevector<'gc>> {
        AnyBytevector::of(value)
    }

    /// Downcasts `value` to a mutable [`Bytevector`].
    pub fn mutable(&self, value: Value<'gc>) -> Option<Bytevector<'gc>> {
        match AnyBytevector::of(value) {
            Some(AnyBytevector::Mutable(bytevector)) => Some(bytevector),
            _ => None,
        }
    }

    /// Returns a bytevector of `len` copies of `fill`.
    pub fn make(&self, len: usize, fill: u8) -> Result<Bytevector<'gc>, OutOfMemory> {
        let word = u64::from_le_bytes([fill; 8]);
        let bytevector = objects::Bytevector::new(self.mc, len as u64, words(len), word)?;
        clear_slack(self.mc, bytevector.items(self.mc), len, word);
        Ok(Bytevector(Kept::Inside(bytevector)))
    }

    pub fn from_slice(&self, bytes: &[u8]) -> Result<Bytevector<'gc>, OutOfMemory> {
        let bytevector = objects::Bytevector::new(self.mc, bytes.len() as u64, words(bytes.len()), 0)?;
        pack(self.mc, bytevector.items(self.mc), bytes);
        Ok(Bytevector(Kept::Inside(bytevector)))
    }

    /// Creates a zero-copy read-only view of `store[start..start + len]`.
    pub(crate) fn view(&self, store: FrozenRef<'gc, Store>, start: usize, len: usize) -> Result<AnyBytevector<'gc>, OutOfMemory> {
        let bytevector = objects::ExternBytevector::new(self.mc, range_word(start, len), store)?;
        Ok(AnyBytevector::External(ExternalBytevector(bytevector)))
    }

    pub fn immutable_from_slice(&self, bytes: &[u8]) -> Result<AnyBytevector<'gc>, OutOfMemory> {
        let bytevector = objects::ImmutableBytevector::new(self.mc, bytes.len() as u64, words(bytes.len()), 0)?;
        pack(self.mc, bytevector.items(self.mc), bytes);
        Ok(AnyBytevector::Immutable(ImmutableBytevector(bytevector)))
    }

    /// Creates a read-only bytevector backed by `bytes` outside the arena (charging the budget until collected).
    /// Buffers shorter than `COPY_EXTERNAL` (64 bytes) are copied into the arena instead.
    pub fn external(&self, bytes: impl ExternalBuffer) -> Result<AnyBytevector<'gc>, OutOfMemory> {
        let len = bytes.as_ref().len();
        if len < COPY_EXTERNAL {
            return self.immutable_from_slice(bytes.as_ref());
        }
        let owner: Box<dyn ExternalBuffer> = Box::new(bytes);
        let len = len.min(STORE_MAX);
        let bytevector = objects::ExternBytevector::new(self.mc, range_word(0, len), self.mc.frozen_owning(Store::Bytes(owner), len)?)?;
        Ok(AnyBytevector::External(ExternalBytevector(bytevector)))
    }

    /// Creates a mutable bytevector taking ownership of `buffer` (never copied; fixed to its current
    /// length; charged to the arena budget until collected).
    pub fn external_mutable(&self, mut buffer: impl ExternalBufferMut) -> Result<Bytevector<'gc>, OutOfMemory> {
        let len = buffer.as_mut().len();
        let buffer: RefCell<Box<dyn ExternalBufferMut>> = RefCell::new(Box::new(buffer));
        let bytevector = objects::ExternMutBytevector::new(self.mc, len as u64, self.mc.frozen_owning(buffer, len)?)?;
        Ok(Bytevector(Kept::Outside(bytevector)))
    }
}

/// Returns a mask of the low `size` bytes of a word. `size` is 1 to 8.
fn low_bytes(size: usize) -> u64 {
    u64::MAX >> (64 - size * 8)
}

/// Packs `bytes` into `words`, 8 to a word.
fn pack<'gc>(mc: &Mutation<'gc>, words: Slots<'gc, slot::u64>, bytes: &[u8]) {
    for (i, chunk) in bytes.chunks(8).enumerate() {
        let mut word = [0; 8];
        word[..chunk.len()].copy_from_slice(chunk);
        words.set(mc, i, u64::from_le_bytes(word));
    }
}

/// Zeroes trailing slack bytes past `len` in the final word so equal bytevectors have equal words.
fn clear_slack<'gc>(mc: &Mutation<'gc>, words: Slots<'gc, slot::u64>, len: usize, fill: u64) {
    if !len.is_multiple_of(8) {
        words.set(mc, len / 8, fill & (u64::MAX >> (64 - len % 8 * 8)));
    }
}
