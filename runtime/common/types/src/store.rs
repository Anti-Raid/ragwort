//! Stores: read-only memory outside the arena, for the bytes of a string that is too long to keep in the arena.
//!
//! A store is kept once, as a frozen value, and its bytes are charged to the arena's budget. It never changes.
//! A string or a bytevector that reads from a store is a view: it holds the store, a start and a length. So several
//! values can read from one store, and a part of a long text needs no bytes of its own.
//!
//! # Sharing a part
//!
//! A view of a part of a store keeps the whole store alive. So a part is shared only if it is at least half
//! of the store and at least [`SHARE_MIN`] bytes. A smaller part is copied, and the store can be freed
//! once nothing else reads from it.

/// Read-only bytes outside the arena. They are UTF-8, since a string made them. See the [module docs](self).
pub struct Store(Box<[u8]>);

impl Store {
    pub(crate) fn new(bytes: Box<[u8]>) -> Self {
        Self(bytes)
    }

    /// Returns the bytes.
    #[inline]
    pub(crate) fn bytes(&self) -> &[u8] {
        &self.0
    }

    /// Returns the number of bytes.
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }
}

/// The most bytes that a store can hold. A view keeps its start and its length in 31 bits each.
pub const STORE_MAX: usize = (1 << 31) - 2;

/// A part of a store that has fewer bytes than this is copied, and not shared.
pub const SHARE_MIN: usize = 64;

/// Returns whether a part of `part` bytes of a store of `store` bytes is shared. See the [module docs](self).
pub(crate) fn shares(part: usize, store: usize) -> bool {
    part >= SHARE_MIN && part.saturating_mul(2) >= store
}

/// Packs the range of a view into a word: the start in the upper half and the length in the lower half.
pub(crate) fn range_word(start: usize, len: usize) -> u64 {
    (start as u64) << 32 | len as u64
}

/// Returns the start and the length that `word` holds. See [`range_word`].
#[inline]
pub(crate) fn range_of(word: u64) -> (usize, usize) {
    ((word >> 32) as usize, (word & 0xFFFF_FFFF) as usize)
}
