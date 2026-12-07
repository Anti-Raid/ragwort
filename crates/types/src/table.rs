//! Insertion-ordered hash tables mapping arbitrary values to values.
//!
//! # Keys
//!
//! Any value can be a key, compared using Lua-like equality rules:
//!
//! - Strings compare by UTF-8 contents.
//! - Numbers compare as `eqv?` (value and exactness, so `1` and `1.0` are distinct).
//! - Symbols, characters, booleans, and other constants compare by value word (symbols are interned).
//! - External references compare via their kind's `equal`, or by identity if none is defined (see [`crate::external`]).
//! - All other objects (e.g. pairs) compare by identity.
//!
//! # Layout
//!
//! A map-mode table lazily allocates two arrays on first insertion:
//!
//! - **Entries**: alternating `(key, value)` pairs in insertion order; deletions leave tombstones.
//! - **Index**: linear-probing hash table storing `(hash_hi32 << 32) | (entry_index + 1)` so probes
//!   filter collisions before reading the entries array.
//!
//! When the entries array fills, both arrays rebuild, compacting tombstones and sizing the index
//! to <= 50% load (growing by doubling, or shrinking after heavy deletions).
//!
//! # Shapes
//!
//! Tables sharing the same keys in the same order can share a [`Shape`] (the key list plus hash
//! index) and store only their values:
//!
//! - **Shape tree**: Shapes form a per-arena tree rooted at the empty shape, extended via
//!   [`Shape::child`]. Tables with identical key sequences share the same shape.
//! - **Compact records**: [`Tables::shaped`] allocates a single inline-value object (~90 bytes for
//!   6 keys vs. 250–400 bytes for an unshaped table).
//! - **Incremental records**: [`Tables::make`] starts at the root shape and transitions along
//!   [`Shape::child`] for symbol keys or [`Table::set_field`] writes, storing values in a growable array.
//! - **Transition to map mode**: Adding a non-symbol key via [`Table::set`], an identity-compared
//!   key, a previously deleted key (which must move to the end), or exceeding [`SHAPE_KEYS`] keys
//!   converts the table to private key/index arrays transparently.
//! - **Inline caching**: Because a shape fixes each key's slot index, callers can cache
//!   `(shape, position)` for O(1) unchecked lookups via [`Table::get_hinted`].
//!
//! External tables can also be shaped via [`Tables::external_shaped`] to cache host-fetched values
//! by slot index (see [`ExternalTable::get_at`]).
//!
//! Shape keys must compare by value (strings, symbols, numbers, characters, booleans, or
//! value-compared external refs); identity-hashed keys cannot be shaped because GC evacuation
//! changes their hashes.
//!
//! # Hashes
//!
//! Hashes use the arena's random symbol-table seed to resist hash-flooding. Identity-compared
//! objects hash by their arena index (except symbols, which hash by name); tables holding such
//! keys reindex lazily on first use after a GC evacuation.
//!
//! # External tables
//!
//! A table can wrap host-owned data via [`ExternalTable`], copying values into the arena lazily on
//! read.
//!
//! ```
//! use ragwort_types::Error;
//! use ragwort_types::gc::{Arena, Mutation, Value};
//! use ragwort_types::table::{ExternalTable, Key, Tables};
//!
//! /// A message as the host received it. Its fields are read in place, without copying.
//! struct Message {
//!     id: i64,
//!     pinned: bool,
//! }
//!
//! impl ExternalTable for Message {
//!     fn len(&self) -> usize {
//!         2
//!     }
//!
//!     fn has(&self, key: Key<'_>) -> bool {
//!         matches!(key, Key::Symbol("id" | "pinned"))
//!     }
//!
//!     fn get<'gc>(&self, _: &Mutation<'gc>, key: Key<'_>) -> Result<Option<Value<'gc>>, Error> {
//!         Ok(match key {
//!             Key::Symbol("id") => Value::fixnum(self.id),
//!             Key::Symbol("pinned") => Some(if self.pinned {
//!                 Value::TRUE
//!             } else {
//!                 Value::FALSE
//!             }),
//!             _ => None,
//!         })
//!     }
//!
//!     fn keys(&self) -> impl Iterator<Item = Key<'_>> {
//!         [Key::Symbol("id"), Key::Symbol("pinned")].into_iter()
//!     }
//! }
//!
//! let mut arena = Arena::new(1 << 20, 0);
//! arena.mutate(|mc| {
//!     let table = Tables::new(mc).external(Message { id: 7, pinned: false }, 0).unwrap();
//!     assert_eq!(table.len(mc), 2);
//!     assert!(table.is_external() && !table.is_writable(mc));
//! });
//! ```
//!
//! Arena behavior for external tables:
//!
//! - Read values are cached so repeated reads skip the host and preserve nested-table identity.
//! - Iteration requests all keys at once and caches the walk until the next mutation; implementing
//!   [`ExternalTable::entries`] supplies values in the same pass.
//! - Writes are rejected unless [`ExternalTable::WRITABLE`] is `true`.
//!
//! Host invariants (relied on by the arena; violations cause stale/wrong values, never memory unsafety):
//!
//! - `has` agrees with `get`, and `len` matches the number of items yielded by `keys`.
//! - `keys` yields unique keys in a stable order while unmodified, with no aliasing between keys.
//! - Non-writable tables and frozen tables (`table-freeze!`) are permanently immutable (enabling
//!   indefinite caching and compile-time folding).
//! - A key's value only changes via `set`, `delete`, or `clear`.
//! - Methods must not re-enter the same table.
//! - Tables created with [`Tables::external_shaped`] start with only keys in their shape, and
//!   `get_at` agrees with `get`.
//!
//! External tables only accept strings, symbols, `i64` integers, flonums, characters, and booleans
//! as keys; other keys miss on lookup and fail writes with [`TableError::Refused`].

use std::any::Any;
use std::cell::{Ref, RefCell};
use std::collections::HashMap;
use std::hash::Hasher;

use crate::Error;
use crate::external::ExternalRef;
use crate::gc::{Gc, Mutation, OutOfMemory, Slots, Value, slot};
use crate::num::{Nums, complex, int};
use crate::objects::{self, Data, ExternTableFields, ShapeChildrenFields, TableEntriesFields, TableFields, TableIndexFields, TableRecordFields, TableShapeFields};
use crate::string::{self, Strings};
use crate::symbol::{Symbol, Symbols};

#[cfg(test)]
#[path = "tests/table.rs"]
mod tests;

/// Minimum index slot count once a table allocates its arrays.
const MIN_SLOTS: usize = 8;
/// Maximum keys in a [`Shape`]; tables exceeding this fall back to unshaped map mode.
pub const SHAPE_KEYS: usize = 64;
/// Initial capacity of a shape's child list.
const CHILDREN: usize = 2;
/// Maximum child-list length scanned linearly before adding a hash index.
const CHILD_SCAN: usize = 8;
/// Minimum value-array capacity for a shaped table.
const SHAPED_ROOM: usize = 4;
/// Sentinel `epoch` for tables with no identity-hashed keys (never needs reindexing after GC).
const STILL: u64 = u64::MAX;
/// Mask for the low 32 bits of an index slot (`entry_index + 1`).
const ENTRY: u64 = u32::MAX as u64;
/// Domain-separation constants mixed into symbol, string, and external-value hashes.
const SYMBOL: u64 = 0x5851_F42D_4C95_7F2D;
const STRING: u64 = 0xD6E8_FEB8_6659_FD93;
const EXTERNAL: u64 = 0x1405_7B7E_F767_814F;

/// Error returned by a failed table operation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TableError {
    /// The table is frozen or a read-only external table.
    Immutable,
    /// Host rejected the key/value, or the key kind is unsupported by external tables. See [`Refused`].
    Refused,
    Arena(Error),
}

impl From<Error> for TableError {
    fn from(error: Error) -> Self {
        Self::Arena(error)
    }
}

impl From<OutOfMemory> for TableError {
    fn from(error: OutOfMemory) -> Self {
        Self::Arena(error.into())
    }
}

/// The reason that a list of keys cannot be a [`Shape`]. Each variant gives the position of the key at fault.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShapeError {
    /// The key is the same key as an earlier one.
    Duplicate(usize),
    /// The key is compared by identity, so its hash changes when a collection moves it.
    Identity(usize),
    /// The key would be key number [`SHAPE_KEYS`] or later.
    TooMany(usize),
    Arena(Error),
}

impl From<Error> for ShapeError {
    fn from(error: Error) -> Self {
        Self::Arena(error)
    }
}

impl From<OutOfMemory> for ShapeError {
    fn from(error: OutOfMemory) -> Self {
        Self::Arena(error.into())
    }
}

/// Shared ordered key list and hash index for shaped tables. See the [module docs](self).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shape<'gc>(Gc<'gc, objects::TableShape>);

/// Inline-cache hint returned by lookups for use with [`Table::get_hinted`] / [`Table::set_hinted`].
///
/// - **Shaped (`shape: Some`)**: every table of `shape` stores this key at `position` without key comparison.
/// - **Unshaped (`shape: None`)**: `position` is an entry index that still requires comparing the key word.
///
/// Always store the `Place` returned by the lookup directly rather than querying [`Table::shape`]
/// separately, because an external table's cache layout may diverge from its initial shape.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Place<'gc> {
    pub shape: Option<Shape<'gc>>,
    pub position: usize,
}

impl<'gc> Shape<'gc> {
    #[inline]
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::TableShape(shape)) => Some(Self(shape)),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        Value::object(mc, self.0)
    }

    /// Returns the number of keys.
    #[inline]
    pub fn len(self, mc: &Mutation<'gc>) -> usize {
        self.0.count(mc) as usize
    }

    pub fn is_empty(self, mc: &Mutation<'gc>) -> bool {
        self.len(mc) == 0
    }

    /// Returns the key at `position`, or `None` if `position` is not below the number of keys.
    pub fn key(self, mc: &Mutation<'gc>, position: usize) -> Option<Value<'gc>> {
        let pairs = self.0.pairs(mc)?.items(mc);
        if position < self.len(mc) {
            Some(pairs.get(2 * position))
        } else {
            None
        }
    }

    /// Returns the position of `key`, or `None` if the shape does not have the key. This is the entry number of `key` in every table made from the shape.
    pub fn position(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<usize>, Error> {
        self.position_hashed(mc, key, hash(mc, self.0.seed(mc), key)?.hash)
    }

    /// Works like [`Shape::position`] for a key whose hash is `hash_of_key`.
    fn position_hashed(self, mc: &Mutation<'gc>, key: Value<'gc>, hash_of_key: u64) -> Result<Option<usize>, Error> {
        let Some(parts) = self.parts(mc) else { return Ok(None) };
        // The arrays can hold the keys of shapes made from this one as well. Those keys are past `len`.
        parts.find_below(mc, key, hash_of_key, self.len(mc))
    }

    /// Returns whether the key at `position` is `key`, compared by value. Nothing is hashed.
    fn has_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<bool, Error> {
        match self.key(mc, position) {
            Some(held) => same(mc, held, key),
            None => Ok(false),
        }
    }

    /// Returns the shape with one key fewer, or `None` for the shape with no keys.
    pub fn parent(self, mc: &Mutation<'gc>) -> Option<Self> {
        self.0.parent(mc).map(Self)
    }

    /// Returns whether this shape is an internal frozen twin (see [`Table::freeze`]).
    ///
    /// Twins are never exposed outside this module (public accessors unwrap via `thawed`),
    /// so inline-cached writes comparing against an exposed shape always miss on frozen tables.
    fn is_frozen(self, mc: &Mutation<'gc>) -> bool {
        self.0.thawed(mc).is_some()
    }

    /// Returns the non-frozen shape corresponding to `self`.
    fn thawed(self, mc: &Mutation<'gc>) -> Self {
        self.0.thawed(mc).map_or(self, Self)
    }

    /// Returns whether `self` is the frozen twin of `shape` (out-of-line slow path for frozen reads).
    #[inline(never)]
    fn stands_for(self, mc: &Mutation<'gc>, shape: Value<'gc>) -> bool {
        self.0.thawed(mc).is_some_and(|thawed| Value::object(mc, thawed) == shape)
    }

    /// Returns (or lazily creates) the frozen twin of `self`, sharing its key and index arrays.
    fn frozen(self, mc: &Mutation<'gc>) -> Result<Self, OutOfMemory> {
        if self.is_frozen(mc) {
            return Ok(self);
        }
        if let Some(twin) = self.0.frozen(mc) {
            return Ok(Self(twin));
        }
        let shape = self.0;
        let twin = objects::TableShape::new(mc, shape.index(mc), shape.pairs(mc), shape.seed(mc), shape.count(mc), shape.parent(mc), shape.key(mc), None, None, 0, None, Some(shape))?;
        shape.set_frozen(mc, Some(twin));
        Ok(Self(twin))
    }

    /// Returns the unique arena shape extending `self` with `key`, or [`ShapeError`] if ineligible.
    ///
    /// Equal strings/numbers share the first-inserted key object; external references match only by
    /// identity so hosts can distinguish equal external refs.
    pub fn child(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Self, ShapeError> {
        // Frozen twins have no children; extend the underlying thawed shape.
        if let Some(thawed) = self.0.thawed(mc) {
            return Self(thawed).child(mc, key);
        }
        let key = stored(mc, key)?;
        let hashed = hash(mc, self.0.seed(mc), key)?;
        if self.position_hashed(mc, key, hashed.hash)?.is_some() {
            return Err(ShapeError::Duplicate(self.len(mc)));
        }
        self.child_absent(mc, key, &hashed)
    }

    /// Works like [`Shape::child`] for a key that the shape is known not to have. `hashed` is the hash of `key`.
    fn child_absent(self, mc: &Mutation<'gc>, key: Value<'gc>, hashed: &Hashed) -> Result<Self, ShapeError> {
        let count = self.len(mc);
        if hashed.by_place || key == Value::BROKEN {
            return Err(ShapeError::Identity(count));
        }
        if count >= SHAPE_KEYS {
            return Err(ShapeError::TooMany(count));
        }
        if let Some(child) = self.found(mc, key, hashed.hash)? {
            return Ok(child);
        }
        let child = self.extended(mc, key, hashed.hash)?;
        self.adopt(mc, child, hashed.hash)?;
        Ok(child)
    }

    /// Returns the living shape that was made from this one by adding `key`, if there is one. `hash_of_key` is the hash of `key`.
    fn found(self, mc: &Mutation<'gc>, key: Value<'gc>, hash_of_key: u64) -> Result<Option<Self>, Error> {
        let Some(children) = self.0.children(mc).map(|children| children.items(mc)) else { return Ok(None) };
        let listed = self.0.listed(mc) as usize;
        let Some(links) = self.0.links(mc).map(|links| links.items(mc)) else {
            // A short list is searched from start to end.
            for slot in 0..listed.min(children.len()) {
                if let Some(child) = children.get(slot)
                    && stands_for(mc, child.key(mc), key)?
                {
                    return Ok(Some(Self(child)));
                }
            }
            return Ok(None);
        };
        let mask = links.len().wrapping_sub(1);
        let tag = hash_of_key >> 32;
        let mut at = hash_of_key as usize & mask;
        for _ in 0..links.len() {
            let word = links.get(at);
            if word == 0 {
                return Ok(None);
            }
            let slot = ((word & ENTRY) as usize).wrapping_sub(1);
            if word >> 32 == tag
                && slot < listed.min(children.len())
                && let Some(child) = children.get(slot)
                && stands_for(mc, child.key(mc), key)?
            {
                return Ok(Some(Self(child)));
            }
            at = (at + 1) & mask;
        }
        Ok(None)
    }

    /// Appends `child` to this shape's child list, compacting collected weak entries on resize.
    fn adopt(self, mc: &Mutation<'gc>, child: Self, hash_of_key: u64) -> Result<(), Error> {
        let listed = self.0.listed(mc) as usize;
        let children = self.0.children(mc).map(|children| children.items(mc));
        if let Some(children) = children
            && listed < children.len()
        {
            children.set(mc, listed, Some(child.0));
            if let Some(links) = self.0.links(mc) {
                link(mc, links.items(mc), hash_of_key, listed);
            }
            self.0.set_listed(mc, listed as u64 + 1);
            return Ok(());
        }
        let mut living: usize = 0;
        if let Some(children) = children {
            for slot in 0..listed {
                if children.get(slot).is_some() {
                    living += 1;
                }
            }
        }
        let room = (living + 1).checked_mul(2).ok_or_else(|| mc.out_of_memory())?.max(CHILDREN);
        let grown = objects::ShapeChildren::new(mc, room, None)?;
        // The index is at most half full, so every probe ends at a slot that was never used.
        let links = if room > CHILD_SCAN {
            Some(objects::TableIndex::new(mc, room.checked_mul(2).and_then(usize::checked_next_power_of_two).ok_or_else(|| mc.out_of_memory())?, 0)?)
        } else {
            None
        };
        let slots = grown.items(mc);
        let seed = self.0.seed(mc);
        let mut kept = 0;
        if let Some(children) = children {
            for slot in 0..listed {
                if let Some(sibling) = children.get(slot) {
                    slots.set(mc, kept, Some(sibling));
                    if let Some(links) = links {
                        link(mc, links.items(mc), hash(mc, seed, sibling.key(mc))?.hash, kept);
                    }
                    kept += 1;
                }
            }
        }
        slots.set(mc, kept, Some(child.0));
        if let Some(links) = links {
            link(mc, links.items(mc), hash_of_key, kept);
        }
        self.0.set_children(mc, Some(grown));
        self.0.set_links(mc, links);
        self.0.set_listed(mc, kept as u64 + 1);
        Ok(())
    }

    /// Creates a child shape extending `self` with absent `key`, sharing parent arrays when the next slot is free or already holds `key`.
    fn extended(self, mc: &Mutation<'gc>, key: Value<'gc>, hash_of_key: u64) -> Result<Self, Error> {
        let count = self.len(mc);
        let (index, pairs) = self.arrays_with(mc, key, hash_of_key)?;
        Ok(Self(objects::TableShape::new(mc, index, pairs, self.0.seed(mc), count as u64 + 1, Some(self.0), key, None, None, 0, None, None)?))
    }

    /// Returns shared or freshly copied `(index, pairs)` arrays containing `self`'s keys plus `key`.
    fn arrays_with(self, mc: &Mutation<'gc>, key: Value<'gc>, hash_of_key: u64) -> Result<Arrays<'gc>, Error> {
        let count = self.len(mc);
        let seed = self.0.seed(mc);
        let next = self.parts(mc).filter(|parts| count < parts.room()).map(|parts| parts.entries.get(2 * count));
        let shared = match (self.parts(mc), next) {
            (Some(parts), Some(held)) if held == Value::BROKEN => {
                parts.entries.set(mc, 2 * count, key);
                parts.link(mc, hash_of_key, count);
                true
            }
            (Some(_), Some(held)) => stands_for(mc, held, key)?,
            _ => false,
        };
        if shared {
            return Ok((self.0.index(mc), self.0.pairs(mc)));
        }
        let fresh = arrays(mc, count + 1)?;
        if let Some(parts) = self.parts(mc) {
            for position in 0..count {
                let held = parts.entries.get(2 * position);
                fresh.parts.entries.set(mc, 2 * position, held);
                fresh.parts.link(mc, hash(mc, seed, held)?.hash, position);
            }
        }
        fresh.parts.entries.set(mc, 2 * count, key);
        fresh.parts.link(mc, hash_of_key, count);
        Ok((Some(fresh.index), Some(fresh.entries)))
    }

    fn parts(self, mc: &Mutation<'gc>) -> Option<Parts<'gc>> {
        Some(Parts { index: self.0.index(mc)?.items(mc), entries: self.0.pairs(mc)?.items(mc) })
    }
}

/// The index and the key array of a shape.
type Arrays<'gc> = (Option<Gc<'gc, objects::TableIndex>>, Option<Gc<'gc, objects::TableEntries>>);

/// A table. Its entries are stored in the arena or owned by the host. See the [module docs](self).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Table<'gc>(Kept<'gc>);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kept<'gc> {
    Inside(Inside<'gc>),
    Record(Record<'gc>),
    Outside(Outside<'gc>),
}

impl<'gc> Table<'gc> {
    #[inline]
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::Table(table)) => Some(Self(Kept::Inside(Inside(table)))),
            Some(Data::TableRecord(table)) => Some(Self(Kept::Record(Record(table)))),
            Some(Data::ExternTable(table)) => Some(Self(Kept::Outside(Outside(table)))),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        match self.0 {
            Kept::Inside(table) => Value::object(mc, table.0),
            Kept::Record(table) => Value::object(mc, table.0),
            Kept::Outside(table) => Value::object(mc, table.0),
        }
    }

    /// Returns whether the entries are owned by the host.
    pub fn is_external(self) -> bool {
        matches!(self.0, Kept::Outside(_))
    }

    /// Returns whether the table can be modified. Only an external table can be read-only.
    pub fn is_writable(self, mc: &Mutation<'gc>) -> bool {
        match self.0 {
            Kept::Inside(_) | Kept::Record(_) => true,
            Kept::Outside(table) => table.0.writable(mc),
        }
    }

    /// Returns the host's value behind an external table, or `None` if the table is not external or the value is not a `T`.
    pub fn host<T: ExternalTable>(self, mc: &Mutation<'gc>) -> Option<Ref<'gc, T>> {
        let Kept::Outside(table) = self.0 else { return None };
        Ref::filter_map(table.0.host(mc)?.try_borrow().ok()?, |host| host.as_any().downcast_ref::<T>()).ok()
    }

    /// Returns the number of entries.
    pub fn len(self, mc: &Mutation<'gc>) -> usize {
        match self.0 {
            Kept::Inside(table) => table.len(mc),
            Kept::Record(table) => table.len(mc),
            Kept::Outside(table) => table.len(mc),
        }
    }

    /// Returns the table's current [`Shape`] (or the cache shape for an external table), if any.
    /// Used by inline caches with [`Table::get_hinted`] and [`Table::find`].
    #[inline]
    pub fn shape(self, mc: &Mutation<'gc>) -> Option<Shape<'gc>> {
        // Expose the thawed shape so frozen twins never leak outside this module (see `Shape::is_frozen`).
        match self.0 {
            Kept::Inside(table) => table.0.shape(mc).map(|shape| Shape(shape).thawed(mc)),
            Kept::Record(table) => table.shape(mc).map(|shape| shape.thawed(mc)),
            Kept::Outside(table) => table.shape(mc),
        }
    }

    /// Returns whether this arena table uses `shape` (always `false` for unshaped or external tables),
    /// enabling negative inline-cache checks without hashing.
    #[inline(always)]
    pub fn is_shaped(self, mc: &Mutation<'gc>, shape: Value<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.is_shaped(mc, shape),
            Kept::Record(table) => table.is_shaped(mc, shape),
            Kept::Outside(_) => false,
        }
    }

    /// Unwraps any frozen twin in `found`'s [`Place`] before returning it to callers.
    fn shown(mc: &Mutation<'gc>, found: Option<(Place<'gc>, Value<'gc>)>) -> Option<(Place<'gc>, Value<'gc>)> {
        let (place, value) = found?;
        let shape = place.shape.map(|shape| shape.thawed(mc));
        Some((Place { shape, position: place.position }, value))
    }

    pub fn is_empty(self, mc: &Mutation<'gc>) -> bool {
        self.len(mc) == 0
    }

    /// Returns the value of `key`, or `None` if the table has no such key.
    #[inline]
    pub fn get(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        match self.0 {
            Kept::Inside(table) => table.get(mc, key),
            Kept::Record(table) => table.get(mc, key),
            Kept::Outside(table) => table.get(mc, key),
        }
    }

    /// Fast-path lookup checking only `position` by raw value-word equality (no hashing or probing).
    ///
    /// Matches immediate/interned keys (symbols, fixnums, chars, booleans, inline strings) cached
    /// from an earlier [`Table::find`]. Returns `None` on mismatch or if the table rebuilt.
    /// For external tables, `position` indexes the value cache.
    #[inline]
    pub fn get_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<Value<'gc>> {
        match self.0 {
            Kept::Inside(table) => table.get_at(mc, key, position),
            Kept::Record(table) => table.get_at(mc, key, position),
            Kept::Outside(table) => table.cached(mc)?.get_at(mc, key, position),
        }
    }

    /// Like [`Table::get_at`], skipping key comparison when the table's shape matches `shape`.
    #[inline(always)]
    pub fn get_hinted(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        match self.0 {
            Kept::Inside(table) => table.get_hinted(mc, key, position, shape),
            Kept::Record(table) => table.get_hinted(mc, key, position, shape),
            Kept::Outside(table) => table.cached(mc)?.get_hinted(mc, key, position, shape),
        }
    }

    /// Like [`Table::find`], probing `position` first by value equality to avoid hashing (e.g. for long strings).
    /// For shaped external tables, fetches and caches via [`ExternalTable::get_at`] on a position hit.
    pub fn find_from(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        match self.0 {
            Kept::Inside(table) => Ok(Self::shown(mc, table.find_from(mc, key, position)?)),
            Kept::Record(table) => Ok(Self::shown(mc, table.find_from(mc, key, position)?)),
            Kept::Outside(table) => match table.find_at(mc, key, position)? {
                AtPosition::Found(place, value) => Ok(Some((place, value))),
                AtPosition::Absent => Ok(None),
                AtPosition::Unknown => self.find(mc, key),
            },
        }
    }

    /// Looks up `key` and returns `(Place, value)` for inline caching with [`Table::get_hinted`],
    /// [`Table::set_hinted`], [`Table::get_at`], and [`Table::set_at`] (cache place for external tables).
    pub fn find(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        match self.0 {
            Kept::Inside(table) => Ok(Self::shown(mc, table.find(mc, key)?)),
            Kept::Record(table) => Ok(Self::shown(mc, table.find(mc, key)?)),
            Kept::Outside(table) => table.find(mc, key),
        }
    }

    /// Fast-path update at `position` if its key word equals `key` (analogous to [`Table::get_at`]).
    /// Always returns `false` for external tables so writes notify the host.
    #[inline]
    pub fn set_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, value: Value<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.set_at(mc, key, position, value),
            Kept::Record(table) => table.set_at(mc, key, position, value),
            Kept::Outside(_) => false,
        }
    }

    /// Like [`Table::set_at`], using a cached `shape` hint (see [`Table::get_hinted`]).
    ///
    /// Frozen tables use an internal twin shape that never matches `shape`, so this fast path
    /// needs no explicit frozen check; writes fall through to the slow path and return `Immutable`.
    #[inline(always)]
    pub fn set_hinted(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>, value: Value<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.set_hinted(mc, key, position, shape, value),
            Kept::Record(table) => table.set_hinted(mc, key, position, shape, value),
            Kept::Outside(_) => false,
        }
    }

    /// Returns whether the table is frozen (rejects all mutations with [`TableError::Immutable`]).
    /// Read-only external tables are frozen from creation.
    pub fn is_frozen(self, mc: &Mutation<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.is_frozen(mc),
            Kept::Record(table) => table.is_frozen(mc),
            Kept::Outside(table) => !table.0.writable(mc),
        }
    }

    /// Permanently freezes the table (shallowly; nested tables remain mutable). [`Table::copy`] returns a mutable copy.
    ///
    /// Shaped tables switch to their shape's frozen twin (keeping hinted writes branch-free),
    /// unshaped tables set the high bit of `live`, and external tables clear `writable`.
    pub fn freeze(self, mc: &Mutation<'gc>) -> Result<(), OutOfMemory> {
        match self.0 {
            Kept::Inside(table) => table.freeze(mc),
            Kept::Record(table) => table.freeze(mc),
            Kept::Outside(table) => {
                table.0.set_writable(mc, false);
                Ok(())
            }
        }
    }

    /// Fails with [`TableError::Immutable`] if a table that the arena owns is frozen. An external table checks for itself on each write.
    fn thawed(self, mc: &Mutation<'gc>) -> Result<(), TableError> {
        let frozen = match self.0 {
            Kept::Inside(table) => table.is_frozen(mc),
            Kept::Record(table) => table.is_frozen(mc),
            Kept::Outside(_) => false,
        };
        if frozen {
            Err(TableError::Immutable)
        } else {
            Ok(())
        }
    }

    /// Returns whether the table has an entry for `key`. For an external table, this does not read the value.
    #[inline]
    pub fn has(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, Error> {
        match self.0 {
            Kept::Inside(table) => Ok(table.get(mc, key)?.is_some()),
            Kept::Record(table) => Ok(table.get(mc, key)?.is_some()),
            Kept::Outside(table) => table.has(mc, key),
        }
    }

    /// Sets `key` to `value` (appending new keys at the end). Stores [`Value::NIL`] verbatim;
    /// callers wanting nil-deletes semantics should call [`Table::delete`].
    ///
    /// On shaped tables, new symbol keys transition to a child shape (see [`Tables::make`]);
    /// non-symbol keys convert the table to unshaped map mode (use [`Table::set_field`] to keep a shape).
    pub fn set(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<(), TableError> {
        self.set_finding(mc, key, value).map(drop)
    }

    /// Like [`Table::set`], returning the entry's [`Place`] (or `None` for external tables).
    pub fn set_finding(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Option<Place<'gc>>, TableError> {
        self.thawed(mc)?;
        let key = stored(mc, key)?;
        match self.0 {
            Kept::Inside(table) => Ok(Some(table.set(mc, key, value)?)),
            Kept::Record(table) => Ok(Some(table.set(mc, key, value)?)),
            Kept::Outside(table) => table.set(mc, key, value).map(|()| None),
        }
    }

    /// Like [`Table::set_finding`], treating any shape-eligible key (not just symbols) as a field
    /// name so shaped tables keep their shape. Falls back to unshaped mode on [`ShapeError`].
    /// See [`Shape::child`].
    pub fn set_field(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Option<Place<'gc>>, TableError> {
        self.thawed(mc)?;
        let key = stored(mc, key)?;
        match self.0 {
            Kept::Inside(table) => Ok(Some(table.set_field(mc, key, value)?)),
            Kept::Record(table) => Ok(Some(table.set_field(mc, key, value)?)),
            Kept::Outside(table) => table.set(mc, key, value).map(|()| None),
        }
    }

    /// Removes the entry of `key`. Returns whether the table had one.
    pub fn delete(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, TableError> {
        self.thawed(mc)?;
        match self.0 {
            Kept::Inside(table) => Ok(table.delete(mc, key)?),
            Kept::Record(table) => Ok(table.delete(mc, key)?),
            Kept::Outside(table) => table.delete(mc, key),
        }
    }

    pub fn clear(self, mc: &Mutation<'gc>) -> Result<(), TableError> {
        self.thawed(mc)?;
        match self.0 {
            Kept::Inside(table) => {
                table.clear(mc);
                Ok(())
            }
            Kept::Record(table) => Ok(table.clear(mc)?),
            Kept::Outside(table) => table.clear(mc),
        }
    }

    /// Returns a new table with the entries of this one, in the same order. The new table is held in the arena and can be changed, whatever this table is.
    ///
    /// The copy of a table with a shape has that shape, and is as small as a table from [`Tables::shaped`]. The copy of an external table with a shape gets its keys as fields, in the host's order. See [`Table::set_field`].
    pub fn copy(self, mc: &Mutation<'gc>) -> Result<Self, Error> {
        let tables = Tables::new(mc);
        // The copy of a frozen table is not frozen. `shape` is the shape of the keys, which is the shape that the table had before.
        let shape = self.shape(mc);
        if let Some(shape) = shape
            && !self.is_external()
        {
            return tables.shaped(shape, (0..shape.len(mc)).map(|position| self.held(mc, 2 * position + 1).filter(|&value| value != Value::BROKEN)));
        }
        let fielded = shape.is_some();
        let capacity = if fielded {
            0
        } else {
            self.len(mc)
        };
        let copy = tables.inside(capacity)?;
        if fielded {
            copy.0.set_shape(mc, Some(tables.root()?.0));
        }
        for (key, value) in self.entries(mc)? {
            if fielded {
                copy.set_field(mc, key, value)?;
            } else {
                copy.set(mc, key, value)?;
            }
        }
        Ok(Self(Kept::Inside(copy)))
    }

    /// Returns an iterator over the entries in the order they were added. For an external table,
    /// the order is the host's order.
    ///
    /// For an external table, this reads every value that the arena has not cached yet.
    pub fn entries(self, mc: &Mutation<'gc>) -> Result<Entries<'gc>, Error> {
        match self.0 {
            Kept::Inside(table) => Ok(table.entries(mc)),
            Kept::Record(table) => Ok(table.entries(mc)),
            Kept::Outside(table) => {
                let walk = table.walk(mc)?;
                Ok(Entries { entries: Some(walk), values: None, at: 0, end: walk.len() / 2 })
            }
        }
    }

    /// Returns the value in slot `index` of the entries array, or `None` if `index` is past the
    /// last slot in use. Keys and values alternate, in the order of [`Table::entries`]. Both
    /// slots of a removed entry read as [`Value::BROKEN`]. This method is for code that traverses
    /// any container by position, such as a printer. Use [`Table::entries`] to read a table.
    ///
    /// For an external table, this returns `None` for every index if the entries cannot be read,
    /// for example because allocation fails.
    pub fn held(self, mc: &Mutation<'gc>, index: usize) -> Option<Value<'gc>> {
        match self.0 {
            Kept::Inside(table) => table.held(mc, index),
            Kept::Record(table) => table.held(mc, index),
            Kept::Outside(table) => {
                let walk = table.walk(mc).ok()?;
                if index < walk.len() {
                    Some(walk.get(index))
                } else {
                    None
                }
            }
        }
    }

    /// Returns whether the next read or write rebuilds the index. That happens when a collection
    /// has moved objects since the index was built. The rebuild takes time proportional to the
    /// number of entries.
    pub fn is_stale(self, mc: &Mutation<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.is_stale(mc),
            Kept::Record(table) => table.own(mc).is_some_and(|own| own.is_stale(mc)),
            Kept::Outside(_) => false,
        }
    }
}

/// High bit of `Table::live` marking an unshaped table as frozen (shaped tables use a frozen twin
/// shape instead; see [`Table::freeze`]). Cleared on read in [`Inside::len`].
const FROZEN: u64 = 1 << 63;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Inside<'gc>(Gc<'gc, objects::Table>);

impl<'gc> Inside<'gc> {
    fn len(self, mc: &Mutation<'gc>) -> usize {
        (self.0.live(mc) & !FROZEN) as usize
    }

    fn is_frozen(self, mc: &Mutation<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(shape) => Shape(shape).is_frozen(mc),
            None => self.0.live(mc) & FROZEN != 0,
        }
    }

    /// See [`Table::is_shaped`].
    #[inline(always)]
    fn is_shaped(self, mc: &Mutation<'gc>, shape: Value<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(own) if Value::object(mc, own) == shape => true,
            Some(own) => Shape(own).stands_for(mc, shape),
            None => false,
        }
    }

    fn freeze(self, mc: &Mutation<'gc>) -> Result<(), OutOfMemory> {
        match self.0.shape(mc) {
            Some(shape) => self.0.set_shape(mc, Some(Shape(shape).frozen(mc)?.0)),
            None => self.0.set_live(mc, self.0.live(mc) | FROZEN),
        }
        Ok(())
    }

    /// Returns the value at `position` of a table in shape mode, or `None` if the table does not have the key at that position. The slots past the keys of the shape are unused, so a position past them has no value either.
    #[inline(always)]
    fn value_at(self, mc: &Mutation<'gc>, position: usize) -> Option<Value<'gc>> {
        let values = self.0.pairs(mc)?.items(mc);
        if position >= values.len() {
            return None;
        }
        let value = values.get(position);
        if value == Value::BROKEN {
            None
        } else {
            Some(value)
        }
    }

    /// Finds `key` in a table in shape mode, whose shape is `shape`.
    #[inline(never)]
    fn find_shaped(self, mc: &Mutation<'gc>, shape: Shape<'gc>, key: Value<'gc>) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        let Some(position) = shape.position(mc, key)? else { return Ok(None) };
        Ok(self.value_at(mc, position).map(|value| (Place { shape: Some(shape), position }, value)))
    }

    #[inline]
    fn get(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        if let Some(shape) = self.0.shape(mc) {
            return Ok(self.find_shaped(mc, Shape(shape), key)?.map(|(_, value)| value));
        }
        let Some(parts) = self.settled(mc)? else { return Ok(None) };
        let hashed = hash(mc, self.0.seed(mc), key)?;
        Ok(parts.find(mc, key, hashed.hash)?.map(|entry| parts.entries.get(2 * entry + 1)))
    }

    /// Returns the value of the entry at `position` if its key is the same value word as `key`.
    /// Unused slots and the slots of removed entries hold `Value::BROKEN`, which is never a key.
    /// So the check needs only the array length, not `used`.
    #[inline]
    fn get_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<Value<'gc>> {
        match self.0.shape(mc) {
            Some(shape) => self.get_at_shaped(mc, Shape(shape), key, position),
            None => self.get_at_own(mc, key, position),
        }
    }

    /// Does the work of [`Inside::get_at`] for a table with keys of its own: the key of the entry at `position` is compared with `key`.
    #[inline(always)]
    fn get_at_own(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<Value<'gc>> {
        let entries = self.0.pairs(mc)?.items(mc);
        let place = position.checked_mul(2)?;
        if place < entries.len() && entries.get(place) == key {
            Some(entries.get(place + 1))
        } else {
            None
        }
    }

    /// Does the work of [`Inside::get_at`] for a table in shape mode, whose shape is `shape`: the key at `position` of the shape is compared with `key`.
    #[inline(never)]
    fn get_at_shaped(self, mc: &Mutation<'gc>, shape: Shape<'gc>, key: Value<'gc>, position: usize) -> Option<Value<'gc>> {
        if shape.key(mc, position) == Some(key) {
            self.value_at(mc, position)
        } else {
            None
        }
    }

    /// Works like [`Inside::get_at`]. If the table is in shape mode and its shape is the object `shape`, the key at `position` is `key`, and no key is read.
    #[inline(always)]
    fn get_hinted(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        match self.0.shape(mc) {
            Some(own) if Value::object(mc, own) == shape => self.value_at(mc, position),
            Some(own) => self.get_hinted_other(mc, Shape(own), key, position, shape),
            None => self.get_at_own(mc, key, position),
        }
    }

    /// Out-of-line slow path for [`Inside::get_hinted`] on shape mismatch (handles frozen twin matches).
    #[inline(never)]
    fn get_hinted_other(self, mc: &Mutation<'gc>, own: Shape<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        if own.0.thawed(mc).is_some_and(|thawed| Value::object(mc, thawed) == shape) {
            return self.value_at(mc, position);
        }
        self.get_at_shaped(mc, own, key, position)
    }

    #[inline]
    fn set_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, value: Value<'gc>) -> bool {
        if let Some(shape) = self.0.shape(mc) {
            let shape = Shape(shape);
            return shape.key(mc, position) == Some(key) && !shape.is_frozen(mc) && self.replace(mc, position, value);
        }
        let Some(entries) = self.0.pairs(mc).map(|pairs| pairs.items(mc)) else { return false };
        let Some(place) = position.checked_mul(2).filter(|&place| place < entries.len() && entries.get(place) == key) else { return false };
        // The mark of a table with keys of its own is read last, where a value would be stored. A write that finds no place for its key does not read it.
        if self.0.live(mc) & FROZEN != 0 {
            return false;
        }
        entries.set(mc, place + 1, value);
        true
    }

    /// Works like [`Inside::set_at`] for a write that remembers the shape `shape`. If that is the table's shape, the value at `position` is replaced without a look at the key. If it is the table's shape with `key` added, the write adds the key.
    #[inline(always)]
    fn set_hinted(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>, value: Value<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(own) if Value::object(mc, own) == shape => self.replace(mc, position, value),
            Some(own) => self.set_extending(mc, Shape(own), key, position, shape, value),
            None => self.set_at(mc, key, position, value),
        }
    }

    /// Slow path for [`Inside::set_hinted`] on shape mismatch; handles shape-extending writes and rejects frozen tables.
    #[inline(never)]
    fn set_extending(self, mc: &Mutation<'gc>, own: Shape<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>, value: Value<'gc>) -> bool {
        // Frozen twins never match a caller's remembered shape, so frozen tables always land here.
        if own.is_frozen(mc) {
            return false;
        }
        // If `shape` is `own`'s child for `key`, transition directly; OOM falls back to the caller's slow path.
        if let Some(hinted) = Shape::of(shape)
            && hinted.parent(mc) == Some(own)
            && position + 1 == hinted.len(mc)
            && let Ok(values) = self.room_for(mc, position + 1)
        {
            values.set(mc, position, value);
            self.0.set_shape(mc, Some(hinted.0));
            self.0.set_live(mc, self.0.live(mc) + 1);
            return true;
        }
        own.key(mc, position) == Some(key) && self.replace(mc, position, value)
    }

    /// Replaces the value at `position` of a table in shape mode, if the table has the key at that position. Returns whether it did.
    #[inline(always)]
    fn replace(self, mc: &Mutation<'gc>, position: usize, value: Value<'gc>) -> bool {
        if self.value_at(mc, position).is_none() {
            return false;
        }
        if let Some(values) = self.0.pairs(mc) {
            values.items(mc).set(mc, position, value);
        }
        true
    }

    /// Works like [`Inside::find`], and tries `position` first. See [`Table::find_from`].
    fn find_from(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        if let Some(shape) = self.0.shape(mc).map(Shape) {
            if shape.has_at(mc, key, position)? {
                return Ok(self.value_at(mc, position).map(|value| (Place { shape: Some(shape), position }, value)));
            }
            return self.find_shaped(mc, shape, key);
        }
        // The entry at `position` of a table with keys of its own. A removed entry has no key.
        if let Some(entries) = self.0.pairs(mc).map(|pairs| pairs.items(mc))
            && let Some(place) = position.checked_mul(2).filter(|&place| place < entries.len())
        {
            let held = entries.get(place);
            if held != Value::BROKEN && same(mc, held, key)? {
                return Ok(Some((Place { shape: None, position }, entries.get(place + 1))));
            }
        }
        self.find(mc, key)
    }

    fn find(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        if let Some(shape) = self.0.shape(mc) {
            return self.find_shaped(mc, Shape(shape), key);
        }
        let Some(parts) = self.settled(mc)? else { return Ok(None) };
        let hashed = hash(mc, self.0.seed(mc), key)?;
        Ok(parts.find(mc, key, hashed.hash)?.map(|entry| (Place { shape: None, position: entry }, parts.entries.get(2 * entry + 1))))
    }

    /// Sets the value of `key`, and returns the place of its entry. See [`Table::set`] for what happens to a table in shape mode that does not have `key`.
    #[inline]
    fn set(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, Error> {
        self.put(mc, key, value, false)
    }

    /// Sets the value of `key` as [`Inside::set`] does, and treats `key` as a field name whatever kind of value it is. See [`Table::set_field`].
    fn set_field(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, Error> {
        self.put(mc, key, value, true)
    }

    /// Sets the value of `key`, and returns the place of its entry. `field` says that the caller knows `key` to be a field name. A symbol is a field name in any case.
    fn put(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>, field: bool) -> Result<Place<'gc>, Error> {
        if let Some(shape) = self.0.shape(mc) {
            if let Some(place) = self.put_shaped(mc, Shape(shape), key, value, field)? {
                return Ok(place);
            }
            self.leave_shape(mc)?;
        }
        let hashed = hash(mc, self.0.seed(mc), key)?;
        let parts = self.settled(mc)?;
        if let Some(parts) = parts
            && let Some(entry) = parts.find(mc, key, hashed.hash)?
        {
            parts.entries.set(mc, 2 * entry + 1, value);
            return Ok(Place { shape: None, position: entry });
        }
        let live = self.0.live(mc);
        let parts = match parts {
            Some(parts) if (self.0.used(mc) as usize) < parts.room() => parts,
            _ => self.rebuild(mc, live as usize + 1)?,
        };
        let entry = self.0.used(mc) as usize;
        if entry as u64 >= ENTRY {
            return Err(mc.out_of_memory().into());
        }
        parts.entries.set(mc, 2 * entry, key);
        parts.entries.set(mc, 2 * entry + 1, value);
        parts.link(mc, hashed.hash, entry);
        self.0.set_used(mc, entry as u64 + 1);
        self.0.set_live(mc, live + 1);
        if hashed.by_place && self.0.epoch(mc) == STILL {
            self.0.set_epoch(mc, mc.moves());
        }
        Ok(Place { shape: None, position: entry })
    }

    /// Updates or appends `key` while in shape mode; returns `None` if the table must leave shape
    /// mode (non-field key, [`ShapeError`], or re-inserting a deleted key that must move to the end).
    fn put_shaped(self, mc: &Mutation<'gc>, shape: Shape<'gc>, key: Value<'gc>, value: Value<'gc>, field: bool) -> Result<Option<Place<'gc>>, Error> {
        // The key is hashed once, for the search of the shape and for the search of the shapes made from it.
        let hashed = hash(mc, shape.0.seed(mc), key)?;
        if let Some(position) = shape.position_hashed(mc, key, hashed.hash)? {
            let place = if self.replace(mc, position, value) {
                Some(Place { shape: Some(shape), position })
            } else {
                None
            };
            return Ok(place);
        }
        if !field && Symbol::of(key).is_none() {
            return Ok(None);
        }
        let child = match shape.child_absent(mc, key, &hashed) {
            Ok(child) => child,
            Err(ShapeError::Arena(error)) => return Err(error),
            Err(ShapeError::Duplicate(_) | ShapeError::Identity(_) | ShapeError::TooMany(_)) => return Ok(None),
        };
        let position = shape.len(mc);
        let values = self.room_for(mc, position + 1)?;
        values.set(mc, position, value);
        self.0.set_shape(mc, Some(child.0));
        self.0.set_live(mc, self.0.live(mc) + 1);
        Ok(Some(Place { shape: Some(child), position }))
    }

    /// Returns the values array of a table in shape mode, with at least `count` slots. A larger array is allocated if the current one is too short.
    fn room_for(self, mc: &Mutation<'gc>, count: usize) -> Result<Slots<'gc>, Error> {
        let old = self.0.pairs(mc).map(|pairs| pairs.items(mc));
        if let Some(values) = old
            && values.len() >= count
        {
            return Ok(values);
        }
        let held = old.map_or(0, |values| values.len());
        let grown = objects::TableEntries::new(mc, count.max(2 * held).max(SHAPED_ROOM), Value::BROKEN)?;
        let values = grown.items(mc);
        if let Some(old) = old {
            for position in 0..held {
                values.set(mc, position, old.get(position));
            }
        }
        self.0.set_pairs(mc, Some(grown));
        Ok(values)
    }

    /// Converts a shaped table to unshaped map mode with private key and index arrays.
    #[cold]
    #[inline(never)]
    fn leave_shape(self, mc: &Mutation<'gc>) -> Result<(), Error> {
        let fresh = arrays(mc, self.0.live(mc) as usize + 1)?;
        let seed = self.0.seed(mc);
        let mut kept = 0;
        for (key, value) in self.entries(mc) {
            fresh.parts.entries.set(mc, 2 * kept, key);
            fresh.parts.entries.set(mc, 2 * kept + 1, value);
            fresh.parts.link(mc, hash(mc, seed, key)?.hash, kept);
            kept += 1;
        }
        self.0.set_shape(mc, None);
        self.0.set_index(mc, Some(fresh.index));
        self.0.set_pairs(mc, Some(fresh.entries));
        self.0.set_used(mc, kept as u64);
        Ok(())
    }

    fn delete(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, Error> {
        if let Some(shape) = self.0.shape(mc) {
            // The table keeps its shape. The slot of the key is marked unused.
            let Some((place, _)) = self.find_shaped(mc, Shape(shape), key)? else { return Ok(false) };
            if let Some(values) = self.0.pairs(mc) {
                values.items(mc).set(mc, place.position, Value::BROKEN);
            }
            self.0.set_live(mc, self.0.live(mc) - 1);
            return Ok(true);
        }
        let Some(parts) = self.settled(mc)? else { return Ok(false) };
        let hashed = hash(mc, self.0.seed(mc), key)?;
        let Some(entry) = parts.find(mc, key, hashed.hash)? else { return Ok(false) };
        // The index slot is kept, so probes continue past it. The entry becomes a tombstone, which the next rebuild drops.
        parts.entries.set(mc, 2 * entry, Value::BROKEN);
        parts.entries.set(mc, 2 * entry + 1, Value::BROKEN);
        self.0.set_live(mc, self.0.live(mc) - 1);
        Ok(true)
    }

    /// Removes every entry and releases the arrays. The table is afterwards an empty table without a shape.
    fn clear(self, mc: &Mutation<'gc>) {
        self.0.set_shape(mc, None);
        self.0.set_index(mc, None);
        self.0.set_pairs(mc, None);
        self.0.set_live(mc, 0);
        self.0.set_used(mc, 0);
        self.0.set_epoch(mc, STILL);
    }

    fn entries(self, mc: &Mutation<'gc>) -> Entries<'gc> {
        if let Some(shape) = self.0.shape(mc) {
            let values = self.0.pairs(mc).map(|values| values.items(mc));
            let keys = shape.pairs(mc).map(|keys| keys.items(mc));
            let end = values.map_or(0, |values| values.len().min(Shape(shape).len(mc)));
            return Entries { entries: keys.filter(|_| end > 0), values, at: 0, end };
        }
        Entries { entries: self.0.pairs(mc).map(|entries| entries.items(mc)), values: None, at: 0, end: self.0.used(mc) as usize }
    }

    fn held(self, mc: &Mutation<'gc>, index: usize) -> Option<Value<'gc>> {
        if let Some(shape) = self.0.shape(mc) {
            let count = Shape(shape).len(mc);
            if index / 2 >= count {
                return None;
            }
            let value = self.value_at(mc, index / 2).unwrap_or(Value::BROKEN);
            // A key that the table does not have reads as a removed entry: both its slots are `Value::BROKEN`.
            if index % 2 == 1 || value == Value::BROKEN {
                return Some(value);
            }
            return Shape(shape).key(mc, index / 2);
        }
        let entries = self.0.pairs(mc)?.items(mc);
        if index < 2 * self.0.used(mc) as usize {
            Some(entries.get(index))
        } else {
            None
        }
    }

    #[inline]
    fn is_stale(self, mc: &Mutation<'gc>) -> bool {
        let epoch = self.0.epoch(mc);
        epoch != STILL && epoch != mc.moves()
    }

    #[inline]
    fn parts(self, mc: &Mutation<'gc>) -> Option<Parts<'gc>> {
        Some(Parts { index: self.0.index(mc)?.items(mc), entries: self.0.pairs(mc)?.items(mc) })
    }

    /// Returns the arrays. Rebuilds the index first if objects have moved since it was built.
    #[inline]
    fn settled(self, mc: &Mutation<'gc>) -> Result<Option<Parts<'gc>>, Error> {
        if self.is_stale(mc) {
            self.reindex(mc)
        } else {
            Ok(self.parts(mc))
        }
    }

    /// Rebuilds the index from the current entries, in a new array of the same size.
    #[cold]
    #[inline(never)]
    fn reindex(self, mc: &Mutation<'gc>) -> Result<Option<Parts<'gc>>, Error> {
        let now = mc.moves();
        let Some(old) = self.parts(mc) else {
            self.0.set_epoch(mc, now);
            return Ok(None);
        };
        let index = objects::TableIndex::new(mc, old.index.len(), 0)?;
        let parts = Parts { index: index.items(mc), entries: old.entries };
        let seed = self.0.seed(mc);
        for entry in 0..self.0.used(mc) as usize {
            let key = old.entries.get(2 * entry);
            if key != Value::BROKEN {
                parts.link(mc, hash(mc, seed, key)?.hash, entry);
            }
        }
        self.0.set_index(mc, Some(index));
        self.0.set_epoch(mc, now);
        Ok(Some(parts))
    }

    /// Reallocates both arrays with room for `need` entries, so that the index is at most half
    /// full. Copies the live entries over in order. The table is unchanged if this fails.
    #[inline(never)]
    fn rebuild(self, mc: &Mutation<'gc>, need: usize) -> Result<Parts<'gc>, Error> {
        let fresh = arrays(mc, need)?;
        let seed = self.0.seed(mc);
        let mut kept = 0;
        for (key, value) in self.entries(mc) {
            fresh.parts.entries.set(mc, 2 * kept, key);
            fresh.parts.entries.set(mc, 2 * kept + 1, value);
            fresh.parts.link(mc, hash(mc, seed, key)?.hash, kept);
            kept += 1;
        }
        self.0.set_index(mc, Some(fresh.index));
        self.0.set_pairs(mc, Some(fresh.entries));
        self.0.set_used(mc, kept as u64);
        if self.0.epoch(mc) != STILL {
            self.0.set_epoch(mc, mc.moves());
        }
        Ok(fresh.parts)
    }
}

/// An iterator over the live entries of a table, returned by [`Table::entries`]. Each item is a
/// key and its value.
///
/// It reads the entries that the table had when the iterator was created. Entries that are set
/// or removed during iteration may or may not appear.
#[derive(Clone, Copy)]
pub struct Entries<'gc> {
    /// The keys, each followed by a value slot.
    entries: Option<Slots<'gc>>,
    /// The values of a record, one for each key. If this is `None`, the values are in `entries`.
    values: Option<Slots<'gc>>,
    at: usize,
    end: usize,
}

impl<'gc> Iterator for Entries<'gc> {
    type Item = (Value<'gc>, Value<'gc>);

    fn next(&mut self) -> Option<Self::Item> {
        let entries = self.entries?;
        while self.at < self.end {
            let key = entries.get(2 * self.at);
            let value = match self.values {
                Some(values) => values.get(self.at),
                None => entries.get(2 * self.at + 1),
            };
            self.at += 1;
            // A removed entry has no key. A key that a record does not have has no value.
            if key != Value::BROKEN && value != Value::BROKEN {
                return Some((key, value));
            }
        }
        None
    }
}

/// A table that holds only its values and takes its keys from a shape. See the [module docs](self).
///
/// A record that has grown past its shape keeps its entries in an ordinary table. Every method then passes the call on to that table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Record<'gc>(Gc<'gc, objects::TableRecord>);

impl<'gc> Record<'gc> {
    /// Returns the ordinary table that holds the entries, if the record has grown past its shape.
    #[inline]
    fn own(self, mc: &Mutation<'gc>) -> Option<Inside<'gc>> {
        self.0.own(mc).map(Inside)
    }

    /// Returns the value at `position`, or `None` if the record does not have the key at that position. The record must not have grown.
    #[inline(always)]
    fn value_at(self, mc: &Mutation<'gc>, position: usize) -> Option<Value<'gc>> {
        let values = self.0.items(mc);
        if position >= values.len() {
            return None;
        }
        let value = values.get(position);
        if value == Value::BROKEN {
            None
        } else {
            Some(value)
        }
    }

    /// Returns the shape that gives the positions of the record's entries, if they have one. For a record that has grown, this is the shape of the table that took its entries.
    #[inline]
    fn shape(self, mc: &Mutation<'gc>) -> Option<Shape<'gc>> {
        match self.own(mc) {
            Some(own) => own.0.shape(mc).map(Shape),
            None => self.0.shape(mc).map(Shape),
        }
    }

    /// Returns the position of `key` in the record's shape, or `None` if the shape does not have the key or the record has grown.
    fn position(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<usize>, Error> {
        match self.0.shape(mc) {
            Some(shape) => Shape(shape).position(mc, key),
            None => Ok(None),
        }
    }

    fn len(self, mc: &Mutation<'gc>) -> usize {
        match self.own(mc) {
            Some(own) => own.len(mc),
            None => self.0.live(mc) as usize,
        }
    }

    /// A record that has grown is frozen if the table that holds its entries is.
    /// See [`Table::is_shaped`].
    #[inline(always)]
    fn is_shaped(self, mc: &Mutation<'gc>, shape: Value<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(own) if Value::object(mc, own) == shape => true,
            Some(own) => Shape(own).stands_for(mc, shape),
            None => self.is_shaped_grown(mc, shape),
        }
    }

    /// Does the work of [`Record::is_shaped`] for a record that has grown.
    #[inline(never)]
    fn is_shaped_grown(self, mc: &Mutation<'gc>, shape: Value<'gc>) -> bool {
        self.own(mc).is_some_and(|own| own.is_shaped(mc, shape))
    }

    fn is_frozen(self, mc: &Mutation<'gc>) -> bool {
        // The shape is read first, and the table of a grown record only for a record without one. Most records have a shape.
        if let Some(shape) = self.0.shape(mc) {
            return Shape(shape).is_frozen(mc);
        }
        self.own(mc).is_some_and(|own| own.is_frozen(mc))
    }

    fn freeze(self, mc: &Mutation<'gc>) -> Result<(), OutOfMemory> {
        match (self.0.shape(mc), self.own(mc)) {
            (Some(shape), _) => self.0.set_shape(mc, Some(Shape(shape).frozen(mc)?.0)),
            (None, Some(own)) => own.freeze(mc)?,
            (None, None) => {}
        }
        Ok(())
    }

    fn get(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        Ok(self.find(mc, key)?.map(|(_, value)| value))
    }

    /// Works like [`Record::find`], and tries `position` first. See [`Table::find_from`].
    fn find_from(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        if let Some(own) = self.own(mc) {
            return own.find_from(mc, key, position);
        }
        if let Some(shape) = self.0.shape(mc).map(Shape)
            && shape.has_at(mc, key, position)?
        {
            return Ok(self.value_at(mc, position).map(|value| (Place { shape: Some(shape), position }, value)));
        }
        self.find(mc, key)
    }

    fn find(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        if let Some(own) = self.own(mc) {
            return own.find(mc, key);
        }
        let Some(shape) = self.0.shape(mc).map(Shape) else { return Ok(None) };
        let Some(position) = shape.position(mc, key)? else { return Ok(None) };
        Ok(self.value_at(mc, position).map(|value| (Place { shape: Some(shape), position }, value)))
    }

    #[inline(never)]
    fn get_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<Value<'gc>> {
        match self.0.shape(mc) {
            Some(shape) if Shape(shape).key(mc, position) == Some(key) => self.value_at(mc, position),
            Some(_) => None,
            None => self.own(mc)?.get_at(mc, key, position),
        }
    }

    /// Works like [`Record::get_at`]. If the record's shape is the object `shape`, the key at `position` is `key`, and no key is read.
    #[inline(always)]
    fn get_hinted(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        match self.0.shape(mc) {
            Some(own) if Value::object(mc, own) == shape => self.value_at(mc, position),
            Some(own) => self.get_hinted_other(mc, Shape(own), key, position, shape),
            None => self.get_hinted_grown(mc, key, position, shape),
        }
    }

    /// Finishes [`Record::get_hinted`] for a record whose shape `own` is not the object `shape`, as [`Inside::get_hinted_other`] does for a table.
    #[inline(never)]
    fn get_hinted_other(self, mc: &Mutation<'gc>, own: Shape<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        if own.0.thawed(mc).is_some_and(|thawed| Value::object(mc, thawed) == shape) {
            return self.value_at(mc, position);
        }
        self.get_at(mc, key, position)
    }

    /// Does the work of [`Record::get_hinted`] for a record that has grown. It is kept out of line, so that the read of a record that has not grown stays short.
    #[inline(never)]
    fn get_hinted_grown(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        self.own(mc)?.get_hinted(mc, key, position, shape)
    }

    /// Sets the value of `key`, and returns the place of its entry. See [`Table::set`] for what happens to a record that does not have `key`.
    fn set(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, Error> {
        self.put(mc, key, value, false)
    }

    /// Sets the value of `key` as [`Record::set`] does, and treats `key` as a field name whatever kind of value it is. See [`Table::set_field`].
    fn set_field(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, Error> {
        self.put(mc, key, value, true)
    }

    /// Sets `key` to `value`. If `key` is outside the record's fixed shape, migrates to a growable
    /// [`Inside`] table (preserving shape mode for field names, or switching to map mode otherwise).
    fn put(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>, field: bool) -> Result<Place<'gc>, Error> {
        if let Some(own) = self.own(mc) {
            return own.put(mc, key, value, field);
        }
        let position = self.position(mc, key)?;
        if let Some(position) = position
            && self.value_at(mc, position).is_some()
        {
            self.0.items(mc).set(mc, position, value);
            return Ok(Place { shape: self.0.shape(mc).map(Shape), position });
        }
        if position.is_none()
            && (field || Symbol::of(key).is_some())
            && let Some(shape) = self.0.shape(mc).map(Shape)
        {
            let table = Tables::new(mc).inside(0)?;
            let count = shape.len(mc);
            let values = table.room_for(mc, count + 1)?;
            let held = self.0.items(mc);
            for position in 0..count.min(held.len()) {
                values.set(mc, position, held.get(position));
            }
            table.0.set_shape(mc, Some(shape.0));
            table.0.set_live(mc, self.0.live(mc));
            self.move_to(mc, table);
            return table.put(mc, key, value, true);
        }
        self.grow(mc)?.set(mc, key, value)
    }

    #[inline(never)]
    fn set_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, value: Value<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(shape) if Shape(shape).key(mc, position) == Some(key) => !Shape(shape).is_frozen(mc) && self.replace(mc, position, value),
            Some(_) => false,
            None => self.own(mc).is_some_and(|own| own.set_at(mc, key, position, value)),
        }
    }

    #[inline(always)]
    fn set_hinted(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>, value: Value<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(own) if Value::object(mc, own) == shape => self.replace(mc, position, value),
            Some(_) => self.set_at(mc, key, position, value),
            None => self.set_hinted_grown(mc, key, position, shape, value),
        }
    }

    /// Does the work of [`Record::set_hinted`] for a record that has grown. See [`Record::get_hinted_grown`].
    #[inline(never)]
    fn set_hinted_grown(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>, value: Value<'gc>) -> bool {
        self.own(mc).is_some_and(|own| own.set_hinted(mc, key, position, shape, value))
    }

    /// Replaces the value at `position`, if the record has the key at that position. Returns whether it did.
    #[inline(always)]
    fn replace(self, mc: &Mutation<'gc>, position: usize, value: Value<'gc>) -> bool {
        if self.value_at(mc, position).is_none() {
            return false;
        }
        self.0.items(mc).set(mc, position, value);
        true
    }

    /// Removes the entry of `key`. The record keeps its shape. If the key is set again, [`Record::set`] appends it as the last entry, as an ordinary table does.
    fn delete(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, Error> {
        if let Some(own) = self.own(mc) {
            return own.delete(mc, key);
        }
        let Some(position) = self.position(mc, key)? else { return Ok(false) };
        if self.value_at(mc, position).is_none() {
            return Ok(false);
        }
        self.0.items(mc).set(mc, position, Value::BROKEN);
        self.0.set_live(mc, self.0.live(mc) - 1);
        Ok(true)
    }

    fn clear(self, mc: &Mutation<'gc>) -> Result<(), Error> {
        match self.own(mc) {
            Some(own) => own.clear(mc),
            None => self.move_to(mc, Tables::new(mc).inside(0)?),
        }
        Ok(())
    }

    fn entries(self, mc: &Mutation<'gc>) -> Entries<'gc> {
        if let Some(own) = self.own(mc) {
            return own.entries(mc);
        }
        let values = self.0.items(mc);
        let keys = self.0.shape(mc).and_then(|shape| shape.pairs(mc)).map(|pairs| pairs.items(mc));
        Entries { entries: keys, values: Some(values), at: 0, end: values.len() }
    }

    fn held(self, mc: &Mutation<'gc>, index: usize) -> Option<Value<'gc>> {
        if let Some(own) = self.own(mc) {
            return own.held(mc, index);
        }
        let values = self.0.items(mc);
        if index / 2 >= values.len() {
            return None;
        }
        let value = values.get(index / 2);
        // A key that the record does not have reads as a removed entry: both its slots are `Value::BROKEN`.
        if index % 2 == 1 || value == Value::BROKEN {
            return Some(value);
        }
        Shape(self.0.shape(mc)?).key(mc, index / 2)
    }

    /// Moves the entries to an ordinary table with room for one more, and returns that table. The record then passes every call on to it.
    #[cold]
    #[inline(never)]
    fn grow(self, mc: &Mutation<'gc>) -> Result<Inside<'gc>, Error> {
        let table = Tables::new(mc).inside(self.0.live(mc) as usize + 1)?;
        for (key, value) in self.entries(mc) {
            table.set(mc, key, value)?;
        }
        self.move_to(mc, table);
        Ok(table)
    }

    /// Makes `table` the table that holds the record's entries from now on.
    fn move_to(self, mc: &Mutation<'gc>, table: Inside<'gc>) {
        self.0.set_own(mc, Some(table.0));
        self.0.set_shape(mc, None);
        self.0.set_live(mc, 0);
        // The record's own values are not read again. Clearing them lets the collector free what only they refer to.
        let values = self.0.items(mc);
        for position in 0..values.len() {
            values.set(mc, position, Value::BROKEN);
        }
    }

    /// Returns the slot at `position`: the value, or `Value::BROKEN` if the record does not have the key. Returns `None` if the record has grown or has no such position.
    fn slot(self, mc: &Mutation<'gc>, position: usize) -> Option<Value<'gc>> {
        self.0.shape(mc)?;
        let values = self.0.items(mc);
        if position < values.len() {
            Some(values.get(position))
        } else {
            None
        }
    }

    /// Writes `value` directly to `position` on an un-grown record (used by external-table caches,
    /// where insertion order is irrelevant).
    fn fill(self, mc: &Mutation<'gc>, position: usize, value: Value<'gc>) {
        let values = self.0.items(mc);
        if values.get(position) == Value::BROKEN {
            self.0.set_live(mc, self.0.live(mc) + 1);
        }
        values.set(mc, position, value);
    }
}

/// The cache of the values read from an external table: an ordinary table, or a record if the external table has a shape.
#[derive(Clone, Copy)]
enum Memo<'gc> {
    Plain(Inside<'gc>),
    Fields(Record<'gc>),
}

impl<'gc> Memo<'gc> {
    fn get(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        match self {
            Self::Plain(table) => table.get(mc, key),
            Self::Fields(record) => record.get(mc, key),
        }
    }

    fn find(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        match self {
            Self::Plain(table) => table.find(mc, key),
            Self::Fields(record) => record.find(mc, key),
        }
    }

    #[inline]
    fn get_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<Value<'gc>> {
        match self {
            Self::Plain(table) => table.get_at(mc, key, position),
            Self::Fields(record) => record.get_at(mc, key, position),
        }
    }

    #[inline(always)]
    fn get_hinted(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        match self {
            // The cache of a table without a shape is made without a shape, and never gets one.
            Self::Plain(table) => table.get_at_own(mc, key, position),
            Self::Fields(record) => record.get_hinted(mc, key, position, shape),
        }
    }

    fn delete(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, Error> {
        match self {
            Self::Plain(table) => table.delete(mc, key),
            Self::Fields(record) => record.delete(mc, key),
        }
    }

    /// Caches `value` as the value of `key`, and returns the place of the entry. A record caches a key of its shape at the position of the shape.
    fn cache(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, Error> {
        match self {
            Self::Plain(table) => table.set(mc, key, value),
            Self::Fields(record) => {
                if let Some(position) = record.position(mc, key)? {
                    record.fill(mc, position, value);
                    return Ok(Place { shape: record.0.shape(mc).map(Shape), position });
                }
                record.set(mc, key, value)
            }
        }
    }
}

/// Table operations for one step.
#[derive(Clone, Copy)]
pub struct Tables<'a, 'gc> {
    mc: &'a Mutation<'gc>,
}

impl<'a, 'gc> Tables<'a, 'gc> {
    pub fn new(mc: &'a Mutation<'gc>) -> Self {
        Self { mc }
    }

    pub fn table(&self, value: Value<'gc>) -> Option<Table<'gc>> {
        Table::of(value)
    }

    /// Returns an empty table starting at the root shape; switches to map mode on the first non-field key (see [`Table::set`], [`Table::set_field`]).
    pub fn make(&self) -> Result<Table<'gc>, Error> {
        let table = self.inside(0)?;
        table.0.set_shape(self.mc, Some(self.root()?.0));
        Ok(Table(Kept::Inside(table)))
    }

    /// Returns an empty table pre-sized for `entries` in map mode (equivalent to [`Tables::make`] when `entries == 0`).
    pub fn with_room(&self, entries: usize) -> Result<Table<'gc>, Error> {
        if entries == 0 {
            return self.make();
        }
        Ok(Table(Kept::Inside(self.inside(entries)?)))
    }

    /// Returns the canonical [`Shape`] for `keys` (extending from the root via [`Shape::child`]), or [`ShapeError`].
    pub fn shape(&self, keys: &[Value<'gc>]) -> Result<Shape<'gc>, ShapeError> {
        let mut shape = self.root()?;
        for &key in keys {
            shape = shape.child(self.mc, key)?;
        }
        Ok(shape)
    }

    /// Returns the shape with no keys, the root of the arena's tree of shapes. It is made on the first call and kept with the arena's symbol table.
    pub fn root(&self) -> Result<Shape<'gc>, Error> {
        let mc = self.mc;
        let symbols = Symbols::of_arena(mc)?;
        if let Some(root) = symbols.shapes(mc) {
            return Ok(Shape(root));
        }
        let root = objects::TableShape::new(mc, None, None, symbols.seed(mc), 0, None, Value::BROKEN, None, None, 0, None, None)?;
        symbols.set_shapes(mc, root);
        Ok(Shape(root))
    }

    /// Returns a table with the keys of `shape` and a value for each key, in the order of the keys. A `None` leaves its key out of the table, as if the key had been removed. Values past the number of keys are ignored, and keys without a value are left out.
    ///
    /// The table holds only the values. It takes its keys from `shape`. See the [module docs](self).
    pub fn shaped(&self, shape: Shape<'gc>, values: impl Iterator<Item = Option<Value<'gc>>>) -> Result<Table<'gc>, Error> {
        Ok(Table(Kept::Record(self.record(shape, values)?)))
    }

    fn record(&self, shape: Shape<'gc>, values: impl Iterator<Item = Option<Value<'gc>>>) -> Result<Record<'gc>, Error> {
        let mc = self.mc;
        let count = shape.len(mc);
        let record = objects::TableRecord::new(mc, Some(shape.0), None, 0, count, Value::BROKEN)?;
        let slots = record.items(mc);
        let mut live = 0;
        for (position, value) in values.take(count).enumerate() {
            if let Some(value) = value {
                slots.set(mc, position, value);
                live += 1;
            }
        }
        record.set_live(mc, live);
        Ok(Record(record))
    }

    /// Returns an empty table without a shape, with room for `entries` entries.
    fn inside(&self, entries: usize) -> Result<Inside<'gc>, Error> {
        let mc = self.mc;
        let seed = Symbols::of_arena(mc)?.seed(mc);
        let table = objects::Table::new(mc, None, None, 0, 0, seed, STILL, None)?;
        if entries > 0 {
            let fresh = arrays(mc, entries)?;
            table.set_index(mc, Some(fresh.index));
            table.set_pairs(mc, Some(fresh.entries));
        }
        Ok(Inside(table))
    }

    /// Returns a table whose entries are owned by `host`. See the [module docs](self).
    ///
    /// `bytes` is the size of the memory that `host` owns. It is charged to the arena's budget
    /// until the table is collected and `host` is dropped.
    pub fn external<T: ExternalTable>(&self, host: T, bytes: usize) -> Result<Table<'gc>, Error> {
        let mc = self.mc;
        let host: RefCell<Box<dyn Hosted>> = RefCell::new(Box::new(host));
        let table = objects::ExternTable::new(mc, None, None, None, None, T::WRITABLE, mc.frozen_owning(host, bytes)?)?;
        Ok(Table(Kept::Outside(Outside(table))))
    }

    /// Like [`Tables::external`], with a known `shape` so cached values are stored by slot index
    /// and first reads can use [`ExternalTable::get_at`]. The host promises no initial key lies outside `shape`.
    pub fn external_shaped<T: ExternalTable>(&self, shape: Shape<'gc>, host: T, bytes: usize) -> Result<Table<'gc>, Error> {
        let mc = self.mc;
        let host: RefCell<Box<dyn Hosted>> = RefCell::new(Box::new(host));
        let table = objects::ExternTable::new(mc, None, None, None, Some(shape.0), T::WRITABLE, mc.frozen_owning(host, bytes)?)?;
        Ok(Table(Kept::Outside(Outside(table))))
    }
}

/// A key of an external table, in the form that is passed to the host.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Key<'a> {
    String(&'a str),
    Symbol(&'a str),
    /// An integer that fits in an `i64`.
    Integer(i64),
    Float(f64),
    Char(char),
    Boolean(bool),
}

/// The error that a host returns when it rejects a key or a value passed to `set`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused;

/// A table whose entries are owned by the host. See the [module docs](self) for what the arena
/// does with an external table and what the host promises.
///
/// A type is read-only unless it sets [`ExternalTable::WRITABLE`]. A read-only type implements
/// `len`, `has`, `get` and `keys`, and keeps the default implementations of the other methods.
pub trait ExternalTable: 'static {
    /// Whether programs can modify the table. It is read once, when the table is created.
    const WRITABLE: bool = false;

    /// Returns the number of entries.
    fn len(&self) -> usize;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns whether there is an entry for `key`.
    fn has(&self, key: Key<'_>) -> bool;

    /// Returns the value of `key`, allocated in the arena, or `None` if there is no such entry.
    fn get<'gc>(&self, mc: &Mutation<'gc>, key: Key<'_>) -> Result<Option<Value<'gc>>, Error>;

    /// Returns an iterator over every key. Each key is yielded once.
    fn keys(&self) -> impl Iterator<Item = Key<'_>>;

    /// Optional single-pass iterator over `(key, value)` pairs in [`ExternalTable::keys`] order,
    /// agreeing with [`ExternalTable::get`]. Returning `None` (default) falls back to `keys` + `get`.
    fn entries<'gc>(&self, mc: &Mutation<'gc>) -> Option<impl Iterator<Item = Result<(Key<'_>, Value<'gc>), Error>>> {
        let _ = mc;
        None::<std::iter::Empty<Result<(Key<'_>, Value<'gc>), Error>>>
    }

    /// Optional positional lookup for [`Tables::external_shaped`] tables (must agree with [`ExternalTable::get`]).
    /// Returning `None` (default) falls back to `get` by key.
    fn get_at<'gc>(&self, mc: &Mutation<'gc>, position: usize) -> Option<Result<Option<Value<'gc>>, Error>> {
        let _ = (mc, position);
        None
    }

    /// Sets the value of `key`. The host must copy the data it needs out of `value` during the
    /// call. It cannot keep `value` itself.
    fn set<'gc>(&mut self, mc: &Mutation<'gc>, key: Key<'_>, value: Value<'gc>) -> Result<(), Refused> {
        let _ = (mc, key, value);
        Err(Refused)
    }

    /// Removes the entry of `key`. Returns whether there was one.
    fn delete(&mut self, key: Key<'_>) -> bool {
        let _ = key;
        false
    }

    /// Removes every entry.
    fn clear(&mut self) {}
}

/// A type-erased [`ExternalTable`], as stored in a table object.
pub(crate) trait Hosted: 'static {
    fn count(&self) -> usize;
    fn contains(&self, key: Key<'_>) -> bool;
    fn fetch<'gc>(&self, mc: &Mutation<'gc>, key: Key<'_>) -> Result<Option<Value<'gc>>, Error>;
    fn fetch_at<'gc>(&self, mc: &Mutation<'gc>, position: usize) -> Option<Result<Option<Value<'gc>>, Error>>;
    /// Appends every key to `listed`, as an arena value. If the host implements
    /// [`ExternalTable::entries`], each key is followed by its value, and this returns `true`.
    /// Otherwise this returns `false`.
    fn list<'gc>(&self, mc: &Mutation<'gc>, listed: &mut Vec<Value<'gc>>) -> Result<bool, Error>;
    fn store<'gc>(&mut self, mc: &Mutation<'gc>, key: Key<'_>, value: Value<'gc>) -> Result<(), Refused>;
    fn remove(&mut self, key: Key<'_>) -> bool;
    fn empty(&mut self);
    fn as_any(&self) -> &dyn Any;
}

impl<T: ExternalTable> Hosted for T {
    fn count(&self) -> usize {
        self.len()
    }

    fn contains(&self, key: Key<'_>) -> bool {
        self.has(key)
    }

    fn fetch<'gc>(&self, mc: &Mutation<'gc>, key: Key<'_>) -> Result<Option<Value<'gc>>, Error> {
        self.get(mc, key)
    }

    fn fetch_at<'gc>(&self, mc: &Mutation<'gc>, position: usize) -> Option<Result<Option<Value<'gc>>, Error>> {
        self.get_at(mc, position)
    }

    fn list<'gc>(&self, mc: &Mutation<'gc>, listed: &mut Vec<Value<'gc>>) -> Result<bool, Error> {
        if let Some(entries) = self.entries(mc) {
            for entry in entries {
                let (key, value) = entry?;
                listed.extend([key.value(mc)?, value]);
            }
            return Ok(true);
        }
        for key in self.keys() {
            listed.push(key.value(mc)?);
        }
        Ok(false)
    }

    fn store<'gc>(&mut self, mc: &Mutation<'gc>, key: Key<'_>, value: Value<'gc>) -> Result<(), Refused> {
        self.set(mc, key, value)
    }

    fn remove(&mut self, key: Key<'_>) -> bool {
        self.delete(key)
    }

    fn empty(&mut self) {
        self.clear();
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

impl Key<'_> {
    /// Returns the key as an arena value.
    fn value<'gc>(self, mc: &Mutation<'gc>) -> Result<Value<'gc>, Error> {
        let strings = Strings::new(mc);
        Ok(match self {
            Key::String(text) => string::from_str(&strings, text)?.value(),
            Key::Symbol(name) => Symbols::of_arena(mc)?.intern_str(&strings, name)?.value(mc),
            Key::Integer(number) => match Value::fixnum(number) {
                Some(fixnum) => fixnum,
                None => int::from_i128(&Nums::new(mc), i128::from(number))?.value(),
            },
            Key::Float(number) => Value::flonum(mc, number)?,
            Key::Char(character) => Value::char(character),
            Key::Boolean(flag) => {
                if flag {
                    Value::TRUE
                } else {
                    Value::FALSE
                }
            }
        })
    }
}

/// The longest text, in UTF-8 bytes, that a [`Text`] holds without allocating.
const SHORT: usize = 40;

/// The text of a string or of a symbol's name, copied out of the arena as UTF-8.
///
/// Arena strings are packed, so a host cannot borrow their characters. Text of up to [`SHORT`]
/// bytes is copied into the value itself. Longer text is copied into a `String`.
struct Text {
    short: [u8; SHORT],
    len: usize,
    /// The whole text if it is longer than [`SHORT`] bytes. It is empty otherwise.
    long: String,
}

impl Text {
    fn copy<'gc>(strings: &Strings<'_, 'gc>, string: string::Str<'gc>) -> Self {
        let mut short = [0; SHORT];
        match string::copy_utf8(strings, string, &mut short) {
            Some(len) => Self { short, len, long: String::new() },
            None => Self { short, len: 0, long: string::to_string(strings, string) },
        }
    }

    fn as_str(&self) -> &str {
        if self.long.is_empty() {
            std::str::from_utf8(&self.short[..self.len]).expect("a whole string was copied in")
        } else {
            &self.long
        }
    }
}

/// An arena key in the form that a host accepts. The text of a string or of a symbol's name is
/// copied out of the arena.
enum HostKey {
    String(Text),
    Symbol(Text),
    Plain(Key<'static>),
}

impl HostKey {
    /// Converts `key` for the host. Returns `None` if `key` is of a kind that no external table accepts.
    fn of<'gc>(mc: &Mutation<'gc>, key: Value<'gc>) -> Option<Self> {
        if let Some(number) = key.as_fixnum() {
            return Some(Self::Plain(Key::Integer(number)));
        }
        let strings = Strings::new(mc);
        if let Some(symbol) = Symbol::of(key) {
            // A host gets a symbol as its name, which stands for the interned symbol. A symbol that is not interned is one object, and
            // no plain data stands for that.
            if !symbol.is_interned(mc) {
                return None;
            }
            return Some(Self::Symbol(Text::copy(&strings, symbol.name(mc))));
        }
        if let Some(text) = strings.string(key) {
            return Some(Self::String(Text::copy(&strings, text)));
        }
        if let Some(character) = key.as_char() {
            return Some(Self::Plain(Key::Char(character)));
        }
        if key == Value::TRUE || key == Value::FALSE {
            return Some(Self::Plain(Key::Boolean(key == Value::TRUE)));
        }
        if key.is_flonum() {
            return key.as_flonum(mc).map(|number| Self::Plain(Key::Float(number)));
        }
        // An integer outside the fixnum range that still fits in an `i64`.
        let nums = Nums::new(mc);
        let number = int::to_i64(&nums, nums.integer(key)?)?;
        Some(Self::Plain(Key::Integer(number)))
    }

    fn key(&self) -> Key<'_> {
        match self {
            Self::String(text) => Key::String(text.as_str()),
            Self::Symbol(name) => Key::Symbol(name.as_str()),
            Self::Plain(key) => *key,
        }
    }
}

/// The result of reading a key of an external table at a position of the table's shape. See [`Outside::find_at`].
enum AtPosition<'gc> {
    /// The key has this value, which is now cached at this place.
    Found(Place<'gc>, Value<'gc>),
    /// The host has no entry for the key.
    Absent,
    /// The position does not answer the read. The table has no shape, the key is not at the position, or the host is asked by key. The key has to be found the general way.
    Unknown,
}

/// A table whose entries are owned by the host.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Outside<'gc>(Gc<'gc, objects::ExternTable>);

impl<'gc> Outside<'gc> {
    /// Returns the cache's current shape, or `None` once a write outside the initial shape causes the cache to grow.
    #[inline]
    fn shape(self, mc: &Mutation<'gc>) -> Option<Shape<'gc>> {
        match self.0.fields(mc) {
            Some(fields) => Record(fields).shape(mc),
            None => self.0.shape(mc).map(Shape),
        }
    }

    fn len(self, mc: &Mutation<'gc>) -> usize {
        self.0.host(mc).and_then(|host| host.try_borrow().ok()).map_or(0, |host| host.count())
    }

    /// Returns the cache of the values read from the host so far, or `None` if nothing has been cached yet.
    #[inline(always)]
    fn cached(self, mc: &Mutation<'gc>) -> Option<Memo<'gc>> {
        match self.0.fields(mc) {
            Some(fields) => Some(Memo::Fields(Record(fields))),
            None => self.0.memo(mc).map(|memo| Memo::Plain(Inside(memo))),
        }
    }

    /// Returns the cache of the values read from the host so far. Creates it if it does not exist yet: a record for a table with a shape, and an ordinary table otherwise.
    fn memo(self, mc: &Mutation<'gc>) -> Result<Memo<'gc>, Error> {
        if let Some(memo) = self.cached(mc) {
            return Ok(memo);
        }
        let tables = Tables::new(mc);
        match self.0.shape(mc) {
            Some(shape) => {
                // The record starts without any of its keys. A key is added when its value is read.
                let fields = tables.record(Shape(shape), std::iter::empty())?;
                self.0.set_fields(mc, Some(fields.0));
                Ok(Memo::Fields(fields))
            }
            None => {
                let memo = tables.inside(0)?;
                self.0.set_memo(mc, Some(memo.0));
                Ok(Memo::Plain(memo))
            }
        }
    }

    /// Returns the cached value of `key`, or `None` if the value of `key` has not been read from the host.
    fn known(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        match self.cached(mc) {
            Some(memo) => memo.get(mc, key),
            None => Ok(None),
        }
    }

    /// Reads `key` at `position` of the table's shape, without hashing `key`. The key at that position is compared with `key` by value. The value comes from the cache, or from the host by position.
    fn find_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<AtPosition<'gc>, Error> {
        let Some(shape) = self.0.shape(mc) else { return Ok(AtPosition::Unknown) };
        if !Shape(shape).has_at(mc, key, position)? {
            return Ok(AtPosition::Unknown);
        }
        // The cache is a record of the shape. It has a slot for the key at `position`, unless the program gave the table a key outside the shape and the record grew.
        let Memo::Fields(fields) = self.memo(mc)? else { return Ok(AtPosition::Unknown) };
        let Some(known) = fields.slot(mc, position) else { return Ok(AtPosition::Unknown) };
        // The record has not grown, so the position is a position of the record's shape.
        let place = Place { shape: fields.0.shape(mc).map(Shape), position };
        if known != Value::BROKEN {
            return Ok(AtPosition::Found(place, known));
        }
        let Some(host) = self.0.host(mc) else { return Ok(AtPosition::Unknown) };
        let Ok(host) = host.try_borrow() else { return Ok(AtPosition::Unknown) };
        let fetched = host.fetch_at(mc, position);
        drop(host);
        // A host that does not look values up by position is asked by key. The value is cached at the position either way.
        let value = match fetched {
            Some(fetched) => fetched?,
            None => self.fetch(mc, key)?,
        };
        let Some(value) = value else { return Ok(AtPosition::Absent) };
        fields.fill(mc, position, value);
        Ok(AtPosition::Found(place, value))
    }

    /// Reads the value of `key` from the host. Returns `None` if the host has no entry for `key`, or if `key` is of a kind that no external table has.
    fn fetch(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        let (Some(host_key), Some(host)) = (HostKey::of(mc, key), self.0.host(mc)) else { return Ok(None) };
        let Ok(host) = host.try_borrow() else { return Ok(None) };
        host.fetch(mc, host_key.key())
    }

    /// Returns the place of `key` in the cache and the value of `key`. The value is read from the host and cached if it was not cached yet.
    fn find(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        if let Some(memo) = self.cached(mc)
            && let Some(found) = memo.find(mc, key)?
        {
            return Ok(Some(found));
        }
        let Some(value) = self.fetch(mc, key)? else { return Ok(None) };
        Ok(Some((self.memo(mc)?.cache(mc, key, value)?, value)))
    }

    fn get(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        if let Some(known) = self.known(mc, key)? {
            return Ok(Some(known));
        }
        let Some(value) = self.fetch(mc, key)? else { return Ok(None) };
        // Only present keys are cached. A missing key is requested from the host again on every read. Otherwise a program could fill the arena by reading an unbounded number of missing keys.
        self.memo(mc)?.cache(mc, key, value)?;
        Ok(Some(value))
    }

    fn has(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, Error> {
        if self.known(mc, key)?.is_some() {
            return Ok(true);
        }
        let (Some(host_key), Some(host)) = (HostKey::of(mc, key), self.0.host(mc)) else { return Ok(false) };
        Ok(host.try_borrow().is_ok_and(|host| host.contains(host_key.key())))
    }

    fn set(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<(), TableError> {
        if !self.0.writable(mc) {
            return Err(TableError::Immutable);
        }
        let (Some(host_key), Some(host)) = (HostKey::of(mc, key), self.0.host(mc)) else { return Err(TableError::Refused) };
        host.try_borrow_mut().map_err(|_| TableError::Refused)?.store(mc, host_key.key(), value).map_err(|Refused| TableError::Refused)?;
        self.0.set_walk(mc, None);
        // Cache the value that the program stored. A later read then returns that same value, as it does for a table in the arena.
        self.memo(mc)?.cache(mc, key, value)?;
        Ok(())
    }

    fn delete(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, TableError> {
        if !self.0.writable(mc) {
            return Err(TableError::Immutable);
        }
        let (Some(host_key), Some(host)) = (HostKey::of(mc, key), self.0.host(mc)) else { return Ok(false) };
        let removed = host.try_borrow_mut().map_err(|_| TableError::Refused)?.remove(host_key.key());
        self.0.set_walk(mc, None);
        if let Some(memo) = self.cached(mc) {
            memo.delete(mc, key)?;
        }
        Ok(removed)
    }

    fn clear(self, mc: &Mutation<'gc>) -> Result<(), TableError> {
        if !self.0.writable(mc) {
            return Err(TableError::Immutable);
        }
        if let Some(host) = self.0.host(mc) {
            host.try_borrow_mut().map_err(|_| TableError::Refused)?.empty();
        }
        self.0.set_walk(mc, None);
        self.0.set_memo(mc, None);
        self.0.set_fields(mc, None);
        Ok(())
    }

    /// Returns the keys and values in the host's order, as alternating key and value slots. They
    /// are read from the host once and cached until the next write to the table.
    fn walk(self, mc: &Mutation<'gc>) -> Result<Slots<'gc>, Error> {
        if let Some(walk) = self.0.walk(mc) {
            return Ok(walk.items(mc));
        }
        let mut listed = Vec::new();
        let mut with_values = false;
        if let Some(host) = self.0.host(mc) {
            let Ok(host) = host.try_borrow() else {
                // The host is mutably borrowed by a write in progress, so it cannot be read. Return an empty walk without caching it. The next walk then reads from the host again.
                return Ok(objects::TableEntries::new(mc, 0, Value::BROKEN)?.items(mc));
            };
            with_values = host.list(mc, &mut listed)?;
        }
        let slots = if with_values {
            listed.len()
        } else {
            2 * listed.len()
        };
        let walk = objects::TableEntries::new(mc, slots, Value::BROKEN)?;
        let items = walk.items(mc);
        let mut place = 0;
        if with_values {
            let memo = self.memo(mc)?;
            for &[key, given] in listed.as_chunks::<2>().0 {
                // A value that is already cached takes precedence over the value the host just returned, so that a nested table keeps its identity. Any other value is cached as returned.
                let value = match self.known(mc, key)? {
                    Some(known) => known,
                    None => {
                        memo.cache(mc, key, given)?;
                        given
                    }
                };
                items.set(mc, place, key);
                items.set(mc, place + 1, value);
                place += 2;
            }
        } else {
            for key in listed {
                // Skip a key that the host lists but returns no value for. The two slots reserved for it stay unused at the end of the walk.
                if let Some(value) = self.get(mc, key)? {
                    items.set(mc, place, key);
                    items.set(mc, place + 1, value);
                    place += 2;
                }
            }
        }
        self.0.set_walk(mc, Some(walk));
        Ok(items)
    }
}

/// Newly allocated arrays for a table, with the slot views of both.
struct Fresh<'gc> {
    index: Gc<'gc, objects::TableIndex>,
    entries: Gc<'gc, objects::TableEntries>,
    parts: Parts<'gc>,
}

/// Allocates empty arrays with room for `need` entries, so that the index is at most half full.
fn arrays<'gc>(mc: &Mutation<'gc>, need: usize) -> Result<Fresh<'gc>, Error> {
    let slots = need.checked_mul(2).and_then(usize::checked_next_power_of_two).ok_or_else(|| mc.out_of_memory())?.max(MIN_SLOTS);
    let index = objects::TableIndex::new(mc, slots, 0)?;
    // The entries array has room for three quarters as many entries as the index has slots. So the index always has a slot that was never used, and every probe ends there.
    let entries = objects::TableEntries::new(mc, 2 * (slots / 4 * 3), Value::BROKEN)?;
    Ok(Fresh { index, entries, parts: Parts { index: index.items(mc), entries: entries.items(mc) } })
}

/// The slot views of a table's two arrays.
#[derive(Clone, Copy)]
struct Parts<'gc> {
    index: Slots<'gc, slot::u64>,
    entries: Slots<'gc>,
}

impl<'gc> Parts<'gc> {
    /// Returns the number of entries that the arrays have room for.
    fn room(self) -> usize {
        self.entries.len() / 2
    }

    /// Returns the number of the live entry whose key is `key`, or `None` if there is none. `hash` is the hash of `key`.
    #[inline]
    fn find(self, mc: &Mutation<'gc>, key: Value<'gc>, hash: u64) -> Result<Option<usize>, Error> {
        self.find_below(mc, key, hash, self.room())
    }

    /// Works like [`Parts::find`], and looks only at the entries with a number below `limit`.
    #[inline]
    fn find_below(self, mc: &Mutation<'gc>, key: Value<'gc>, hash: u64, limit: usize) -> Result<Option<usize>, Error> {
        let mask = self.index.len().wrapping_sub(1);
        let tag = hash >> 32;
        let mut at = hash as usize & mask;
        // A corrupted index may have no unused slot. So the probe stops after one pass over the index.
        for _ in 0..self.index.len() {
            let word = self.index.get(at);
            if word == 0 {
                return Ok(None);
            }
            let entry = ((word & ENTRY) as usize).wrapping_sub(1);
            if word >> 32 == tag && entry < limit {
                let held = self.entries.get(2 * entry);
                if held != Value::BROKEN && same(mc, held, key)? {
                    return Ok(Some(entry));
                }
            }
            at = (at + 1) & mask;
        }
        Ok(None)
    }

    /// Records in the index that entry number `entry` has a key that hashes to `hash`.
    fn link(self, mc: &Mutation<'gc>, hash: u64, entry: usize) {
        link(mc, self.index, hash, entry);
    }
}

/// Reseeds an image-loaded table with the arena's `seed` and rebuilds its index if unshaped.
pub(crate) fn reseed_table<'gc>(mc: &Mutation<'gc>, table: Gc<'gc, objects::Table>, seed: u64) -> Result<(), Error> {
    table.set_seed(mc, seed);
    let still = table.epoch(mc) == STILL;
    // Shaped tables share their shape's index.
    if table.shape(mc).is_none() {
        Inside(table).reindex(mc)?;
    }
    // Preserve `STILL` so tables without identity-hashed keys do not start reindexing on GC.
    if still {
        table.set_epoch(mc, STILL);
    }
    Ok(())
}

/// Reseeds an image-loaded shape and rebuilds its shared index (deduplicated via `rebuilt`) and
/// child hash index. Shapes whose arrays are `borrowed` from an earlier image are handled by [`reshare_shape`].
pub(crate) fn reseed_shape<'gc>(mc: &Mutation<'gc>, shape: Gc<'gc, objects::TableShape>, seed: u64, borrowed: bool, rebuilt: &mut HashMap<u64, Gc<'gc, objects::TableIndex>>) -> Result<(), Error> {
    shape.set_seed(mc, seed);
    if let (Some(index), Some(pairs), false) = (shape.index(mc), shape.pairs(mc), borrowed) {
        let old = Value::object(mc, index).to_bits();
        let fresh = match rebuilt.get(&old) {
            Some(&fresh) => fresh,
            None => {
                let fresh = objects::TableIndex::new(mc, index.items(mc).len(), 0)?;
                let entries = pairs.items(mc);
                // The array holds the keys of every shape that shares it. A slot that no shape has used holds `Value::BROKEN`.
                for position in 0..entries.len() / 2 {
                    let key = entries.get(2 * position);
                    if key != Value::BROKEN {
                        link(mc, fresh.items(mc), hash(mc, seed, key)?.hash, position);
                    }
                }
                rebuilt.insert(old, fresh);
                fresh
            }
        };
        shape.set_index(mc, Some(fresh));
    }
    if let (Some(links), Some(children)) = (shape.links(mc), shape.children(mc)) {
        let fresh = objects::TableIndex::new(mc, links.items(mc).len(), 0)?;
        let slots = children.items(mc);
        for slot in 0..shape.listed(mc) as usize {
            if let Some(child) = slots.get(slot) {
                link(mc, fresh.items(mc), hash(mc, seed, child.key(mc))?.hash, slot);
            }
        }
        shape.set_links(mc, Some(fresh));
    }
    Ok(())
}

/// Reattaches an image-loaded shape whose arrays came from an earlier image by re-adding its key
/// to its parent's arrays (or copying on conflict). Must be called in ascending key-count order.
pub(crate) fn reshare_shape<'gc>(mc: &Mutation<'gc>, shape: Gc<'gc, objects::TableShape>) -> Result<(), Error> {
    let Some(parent) = shape.parent(mc).map(Shape) else { return Ok(()) };
    let key = shape.key(mc);
    let (index, pairs) = parent.arrays_with(mc, key, hash(mc, parent.0.seed(mc), key)?.hash)?;
    shape.set_index(mc, index);
    shape.set_pairs(mc, pairs);
    Ok(())
}

/// Returns whether a loaded shape is a frozen twin (see [`Shape::is_frozen`]).
pub(crate) fn shape_is_twin<'gc>(mc: &Mutation<'gc>, shape: Gc<'gc, objects::TableShape>) -> bool {
    shape.thawed(mc).is_some()
}

/// Syncs a loaded frozen twin's arrays and seed from its thawed shape, and back-links it if absent.
pub(crate) fn retwin_shape<'gc>(mc: &Mutation<'gc>, shape: Gc<'gc, objects::TableShape>) {
    let Some(thawed) = shape.thawed(mc) else { return };
    shape.set_index(mc, thawed.index(mc));
    shape.set_pairs(mc, thawed.pairs(mc));
    shape.set_seed(mc, thawed.seed(mc));
    if thawed.frozen(mc).is_none() {
        thawed.set_frozen(mc, Some(shape));
    }
}

/// Returns the key count of a loaded shape (used to order [`reshare_shape`] calls).
pub(crate) fn shape_keys<'gc>(mc: &Mutation<'gc>, shape: Gc<'gc, objects::TableShape>) -> u64 {
    shape.count(mc)
}

/// Returns a shape's key array as a [`Value`], if allocated.
pub(crate) fn shape_array<'gc>(mc: &Mutation<'gc>, shape: Gc<'gc, objects::TableShape>) -> Option<Value<'gc>> {
    shape.pairs(mc).map(|pairs| Value::object(mc, pairs))
}

/// Registers an image-loaded shape with its parent if not already listed (e.g. when the parent
/// came from an earlier image). Call after reseeding.
pub(crate) fn rejoin_shape<'gc>(mc: &Mutation<'gc>, shape: Gc<'gc, objects::TableShape>) -> Result<(), Error> {
    let shape = Shape(shape);
    // Never register frozen twins as children, or transitioning to that key would freeze the table.
    if shape.is_frozen(mc) {
        return Ok(());
    }
    let Some(parent) = shape.parent(mc) else { return Ok(()) };
    let key = shape.0.key(mc);
    let hashed = hash(mc, parent.0.seed(mc), key)?;
    // If the arena made a shape with this key from the parent in the meantime, that shape stays the parent's child.
    if parent.found(mc, key, hashed.hash)?.is_none() {
        parent.adopt(mc, shape, hashed.hash)?;
    }
    Ok(())
}

/// Records in `index` that entry number `entry` has a key that hashes to `hash`.
fn link<'gc>(mc: &Mutation<'gc>, index: Slots<'gc, slot::u64>, hash: u64, entry: usize) {
    let mask = index.len().wrapping_sub(1);
    let mut at = hash as usize & mask;
    for _ in 0..index.len() {
        if index.get(at) == 0 {
            index.set(mc, at, hash >> 32 << 32 | (entry as u64 + 1));
            return;
        }
        at = (at + 1) & mask;
    }
}

/// A key's hash. `by_place` is whether the hash was computed from the key's object word, which changes when a collection moves the object.
struct Hashed {
    hash: u64,
    by_place: bool,
}

/// Hashes `key`. Two keys that are the same key under [`same`] have the same hash.
#[inline]
fn hash<'gc>(mc: &Mutation<'gc>, seed: u64, key: Value<'gc>) -> Result<Hashed, Error> {
    if key.is_fixnum() {
        return Ok(Hashed { hash: mix(key.to_bits() ^ seed), by_place: false });
    }
    // A symbol stores the hash of its name, which is already seeded with the arena's seed.
    if let Some(symbol) = Symbol::of(key) {
        return Ok(Hashed { hash: mix(symbol.hash(mc) ^ SYMBOL), by_place: false });
    }
    // A string keeps its hash, which is seeded with the arena's seed. That is the seed of every table of the arena.
    let strings = Strings::new(mc);
    if let Some(text) = strings.string(key) {
        return Ok(Hashed { hash: mix(u64::from(strings.hash(text)?) ^ STRING), by_place: false });
    }
    Ok(hash_other(mc, seed, key))
}

/// Hashes a key that is not a fixnum, symbol or string. A number is hashed by its value. An
/// external reference is hashed as its kind specifies. Any other key is hashed by its value word,
/// which for an object holds the object's index in the arena.
#[inline(never)]
fn hash_other<'gc>(mc: &Mutation<'gc>, seed: u64, key: Value<'gc>) -> Hashed {
    let nums = Nums::new(mc);
    if let Some(number) = nums.number(key) {
        let mut state = Mixer(seed);
        complex::hash(&nums, number, &mut state);
        return Hashed { hash: state.finish(), by_place: false };
    }
    if let Some(hash) = ExternalRef::of(key).and_then(|external| external.hash(mc)) {
        return Hashed { hash: mix(hash ^ seed ^ EXTERNAL), by_place: false };
    }
    Hashed { hash: mix(key.to_bits() ^ seed), by_place: key.object_parts().is_some() }
}

/// Normalizes `key` for storage (interns string keys so stored strings compare equal by value word).
fn stored<'gc>(mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Value<'gc>, Error> {
    let strings = Strings::new(mc);
    match strings.string(key) {
        Some(text) => Ok(strings.intern(text)?.value()),
        None => Ok(key),
    }
}

/// Returns whether shape key `held` can represent `key` (see [`Shape::child`]).
fn stands_for<'gc>(mc: &Mutation<'gc>, held: Value<'gc>, key: Value<'gc>) -> Result<bool, Error> {
    if held == key {
        return Ok(true);
    }
    if ExternalRef::of(key).is_some() {
        return Ok(false);
    }
    same(mc, held, key)
}

/// Returns whether `held` and `key` are the same key. See the [module docs](self).
#[inline]
fn same<'gc>(mc: &Mutation<'gc>, held: Value<'gc>, key: Value<'gc>) -> Result<bool, Error> {
    if held == key {
        return Ok(true);
    }
    // Two fixnums with different words are different numbers. A fixnum is also never the same key as a number of any other kind.
    if held.is_fixnum() || key.is_fixnum() {
        return Ok(false);
    }
    same_contents(mc, held, key)
}

/// Compares two values that have different words. Returns whether they are strings with the
/// same characters, numbers with the same value and exactness, or external references that
/// their kind reports as equal.
#[inline(never)]
fn same_contents<'gc>(mc: &Mutation<'gc>, held: Value<'gc>, key: Value<'gc>) -> Result<bool, Error> {
    let strings = Strings::new(mc);
    if let (Some(first), Some(second)) = (strings.string(held), strings.string(key)) {
        return string::equal(&strings, first, second);
    }
    let nums = Nums::new(mc);
    if let (Some(first), Some(second)) = (nums.number(held), nums.number(key)) {
        return Ok(complex::eqv(&nums, first, second));
    }
    match (ExternalRef::of(held), ExternalRef::of(key)) {
        (Some(first), Some(second)) => Ok(first.same(mc, second)),
        _ => Ok(false),
    }
}

/// Mixes `word` so that every bit of it affects both halves of the result.
#[inline]
fn mix(word: u64) -> u64 {
    let product = u128::from(word) * 0x9E37_79B9_7F4A_7C15;
    (product >> 64) as u64 ^ product as u64
}

/// A [`Hasher`] over the words that make up a number.
struct Mixer(u64);

impl Hasher for Mixer {
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn write_u64(&mut self, word: u64) {
        self.0 = mix(self.0 ^ word);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}
