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
//! # Meta tables
//!
//! A table can have a meta table ([`Table::set_meta`]). A frozen table keeps the one it has, and a copy gets it too.
//!
//! - A compact record keeps it in a meta twin of its shape, so records stay small. The twin shares the shape's arrays, and every
//!   record of the shape with that meta table shares the twin.
//! - A shape shares a few twins. A record with a meta table that has no twin moves to a table of its shape with a word for it.
//! - Any other table has a word for it.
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
//! use ragwort_common_types::Error;
//! use ragwort_common_types::gc::{Arena, Mutation, Value};
//! use ragwort_common_types::table::{ExternalTable, Key, Tables};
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
//!   Plain values are cached up to [`ExternalTable::cache_limit`]; a nested table or vector stays.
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
use crate::cache::{self, CACHE_LIMIT, UNLIMITED};
use crate::external::ExternalRef;
use crate::gc::{Gc, Mutation, OutOfMemory, Slots, Value, slot};
use crate::num::{Complexes, Ints, Nums};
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
/// The number of meta twins a plain shape lists, and so shares.
const META_TWINS: usize = 4;
/// Minimum value-array capacity for a shaped table.
const SHAPED_ROOM: usize = 4;
/// Sentinel `epoch` for tables with no identity-hashed keys (never needs reindexing after GC).
const STILL: u64 = u64::MAX;
/// Sentinel `epoch` for a table whose index a failed rebuild left part built (always stale, so the next access reindexes).
const UNLINKED: u64 = u64::MAX - 1;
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

/// Failure reason when building a [`Shape`]; each variant carries the offending key's index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShapeError {
    /// Key duplicates an earlier key in the shape.
    Duplicate(usize),
    /// Key is compared by identity (its hash changes on GC evacuation).
    Identity(usize),
    /// Exceeds [`SHAPE_KEYS`].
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

    /// Returns the key at `position`, or `None` if out of bounds.
    pub fn key(self, mc: &Mutation<'gc>, position: usize) -> Option<Value<'gc>> {
        let pairs = self.0.pairs(mc)?.items(mc);
        if position < self.len(mc) {
            Some(pairs.get(2 * position))
        } else {
            None
        }
    }

    /// Returns `key`'s slot index in this shape, or `None` if absent.
    pub fn position(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<usize>, Error> {
        self.position_hashed(mc, key, hash(mc, self.0.seed(mc), key)?.hash)
    }

    /// Like [`Shape::position`] using a precomputed `hash_of_key`.
    fn position_hashed(self, mc: &Mutation<'gc>, key: Value<'gc>, hash_of_key: u64) -> Result<Option<usize>, Error> {
        let Some(parts) = self.parts(mc) else { return Ok(None) };
        // Shared arrays may contain child-shape keys past `len`.
        parts.find_below(mc, key, hash_of_key, self.len(mc))
    }

    /// Checks by value equality whether `key` is at `position` without hashing.
    fn has_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<bool, Error> {
        match self.key(mc, position) {
            Some(held) => same(mc, held, key),
            None => Ok(false),
        }
    }

    /// Returns the parent shape (one fewer key), or `None` for the root shape.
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

    /// Returns the shape without a frozen twin or a meta twin: the one that has children.
    fn plain(self, mc: &Mutation<'gc>) -> Self {
        let thawed = self.thawed(mc);
        thawed.0.plain(mc).map_or(thawed, Self)
    }

    /// Returns whether a weak reference that a collection counts in [`crate::gc::Arena::hint_changes`] holds `self` or a
    /// shape that keeps `self` alive: a frozen twin through its shape, a meta twin through its plain shape's list, and a plain
    /// shape through its parent's list of children, up to the arena's root shape. A shape of an image whose tree is not the
    /// arena's, or that its parent does not list, is not held.
    fn is_held(self, mc: &Mutation<'gc>) -> Result<bool, Error> {
        let mut shape = self;
        if let Some(thawed) = shape.0.thawed(mc) {
            if thawed.frozen(mc) != Some(shape.0) {
                return Ok(false);
            }
            shape = Self(thawed);
        }
        if let Some(plain) = shape.0.plain(mc) {
            let Some(metas) = plain.metas(mc) else { return Ok(false) };
            let slots = metas.items(mc);
            let mut listed = false;
            for slot in 0..slots.len() {
                if slots.get(slot) == Some(shape.0) {
                    listed = true;
                }
            }
            if !listed {
                return Ok(false);
            }
            shape = Self(plain);
        }
        let root = Symbols::of_arena(mc)?.shapes(mc);
        loop {
            mc.spend_work(1)?;
            let Some(parent) = shape.0.parent(mc) else { return Ok(root == Some(shape.0)) };
            let key = shape.0.key(mc);
            let hashed = hash(mc, parent.seed(mc), key)?;
            if Self(parent).found(mc, key, hashed.hash)? != Some(shape) {
                return Ok(false);
            }
            shape = Self(parent);
        }
    }

    /// Returns the meta table of records of this shape, or `#f`.
    fn meta(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.thawed(mc).0.meta(mc)
    }

    /// Returns the meta twin of the plain shape of `self` for `meta`, or the plain shape if `meta` is `#f`. The plain shape lists
    /// its twins weakly in [`META_TWINS`] slots. Returns `None` if they all hold twins for other meta tables, so a meta table made
    /// for each record never makes a shape for each record.
    fn with_meta(self, mc: &Mutation<'gc>, meta: Value<'gc>) -> Result<Option<Self>, OutOfMemory> {
        let plain = self.plain(mc);
        if meta == Value::FALSE {
            return Ok(Some(plain));
        }
        let shape = plain.0;
        let metas = match shape.metas(mc) {
            Some(metas) => metas,
            None => {
                let metas = objects::ShapeChildren::new(mc, META_TWINS, None)?;
                shape.set_metas(mc, Some(metas));
                metas
            }
        };
        let slots = metas.items(mc);
        let mut free = None;
        for slot in 0..slots.len() {
            match slots.get(slot) {
                Some(twin) if twin.meta(mc) == meta => return Ok(Some(Self(twin))),
                Some(_) => {}
                None => {
                    if free.is_none() {
                        free = Some(slot);
                    }
                }
            }
        }
        let Some(slot) = free else { return Ok(None) };
        let twin = objects::TableShape::new(mc, shape.index(mc), shape.pairs(mc), shape.seed(mc), shape.count(mc), shape.parent(mc), shape.key(mc), None, None, 0, None, None, meta, Some(shape), None)?;
        slots.set(mc, slot, Some(twin));
        Ok(Some(Self(twin)))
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
        let twin = objects::TableShape::new(mc, shape.index(mc), shape.pairs(mc), shape.seed(mc), shape.count(mc), shape.parent(mc), shape.key(mc), None, None, 0, None, Some(shape), Value::FALSE, None, None)?;
        shape.set_frozen(mc, Some(twin));
        Ok(Self(twin))
    }

    /// Returns the unique arena shape extending `self` with `key`, or [`ShapeError`] if ineligible.
    ///
    /// Equal strings/numbers share the first-inserted key object; external references match only by
    /// identity so hosts can distinguish equal external refs.
    pub fn child(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Self, ShapeError> {
        // Twins have no children; extend the plain shape.
        let plain = self.plain(mc);
        if plain != self {
            return plain.child(mc, key);
        }
        let key = stored(mc, key)?;
        let hashed = hash(mc, self.0.seed(mc), key)?;
        if self.position_hashed(mc, key, hashed.hash)?.is_some() {
            return Err(ShapeError::Duplicate(self.len(mc)));
        }
        self.child_absent(mc, key, &hashed)
    }

    /// Like [`Shape::child`] when `key` is already known to be absent, using precomputed `hashed`.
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

    /// Looks up an existing live child shape for `key` (precomputed `hash_of_key`).
    fn found(self, mc: &Mutation<'gc>, key: Value<'gc>, hash_of_key: u64) -> Result<Option<Self>, Error> {
        let Some(children) = self.0.children(mc).map(|children| children.items(mc)) else { return Ok(None) };
        let listed = self.0.listed(mc) as usize;
        let Some(links) = self.0.links(mc).map(|links| links.items(mc)) else {
            // Linear scan for small child lists.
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
        Ok(Self(objects::TableShape::new(mc, index, pairs, self.0.seed(mc), count as u64 + 1, Some(self.0), key, None, None, 0, None, None, Value::FALSE, None, None)?))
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

    /// Borrows the host object backing an external table if it has type `T`.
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

    /// Returns where the inline table read of compiled Wasm code finds `key`, which a lookup found at `position`: the word
    /// index of the shape of the object that holds the values (0 for one without a shape) and the position. Returns
    /// `None` if that read would not find `key` there.
    ///
    /// The read takes the values from this table, or from the cache of a host table, and checks only that object's shape
    /// word. So a shape is returned only if the object's own shape has `key` at `position`. Without a shape, the read
    /// compares the key word of the entry at `position` itself.
    ///
    /// A shape is returned only if it is held as [`crate::gc::Arena::hint_changes`] needs, which costs work for each of its
    /// keys the first time.
    pub fn inline_place(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<Option<(u32, u32)>, Error> {
        let Ok(position_word) = u32::try_from(position) else { return Ok(None) };
        let found = match self.0 {
            Kept::Inside(table) => table.inline_shape(mc, key, position),
            Kept::Record(record) => record.inline_shape(mc, key, position),
            Kept::Outside(table) => match table.cached(mc) {
                Some(Memo::Plain(cache)) => cache.inline_shape(mc, key, position),
                Some(Memo::Fields(cache)) => cache.inline_shape(mc, key, position),
                None => None,
            },
        };
        let Some((shape, word)) = found else { return Ok(None) };
        if let Some(shape) = shape
            && !shape.is_held(mc)?
        {
            return Ok(None);
        }
        Ok(Some((word, position_word)))
    }

    /// Returns the word index of the shape that the inline read of compiled code may remember `key` as absent from, or
    /// `None` (see [`Table::inline_place`]). Only a table of the arena with a shape that lacks `key` qualifies: the shape fixes
    /// the keys, and a host may answer for a key later. The key must be one that no collection frees and replaces unnoticed: not
    /// an object, or an interned symbol. The shape must be held as [`crate::gc::Arena::hint_changes`] needs.
    pub fn inline_absent(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<u32>, Error> {
        let shape = match self.0 {
            Kept::Inside(table) => table.0.shape(mc),
            Kept::Record(record) => record.0.shape(mc),
            Kept::Outside(_) => None,
        };
        let Some(shape) = shape.map(Shape) else { return Ok(None) };
        if key.to_bits() & crate::layout::TAG_MASK == crate::layout::OBJECT_TAG {
            let Some(symbol) = Symbol::of(key) else { return Ok(None) };
            if !symbol.is_interned(mc) {
                return Ok(None);
            }
        }
        if shape.position(mc, key)?.is_some() || !shape.is_held(mc)? {
            return Ok(None);
        }
        Ok(Some(word_index(Value::object(mc, shape.0))))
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

    /// Returns the table's meta table, or `#f` if it has none.
    pub fn meta(self, mc: &Mutation<'gc>) -> Value<'gc> {
        match self.0 {
            Kept::Inside(table) => table.0.meta(mc),
            Kept::Record(table) => table.meta(mc),
            Kept::Outside(table) => table.0.meta(mc),
        }
    }

    /// Sets the table's meta table, or clears it with `None`. A frozen table keeps the one it has.
    pub fn set_meta(self, mc: &Mutation<'gc>, meta: Option<Self>) -> Result<(), TableError> {
        let meta = match meta {
            Some(meta) => meta.value(mc),
            None => Value::FALSE,
        };
        if self.is_frozen(mc) {
            return Err(TableError::Immutable);
        }
        Ok(self.put_meta(mc, meta)?)
    }

    fn put_meta(self, mc: &Mutation<'gc>, meta: Value<'gc>) -> Result<(), Error> {
        match self.0 {
            Kept::Inside(table) => table.0.set_meta(mc, meta),
            Kept::Record(table) => table.set_meta(mc, meta)?,
            Kept::Outside(table) => table.0.set_meta(mc, meta),
        }
        Ok(())
    }

    /// Returns [`TableError::Immutable`] if this arena table is frozen (external tables check on write).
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

    /// Returns a shallow mutable arena copy of this table preserving entry order, shape and meta table.
    ///
    /// Shaped arena copies use a compact record (like [`Tables::shaped`]); shaped external copies
    /// insert keys via [`Table::set_field`] in host order.
    pub fn copy(self, mc: &Mutation<'gc>) -> Result<Self, Error> {
        let copy = self.copied(mc)?;
        copy.put_meta(mc, self.meta(mc))?;
        Ok(copy)
    }

    fn copied(self, mc: &Mutation<'gc>) -> Result<Self, Error> {
        let tables = Tables::new(mc);
        // Copies are mutable; `shape()` unwraps any frozen twin.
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

    /// Returns an iterator over entries in insertion order (or host order for external tables,
    /// fetching any uncached values).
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

    /// Returns raw slot `index` of the alternating `(key, value)` entry array (`Value::BROKEN` for
    /// tombstones), or `None` if out of bounds (or on external-table OOM). Intended for generic
    /// positional traversals such as printers; prefer [`Table::entries`] for normal iteration.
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

    /// Returns `true` if a GC evacuation invalidated this table's index (next access will O(n) reindex).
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

    /// Returns the shape and the shape word that the inline read of compiled code compares for `key` at `position` (see
    /// [`Table::inline_place`]): the word index of the table's shape if the shape has `key` there, or 0 without a shape if
    /// the entry at `position` has `key`.
    fn inline_shape(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<(Option<Shape<'gc>>, u32)> {
        let values = self.0.pairs(mc)?.items(mc).len();
        match self.0.shape(mc) {
            Some(shape) => {
                if position < values && Shape(shape).key(mc, position) == Some(key) {
                    Some((Some(Shape(shape)), word_index(Value::object(mc, shape))))
                } else {
                    None
                }
            }
            None => {
                if self.get_at_own(mc, key, position).is_some() {
                    Some((None, 0))
                } else {
                    None
                }
            }
        }
    }

    /// Returns the value at `position` in shape mode, or `None` if absent or out of bounds.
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

    /// Looks up `key` in shape mode using `shape`.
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

    /// Fast-path lookup at `position` by raw key-word equality. Unused/deleted slots hold
    /// `Value::BROKEN` (never a valid key), so checking against array length suffices.
    #[inline]
    fn get_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<Value<'gc>> {
        match self.0.shape(mc) {
            Some(shape) => self.get_at_shaped(mc, Shape(shape), key, position),
            None => self.get_at_own(mc, key, position),
        }
    }

    /// Map-mode fast path for [`Inside::get_at`].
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

    /// Shape-mode fast path for [`Inside::get_at`].
    #[inline(never)]
    fn get_at_shaped(self, mc: &Mutation<'gc>, shape: Shape<'gc>, key: Value<'gc>, position: usize) -> Option<Value<'gc>> {
        if shape.key(mc, position) == Some(key) {
            self.value_at(mc, position)
        } else {
            None
        }
    }

    /// Like [`Inside::get_at`], skipping key comparison when the table's shape equals `shape`.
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
        // Check frozen flag only after confirming a key match to keep misses cheap.
        if self.0.live(mc) & FROZEN != 0 {
            return false;
        }
        entries.set(mc, place + 1, value);
        true
    }

    /// Like [`Inside::set_at`] using a cached `shape` hint; skips key comparison on match and
    /// extends directly if `shape` is the table's child shape for `key`.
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
        // A meta twin is a shape of records only, so a table never moves to one.
        if let Some(hinted) = Shape::of(shape)
            && hinted.0.plain(mc).is_none()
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

    /// Overwrites the value at `position` in shape mode if present. Returns `false` if absent.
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

    /// Like [`Inside::find`], probing `position` first (see [`Table::find_from`]).
    fn find_from(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        if let Some(shape) = self.0.shape(mc).map(Shape) {
            if shape.has_at(mc, key, position)? {
                return Ok(self.value_at(mc, position).map(|value| (Place { shape: Some(shape), position }, value)));
            }
            return self.find_shaped(mc, shape, key);
        }
        // Probe `position` in map mode (`Value::BROKEN` marks a tombstone).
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

    /// Sets `key` to `value` and returns its [`Place`] (see [`Table::set`]).
    #[inline]
    fn set(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, Error> {
        self.put(mc, key, value, false)
    }

    /// Like [`Inside::set`], treating any shape-eligible key as a field (see [`Table::set_field`]).
    fn set_field(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, Error> {
        self.put(mc, key, value, true)
    }

    /// Shared implementation of [`Inside::set`] and [`Inside::set_field`] (`field` forces shape-field treatment for non-symbols).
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

    /// Ensures the shape-mode value array has at least `count` slots, growing if needed.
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

    /// Clears all entries and resets to an empty unshaped table.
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

    #[cfg_attr(target_arch = "wasm32", inline(always))]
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

    // The wasm build inlines the helpers of each table read and write: a wasm call costs more than their work.
    #[cfg_attr(target_arch = "wasm32", inline(always))]
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    fn is_stale(self, mc: &Mutation<'gc>) -> bool {
        let epoch = self.0.epoch(mc);
        epoch != STILL && epoch != mc.moves()
    }

    #[cfg_attr(target_arch = "wasm32", inline(always))]
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    fn parts(self, mc: &Mutation<'gc>) -> Option<Parts<'gc>> {
        Some(Parts { index: self.0.index(mc)?.items(mc), entries: self.0.pairs(mc)?.items(mc) })
    }

    /// Returns the `(index, entries)` arrays, reindexing first if stale after GC evacuation.
    #[cfg_attr(target_arch = "wasm32", inline(always))]
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    fn settled(self, mc: &Mutation<'gc>) -> Result<Option<Parts<'gc>>, Error> {
        if self.is_stale(mc) {
            self.reindex(mc)
        } else {
            Ok(self.parts(mc))
        }
    }

    /// Rebuilds the hash index in a fresh array of the same size.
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

    /// Rebuilds both arrays of a map-mode table for `need` entries (<= 50% load), compacting tombstones. Unchanged on error.
    ///
    /// A table that the compaction leaves more than half full gets the next size up. So a table that deletes as many keys as it
    /// adds, as a cache does, rebuilds only after as many inserts as it holds. A rebuild that keeps the size reuses the arrays.
    #[inline(never)]
    fn rebuild(self, mc: &Mutation<'gc>, need: usize) -> Result<Parts<'gc>, Error> {
        mc.spend_work(self.0.used(mc))?;
        let mut slots = index_slots(mc, need)?;
        if self.len(mc) > slots / 4 * 3 / 2 {
            slots = slots.checked_mul(2).ok_or_else(|| mc.out_of_memory())?;
        }
        if let Some(parts) = self.parts(mc)
            && parts.index.len() == slots
        {
            return self.compact(mc, parts);
        }
        let fresh = sized(mc, slots)?;
        let seed = self.0.seed(mc);
        let mut kept = 0;
        if let Some(old) = self.parts(mc) {
            for entry in 0..self.0.used(mc) as usize {
                let key = old.entries.get(2 * entry);
                let value = old.entries.get(2 * entry + 1);
                if key == Value::BROKEN || value == Value::BROKEN {
                    continue;
                }
                fresh.parts.entries.set(mc, 2 * kept, key);
                fresh.parts.entries.set(mc, 2 * kept + 1, value);
                fresh.parts.link(mc, hash(mc, seed, key)?.hash, kept);
                kept += 1;
            }
        }
        self.0.set_index(mc, Some(fresh.index));
        self.0.set_pairs(mc, Some(fresh.entries));
        self.0.set_used(mc, kept as u64);
        if self.0.epoch(mc) != STILL {
            self.0.set_epoch(mc, mc.moves());
        }
        Ok(fresh.parts)
    }

    /// Moves the entries of `parts` to its front and relinks them, without allocation. See [`Inside::rebuild`].
    fn compact(self, mc: &Mutation<'gc>, parts: Parts<'gc>) -> Result<Parts<'gc>, Error> {
        let used = self.0.used(mc) as usize;
        let mut kept = 0;
        for entry in 0..used {
            let key = parts.entries.get(2 * entry);
            let value = parts.entries.get(2 * entry + 1);
            if key == Value::BROKEN || value == Value::BROKEN {
                continue;
            }
            if kept < entry {
                parts.entries.set(mc, 2 * kept, key);
                parts.entries.set(mc, 2 * kept + 1, value);
            }
            kept += 1;
        }
        if let Some(rest) = parts.entries.slice(2 * kept..2 * used) {
            rest.fill(mc, Value::BROKEN);
        }
        parts.index.fill(mc, 0);
        self.0.set_used(mc, kept as u64);
        let seed = self.0.seed(mc);
        for entry in 0..kept {
            match hash(mc, seed, parts.entries.get(2 * entry)) {
                Ok(hashed) => parts.link(mc, hashed.hash, entry),
                Err(error) => {
                    // The index is part built. A stale table rebuilds its index on the next access, so it still finds every key.
                    self.0.set_epoch(mc, UNLINKED);
                    return Err(error);
                }
            }
        }
        if self.0.epoch(mc) != STILL {
            self.0.set_epoch(mc, mc.moves());
        }
        Ok(parts)
    }

    /// Removes the entry numbered `entry`, as [`Inside::delete`] does. `entry` must hold a key.
    #[cfg_attr(target_arch = "wasm32", inline(always))]
    fn remove_at(self, mc: &Mutation<'gc>, entry: usize) {
        if self.0.shape(mc).is_some() {
            if let Some(values) = self.0.pairs(mc) {
                values.items(mc).set(mc, entry, Value::BROKEN);
            }
        } else if let Some(entries) = self.0.pairs(mc) {
            let entries = entries.items(mc);
            entries.set(mc, 2 * entry, Value::BROKEN);
            entries.set(mc, 2 * entry + 1, Value::BROKEN);
        }
        self.0.set_live(mc, self.0.live(mc) - 1);
    }
}

/// Iterator over live `(key, value)` entries returned by [`Table::entries`].
/// Concurrent mutations during iteration may or may not be observed.
#[derive(Clone, Copy)]
pub struct Entries<'gc> {
    /// Alternating `(key, value)` array (or shape key array when `values` is `Some`).
    entries: Option<Slots<'gc>>,
    /// Separate value array for shaped tables; `None` in map mode.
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

/// Compact shaped table storing values inline; delegates to an [`Inside`] table once grown past its shape.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Record<'gc>(Gc<'gc, objects::TableRecord>);

impl<'gc> Record<'gc> {
    /// Backing [`Inside`] table if this record has grown past its shape.
    #[inline]
    fn own(self, mc: &Mutation<'gc>) -> Option<Inside<'gc>> {
        self.0.own(mc).map(Inside)
    }

    /// Returns the record's shape and its word index if the shape has `key` at `position`, for the inline read of compiled
    /// code (see [`Table::inline_place`]). A record that grew past its shape has none, and the read takes its slow path.
    fn inline_shape(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<(Option<Shape<'gc>>, u32)> {
        let shape = self.0.shape(mc)?;
        if position < self.0.items(mc).len() && Shape(shape).key(mc, position) == Some(key) {
            Some((Some(Shape(shape)), word_index(Value::object(mc, shape))))
        } else {
            None
        }
    }

    /// Returns the value at `position` on an un-grown record, or `None` if absent or out of bounds.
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

    /// Current shape (or the backing table's shape if grown).
    #[inline]
    fn shape(self, mc: &Mutation<'gc>) -> Option<Shape<'gc>> {
        match self.own(mc) {
            Some(own) => own.0.shape(mc).map(Shape),
            None => self.0.shape(mc).map(Shape),
        }
    }

    /// Slot index of `key` in this un-grown record's shape, or `None` if absent or grown.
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

    /// See [`Table::is_shaped`].
    #[inline(always)]
    fn is_shaped(self, mc: &Mutation<'gc>, shape: Value<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(own) if Value::object(mc, own) == shape => true,
            Some(own) => Shape(own).stands_for(mc, shape),
            None => self.is_shaped_grown(mc, shape),
        }
    }

    /// Slow path for [`Record::is_shaped`] when grown.
    #[inline(never)]
    fn is_shaped_grown(self, mc: &Mutation<'gc>, shape: Value<'gc>) -> bool {
        self.own(mc).is_some_and(|own| own.is_shaped(mc, shape))
    }

    fn is_frozen(self, mc: &Mutation<'gc>) -> bool {
        // Check `shape` first since most records never grow.
        if let Some(shape) = self.0.shape(mc) {
            return Shape(shape).is_frozen(mc);
        }
        self.own(mc).is_some_and(|own| own.is_frozen(mc))
    }

    /// Returns the meta table: the one of the shape, or of the table the record grew into.
    fn meta(self, mc: &Mutation<'gc>) -> Value<'gc> {
        match (self.0.shape(mc), self.own(mc)) {
            (Some(shape), _) => Shape(shape).meta(mc),
            (None, Some(own)) => own.0.meta(mc),
            (None, None) => Value::FALSE,
        }
    }

    /// Sets the meta table by moving the record to a meta twin of its shape. Without a free twin, the record moves to a table
    /// of the plain shape, which keeps the meta table in a word of its own.
    fn set_meta(self, mc: &Mutation<'gc>, meta: Value<'gc>) -> Result<(), Error> {
        match (self.0.shape(mc), self.own(mc)) {
            (Some(shape), _) => match Shape(shape).with_meta(mc, meta)? {
                Some(twin) => self.0.set_shape(mc, Some(twin.0)),
                None => self.keep_shape(mc, Shape(shape))?.0.set_meta(mc, meta),
            },
            (None, Some(own)) => own.0.set_meta(mc, meta),
            (None, None) => {
                let own = Tables::new(mc).inside(0)?;
                self.move_to(mc, own);
                own.0.set_meta(mc, meta);
            }
        }
        Ok(())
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

    /// Like [`Record::find`], probing `position` first (see [`Table::find_from`]).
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

    /// Like [`Record::get_at`], skipping key comparison when the record's shape equals `shape`.
    #[inline(always)]
    fn get_hinted(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        match self.0.shape(mc) {
            Some(own) if Value::object(mc, own) == shape => self.value_at(mc, position),
            Some(own) => self.get_hinted_other(mc, Shape(own), key, position, shape),
            None => self.get_hinted_grown(mc, key, position, shape),
        }
    }

    /// Slow path for [`Record::get_hinted`] on shape mismatch (handles frozen twins).
    #[inline(never)]
    fn get_hinted_other(self, mc: &Mutation<'gc>, own: Shape<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        if own.0.thawed(mc).is_some_and(|thawed| Value::object(mc, thawed) == shape) {
            return self.value_at(mc, position);
        }
        self.get_at(mc, key, position)
    }

    /// Out-of-line slow path for [`Record::get_hinted`] when grown.
    #[inline(never)]
    fn get_hinted_grown(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        self.own(mc)?.get_hinted(mc, key, position, shape)
    }

    /// Sets `key` to `value` and returns its [`Place`] (see [`Table::set`]).
    fn set(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, Error> {
        self.put(mc, key, value, false)
    }

    /// Like [`Record::set`], treating any shape-eligible key as a field (see [`Table::set_field`]).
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
            return self.keep_shape(mc, shape)?.put(mc, key, value, true);
        }
        self.grow(mc)?.set(mc, key, value)
    }

    /// Moves the record to an [`Inside`] table of the plain shape of `shape`, the record's shape, with room for one more key.
    fn keep_shape(self, mc: &Mutation<'gc>, shape: Shape<'gc>) -> Result<Inside<'gc>, Error> {
        let table = Tables::new(mc).inside(0)?;
        let count = shape.len(mc);
        let values = table.room_for(mc, count + 1)?;
        let held = self.0.items(mc);
        for position in 0..count.min(held.len()) {
            values.set(mc, position, held.get(position));
        }
        // The meta table moves to the table's own word in `move_to`.
        table.0.set_shape(mc, Some(shape.plain(mc).0));
        table.0.set_live(mc, self.0.live(mc));
        self.move_to(mc, table);
        Ok(table)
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

    /// Out-of-line slow path for [`Record::set_hinted`] when grown.
    #[inline(never)]
    fn set_hinted_grown(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>, value: Value<'gc>) -> bool {
        self.own(mc).is_some_and(|own| own.set_hinted(mc, key, position, shape, value))
    }

    /// Overwrites the value at `position` if present. Returns `false` if absent.
    #[inline(always)]
    fn replace(self, mc: &Mutation<'gc>, position: usize, value: Value<'gc>) -> bool {
        if self.value_at(mc, position).is_none() {
            return false;
        }
        self.0.items(mc).set(mc, position, value);
        true
    }

    /// Deletes `key`, keeping the record's shape (re-inserting later appends at the end via [`Record::set`]).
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

    /// Migrates entries into a new map-mode [`Inside`] table with room for one more entry.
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

    /// Switches this record to delegate all future operations to `table`.
    fn move_to(self, mc: &Mutation<'gc>, table: Inside<'gc>) {
        table.0.set_meta(mc, self.meta(mc));
        self.0.set_own(mc, Some(table.0));
        self.0.set_shape(mc, None);
        self.0.set_live(mc, 0);
        // Clear inline slots so GC can collect values no longer referenced elsewhere.
        let values = self.0.items(mc);
        for position in 0..values.len() {
            values.set(mc, position, Value::BROKEN);
        }
    }

    /// Returns the raw slot at `position` (`Value::BROKEN` if absent), or `None` if grown or out of bounds.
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

    /// Removes the entry numbered `entry`, as [`Record::delete`] does. `entry` must hold a key.
    fn remove_at(self, mc: &Mutation<'gc>, entry: usize) {
        match self.own(mc) {
            Some(own) => own.remove_at(mc, entry),
            None => {
                self.0.items(mc).set(mc, entry, Value::BROKEN);
                self.0.set_live(mc, self.0.live(mc) - 1);
            }
        }
    }
}

/// Cache of values fetched from an external table (unshaped [`Inside`] or shaped [`Record`]).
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

    /// Returns raw slot `index` of the cache's entries, as [`Table::held`] does.
    #[cfg_attr(target_arch = "wasm32", inline(always))]
    fn held(self, mc: &Mutation<'gc>, index: usize) -> Option<Value<'gc>> {
        match self {
            Self::Plain(table) => table.held(mc, index),
            Self::Fields(record) => record.held(mc, index),
        }
    }

    /// Removes the entry numbered `entry`, which must hold a key.
    #[cfg_attr(target_arch = "wasm32", inline(always))]
    fn remove_at(self, mc: &Mutation<'gc>, entry: usize) {
        match self {
            Self::Plain(table) => table.remove_at(mc, entry),
            Self::Fields(record) => record.remove_at(mc, entry),
        }
    }

    /// Caches `(key, value)` and returns its [`Place`] (placing shaped keys at their shape slot).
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

/// Scoped table operations for an arena step.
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

    /// Returns the empty root [`Shape`] for this arena (lazily created and stored on the intern table).
    pub fn root(&self) -> Result<Shape<'gc>, Error> {
        let mc = self.mc;
        let symbols = Symbols::of_arena(mc)?;
        if let Some(root) = symbols.shapes(mc) {
            return Ok(Shape(root));
        }
        let root = objects::TableShape::new(mc, None, None, symbols.seed(mc), 0, None, Value::BROKEN, None, None, 0, None, None, Value::FALSE, None, None)?;
        symbols.set_shapes(mc, root);
        Ok(Shape(root))
    }

    /// Allocates a compact shaped table populated from `values` in `shape` key order (`None` leaves
    /// a key absent; excess values are ignored and missing ones remain absent).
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
        let table = objects::Table::new(mc, None, None, 0, 0, seed, STILL, None, Value::FALSE)?;
        if entries > 0 {
            let fresh = arrays(mc, entries)?;
            table.set_index(mc, Some(fresh.index));
            table.set_pairs(mc, Some(fresh.entries));
        }
        Ok(Inside(table))
    }

    /// Wraps `host` as an external table, charging `bytes` to the arena budget until collected. See the [module docs](self).
    pub fn external<T: ExternalTable>(&self, host: T, bytes: usize) -> Result<Table<'gc>, Error> {
        let mc = self.mc;
        let limit = cache::limit_word(host.cache_limit());
        let host: RefCell<Box<dyn Hosted>> = RefCell::new(Box::new(host));
        let table = objects::ExternTable::new(mc, None, None, None, None, T::WRITABLE, Value::FALSE, limit, 0, 0, mc.frozen_owning(host, bytes)?)?;
        Ok(Table(Kept::Outside(Outside(table))))
    }

    /// Like [`Tables::external`], with a known `shape` so cached values are stored by slot index
    /// and first reads can use [`ExternalTable::get_at`]. The host promises no initial key lies outside `shape`.
    pub fn external_shaped<T: ExternalTable>(&self, shape: Shape<'gc>, host: T, bytes: usize) -> Result<Table<'gc>, Error> {
        let mc = self.mc;
        let limit = cache::limit_word(host.cache_limit());
        let host: RefCell<Box<dyn Hosted>> = RefCell::new(Box::new(host));
        let table = objects::ExternTable::new(mc, None, None, None, Some(shape.0), T::WRITABLE, Value::FALSE, limit, 0, 0, mc.frozen_owning(host, bytes)?)?;
        Ok(Table(Kept::Outside(Outside(table))))
    }
}

/// Key passed to [`ExternalTable`] host methods.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Key<'a> {
    String(&'a str),
    Symbol(&'a str),
    Integer(i64),
    Float(f64),
    Char(char),
    Boolean(bool),
}

/// Returned by [`ExternalTable::set`] when the host rejects a key or value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused;

/// Host-owned table exposed to the arena. See the [module docs](self) for caching and invariants.
///
/// Read-only by default (implement `len`, `has`, `get`, `keys`); set [`ExternalTable::WRITABLE`] to
/// `true` and override `set`, `delete`, and `clear` for writable tables.
pub trait ExternalTable: 'static {
    /// Whether mutations are allowed (checked once at creation).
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

    /// Sets `key` to `value`. The host must copy any data it needs out of `value` rather than retaining it.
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

    /// Returns how many plain values the arena caches: `Some(0)` caches none, so every read asks the host, and `None` caches
    /// every value read. Past the limit, a new plain value pushes out the oldest. A nested table or vector is always cached,
    /// so it stays the same object, and it does not count. It is read once, when the table is created.
    fn cache_limit(&self) -> Option<usize> {
        Some(CACHE_LIMIT)
    }
}

/// A type-erased [`ExternalTable`], as stored in a table object.
pub(crate) trait Hosted: 'static {
    fn count(&self) -> usize;
    fn contains(&self, key: Key<'_>) -> bool;
    fn fetch<'gc>(&self, mc: &Mutation<'gc>, key: Key<'_>) -> Result<Option<Value<'gc>>, Error>;
    fn fetch_at<'gc>(&self, mc: &Mutation<'gc>, position: usize) -> Option<Result<Option<Value<'gc>>, Error>>;
    /// Appends arena-converted keys to `listed`. If [`ExternalTable::entries`] is implemented,
    /// appends alternating `(key, value)` pairs and returns `true`; otherwise returns `false`.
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
                None => Ints(&Nums::new(mc)).from_i128(i128::from(number))?.value(),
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

/// Max UTF-8 byte length stored inline in [`Text`] without heap allocation.
const SHORT: usize = 40;

/// UTF-8 copy of an arena string or symbol name (inline up to [`SHORT`] bytes, `String` otherwise).
struct Text {
    short: [u8; SHORT],
    len: usize,
    /// Heap buffer when longer than [`SHORT`] bytes; empty otherwise.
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

/// Arena key converted for [`ExternalTable`] host calls.
enum HostKey {
    String(Text),
    Symbol(Text),
    Plain(Key<'static>),
}

impl HostKey {
    /// Converts `key` for the host, or `None` if external tables do not support this key kind.
    fn of<'gc>(mc: &Mutation<'gc>, key: Value<'gc>) -> Option<Self> {
        if let Some(number) = key.as_fixnum() {
            return Some(Self::Plain(Key::Integer(number)));
        }
        let strings = Strings::new(mc);
        if let Some(symbol) = Symbol::of(key) {
            // Uninterned symbols are identity-compared and cannot be represented by name alone.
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
        let number = Ints(&nums).to_i64(nums.integer(key)?)?;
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

/// A copy of a value that a host reads as a [`Key`]: a string, an interned symbol, a number that fits an `i64` or `f64`, a character
/// or a boolean. Host-owned tables read their keys this way, and host-owned tables and vectors also read the values they store.
pub struct KeyCopy(HostKey);

impl KeyCopy {
    /// Copies `value`, or returns `None` if a [`Key`] cannot say it. It copies the text of a string or symbol.
    pub fn of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<Self> {
        HostKey::of(mc, value).map(Self)
    }

    pub fn key(&self) -> Key<'_> {
        self.0.key()
    }
}

/// Result of a positional lookup on a shaped external table (see [`Outside::find_at`]).
enum AtPosition<'gc> {
    Found(Place<'gc>, Value<'gc>),
    Absent,
    /// Could not resolve at `position` (unshaped, key mismatch, or grown cache); fall back to general lookup.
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

    /// Returns the value cache if already created.
    #[inline(always)]
    fn cached(self, mc: &Mutation<'gc>) -> Option<Memo<'gc>> {
        match self.0.fields(mc) {
            Some(fields) => Some(Memo::Fields(Record(fields))),
            None => self.0.memo(mc).map(|memo| Memo::Plain(Inside(memo))),
        }
    }

    /// Returns or lazily allocates the value cache (a [`Record`] if shaped, an [`Inside`] table otherwise).
    #[cfg_attr(target_arch = "wasm32", inline(always))]
    fn memo(self, mc: &Mutation<'gc>) -> Result<Memo<'gc>, Error> {
        if let Some(memo) = self.cached(mc) {
            return Ok(memo);
        }
        let tables = Tables::new(mc);
        match self.0.shape(mc) {
            Some(shape) => {
                // Start empty; slots are populated lazily on read.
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

    /// Returns the cached value for `key`, if any.
    fn known(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        match self.cached(mc) {
            Some(memo) => memo.get(mc, key),
            None => Ok(None),
        }
    }

    /// Looks up `key` at `position` of the table's shape without hashing (checking cache, then [`ExternalTable::get_at`]).
    fn find_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<AtPosition<'gc>, Error> {
        let Some(shape) = self.0.shape(mc) else { return Ok(AtPosition::Unknown) };
        if !Shape(shape).has_at(mc, key, position)? {
            return Ok(AtPosition::Unknown);
        }
        let Memo::Fields(fields) = self.memo(mc)? else { return Ok(AtPosition::Unknown) };
        let Some(known) = fields.slot(mc, position) else { return Ok(AtPosition::Unknown) };
        let place = Place { shape: fields.0.shape(mc).map(Shape), position };
        if known != Value::BROKEN {
            return Ok(AtPosition::Found(place, known));
        }
        let Some(host) = self.0.host(mc) else { return Ok(AtPosition::Unknown) };
        let Ok(host) = host.try_borrow() else { return Ok(AtPosition::Unknown) };
        let fetched = host.fetch_at(mc, position);
        drop(host);
        // Fall back to key-based fetch if the host does not implement `get_at`.
        let value = match fetched {
            Some(fetched) => fetched?,
            None => self.fetch(mc, key)?,
        };
        let Some(value) = value else { return Ok(AtPosition::Absent) };
        if self.admit(mc, key, value, None)? {
            fields.fill(mc, position, value);
        }
        Ok(AtPosition::Found(place, value))
    }

    /// Fetches `key` from the host, or `None` if absent or unsupported.
    fn fetch(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        let (Some(host_key), Some(host)) = (HostKey::of(mc, key), self.0.host(mc)) else { return Ok(None) };
        let Ok(host) = host.try_borrow() else { return Ok(None) };
        host.fetch(mc, host_key.key())
    }

    /// Returns `(cache_place, value)`, fetching and caching from the host on miss.
    fn find(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        if let Some(memo) = self.cached(mc)
            && let Some(found) = memo.find(mc, key)?
        {
            return Ok(Some(found));
        }
        let Some(value) = self.fetch(mc, key)? else { return Ok(None) };
        // A place without a shape is checked against the key, so an uncached value leaves a place that never matches another key.
        let place = self.keep(mc, key, value, None)?.unwrap_or(Place { shape: None, position: 0 });
        Ok(Some((place, value)))
    }

    /// Caches `value` for `key` and returns its place, or returns `None` if the value is not cached (see [`Outside::admit`]).
    /// `old` is the value cached for `key` before, if any.
    fn keep(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>, old: Option<Value<'gc>>) -> Result<Option<Place<'gc>>, Error> {
        if !self.admit(mc, key, value, old)? {
            return Ok(None);
        }
        Ok(Some(self.memo(mc)?.cache(mc, key, value)?))
    }

    /// Makes room to cache `value` for `key`, replacing `old`, and returns whether to cache it. A new plain value pushes out the
    /// oldest plain value once the table holds its limit. A table with a limit of `0` caches no plain value, and drops the value
    /// cached for `key`. See [`crate::cache`].
    fn admit(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>, old: Option<Value<'gc>>) -> Result<bool, Error> {
        let limit = self.0.limit(mc);
        if limit == UNLIMITED {
            return Ok(true);
        }
        let replaces_plain = old.is_some_and(cache::evictable);
        if !cache::evictable(value) {
            if replaces_plain {
                self.0.set_plain(mc, self.0.plain(mc).saturating_sub(1));
            }
            return Ok(true);
        }
        if limit == 0 {
            if old.is_some()
                && let Some(memo) = self.cached(mc)
            {
                memo.delete(mc, key)?;
            }
            return Ok(false);
        }
        if !replaces_plain {
            if self.0.plain(mc) >= limit {
                self.evict(mc)?;
            }
            self.0.set_plain(mc, self.0.plain(mc) + 1);
        }
        Ok(true)
    }

    /// Drops the oldest plain value: the first one in cache order from the cursor on, wrapping to the start once. A table or
    /// other object is skipped. Each entry looked at is charged as work. A rebuild moves the entries to the front, so the cursor
    /// then usually lies past the last one, and the next search starts again at the front.
    fn evict(self, mc: &Mutation<'gc>) -> Result<(), Error> {
        let Some(memo) = self.cached(mc) else {
            self.0.set_plain(mc, 0);
            return Ok(());
        };
        let start = self.0.cursor(mc) as usize;
        let mut entry = start;
        let mut wrapped = false;
        let mut looked = 0;
        loop {
            if wrapped && entry >= start {
                break;
            }
            let Some(key) = memo.held(mc, 2 * entry) else {
                if wrapped {
                    break;
                }
                wrapped = true;
                entry = 0;
                continue;
            };
            looked += 1;
            let value = memo.held(mc, 2 * entry + 1).unwrap_or(Value::BROKEN);
            if key != Value::BROKEN && value != Value::BROKEN && cache::evictable(value) {
                memo.remove_at(mc, entry);
                self.0.set_cursor(mc, entry as u64 + 1);
                self.0.set_plain(mc, self.0.plain(mc).saturating_sub(1));
                mc.spend_work(looked)?;
                return Ok(());
            }
            entry += 1;
        }
        // The cache holds no plain value, so the count starts again.
        self.0.set_plain(mc, 0);
        mc.spend_work(looked)?;
        Ok(())
    }

    fn get(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        if let Some(known) = self.known(mc, key)? {
            return Ok(Some(known));
        }
        let Some(value) = self.fetch(mc, key)? else { return Ok(None) };
        // Never cache misses so scripts cannot exhaust arena memory by probing unbounded missing keys.
        self.keep(mc, key, value, None)?;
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
        // Cache the written value so subsequent reads return the exact same arena value.
        let old = self.known(mc, key)?;
        self.keep(mc, key, value, old)?;
        Ok(())
    }

    fn delete(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, TableError> {
        if !self.0.writable(mc) {
            return Err(TableError::Immutable);
        }
        let (Some(host_key), Some(host)) = (HostKey::of(mc, key), self.0.host(mc)) else { return Ok(false) };
        let removed = host.try_borrow_mut().map_err(|_| TableError::Refused)?.remove(host_key.key());
        self.0.set_walk(mc, None);
        if let Some(memo) = self.cached(mc)
            && let Some(old) = memo.get(mc, key)?
        {
            if cache::evictable(old) && self.0.limit(mc) != UNLIMITED {
                self.0.set_plain(mc, self.0.plain(mc).saturating_sub(1));
            }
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
        self.0.set_cursor(mc, 0);
        self.0.set_plain(mc, 0);
        Ok(())
    }

    /// Returns alternating `(key, value)` slots in host order, cached until the next write.
    fn walk(self, mc: &Mutation<'gc>) -> Result<Slots<'gc>, Error> {
        if let Some(walk) = self.0.walk(mc) {
            return Ok(walk.items(mc));
        }
        let mut listed = Vec::new();
        let mut with_values = false;
        if let Some(host) = self.0.host(mc) {
            let Ok(host) = host.try_borrow() else {
                // Host is mutably borrowed by an active write; return an uncached empty walk.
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
            for &[key, given] in listed.as_chunks::<2>().0 {
                // Prefer already-cached values to preserve nested-table identity.
                let value = match self.known(mc, key)? {
                    Some(known) => known,
                    None => {
                        self.keep(mc, key, given, None)?;
                        given
                    }
                };
                items.set(mc, place, key);
                items.set(mc, place + 1, value);
                place += 2;
            }
        } else {
            for key in listed {
                // Skip keys that `get` reports absent (trailing slots stay `Value::BROKEN`).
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

/// Allocates empty `(index, entries)` arrays sized for `need` entries at <= 50% load.
fn arrays<'gc>(mc: &Mutation<'gc>, need: usize) -> Result<Fresh<'gc>, Error> {
    sized(mc, index_slots(mc, need)?)
}

/// Returns the number of index slots for `need` entries at <= 50% load.
fn index_slots<'gc>(mc: &Mutation<'gc>, need: usize) -> Result<usize, Error> {
    Ok(need.checked_mul(2).and_then(usize::checked_next_power_of_two).ok_or_else(|| mc.out_of_memory())?.max(MIN_SLOTS))
}

/// Allocates empty `(index, entries)` arrays with `slots` index slots.
fn sized<'gc>(mc: &Mutation<'gc>, slots: usize) -> Result<Fresh<'gc>, Error> {
    let index = objects::TableIndex::new(mc, slots, 0)?;
    // Cap entries at 3/4 of index slots so at least one empty index slot always terminates probes.
    let entries = objects::TableEntries::new(mc, 2 * (slots / 4 * 3), Value::BROKEN)?;
    Ok(Fresh { index, entries, parts: Parts { index: index.items(mc), entries: entries.items(mc) } })
}

/// Slot views of a table's `(index, entries)` arrays.
#[derive(Clone, Copy)]
struct Parts<'gc> {
    index: Slots<'gc, slot::u64>,
    entries: Slots<'gc>,
}

impl<'gc> Parts<'gc> {
    /// Maximum entry count before rebuild.
    fn room(self) -> usize {
        self.entries.len() / 2
    }

    /// Finds the live entry index for `key` (precomputed `hash`), or `None` if absent.
    #[inline]
    fn find(self, mc: &Mutation<'gc>, key: Value<'gc>, hash: u64) -> Result<Option<usize>, Error> {
        self.find_below(mc, key, hash, self.room())
    }

    /// Like [`Parts::find`], considering only entry indices below `limit`.
    #[inline]
    fn find_below(self, mc: &Mutation<'gc>, key: Value<'gc>, hash: u64, limit: usize) -> Result<Option<usize>, Error> {
        let mask = self.index.len().wrapping_sub(1);
        let tag = hash >> 32;
        let mut at = hash as usize & mask;
        // Bound probes to one full pass so a corrupted index cannot loop forever.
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

    /// Inserts `(hash, entry)` into the hash index.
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

/// Returns whether a loaded shape is a frozen twin or a meta twin (see [`Shape::plain`]).
pub(crate) fn shape_is_twin<'gc>(mc: &Mutation<'gc>, shape: Gc<'gc, objects::TableShape>) -> bool {
    shape.thawed(mc).is_some() || shape.plain(mc).is_some()
}

/// Syncs a loaded twin's arrays and seed from its plain shape, and back-links a frozen twin if absent.
pub(crate) fn retwin_shape<'gc>(mc: &Mutation<'gc>, shape: Gc<'gc, objects::TableShape>) {
    let plain = Shape(shape).plain(mc).0;
    if plain == shape {
        return;
    }
    shape.set_index(mc, plain.index(mc));
    shape.set_pairs(mc, plain.pairs(mc));
    shape.set_seed(mc, plain.seed(mc));
    if let Some(thawed) = shape.thawed(mc)
        && thawed.frozen(mc).is_none()
    {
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
    // Never register twins as children, or transitioning to that key would freeze the table or give it a meta table.
    if shape.plain(mc) != shape {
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

/// Inserts `(hash, entry)` into the linear-probing `index`.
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

/// Key hash result. `by_place` is true if hashed by object word (invalidated by GC evacuation).
struct Hashed {
    hash: u64,
    by_place: bool,
}

/// Hashes `key` consistently with [`same`].
#[inline]
fn hash<'gc>(mc: &Mutation<'gc>, seed: u64, key: Value<'gc>) -> Result<Hashed, Error> {
    if key.is_fixnum() {
        return Ok(Hashed { hash: mix(key.to_bits() ^ seed), by_place: false });
    }
    // Symbols store a pre-seeded name hash.
    if let Some(symbol) = Symbol::of(key) {
        return Ok(Hashed { hash: mix(symbol.hash(mc) ^ SYMBOL), by_place: false });
    }
    // Strings cache a hash seeded with the arena's seed.
    let strings = Strings::new(mc);
    if let Some(text) = strings.string(key) {
        return Ok(Hashed { hash: mix(u64::from(strings.hash(text)?) ^ STRING), by_place: false });
    }
    hash_other(mc, seed, key)
}

/// Out-of-line hash path for numbers (by value), external refs (via kind hook), and other values (by word).
#[inline(never)]
fn hash_other<'gc>(mc: &Mutation<'gc>, seed: u64, key: Value<'gc>) -> Result<Hashed, Error> {
    let nums = Nums::new(mc);
    if let Some(number) = nums.number(key) {
        nums.charge_hash(number)?;
        let mut state = Mixer(seed);
        Complexes(&nums).hash(number, &mut state);
        return Ok(Hashed { hash: state.finish(), by_place: false });
    }
    if let Some(hash) = ExternalRef::of(key).and_then(|external| external.hash(mc)) {
        return Ok(Hashed { hash: mix(hash ^ seed ^ EXTERNAL), by_place: false });
    }
    Ok(Hashed { hash: mix(key.to_bits() ^ seed), by_place: key.object_parts().is_some() })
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

/// Returns whether `held` and `key` are equal table keys (see [module docs](self)).
#[inline]
fn same<'gc>(mc: &Mutation<'gc>, held: Value<'gc>, key: Value<'gc>) -> Result<bool, Error> {
    if held == key {
        return Ok(true);
    }
    // Distinct fixnums never equal each other or any non-fixnum number.
    if held.is_fixnum() || key.is_fixnum() {
        return Ok(false);
    }
    same_contents(mc, held, key)
}

/// Value-equality fallback for non-identical words (strings, `eqv?` numbers, and external refs).
#[inline(never)]
fn same_contents<'gc>(mc: &Mutation<'gc>, held: Value<'gc>, key: Value<'gc>) -> Result<bool, Error> {
    let strings = Strings::new(mc);
    if let (Some(first), Some(second)) = (strings.string(held), strings.string(key)) {
        return string::equal(&strings, first, second);
    }
    let nums = Nums::new(mc);
    if let (Some(first), Some(second)) = (nums.number(held), nums.number(key)) {
        nums.charge_compare(first, second)?;
        return Ok(Complexes(&nums).eqv(first, second));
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
/// Returns the word index of the object that `value` refers to.
fn word_index(value: Value<'_>) -> u32 {
    (value.to_bits() >> crate::layout::INDEX_SHIFT & crate::layout::INDEX_MASK) as u32
}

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
