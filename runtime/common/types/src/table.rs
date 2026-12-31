//! Insertion-ordered hash tables mapping arbitrary values to values.
//!
//! # Keys
//!
//! Any value can be a key, compared using Lua-like equality rules:
//!
//! - Strings compare by UTF-8 contents.
//! - Numbers compare as `eqv?` (value and exactness, so `1` and `1.0` are distinct).
//! - Symbols, characters, booleans, and other constants compare by value word (symbols are interned).
//! - External references compare by kind and number (see [`crate::external`]).
//! - All other objects (e.g. pairs) compare by identity.
//!
//! # Layout
//!
//! A map-mode table lazily allocates two arrays on first insertion:
//!
//! - **Entries**: alternating `(key, value)` pairs in insertion order; deletions leave tombstones.
//! - **Index**: linear-probing hash table storing `(hash_hi32 << 32) | (entry_index + 1)` so probes
//!   filter collisions before reading the entries array. A search starts at the slot that the low bits
//!   of `hash_hi32` name, so growing moves the words to a larger index without hashing a key.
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
//! - A compact record keeps it in a twin of its shape, so records stay small. The twin shares the shape's arrays, and every
//!   record of the shape with that meta table shares the twin.
//! - A shape shares a few twins. A record with a meta table that has no twin moves to a table of its shape with a word for it.
//! - Any other table has a word for it.
//!
//! # Read-only keys
//!
//! [`Table::freeze_keys`] makes single keys read-only: their values cannot change, and they cannot be deleted. A copy has the same read-only keys.
//!
//! - A table with a shape gets a twin of the shape that knows the read-only keys. An inline cache of a write only remembers a key that a write
//!   has changed, so it needs no check.
//! - A table without a shape has a bitmap with a bit for each entry.
//!
//! # Sealed and strict tables
//!
//! No key can be added to a sealed table ([`Table::seal`]) or deleted from it. Its values can change. A read of a key that a strict table
//! ([`Table::make_strict`]) lacks is an error of the program. The table only knows that it is strict: [`Table::find`] finds nothing, and the
//! operation that reads raises the error. Shapes have twins for both, as for read-only keys. A copy is strict if the table is, and never sealed.
//!
//! # Table types
//!
//! A type ([`Tables::make_type`]) is a named shape that only its own tables have. Its tables are sealed and strict, their keys are read-only unless the type says
//! otherwise, and they stay tables of the type for good ([`Table::is_of`]).
//!
//! - It shares the arrays of the ordinary shape with the same keys, as a twin does.
//! - In the shape tree it is a child of the root, under an uninterned symbol with the name of the type. So no table reaches it by its keys, and a
//!   collection that frees it is noticed as for any other shape.
//! - A frozen table of the type has a twin of the type, and [`Shape::type_of`] leads back.
//!
//! Shape keys must compare by value (strings, symbols, numbers, characters, booleans, or
//! value-compared external refs); identity-hashed keys cannot be shaped because GC evacuation
//! changes their hashes.
//!
//! # Hashes
//!
//! Hashes use the arena's random symbol-table seed to resist hash-flooding. A fixnum or an inline string is hashed by
//! its word, which compiled code also does (`docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.12). Identity-compared
//! objects hash by their arena index (except symbols, which hash by name); tables holding such
//! keys reindex lazily on first use after a GC evacuation.

use std::hash::Hasher;

use crate::Error;
use crate::external::ExternalRef;
use crate::gc::{Arena, Gc, Mutation, OutOfMemory, Slots, Value, slot};
use crate::num::{Complexes, Nums};
use crate::objects::{self, Data, ShapeChildrenFields, TableEntriesFields, TableFields, TableIndexFields, TableRecordFields, TableShapeFields};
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
/// The number of twins a plain shape lists, and so shares.
const TWINS: usize = 8;
/// Property of a table without a shape: nothing can change.
const FROZEN: u32 = 1;
/// Property of a table without a shape: at least one key is read-only.
const LOCKED: u32 = 1 << 1;
/// Property of a table without a shape, or of a shape: no key can be added or deleted.
const SEALED: u32 = 1 << 2;
/// Property of a table without a shape, or of a shape: reading an absent key is an error.
pub(crate) const STRICT: u32 = 1 << 3;
/// Property of a shape: it is a type or a twin of one.
pub(crate) const TYPED: u32 = 1 << 4;
/// Property of a type: it is an enum, whose tables are those of its variants. A variant is a type with the enum as its parent.
const ENUM: u32 = 1 << 5;
/// Property of a type: typed code relies on what its fields hold, so only `make-checked-table` makes its tables. The variants of such an enum have it too.
pub(crate) const CHECKED: u32 = 1 << 6;
/// Minimum value-array capacity for a shaped table.
pub(crate) const SHAPED_ROOM: usize = 4;
/// Sentinel `epoch` for tables with no identity-hashed keys (never needs reindexing after GC).
pub(crate) const STILL: u64 = u64::MAX;
/// Sentinel `epoch` for a table whose index a failed rebuild left part built (always stale, so the next access reindexes).
pub(crate) const UNLINKED: u64 = u64::MAX - 1;
/// Mask for the low 32 bits of an index slot (`entry_index + 1`).
pub(crate) const ENTRY: u64 = u32::MAX as u64;
/// Index slots that a search reads for one unit of work. Most searches end sooner and cost none.
pub(crate) const PROBES: usize = 8;
/// Domain-separation constants mixed into symbol, string, and external-value hashes.
pub(crate) const SYMBOL: u64 = 0x5851_F42D_4C95_7F2D;
pub(crate) const STRING: u64 = 0xD6E8_FEB8_6659_FD93;
const EXTERNAL: u64 = 0x1405_7B7E_F767_814F;
/// The multiplier of [`mix`].
pub(crate) const MULTIPLIER: u64 = 0x9E37_79B9_7F4A_7C15;

/// What tables of a shape refuse: the bits of the read-only keys, and [`SEALED`] and [`STRICT`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Rules {
    locked: u64,
    props: u32,
}

impl Rules {
    fn with(self, prop: u32) -> Self {
        Self { props: self.props | prop, ..self }
    }
}

/// Error returned by a failed table operation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TableError {
    /// The table is frozen, or the key is read-only, or a key of a sealed table was to be deleted.
    Immutable,
    /// The table is sealed and lacks the key that was to be set.
    Absent,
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
/// separately.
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
        self.position_hashed(mc, key, hash(mc, key)?.hash)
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
    /// The accessors of [`Table`] unwrap twins via `thawed`, so inline-cached writes comparing against an exposed shape always miss on
    /// frozen tables. Only the compiler gets a twin, from [`Shape::frozen`], to make tables that are frozen from the start.
    fn is_frozen(self, mc: &Mutation<'gc>) -> bool {
        self.0.thawed(mc).is_some()
    }

    /// Returns the non-frozen shape corresponding to `self`.
    fn thawed(self, mc: &Mutation<'gc>) -> Self {
        self.0.thawed(mc).map_or(self, Self)
    }

    /// Returns the shape that `self` is a twin of, or `self`: the one that has children.
    fn plain(self, mc: &Mutation<'gc>) -> Self {
        let thawed = self.thawed(mc);
        thawed.0.plain(mc).map_or(thawed, Self)
    }

    /// Returns whether a weak reference that a collection counts in [`crate::gc::Arena::hint_changes`] holds `self` or a
    /// shape that keeps `self` alive: a frozen twin through its shape, any other twin through its plain shape's list, and a plain
    /// shape through its parent's list of children, up to the arena's root shape. A shape that its parent does not list is
    /// not held.
    fn is_held(self, mc: &Mutation<'gc>) -> Result<bool, Error> {
        let mut shape = self;
        if let Some(thawed) = shape.0.thawed(mc) {
            if thawed.frozen(mc) != Some(shape.0) {
                return Ok(false);
            }
            shape = Self(thawed);
        }
        if let Some(plain) = shape.0.plain(mc) {
            let Some(twins) = plain.twins(mc) else { return Ok(false) };
            let slots = twins.items(mc);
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
            let hashed = hash(mc, key)?;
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

    /// Returns the bits of the read-only keys: bit `n` is for the key at position `n`.
    #[inline]
    pub fn locked(self, mc: &Mutation<'gc>) -> u64 {
        self.0.locked(mc)
    }

    /// Returns whether the key at `position` is read-only.
    pub fn is_locked(self, mc: &Mutation<'gc>, position: usize) -> bool {
        position < SHAPE_KEYS && self.locked(mc) >> position & 1 != 0
    }

    /// Returns whether a table of this shape refuses some writes.
    #[inline]
    fn is_guarded(self, mc: &Mutation<'gc>) -> bool {
        self.is_frozen(mc) || self.locked(mc) != 0 || self.is_sealed(mc)
    }

    /// Returns whether no key can be added to tables of this shape or deleted from them.
    pub fn is_sealed(self, mc: &Mutation<'gc>) -> bool {
        self.0.props(mc) & SEALED != 0
    }

    /// Returns whether reading a key that a table of this shape lacks is an error.
    pub fn is_strict(self, mc: &Mutation<'gc>) -> bool {
        self.0.props(mc) & STRICT != 0
    }

    /// Returns the type that `self` is or is a twin of.
    pub fn type_of(self, mc: &Mutation<'gc>) -> Option<Self> {
        if self.0.props(mc) & TYPED == 0 {
            return None;
        }
        Some(self.plain(mc))
    }

    /// Returns the type `value`, or `None` if it is anything else.
    pub fn of_type(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<Self> {
        let shape = Self::of(value)?;
        shape.type_of(mc).filter(|&plain| plain == shape)
    }

    /// Returns the enum that `value` is, or `None` for any other value.
    pub fn of_enum(mc: &Mutation<'gc>, value: Value<'gc>) -> Option<Self> {
        Self::of_type(mc, value).filter(|kind| kind.is_enum(mc))
    }

    /// Returns whether `self` is an enum. No table is made of the enum itself.
    pub fn is_enum(self, mc: &Mutation<'gc>) -> bool {
        self.0.props(mc) & ENUM != 0
    }

    /// Returns how many variants the enum `self` has.
    pub fn variant_count(self, mc: &Mutation<'gc>) -> usize {
        self.0.variant(mc) as usize
    }

    /// Returns the enum that the type `self` is a variant of.
    pub fn enum_of(self, mc: &Mutation<'gc>) -> Option<Self> {
        self.type_of(mc)?.parent(mc).filter(|parent| parent.is_enum(mc))
    }

    /// Returns whether tables of this shape are of the type `kind`, or of a variant of the enum `kind`.
    pub fn is_of(self, mc: &Mutation<'gc>, kind: Self) -> bool {
        self == kind || self.type_of(mc).is_some_and(|own| own == kind || own.0.parent(mc) == Some(kind.0))
    }

    /// Returns the position among the variants of the enum `kind` of the one that tables of this shape are of, if they are of one.
    #[inline]
    pub fn variant_in(self, mc: &Mutation<'gc>, kind: Self) -> Option<u32> {
        // A twin has the parent and the number of the type.
        if kind.is_enum(mc) && self.0.parent(mc) == Some(kind.0) {
            Some(self.0.variant(mc))
        } else {
            None
        }
    }

    /// Returns the position of the type of `value` among the variants of the enum `self`, as a fixnum, or `#f` if it is not of one.
    #[inline]
    pub fn variant_index(self, mc: &Mutation<'gc>, value: Value<'gc>) -> Value<'gc> {
        match Table::of(value).and_then(|table| table.holders(mc).0?.variant_in(mc, self)) {
            Some(variant) => Value::fixnum(i64::from(variant)).unwrap_or(Value::FALSE),
            None => Value::FALSE,
        }
    }

    /// Returns whether this is the shape that the first key of a table is added to: it has no keys, no rules and no meta table.
    pub fn is_root(self, mc: &Mutation<'gc>) -> bool {
        self.0.parent(mc).is_none() && self.0.count(mc) == 0 && self.0.props(mc) == 0 && self.0.plain(mc).is_none() && self.0.thawed(mc).is_none()
    }

    /// Returns whether `self` is a type whose tables only code with checked types may make, or a twin of one.
    pub fn is_checked(self, mc: &Mutation<'gc>) -> bool {
        self.0.props(mc) & CHECKED != 0
    }

    /// Returns whether a table of this shape can be made from `count` values. [`Shape::is_checked`] tells which code may make it.
    pub fn takes(self, mc: &Mutation<'gc>, count: usize) -> bool {
        self.len(mc) == count && !self.is_enum(mc)
    }

    /// Returns the name of the type `self`, as an uninterned symbol.
    pub fn name(self, mc: &Mutation<'gc>) -> Option<Symbol<'gc>> {
        Symbol::of(self.type_of(mc)?.0.key(mc))
    }

    /// Gives the type `self` the meta table `meta`. Call it before the first table of the type is made, since a twin copies the meta table.
    pub fn set_type_meta(self, mc: &Mutation<'gc>, meta: Table<'gc>) {
        self.0.set_meta(mc, meta.value(mc));
    }

    /// Returns the meta table of the plain shape: `#f`, or the one of the type.
    fn plain_meta(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.plain(mc).0.meta(mc)
    }

    #[inline]
    fn rules(self, mc: &Mutation<'gc>) -> Rules {
        Rules { locked: self.0.locked(mc), props: self.0.props(mc) }
    }

    /// Returns the shape of sealed tables that are otherwise like those of `self`. See [`Shape::with_locked`].
    pub fn sealed(self, mc: &Mutation<'gc>) -> Result<Self, OutOfMemory> {
        self.with_rules(mc, self.rules(mc).with(SEALED))
    }

    /// Returns the shape of strict tables that are otherwise like those of `self`. See [`Shape::with_locked`].
    pub fn strict(self, mc: &Mutation<'gc>) -> Result<Self, OutOfMemory> {
        self.with_rules(mc, self.rules(mc).with(STRICT))
    }

    /// Returns the shape of tables that are like those of `self`, without a meta table of their own, and whose read-only keys are those of `locked`.
    pub fn with_locked(self, mc: &Mutation<'gc>, locked: u64) -> Result<Self, OutOfMemory> {
        self.with_rules(mc, Rules { locked, ..self.rules(mc) })
    }

    /// Returns the shape of tables without a meta table of their own that have `rules`. If the plain shape lists other twins only, it makes one
    /// that is not shared.
    fn with_rules(self, mc: &Mutation<'gc>, rules: Rules) -> Result<Self, OutOfMemory> {
        let meta = self.plain_meta(mc);
        match self.with_twin(mc, meta, rules)? {
            Some(twin) => Ok(twin),
            None => self.plain(mc).new_twin(mc, meta, rules),
        }
    }

    /// Returns the twin of the plain shape of `self` for `meta` and `rules`, or the plain shape if it has both itself. The plain shape lists its twins weakly in [`TWINS`] slots. Returns `None` if they all hold other twins, so a meta table made
    /// for each record never makes a shape for each record.
    fn with_twin(self, mc: &Mutation<'gc>, meta: Value<'gc>, rules: Rules) -> Result<Option<Self>, OutOfMemory> {
        let plain = self.plain(mc);
        if meta == plain.0.meta(mc) && rules == plain.rules(mc) {
            return Ok(Some(plain));
        }
        let shape = plain.0;
        let twins = match shape.twins(mc) {
            Some(twins) => twins,
            None => {
                let twins = objects::ShapeChildren::new(mc, TWINS, None)?;
                shape.set_twins(mc, Some(twins));
                twins
            }
        };
        let slots = twins.items(mc);
        let mut free = None;
        for slot in 0..slots.len() {
            match slots.get(slot) {
                Some(twin) if twin.meta(mc) == meta && Self(twin).rules(mc) == rules => return Ok(Some(Self(twin))),
                Some(_) => {}
                None => {
                    if free.is_none() {
                        free = Some(slot);
                    }
                }
            }
        }
        let Some(slot) = free else { return Ok(None) };
        let twin = plain.new_twin(mc, meta, rules)?;
        slots.set(mc, slot, Some(twin.0));
        Ok(Some(twin))
    }

    /// Makes a twin of the plain shape `self`, which does not list it.
    fn new_twin(self, mc: &Mutation<'gc>, meta: Value<'gc>, rules: Rules) -> Result<Self, OutOfMemory> {
        let shape = self.0;
        Ok(Self(objects::TableShape::new(mc, shape.index(mc), shape.pairs(mc), shape.count(mc), shape.parent(mc), shape.key(mc), None, None, 0, None, None, meta, Some(shape), None, rules.locked, rules.props, shape.variant(mc))?))
    }

    /// Returns whether `self` is the frozen twin of `shape` (out-of-line slow path for frozen reads).
    #[inline(never)]
    fn stands_for(self, mc: &Mutation<'gc>, shape: Value<'gc>) -> bool {
        self.0.thawed(mc).is_some_and(|thawed| Value::object(mc, thawed) == shape)
    }

    /// Returns (or lazily creates) the frozen twin of `self`, sharing its key and index arrays.
    pub fn frozen(self, mc: &Mutation<'gc>) -> Result<Self, OutOfMemory> {
        if self.is_frozen(mc) {
            return Ok(self);
        }
        if let Some(twin) = self.0.frozen(mc) {
            return Ok(Self(twin));
        }
        let shape = self.0;
        let twin = objects::TableShape::new(mc, shape.index(mc), shape.pairs(mc), shape.count(mc), shape.parent(mc), shape.key(mc), None, None, 0, None, Some(shape), Value::FALSE, None, None, shape.locked(mc), shape.props(mc), shape.variant(mc))?;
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
        let hashed = hash(mc, key)?;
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
        let mut at = tag as usize & mask;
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
        let mut kept = 0;
        if let Some(children) = children {
            for slot in 0..listed {
                if let Some(sibling) = children.get(slot) {
                    slots.set(mc, kept, Some(sibling));
                    if let Some(links) = links {
                        link(mc, links.items(mc), hash(mc, sibling.key(mc))?.hash, kept);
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
        Ok(Self(objects::TableShape::new(mc, index, pairs, count as u64 + 1, Some(self.0), key, None, None, 0, None, None, Value::FALSE, None, None, 0, 0, 0)?))
    }

    /// Returns shared or freshly copied `(index, pairs)` arrays containing `self`'s keys plus `key`.
    fn arrays_with(self, mc: &Mutation<'gc>, key: Value<'gc>, hash_of_key: u64) -> Result<Arrays<'gc>, Error> {
        let count = self.len(mc);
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
                fresh.parts.link(mc, hash(mc, held)?.hash, position);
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

/// A table. See the [module docs](self).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Table<'gc>(Kept<'gc>);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kept<'gc> {
    Inside(Inside<'gc>),
    Record(Record<'gc>),
}

impl<'gc> Table<'gc> {
    #[inline]
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::Table(table)) => Some(Self(Kept::Inside(Inside(table)))),
            Some(Data::TableRecord(table)) => Some(Self(Kept::Record(Record(table)))),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        match self.0 {
            Kept::Inside(table) => Value::object(mc, table.0),
            Kept::Record(table) => Value::object(mc, table.0),
        }
    }

    /// Returns the number of entries.
    pub fn len(self, mc: &Mutation<'gc>) -> usize {
        match self.0 {
            Kept::Inside(table) => table.len(mc),
            Kept::Record(table) => table.len(mc),
        }
    }

    /// Returns the table's current [`Shape`], if any.
    /// Used by inline caches with [`Table::get_hinted`] and [`Table::find`].
    #[inline]
    pub fn shape(self, mc: &Mutation<'gc>) -> Option<Shape<'gc>> {
        // Expose the thawed shape so frozen twins never leak outside this module (see `Shape::is_frozen`).
        match self.0 {
            Kept::Inside(table) => table.0.shape(mc).map(|shape| Shape(shape).thawed(mc)),
            Kept::Record(table) => table.shape(mc).map(|shape| shape.thawed(mc)),
        }
    }

    /// Returns the value at `position` of a table with exactly the shape `shape`, or `Some(None)` if there is none. Returns `None` for any other table,
    /// even one that [`Table::get_hinted`] can read. Unlike that, this calls no function.
    #[inline(always)]
    pub fn get_shaped(self, mc: &Mutation<'gc>, position: usize, shape: Value<'gc>) -> Option<Option<Value<'gc>>> {
        match self.0 {
            Kept::Inside(table) => {
                if Value::object(mc, table.0.shape(mc)?) != shape {
                    return None;
                }
                Some(table.value_at(mc, position))
            }
            Kept::Record(table) => {
                if Value::object(mc, table.0.shape(mc)?) != shape {
                    return None;
                }
                Some(table.value_at(mc, position))
            }
        }
    }

    /// Overwrites the value at `position` if the table has `shape` and a value there, and returns whether it did. Like [`Table::get_shaped`], this is for the
    /// bytecode loop and calls nothing.
    #[inline(always)]
    pub fn set_shaped(self, mc: &Mutation<'gc>, position: usize, shape: Value<'gc>, value: Value<'gc>) -> bool {
        let (own, values) = match self.0 {
            Kept::Inside(table) => match table.0.pairs(mc) {
                Some(values) => (table.0.shape(mc), values.items(mc)),
                None => return false,
            },
            Kept::Record(table) => (table.0.shape(mc), table.0.items(mc)),
        };
        // A frozen table has another shape.
        let shaped = own.is_some_and(|own| Value::object(mc, own) == shape);
        shaped && position < values.len() && values.get(position) != Value::BROKEN && values.set_without_call(mc, position, value)
    }

    /// Returns the entries of a table without a shape, and the index there of the key `key` if it is a fixnum and its entry is as far from the first one as
    /// `key` is from the first key. That is so for keys that were added in ascending order without gaps.
    #[inline(always)]
    fn numbered(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Option<(Inside<'gc>, Slots<'gc>, usize)> {
        let Kept::Inside(table) = self.0 else { return None };
        if !key.is_fixnum() || table.0.shape(mc).is_some() {
            return None;
        }
        let entries = table.0.pairs(mc)?.items(mc);
        if entries.is_empty() {
            return None;
        }
        // The word of a fixnum is twice its number, and an entry takes two items. The distance from a first key that is no fixnum is odd, and the item there
        // is a value, which may be the same number as `key`.
        let index = usize::try_from(key.to_bits().wrapping_sub(entries.get(0).to_bits())).ok()?;
        if index % 2 != 0 || index >= entries.len() || entries.get(index) != key {
            return None;
        }
        Some((table, entries, index))
    }

    /// Returns the value of the fixnum `key` if its entry is where keys that were added in ascending order without gaps have theirs. `None` does not mean that
    /// the table lacks the key.
    #[inline(always)]
    pub fn get_numbered(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Option<Value<'gc>> {
        let (_, entries, index) = self.numbered(mc, key)?;
        Some(entries.get(index + 1))
    }

    /// Overwrites the value of `key` if [`Table::get_numbered`] finds it, and returns whether it did.
    #[inline(always)]
    pub fn set_numbered(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> bool {
        let Some((table, entries, index)) = self.numbered(mc, key) else { return false };
        table.0.props(mc) & !STRICT == 0 && entries.set_without_call(mc, index + 1, value)
    }

    /// Returns whether this arena table uses `shape` (always `false` for unshaped tables),
    /// enabling negative inline-cache checks without hashing.
    #[inline(always)]
    pub fn is_shaped(self, mc: &Mutation<'gc>, shape: Value<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.is_shaped(mc, shape),
            Kept::Record(table) => table.is_shaped(mc, shape),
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
        }
    }

    /// Fast-path lookup checking only `position` by raw value-word equality (no hashing or probing).
    ///
    /// Matches immediate/interned keys (symbols, fixnums, chars, booleans, inline strings) cached
    /// from an earlier [`Table::find`]. Returns `None` on mismatch or if the table rebuilt.
    #[inline]
    pub fn get_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<Value<'gc>> {
        match self.0 {
            Kept::Inside(table) => table.get_at(mc, key, position),
            Kept::Record(table) => table.get_at(mc, key, position),
        }
    }

    /// Like [`Table::get_at`], skipping key comparison when the table's shape matches `shape`.
    #[inline(always)]
    pub fn get_hinted(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, shape: Value<'gc>) -> Option<Value<'gc>> {
        match self.0 {
            Kept::Inside(table) => table.get_hinted(mc, key, position, shape),
            Kept::Record(table) => table.get_hinted(mc, key, position, shape),
        }
    }

    /// Returns where the inline table read of compiled Wasm code finds `key`, which a lookup found at `position`: the word
    /// index of the shape of the object that holds the values (0 for one without a shape) and the position. Returns
    /// `None` if that read would not find `key` there.
    ///
    /// The read checks only the table's shape word. So a shape is returned only if that shape has `key` at `position`. Without a shape, the read
    /// compares the key word of the entry at `position` itself.
    ///
    /// A shape is returned only if it is held as [`crate::gc::Arena::hint_changes`] needs, which costs work for each of its
    /// keys the first time.
    pub fn inline_place(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<Option<(u32, u32)>, Error> {
        let Ok(position_word) = u32::try_from(position) else { return Ok(None) };
        let found = match self.0 {
            Kept::Inside(table) => table.inline_shape(mc, key, position),
            Kept::Record(record) => record.inline_shape(mc, key, position),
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
    /// `None` (see [`Table::inline_place`]). Only a table with a shape that lacks `key` qualifies: the shape fixes
    /// the keys. The key must be one that no collection frees and replaces unnoticed: not
    /// an object, or an interned symbol. The shape must be held as [`crate::gc::Arena::hint_changes`] needs. A strict table never qualifies: such a
    /// read is an error there.
    pub fn inline_absent(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<u32>, Error> {
        let shape = match self.0 {
            Kept::Inside(table) => table.0.shape(mc).map(Shape),
            Kept::Record(record) => record.shape(mc),
        };
        let Some(shape) = shape.filter(|shape| !shape.is_strict(mc)) else { return Ok(None) };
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
    pub fn find_from(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        match self.0 {
            Kept::Inside(table) => Ok(Self::shown(mc, table.find_from(mc, key, position)?)),
            Kept::Record(table) => Ok(Self::shown(mc, table.find_from(mc, key, position)?)),
        }
    }

    /// Looks up `key` and returns `(Place, value)` for inline caching with [`Table::get_hinted`],
    /// [`Table::set_hinted`], [`Table::get_at`], and [`Table::set_at`].
    pub fn find(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<(Place<'gc>, Value<'gc>)>, Error> {
        match self.0 {
            Kept::Inside(table) => Ok(Self::shown(mc, table.find(mc, key)?)),
            Kept::Record(table) => Ok(Self::shown(mc, table.find(mc, key)?)),
        }
    }

    /// Fast-path update at `position` if its key word equals `key` (analogous to [`Table::get_at`]).
    #[inline]
    pub fn set_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, value: Value<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.set_at(mc, key, position, value),
            Kept::Record(table) => table.set_at(mc, key, position, value),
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
        }
    }

    /// Returns whether the table is frozen (rejects all mutations with [`TableError::Immutable`]).
    pub fn is_frozen(self, mc: &Mutation<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.is_frozen(mc),
            Kept::Record(table) => table.is_frozen(mc),
        }
    }

    /// Permanently freezes the table (shallowly; nested tables remain mutable). [`Table::copy`] returns a mutable copy.
    ///
    /// Shaped tables switch to their shape's frozen twin (keeping hinted writes branch-free),
    /// and unshaped tables set the high bit of `live`.
    pub fn freeze(self, mc: &Mutation<'gc>) -> Result<(), OutOfMemory> {
        match self.0 {
            Kept::Inside(table) => table.freeze(mc),
            Kept::Record(table) => table.freeze(mc),
        }
    }

    /// Makes each of `keys` read-only for good. Returns `false`, and changes nothing, if the table lacks one of them.
    pub fn freeze_keys(self, mc: &Mutation<'gc>, keys: &[Value<'gc>]) -> Result<bool, Error> {
        for &key in keys {
            if !self.has(mc, key)? {
                return Ok(false);
            }
        }
        if self.is_frozen(mc) {
            return Ok(true);
        }
        let (table, shape) = match self.0 {
            Kept::Inside(table) => (Some(table), table.0.shape(mc)),
            Kept::Record(record) => (record.own(mc), record.shape(mc).map(|shape| shape.0)),
        };
        if let Some(shape) = shape.map(Shape) {
            let mut rules = shape.rules(mc);
            for &key in keys {
                if let Some(position) = shape.position(mc, key)? {
                    rules.locked |= 1 << position;
                }
            }
            self.put_rules(mc, shape, rules)?;
        } else if let Some(table) = table {
            for &key in keys {
                if let Some((place, _)) = table.find(mc, key)? {
                    table.lock_entry(mc, place.position)?;
                }
            }
        }
        Ok(true)
    }

    /// Seals the table for good: no key can be added or deleted.
    pub fn seal(self, mc: &Mutation<'gc>) -> Result<(), Error> {
        self.put_prop(mc, SEALED)
    }

    /// Makes the table strict for good: reading a key that it lacks is an error.
    pub fn make_strict(self, mc: &Mutation<'gc>) -> Result<(), Error> {
        self.put_prop(mc, STRICT)
    }

    /// Returns whether no key can be added to the table or deleted from it. A frozen table is not sealed for that reason alone.
    pub fn is_sealed(self, mc: &Mutation<'gc>) -> bool {
        self.has_prop(mc, SEALED)
    }

    /// Returns whether reading a key that the table lacks is an error.
    pub fn is_strict(self, mc: &Mutation<'gc>) -> bool {
        self.has_prop(mc, STRICT)
    }

    /// Returns the type of the table, or `None` for a table without one.
    pub fn type_of(self, mc: &Mutation<'gc>) -> Option<Shape<'gc>> {
        self.holders(mc).0?.type_of(mc)
    }

    /// Returns whether the table was made as one of the type `kind`, or of a variant of the enum `kind`.
    #[inline]
    pub fn is_of(self, mc: &Mutation<'gc>, kind: Shape<'gc>) -> bool {
        match self.holders(mc).0 {
            Some(shape) => shape.is_of(mc, kind),
            None => false,
        }
    }

    /// Returns the shape of the table, a twin or not, and the table that a record has grown into or a growable table is.
    fn holders(self, mc: &Mutation<'gc>) -> (Option<Shape<'gc>>, Option<Inside<'gc>>) {
        match self.0 {
            Kept::Inside(table) => (table.0.shape(mc).map(Shape), Some(table)),
            Kept::Record(record) => match record.own(mc) {
                Some(own) => (own.0.shape(mc).map(Shape), Some(own)),
                None => (record.0.shape(mc).map(Shape), None),
            },
        }
    }

    fn has_prop(self, mc: &Mutation<'gc>, prop: u32) -> bool {
        match self.holders(mc) {
            (Some(shape), _) => shape.0.props(mc) & prop != 0,
            (None, Some(table)) => table.0.props(mc) & prop != 0,
            (None, None) => false,
        }
    }

    fn put_prop(self, mc: &Mutation<'gc>, prop: u32) -> Result<(), Error> {
        match self.holders(mc) {
            (Some(shape), _) if shape.0.props(mc) & (prop | TYPED) != 0 => Ok(()),
            (Some(shape), _) => self.put_rules(mc, shape, shape.rules(mc).with(prop)),
            (None, Some(table)) => {
                table.0.set_props(mc, table.0.props(mc) | prop);
                Ok(())
            }
            (None, None) => Ok(()),
        }
    }

    /// Gives the table, whose shape is `shape`, the twin for `rules`. A frozen table stays frozen, also if memory runs out.
    fn put_rules(self, mc: &Mutation<'gc>, shape: Shape<'gc>, rules: Rules) -> Result<(), Error> {
        let frozen = shape.is_frozen(mc);
        let grown = self.holders(mc).1;
        if grown.is_none()
            && let Kept::Record(record) = self.0
            && let Some(mut twin) = shape.with_twin(mc, shape.meta(mc), rules)?
        {
            if frozen {
                twin = twin.frozen(mc)?;
            }
            record.0.set_shape(mc, Some(twin.0));
            return Ok(());
        }
        let mut made = shape.with_rules(mc, rules)?;
        if frozen {
            made = made.frozen(mc)?;
        }
        let table = match (self.0, grown) {
            (_, Some(table)) | (Kept::Inside(table), None) => table,
            (Kept::Record(record), None) => record.keep_shape(mc, shape)?,
        };
        table.0.set_shape(mc, Some(made.0));
        Ok(())
    }

    /// Returns whether `key` is in the table and its value cannot change: the table is frozen, or the key is read-only.
    pub fn is_key_frozen(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, Error> {
        let Some((place, _)) = self.find(mc, key)? else { return Ok(false) };
        if self.is_frozen(mc) {
            return Ok(true);
        }
        Ok(match (place.shape, self.0) {
            (Some(shape), _) => shape.is_locked(mc, place.position),
            (None, Kept::Inside(table)) => table.is_entry_locked(mc, place.position),
            (None, Kept::Record(record)) => record.own(mc).is_some_and(|own| own.is_entry_locked(mc, place.position)),
        })
    }

    /// Returns the table's meta table, or `#f` if it has none.
    pub fn meta(self, mc: &Mutation<'gc>) -> Value<'gc> {
        match self.0 {
            Kept::Inside(table) => table.0.meta(mc),
            Kept::Record(table) => table.meta(mc),
        }
    }

    /// Sets the table's meta table, or clears it with `None`. A frozen table keeps the one it has, and a table with a type the one of the type.
    pub fn set_meta(self, mc: &Mutation<'gc>, meta: Option<Self>) -> Result<(), TableError> {
        let meta = match meta {
            Some(meta) => meta.value(mc),
            None => Value::FALSE,
        };
        if self.is_frozen(mc) || self.type_of(mc).is_some() {
            return Err(TableError::Immutable);
        }
        Ok(self.put_meta(mc, meta)?)
    }

    fn put_meta(self, mc: &Mutation<'gc>, meta: Value<'gc>) -> Result<(), Error> {
        match self.0 {
            Kept::Inside(table) => table.0.set_meta(mc, meta),
            Kept::Record(table) => table.set_meta(mc, meta)?,
        }
        Ok(())
    }

    /// Returns [`TableError::Immutable`] if the table is frozen, or if `key` is read-only in it. A table without either costs no search.
    #[inline(always)]
    fn check_writable(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<(), TableError> {
        if self.is_guarded(mc) && (self.is_frozen(mc) || self.is_key_frozen(mc, key)?) {
            Err(TableError::Immutable)
        } else {
            Ok(())
        }
    }

    /// Returns the error of setting `key` if the table refuses it: as [`Table::check_writable`], and [`TableError::Absent`] if the table is sealed
    /// and lacks the key.
    #[inline(always)]
    fn check_settable(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<(), TableError> {
        if !self.is_guarded(mc) {
            return Ok(());
        }
        self.check_writable(mc, key)?;
        if self.is_sealed(mc) && !self.has(mc, key)? {
            return Err(TableError::Absent);
        }
        Ok(())
    }

    /// Returns whether the table is frozen, is sealed or has a read-only key.
    #[inline(always)]
    fn is_guarded(self, mc: &Mutation<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.is_guarded(mc),
            Kept::Record(table) => table.is_guarded(mc),
        }
    }

    /// Returns whether the table has an entry for `key`.
    #[inline]
    pub fn has(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, Error> {
        match self.0 {
            Kept::Inside(table) => Ok(table.get(mc, key)?.is_some()),
            Kept::Record(table) => Ok(table.get(mc, key)?.is_some()),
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

    /// Like [`Table::set`], returning the entry's [`Place`].
    #[inline(always)]
    pub fn set_finding(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, TableError> {
        self.check_settable(mc, key)?;
        let key = stored(mc, key)?;
        match self.0 {
            Kept::Inside(table) => Ok(table.set(mc, key, value)?),
            Kept::Record(table) => Ok(table.set(mc, key, value)?),
        }
    }

    /// Like [`Table::set_finding`], treating any shape-eligible key (not just symbols) as a field
    /// name so shaped tables keep their shape. Falls back to unshaped mode on [`ShapeError`].
    /// See [`Shape::child`].
    pub fn set_field(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, TableError> {
        self.check_settable(mc, key)?;
        let key = stored(mc, key)?;
        match self.0 {
            Kept::Inside(table) => Ok(table.set_field(mc, key, value)?),
            Kept::Record(table) => Ok(table.set_field(mc, key, value)?),
        }
    }

    /// Removes the entry of `key`. Returns whether the table had one.
    pub fn delete(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, TableError> {
        self.check_writable(mc, key)?;
        if self.is_sealed(mc) {
            return Err(TableError::Immutable);
        }
        match self.0 {
            Kept::Inside(table) => Ok(table.delete(mc, key)?),
            Kept::Record(table) => Ok(table.delete(mc, key)?),
        }
    }

    /// Removes every entry. A sealed table and one with a read-only key refuse, as a frozen one does.
    pub fn clear(self, mc: &Mutation<'gc>) -> Result<(), TableError> {
        if self.is_guarded(mc) {
            return Err(TableError::Immutable);
        }
        match self.0 {
            Kept::Inside(table) => {
                table.clear(mc);
                Ok(())
            }
            Kept::Record(table) => Ok(table.clear(mc)?),
        }
    }

    /// Returns a shallow arena copy of this table that is not frozen, with the same entry order, shape, read-only keys and meta table. It is sealed only
    /// if the table has a type, which the copy has too.
    ///
    /// A shaped copy uses a compact record (like [`Tables::shaped`]).
    pub fn copy(self, mc: &Mutation<'gc>) -> Result<Self, Error> {
        let copy = self.copied(mc)?;
        copy.put_meta(mc, self.meta(mc))?;
        Ok(copy)
    }

    fn copied(self, mc: &Mutation<'gc>) -> Result<Self, Error> {
        let tables = Tables::new(mc);
        // Copies are mutable; `shape()` unwraps any frozen twin.
        if let Some(mut shape) = self.shape(mc) {
            if shape.is_sealed(mc) && shape.type_of(mc).is_none() {
                let rules = shape.rules(mc);
                shape = shape.with_rules(mc, Rules { props: rules.props & !SEALED, ..rules })?;
            }
            return tables.shaped(shape, (0..shape.len(mc)).map(|position| self.held(mc, 2 * position + 1).filter(|&value| value != Value::BROKEN)));
        }
        let copy = tables.inside(self.len(mc))?;
        if self.is_strict(mc) {
            copy.0.set_props(mc, STRICT);
        }
        for (key, value) in self.entries(mc) {
            let place = copy.set(mc, key, value)?;
            if self.is_guarded(mc) && self.is_entry_locked(mc, key)? {
                copy.lock_entry(mc, place.position)?;
            }
        }
        Ok(Self(Kept::Inside(copy)))
    }

    /// Returns whether `key` is read-only in this table without a shape, whether the table is frozen or not.
    fn is_entry_locked(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<bool, Error> {
        let table = match self.0 {
            Kept::Inside(table) => Some(table),
            Kept::Record(record) => record.own(mc),
        };
        let Some(table) = table else { return Ok(false) };
        Ok(table.find(mc, key)?.is_some_and(|(place, _)| table.is_entry_locked(mc, place.position)))
    }

    /// Returns the values of both tables, key by key, if they have a value for each key of one shape.
    pub fn columns(self, mc: &Mutation<'gc>, other: Self) -> Option<Columns<'gc>> {
        let (first, left) = self.column(mc)?;
        let (second, right) = other.column(mc)?;
        if first != second && first.plain(mc) != second.plain(mc) {
            return None;
        }
        let end = first.len(mc);
        if left.len() < end || right.len() < end {
            return None;
        }
        Some(Columns { left, right, at: 0, end })
    }

    /// Returns the shape of the table and its values in the order of the keys, if it has a value for each of them.
    fn column(self, mc: &Mutation<'gc>) -> Option<(Shape<'gc>, Slots<'gc>)> {
        let (shape, live, values) = match self.holders(mc) {
            (Some(shape), Some(table)) => (shape, table.len(mc), table.0.pairs(mc)?.items(mc)),
            (Some(shape), None) => {
                let Kept::Record(record) = self.0 else { return None };
                (shape, record.0.live(mc) as usize, record.0.items(mc))
            }
            (None, _) => return None,
        };
        if live == shape.len(mc) {
            Some((shape, values))
        } else {
            None
        }
    }

    /// Returns an iterator over entries in insertion order.
    pub fn entries(self, mc: &Mutation<'gc>) -> Entries<'gc> {
        match self.0 {
            Kept::Inside(table) => table.entries(mc),
            Kept::Record(table) => table.entries(mc),
        }
    }

    /// Returns raw slot `index` of the alternating `(key, value)` entry array (`Value::BROKEN` for
    /// tombstones), or `None` if out of bounds. Intended for generic
    /// positional traversals such as printers; prefer [`Table::entries`] for normal iteration.
    pub fn held(self, mc: &Mutation<'gc>, index: usize) -> Option<Value<'gc>> {
        match self.0 {
            Kept::Inside(table) => table.held(mc, index),
            Kept::Record(table) => table.held(mc, index),
        }
    }

    /// Returns `true` if a GC evacuation invalidated this table's index (next access will O(n) reindex).
    pub fn is_stale(self, mc: &Mutation<'gc>) -> bool {
        match self.0 {
            Kept::Inside(table) => table.is_stale(mc),
            Kept::Record(table) => table.own(mc).is_some_and(|own| own.is_stale(mc)),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Inside<'gc>(Gc<'gc, objects::Table>);

impl<'gc> Inside<'gc> {
    fn len(self, mc: &Mutation<'gc>) -> usize {
        self.0.live(mc) as usize
    }

    fn is_frozen(self, mc: &Mutation<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(shape) => Shape(shape).is_frozen(mc),
            None => self.0.props(mc) & FROZEN != 0,
        }
    }

    #[inline(always)]
    fn is_guarded(self, mc: &Mutation<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(shape) => Shape(shape).is_guarded(mc),
            None => self.0.props(mc) & !STRICT != 0,
        }
    }

    /// Returns whether the key of entry `entry` is read-only in this table without a shape.
    fn is_entry_locked(self, mc: &Mutation<'gc>, entry: usize) -> bool {
        let Some(bits) = self.0.locks(mc).map(|locks| locks.items(mc)) else { return false };
        entry / 64 < bits.len() && bits.get(entry / 64) >> (entry % 64) & 1 != 0
    }

    /// Makes the key of entry `entry` read-only in this table without a shape.
    fn lock_entry(self, mc: &Mutation<'gc>, entry: usize) -> Result<(), Error> {
        let old = self.0.locks(mc).map(|locks| locks.items(mc));
        let bits = match old {
            Some(bits) if entry / 64 < bits.len() => bits,
            _ => {
                let held = old.map_or(0, |bits| bits.len());
                let grown = objects::TableIndex::new(mc, (entry / 64 + 1).max(2 * held), 0)?;
                let bits = grown.items(mc);
                if let Some(old) = old {
                    for word in 0..held {
                        bits.set(mc, word, old.get(word));
                    }
                }
                self.0.set_locks(mc, Some(grown));
                bits
            }
        };
        bits.set(mc, entry / 64, bits.get(entry / 64) | 1 << (entry % 64));
        self.0.set_props(mc, self.0.props(mc) | LOCKED);
        Ok(())
    }

    /// Gives the bits of the read-only keys the numbers that the first `used` entries of `entries` get when the removed ones among them are dropped.
    /// A read-only key is never removed, so a bit only moves down.
    fn renumber_locks(self, mc: &Mutation<'gc>, entries: Slots<'gc>, used: usize) {
        let Some(bits) = self.0.locks(mc).map(|locks| locks.items(mc)) else { return };
        let mut kept = 0;
        for entry in 0..used.min(64 * bits.len()) {
            if entries.get(2 * entry) == Value::BROKEN {
                continue;
            }
            if self.is_entry_locked(mc, entry) {
                bits.set(mc, entry / 64, bits.get(entry / 64) & !(1 << (entry % 64)));
                bits.set(mc, kept / 64, bits.get(kept / 64) | 1 << (kept % 64));
            }
            kept += 1;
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
            None => self.0.set_props(mc, self.0.props(mc) | FROZEN),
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
        let hashed = hash(mc, key)?;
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
            return shape.key(mc, position) == Some(key) && !shape.is_guarded(mc) && self.replace(mc, position, value);
        }
        let Some(entries) = self.0.pairs(mc).map(|pairs| pairs.items(mc)) else { return false };
        let Some(place) = position.checked_mul(2).filter(|&place| place < entries.len() && entries.get(place) == key) else { return false };
        // Check the properties only after confirming a key match to keep misses cheap.
        if self.0.props(mc) & !STRICT != 0 {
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
        if own.is_guarded(mc) {
            return false;
        }
        // If `shape` is `own`'s child for `key`, transition directly; OOM falls back to the caller's slow path.
        // A twin is for records only, or has read-only keys, which the table lacks, so the table never moves to one here.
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
        let hashed = hash(mc, key)?;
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
        let hashed = hash(mc, key)?;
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
        parts.link_new(mc, hashed.hash, entry);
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
        let hashed = hash(mc, key)?;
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
        let child = match shape.plain(mc).child_absent(mc, key, &hashed) {
            Ok(child) if shape.rules(mc) == Rules::default() => child,
            Ok(child) => child.with_rules(mc, shape.rules(mc))?,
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
        if let Some(shape) = self.0.shape(mc).map(Shape)
            && shape.locked(mc) != 0
        {
            // A read-only key is never removed. The keys before it can be, so its entry gets a lower number than its position.
            let mut kept = 0;
            for position in 0..shape.len(mc) {
                if shape.is_locked(mc, position) {
                    self.lock_entry(mc, kept)?;
                }
                if self.value_at(mc, position).is_some() {
                    kept += 1;
                }
            }
        }
        let mut kept = 0;
        for (key, value) in self.entries(mc) {
            fresh.parts.entries.set(mc, 2 * kept, key);
            fresh.parts.entries.set(mc, 2 * kept + 1, value);
            fresh.parts.link(mc, hash(mc, key)?.hash, kept);
            kept += 1;
        }
        if let Some(shape) = self.0.shape(mc) {
            self.0.set_props(mc, self.0.props(mc) | shape.props(mc));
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
        let hashed = hash(mc, key)?;
        let Some(entry) = parts.find(mc, key, hashed.hash)? else { return Ok(false) };
        // The index slot is kept, so probes continue past it, until a new key takes it. The entry becomes a tombstone, which the next rebuild drops.
        parts.entries.set(mc, 2 * entry, Value::BROKEN);
        parts.entries.set(mc, 2 * entry + 1, Value::BROKEN);
        self.0.set_live(mc, self.0.live(mc) - 1);
        Ok(true)
    }

    /// Clears all entries and resets to an empty unshaped table.
    fn clear(self, mc: &Mutation<'gc>) {
        if let Some(shape) = self.0.shape(mc) {
            self.0.set_props(mc, shape.props(mc));
        }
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
        for entry in 0..self.0.used(mc) as usize {
            let key = old.entries.get(2 * entry);
            if key != Value::BROKEN {
                parts.link(mc, hash(mc, key)?.hash, entry);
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
        let used = self.0.used(mc) as usize;
        let mut kept = 0;
        if let Some(old) = self.parts(mc)
            && self.len(mc) == used
            && let (Some(from), Some(to)) = (old.entries.slice(0..2 * used), fresh.parts.entries.slice(0..2 * used))
        {
            // No entry is deleted, so each keeps its number and its index word.
            to.copy_from(mc, from);
            for word in old.index.words() {
                if word.get() != 0 {
                    link_word(mc, fresh.parts.index, word.get());
                }
            }
            kept = used;
        } else if let Some(old) = self.parts(mc) {
            for entry in 0..used {
                let key = old.entries.get(2 * entry);
                let value = old.entries.get(2 * entry + 1);
                if key == Value::BROKEN || value == Value::BROKEN {
                    continue;
                }
                fresh.parts.entries.set(mc, 2 * kept, key);
                fresh.parts.entries.set(mc, 2 * kept + 1, value);
                fresh.parts.link(mc, hash(mc, key)?.hash, kept);
                kept += 1;
            }
        }
        if let Some(old) = self.parts(mc) {
            self.renumber_locks(mc, old.entries, used);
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
        self.renumber_locks(mc, parts.entries, used);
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
        for entry in 0..kept {
            match hash(mc, parts.entries.get(2 * entry)) {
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
}

/// The values of two tables with the same keys, from [`Table::columns`].
#[derive(Clone, Copy)]
pub struct Columns<'gc> {
    left: Slots<'gc>,
    right: Slots<'gc>,
    at: usize,
    end: usize,
}

impl<'gc> Columns<'gc> {
    /// Returns the next two values that are not the same word, and the number of values passed before them, or `None` for the values if the
    /// rest are the same.
    pub fn next_different(&mut self) -> (usize, Option<(Value<'gc>, Value<'gc>)>) {
        let start = self.at;
        while self.at < self.end {
            let (left, right) = (self.left.get(self.at), self.right.get(self.at));
            self.at += 1;
            if left != right {
                return (self.at - 1 - start, Some((left, right)));
            }
        }
        (self.end - start, None)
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
    /// code (see [`Table::inline_place`]). A record that grew past its shape has those of the table it grew into.
    fn inline_shape(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize) -> Option<(Option<Shape<'gc>>, u32)> {
        let Some(shape) = self.0.shape(mc) else { return self.own(mc)?.inline_shape(mc, key, position) };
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

    #[inline(always)]
    fn is_guarded(self, mc: &Mutation<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(shape) => Shape(shape).is_guarded(mc),
            None => self.own(mc).is_some_and(|own| own.is_guarded(mc)),
        }
    }

    /// Returns the meta table: the one of the shape, or of the table the record grew into.
    fn meta(self, mc: &Mutation<'gc>) -> Value<'gc> {
        match (self.0.shape(mc), self.own(mc)) {
            (Some(shape), _) => Shape(shape).meta(mc),
            (None, Some(own)) => own.0.meta(mc),
            (None, None) => Value::FALSE,
        }
    }

    /// Sets the meta table by moving the record to a twin of its shape. Without a free twin, the record moves to a table that keeps the meta table
    /// in a word of its own.
    fn set_meta(self, mc: &Mutation<'gc>, meta: Value<'gc>) -> Result<(), Error> {
        match (self.0.shape(mc), self.own(mc)) {
            (Some(shape), _) => match Shape(shape).with_twin(mc, meta, Shape(shape).rules(mc))? {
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

    /// Moves the record to an [`Inside`] table with the keys and the rules of `shape`, the record's shape, and with room for one more key.
    fn keep_shape(self, mc: &Mutation<'gc>, shape: Shape<'gc>) -> Result<Inside<'gc>, Error> {
        let table = Tables::new(mc).inside(0)?;
        let count = shape.len(mc);
        let values = table.room_for(mc, count + 1)?;
        let held = self.0.items(mc);
        for position in 0..count.min(held.len()) {
            values.set(mc, position, held.get(position));
        }
        // The meta table moves to the table's own word in `move_to`.
        table.0.set_shape(mc, Some(shape.with_rules(mc, shape.rules(mc))?.0));
        table.0.set_live(mc, self.0.live(mc));
        self.move_to(mc, table);
        Ok(table)
    }

    #[inline(never)]
    fn set_at(self, mc: &Mutation<'gc>, key: Value<'gc>, position: usize, value: Value<'gc>) -> bool {
        match self.0.shape(mc) {
            Some(shape) if Shape(shape).key(mc, position) == Some(key) => !Shape(shape).is_guarded(mc) && self.replace(mc, position, value),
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
            None => {
                let table = Tables::new(mc).inside(0)?;
                if let Some(shape) = self.0.shape(mc) {
                    table.0.set_props(mc, shape.props(mc));
                }
                self.move_to(mc, table);
            }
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
        let shape = self.0.shape(mc).map(Shape);
        if let Some(shape) = shape {
            table.0.set_props(mc, shape.0.props(mc));
        }
        for position in 0..self.0.items(mc).len() {
            if let (Some(shape), Some(value)) = (shape, self.value_at(mc, position))
                && let Some(key) = shape.key(mc, position)
            {
                let place = table.set(mc, key, value)?;
                if shape.is_locked(mc, position) {
                    table.lock_entry(mc, place.position)?;
                }
            }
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
}

/// Scoped table operations for an arena mutation.
#[derive(Clone, Copy)]
pub struct Tables<'a, 'gc> {
    mc: &'a Mutation<'gc>,
}

impl<'a, 'gc> Tables<'a, 'gc> {
    /// Registers the object type of compact shaped tables on `arena`, so that a host can write such tables before Rust makes one.
    pub fn register(arena: &mut Arena) -> Result<(), OutOfMemory> {
        arena.register::<objects::TableRecord>()?;
        arena.register::<objects::Table>()?;
        arena.register::<objects::TableEntries>()
    }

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

    /// Makes a type named `name` whose tables have the keys `keys`. Those at the bits of `mutable` can change. All its tables have the meta table `meta`,
    /// if it has one. Every call makes a new type.
    pub fn make_type(&self, name: string::Str<'gc>, keys: &[Value<'gc>], mutable: u64, meta: Option<Table<'gc>>) -> Result<Shape<'gc>, ShapeError> {
        self.new_type(self.root()?, name, keys, mutable, meta, 0, 0)
    }

    /// Makes an enum named `name`, which has no variants yet. The tables of all its variants have the meta table `meta`, if there is one.
    pub fn make_enum(&self, name: string::Str<'gc>, meta: Option<Table<'gc>>) -> Result<Shape<'gc>, ShapeError> {
        self.new_type(self.root()?, name, &[], 0, meta, ENUM, 0)
    }

    /// Makes a type as [`Tables::make_type`] does, for typed code. See [`Shape::is_checked`].
    pub fn make_checked_type(&self, name: string::Str<'gc>, keys: &[Value<'gc>], mutable: u64, meta: Option<Table<'gc>>) -> Result<Shape<'gc>, ShapeError> {
        self.new_type(self.root()?, name, keys, mutable, meta, CHECKED, 0)
    }

    /// Makes an enum as [`Tables::make_enum`] does, for typed code. See [`Shape::is_checked`].
    pub fn make_checked_enum(&self, name: string::Str<'gc>, meta: Option<Table<'gc>>) -> Result<Shape<'gc>, ShapeError> {
        self.new_type(self.root()?, name, &[], 0, meta, ENUM | CHECKED, 0)
    }

    /// Makes the next variant of the enum `of`: a type named `name` whose tables have the keys `keys`, all read-only.
    pub fn make_variant(&self, of: Shape<'gc>, name: string::Str<'gc>, keys: &[Value<'gc>]) -> Result<Shape<'gc>, ShapeError> {
        let variant = of.0.variant(self.mc);
        let kind = self.new_type(of, name, keys, 0, Table::of(of.0.meta(self.mc)), of.0.props(self.mc) & CHECKED, variant)?;
        of.0.set_variant(self.mc, variant + 1);
        Ok(kind)
    }

    #[allow(clippy::too_many_arguments)]
    fn new_type(&self, parent: Shape<'gc>, name: string::Str<'gc>, keys: &[Value<'gc>], mutable: u64, meta: Option<Table<'gc>>, props: u32, variant: u32) -> Result<Shape<'gc>, ShapeError> {
        let mc = self.mc;
        let plain = self.shape(keys)?.0;
        let key = Symbols::of_arena(mc)?.unique(&Strings::new(mc), name)?.value(mc);
        let mut locked = 0;
        for position in 0..keys.len() {
            locked |= 1 << position;
        }
        let meta = match meta {
            Some(meta) => meta.value(mc),
            None => Value::FALSE,
        };
        let kind = Shape(objects::TableShape::new(mc, plain.index(mc), plain.pairs(mc), plain.count(mc), Some(parent.0), key, None, None, 0, None, None, meta, None, None, locked & !mutable, SEALED | STRICT | TYPED | props, variant)?);
        parent.adopt(mc, kind, hash(mc, key)?.hash)?;
        Ok(kind)
    }

    /// Returns the empty root [`Shape`] for this arena (lazily created and stored on the intern table).
    pub fn root(&self) -> Result<Shape<'gc>, Error> {
        let mc = self.mc;
        let symbols = Symbols::of_arena(mc)?;
        if let Some(root) = symbols.shapes(mc) {
            return Ok(Shape(root));
        }
        let root = objects::TableShape::new(mc, None, None, 0, None, Value::BROKEN, None, None, 0, None, None, Value::FALSE, None, None, 0, 0, 0)?;
        symbols.set_shapes(mc, root);
        Ok(Shape(root))
    }

    /// Allocates a compact shaped table populated from `values` in `shape` key order (`None` leaves
    /// a key absent; excess values are ignored and missing ones remain absent).
    pub fn shaped(&self, shape: Shape<'gc>, values: impl Iterator<Item = Option<Value<'gc>>>) -> Result<Table<'gc>, Error> {
        Ok(Table(Kept::Record(self.record(shape, values)?)))
    }

    /// Does the same as [`Tables::shaped`], but a table of the root shape is not compact, since it will get keys.
    pub fn literal(&self, shape: Shape<'gc>, values: impl Iterator<Item = Option<Value<'gc>>>) -> Result<Table<'gc>, Error> {
        if shape.is_root(self.mc) {
            return self.make();
        }
        self.shaped(shape, values)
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
        let table = objects::Table::new(mc, None, None, 0, STILL, None, Value::FALSE, None, 0, 0)?;
        if entries > 0 {
            let fresh = arrays(mc, entries)?;
            table.set_index(mc, Some(fresh.index));
            table.set_pairs(mc, Some(fresh.entries));
        }
        Ok(Inside(table))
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
        let mut at = tag as usize & mask;
        // Bound probes to one full pass so a corrupted index cannot loop forever.
        for probe in 1..=self.index.len() {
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
            // Most searches end at the first slot, so only the others count.
            if probe % PROBES == 0 {
                mc.spend_work(1)?;
            }
            at = (at + 1) & mask;
        }
        Ok(None)
    }

    /// Inserts `(hash, entry)` into the hash index.
    fn link(self, mc: &Mutation<'gc>, hash: u64, entry: usize) {
        link(mc, self.index, hash, entry);
    }

    /// Inserts `(hash, entry)` for a key that [`Parts::find`] did not find, into the first slot on its probe path that is empty or
    /// names a deleted entry. Without the reuse, deleting and adding one key again and again would lengthen its path each time.
    fn link_new(self, mc: &Mutation<'gc>, hash: u64, entry: usize) {
        let mask = self.index.len().wrapping_sub(1);
        let mut at = (hash >> 32) as usize & mask;
        for _ in 0..self.index.len() {
            let word = self.index.get(at);
            let held = ((word & ENTRY) as usize).wrapping_sub(1);
            if word == 0 || (held < self.room() && self.entries.get(2 * held) == Value::BROKEN) {
                self.index.set(mc, at, hash >> 32 << 32 | (entry as u64 + 1));
                return;
            }
            at = (at + 1) & mask;
        }
    }
}

/// Inserts `(hash, entry)` into the linear-probing `index`.
fn link<'gc>(mc: &Mutation<'gc>, index: Slots<'gc, slot::u64>, hash: u64, entry: usize) {
    link_word(mc, index, hash >> 32 << 32 | (entry as u64 + 1));
}

/// Inserts the index word `word`. Its place depends only on the hash bits that it holds, so a word can move to a larger index
/// without its key.
fn link_word<'gc>(mc: &Mutation<'gc>, index: Slots<'gc, slot::u64>, word: u64) {
    let mask = index.len().wrapping_sub(1);
    let mut at = (word >> 32) as usize & mask;
    for _ in 0..index.len() {
        if index.get(at) == 0 {
            index.set(mc, at, word);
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

/// Returns the arena's hash seed, which every table and shape uses.
#[inline]
fn seed(mc: &Mutation<'_>) -> Result<u64, Error> {
    Ok(Symbols::of_arena(mc)?.seed(mc))
}

/// Hashes `key` consistently with [`same`].
#[inline]
fn hash<'gc>(mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Hashed, Error> {
    // Equal inline strings have equal words, and a text that fits one is never in another form.
    if key.is_fixnum() || key.to_bits() & crate::gc::TAG == crate::gc::INLINE_STRING {
        return Ok(Hashed { hash: mix(key.to_bits() ^ seed(mc)?), by_place: false });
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
    hash_other(mc, key)
}

/// Out-of-line hash path for numbers (by value), external refs (by kind and number), and other values (by word).
#[inline(never)]
fn hash_other<'gc>(mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Hashed, Error> {
    let seed = seed(mc)?;
    let nums = Nums::new(mc);
    if let Some(number) = nums.number(key) {
        nums.charge_hash(number)?;
        let mut state = Mixer(seed);
        Complexes(&nums).hash(number, &mut state);
        return Ok(Hashed { hash: state.finish(), by_place: false });
    }
    if let Some(external) = ExternalRef::of(key) {
        return Ok(Hashed { hash: mix(external.hash(mc) ^ seed ^ EXTERNAL), by_place: false });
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
    let product = u128::from(word) * u128::from(MULTIPLIER);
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
