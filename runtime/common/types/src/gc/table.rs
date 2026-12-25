//! Open-addressed hash tables in the GC arena using linear probing.
//!
//! Each table splits storage into two arrays: a `u64` probe-key array (storing `hash | 1`,
//! with `0` marking empty slots) so probes scan words before touching entries, and an entry
//! array whose layout is determined by [`Kind`]: [`Strong`], [`Ephemerons`], or [`WeakObjects`].
//!
//! Removed or dead entries become tombstones that retain their probe key until rebuild so probe
//! chains stay intact; subsequent insertions reuse tombstones. Tables rebuild at 75% load
//! (including tombstones) and resize to <= 50% load.
//!
//! Callers supply hashes, which must remain stable while entries are live. Identity tables
//! ([`Table::new_eq`]) hash values by their raw bits and rehash lazily after GC evacuations.

use std::marker::PhantomData;

use crate::gc::raw::Raw;
use crate::gc::slot;
use crate::gc::{Desc, Gc, Items, Mutation, Object, ObjectGroup, OutOfMemory, Slots, Value};

#[cfg(test)]
#[path = "tests/table.rs"]
mod tests;

/// Built-in collector containers.
#[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
#[group(base = 2)]
pub enum Containers<'gc> {
    TableHead(Gc<'gc, TableHead>),
    Keys(Gc<'gc, Keys>),
    Pairs(Gc<'gc, Pairs>),
    EphemeronPairs(Gc<'gc, EphemeronPairs>),
}

/// Table header referencing the probe-key array (`keys`) and entry array (`buf`).
/// `used` counts non-empty slots (including tombstones); for identity tables, `epoch`
/// records the evacuation count at the last rehash.
#[derive(Object)]
pub struct TableHead {
    keys: slot::Member<Keys>,
    buf: slot::Value,
    used: u64,
    epoch: u64,
}

/// Probe keys (`hash | 1`); `0` marks an unused slot.
#[derive(Object)]
#[items(u64)]
pub struct Keys;

/// Strong table entries as `(key, value)` pairs; unused/removed slots hold `Value::BROKEN`.
#[derive(Object)]
#[items(slot::Value)]
pub struct Pairs;

#[derive(Object)]
#[items(slot::Ephemeron)]
pub struct EphemeronPairs;

/// Minimum slot count once a table allocates its backing arrays.
const MIN_SLOTS: usize = 8;
/// Sentinel `epoch` marking a non-identity table (uses caller-supplied hashes).
const NOT_EQ: u64 = u64::MAX;

mod sealed {
    pub trait Sealed {}
}

/// Entry storage mode for a [`Table`] (strong, ephemeron, or weak).
pub trait Kind: sealed::Sealed + 'static {
    type Entry<'gc>: Copy;
    #[doc(hidden)]
    type Buf: Object;

    #[doc(hidden)]
    fn alloc<'gc>(mc: &Mutation<'gc>, slots: usize) -> Result<Gc<'gc, Self::Buf>, OutOfMemory>;

    /// Returns the entry at `index`, or `None` if removed or collected.
    #[doc(hidden)]
    fn entry<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, Self::Buf>, index: usize) -> Option<Self::Entry<'gc>>;

    #[doc(hidden)]
    fn set<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, Self::Buf>, index: usize, entry: Self::Entry<'gc>);

    #[doc(hidden)]
    fn kill<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, Self::Buf>, index: usize);

    /// Returns the value hashed by identity tables for `entry`.
    #[doc(hidden)]
    fn identity<'gc>(mc: &Mutation<'gc>, entry: Self::Entry<'gc>) -> Value<'gc>;
}

/// Strong table kind: retains both keys and values.
pub struct Strong;

/// Ephemeron table kind: values stay alive only while their keys are otherwise reachable.
pub struct Ephemerons;

/// Weak table kind holding objects of type `U`; entries clear when their object is collected (used by symbol tables).
pub struct WeakObjects<U>(PhantomData<fn() -> U>);

/// Entry array for a `WeakObjects` table.
#[doc(hidden)]
pub struct WeakSlots<U>(PhantomData<fn() -> U>);

impl<U: Object> Object for WeakSlots<U> {
    const DESC: Desc = Desc::layout::<Self>(&[], Items::Weaks);
}

impl sealed::Sealed for Strong {}

impl Kind for Strong {
    type Entry<'gc> = (Value<'gc>, Value<'gc>);
    type Buf = Pairs;

    fn alloc<'gc>(mc: &Mutation<'gc>, slots: usize) -> Result<Gc<'gc, Pairs>, OutOfMemory> {
        Pairs::new(mc, 2 * slots, Value::BROKEN)
    }

    #[inline]
    fn entry<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, Pairs>, index: usize) -> Option<Self::Entry<'gc>> {
        let items = buf.items(mc);
        let key = items.get(2 * index);
        if key != Value::BROKEN {
            Some((key, items.get(2 * index + 1)))
        } else {
            None
        }
    }

    #[inline]
    fn set<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, Pairs>, index: usize, (key, value): Self::Entry<'gc>) {
        let items = buf.items(mc);
        items.set(mc, 2 * index, key);
        items.set(mc, 2 * index + 1, value);
    }

    fn kill<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, Pairs>, index: usize) {
        Self::set(mc, buf, index, (Value::BROKEN, Value::BROKEN));
    }

    fn identity<'gc>(_: &Mutation<'gc>, (key, _): Self::Entry<'gc>) -> Value<'gc> {
        key
    }
}

impl sealed::Sealed for Ephemerons {}

impl Kind for Ephemerons {
    type Entry<'gc> = (Value<'gc>, Value<'gc>);
    type Buf = EphemeronPairs;

    fn alloc<'gc>(mc: &Mutation<'gc>, slots: usize) -> Result<Gc<'gc, EphemeronPairs>, OutOfMemory> {
        EphemeronPairs::new(mc, slots)
    }

    #[inline]
    fn entry<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, EphemeronPairs>, index: usize) -> Option<Self::Entry<'gc>> {
        buf.entry(mc, index)
    }

    #[inline]
    fn set<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, EphemeronPairs>, index: usize, (key, value): Self::Entry<'gc>) {
        buf.set_entry(mc, index, key, value);
    }

    fn kill<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, EphemeronPairs>, index: usize) {
        buf.set_entry(mc, index, Value::BROKEN, Value::BROKEN);
    }

    fn identity<'gc>(_: &Mutation<'gc>, (key, _): Self::Entry<'gc>) -> Value<'gc> {
        key
    }
}

impl<U: Object> sealed::Sealed for WeakObjects<U> {}

impl<U: Object> Kind for WeakObjects<U> {
    type Entry<'gc> = Gc<'gc, U>;
    type Buf = WeakSlots<U>;

    fn alloc<'gc>(mc: &Mutation<'gc>, slots: usize) -> Result<Gc<'gc, WeakSlots<U>>, OutOfMemory> {
        mc.alloc_items::<WeakSlots<U>, 0>([], slots, Value::from_bits(0))
    }

    #[inline]
    fn entry<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, WeakSlots<U>>, index: usize) -> Option<Gc<'gc, U>> {
        buf.item_slots::<slot::Weak<U>>(mc).get(index)
    }

    #[inline]
    fn set<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, WeakSlots<U>>, index: usize, entry: Gc<'gc, U>) {
        buf.item_slots::<slot::Weak<U>>(mc).set(mc, index, Some(entry));
    }

    fn kill<'gc>(mc: &Mutation<'gc>, buf: Gc<'gc, WeakSlots<U>>, index: usize) {
        buf.item_slots::<slot::Weak<U>>(mc).set(mc, index, None);
    }

    fn identity<'gc>(mc: &Mutation<'gc>, entry: Gc<'gc, U>) -> Value<'gc> {
        Value::object(mc, entry)
    }
}

/// Computes an identity hash from `value`'s raw bits (not object contents).
#[inline]
pub fn eq_hash(value: Value<'_>) -> u64 {
    let product = value.to_bits().wrapping_mul(0x9E37_79B9_7F4A_7C15);
    product ^ product >> 29
}

/// Result of probing for a key.
enum Probe<E> {
    Found(usize, E),
    /// Key not found; carries the first reusable tombstone or empty slot on the probe path, if any.
    Missing(Option<usize>),
}

/// A hash table of kind `K`.
pub struct Table<'gc, K> {
    head: Gc<'gc, TableHead>,
    _marker: PhantomData<fn() -> K>,
}

impl<K> Clone for Table<'_, K> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K> Copy for Table<'_, K> {}

impl<'gc, K: Kind> Table<'gc, K> {
    /// Creates an empty table that uses hashes computed by the caller.
    pub fn new(mc: &Mutation<'gc>) -> Result<Self, OutOfMemory> {
        Ok(Self::of(TableHead::new(mc, None, Value::FALSE, 0, NOT_EQ)?))
    }

    /// Creates an empty identity table. Use it through the `_eq` methods, which hash with [`eq_hash`].
    pub fn new_eq(mc: &Mutation<'gc>) -> Result<Self, OutOfMemory> {
        Ok(Self::of(TableHead::new(mc, None, Value::FALSE, 0, mc.heap.m.evacuations.get())?))
    }

    /// Wraps `head` as a `Table<K>`. Reads as empty if `K` does not match the table's actual kind.
    pub fn of(head: Gc<'gc, TableHead>) -> Self {
        Self { head, _marker: PhantomData }
    }

    pub fn head(self) -> Gc<'gc, TableHead> {
        self.head
    }

    fn parts(self, mc: &Mutation<'gc>) -> Option<(Slots<'gc, slot::u64>, Gc<'gc, K::Buf>)> {
        let keys = self.head.keys(mc)?.items(mc);
        let buf = self.head.buf(mc).downcast::<K::Buf>(mc)?;
        Some((keys, buf))
    }

    /// Returns the number of slots, used or not.
    pub fn capacity(self, mc: &Mutation<'gc>) -> usize {
        self.parts(mc).map_or(0, |(keys, _)| keys.len())
    }

    /// Returns the number of live entries. This takes a pass over all the slots.
    pub fn count(self, mc: &Mutation<'gc>) -> usize {
        self.entries(mc).count()
    }

    /// Returns the live entries, in slot order. Inserting while iterating may skip or repeat some entries.
    pub fn entries<'m>(self, mc: &'m Mutation<'gc>) -> impl Iterator<Item = K::Entry<'gc>> + use<'m, 'gc, K> {
        let parts = self.parts(mc);
        let len = parts.map_or(0, |(keys, _)| keys.len());
        (0..len).filter_map(move |i| {
            let (keys, buf) = parts?;
            if keys.get(i) == 0 {
                None
            } else {
                K::entry(mc, buf, i)
            }
        })
    }

    /// Returns the live entry with `hash` matching `same`, if present.
    pub fn find<E>(
        self,
        mc: &Mutation<'gc>,
        hash: u64,
        same: impl FnMut(K::Entry<'gc>) -> Result<bool, E>,
    ) -> Result<Option<K::Entry<'gc>>, E> {
        Ok(match self.probe(mc, key_of(hash), same)? {
            Probe::Found(_, entry) => Some(entry),
            Probe::Missing(_) => None,
        })
    }

    /// Returns the live entry with `hash` matching `same`, or inserts and returns `make()`.
    /// Neither callback may mutate the table.
    pub fn find_or_insert<E: From<OutOfMemory>>(
        self,
        mc: &Mutation<'gc>,
        hash: u64,
        same: impl FnMut(K::Entry<'gc>) -> Result<bool, E>,
        make: impl FnOnce() -> Result<K::Entry<'gc>, E>,
    ) -> Result<K::Entry<'gc>, E> {
        let key = key_of(hash);
        match self.probe(mc, key, same)? {
            Probe::Found(_, entry) => Ok(entry),
            Probe::Missing(free) => {
                let entry = make()?;
                self.put(mc, key, free, entry)?;
                Ok(entry)
            }
        }
    }

    /// Removes and returns the live entry with `hash` matching `same`, if present.
    pub fn remove<E>(
        self,
        mc: &Mutation<'gc>,
        hash: u64,
        same: impl FnMut(K::Entry<'gc>) -> Result<bool, E>,
    ) -> Result<Option<K::Entry<'gc>>, E> {
        match self.probe(mc, key_of(hash), same)? {
            Probe::Found(index, entry) => {
                if let Some((_, buf)) = self.parts(mc) {
                    K::kill(mc, buf, index);
                }
                Ok(Some(entry))
            }
            Probe::Missing(_) => Ok(None),
        }
    }

    /// Linearly probes from `key`'s home slot, bounding to one full pass so corrupted tables cannot loop.
    #[inline]
    fn probe<E>(
        self,
        mc: &Mutation<'gc>,
        key: u64,
        mut same: impl FnMut(K::Entry<'gc>) -> Result<bool, E>,
    ) -> Result<Probe<K::Entry<'gc>>, E> {
        let Some((keys, buf)) = self.parts(mc) else { return Ok(Probe::Missing(None)) };
        let mask = keys.len().wrapping_sub(1);
        let mut index = home(key, mask);
        let mut free = None;
        for _ in 0..keys.len() {
            match keys.get(index) {
                0 => return Ok(Probe::Missing(free.or(Some(index)))),
                stored if stored == key => match K::entry(mc, buf, index) {
                    Some(entry) if same(entry)? => return Ok(Probe::Found(index, entry)),
                    Some(_) => {}
                    None => free = free.or(Some(index)),
                },
                _ if free.is_none() && K::entry(mc, buf, index).is_none() => free = Some(index),
                _ => {}
            }
            index = (index + 1) & mask;
        }
        Ok(Probe::Missing(free))
    }

    /// Inserts `entry` into `free`, rebuilding first if `free` is `None` or if using a fresh slot would exceed 75% load.
    fn put(self, mc: &Mutation<'gc>, key: u64, free: Option<usize>, entry: K::Entry<'gc>) -> Result<(), OutOfMemory> {
        let used = self.head.used(mc) as usize;
        let capacity = self.capacity(mc);
        let reused = free.zip(self.parts(mc)).is_some_and(|(index, (keys, _))| keys.get(index) != 0);
        let index = match free {
            Some(index) if reused => index,
            Some(index) if (used + 1) * 4 <= capacity * 3 => {
                self.head.set_used(mc, used as u64 + 1);
                index
            }
            _ => {
                self.rebuild(mc, false)?;
                self.head.set_used(mc, self.head.used(mc) + 1);
                self.unused_slot(mc, key).ok_or_else(|| mc.out_of_memory())?
            }
        };
        if let Some((keys, buf)) = self.parts(mc) {
            keys.set(mc, index, key);
            K::set(mc, buf, index, entry);
        }
        Ok(())
    }

    fn unused_slot(self, mc: &Mutation<'gc>, key: u64) -> Option<usize> {
        let (keys, _) = self.parts(mc)?;
        let mask = keys.len().wrapping_sub(1);
        let mut index = home(key, mask);
        for _ in 0..keys.len() {
            if keys.get(index) == 0 {
                return Some(index);
            }
            index = (index + 1) & mask;
        }
        None
    }

    /// Rebuilds into fresh arrays at <= 50% load (leaving room for one more entry), recomputing identity hashes when `rehash` is true.
    fn rebuild(self, mc: &Mutation<'gc>, rehash: bool) -> Result<(), OutOfMemory> {
        let old = self.parts(mc);
        let live = self.count(mc);
        let len = (2 * (live + 1)).next_power_of_two().max(MIN_SLOTS);
        let keys = Keys::new(mc, len, 0)?;
        let buf = K::alloc(mc, len)?;
        self.head.set_keys(mc, Some(keys));
        self.head.set_buf(mc, Value::object(mc, buf));
        self.head.set_used(mc, live as u64);
        let Some((old_keys, old_buf)) = old else { return Ok(()) };
        for j in 0..old_keys.len() {
            if old_keys.get(j) == 0 {
                continue;
            }
            let Some(entry) = K::entry(mc, old_buf, j) else { continue };
            let key = if rehash {
                key_of(eq_hash(K::identity(mc, entry)))
            } else {
                old_keys.get(j)
            };
            if let Some(index) = self.unused_slot(mc, key) {
                keys.items(mc).set(mc, index, key);
                K::set(mc, buf, index, entry);
            }
        }
        Ok(())
    }

    /// Rehashes an identity table if an evacuation occurred since its last rehash.
    #[inline]
    fn rehashed(self, mc: &Mutation<'gc>) -> Result<(), OutOfMemory> {
        let now = mc.heap.m.evacuations.get();
        let epoch = self.head.epoch(mc);
        if epoch != NOT_EQ && epoch != now {
            if self.parts(mc).is_some() {
                self.rebuild(mc, true)?;
            }
            self.head.set_epoch(mc, now);
        }
        Ok(())
    }
}

/// Map operations for tables with `(key, value)` entries.
impl<'gc, K: for<'a> Kind<Entry<'a> = (Value<'a>, Value<'a>)>> Table<'gc, K> {
    /// Returns the value for the live entry with `hash` matching `same`.
    pub fn get<E>(
        self,
        mc: &Mutation<'gc>,
        hash: u64,
        mut same: impl FnMut(Value<'gc>) -> Result<bool, E>,
    ) -> Result<Option<Value<'gc>>, E> {
        Ok(self.find(mc, hash, |(key, _)| same(key))?.map(|(_, value)| value))
    }

    /// Updates the value for the live entry with `hash` matching `same` (returning the previous value),
    /// or inserts `(key, value)` and returns `None`.
    pub fn insert<E: From<OutOfMemory>>(
        self,
        mc: &Mutation<'gc>,
        hash: u64,
        mut same: impl FnMut(Value<'gc>) -> Result<bool, E>,
        key: Value<'gc>,
        value: Value<'gc>,
    ) -> Result<Option<Value<'gc>>, E> {
        let key_word = key_of(hash);
        match self.probe(mc, key_word, |(old, _)| same(old))? {
            Probe::Found(index, (old_key, old)) => {
                if let Some((_, buf)) = self.parts(mc) {
                    K::set(mc, buf, index, (old_key, value));
                }
                Ok(Some(old))
            }
            Probe::Missing(free) => {
                self.put(mc, key_word, free, (key, value))?;
                Ok(None)
            }
        }
    }

    /// Returns the value for `key` in an identity table.
    pub fn get_eq(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, OutOfMemory> {
        self.rehashed(mc)?;
        self.get(mc, eq_hash(key), |candidate| Ok(candidate == key))
    }

    /// Sets the value for `key` in an identity table, and returns the value it replaced.
    pub fn insert_eq(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Option<Value<'gc>>, OutOfMemory> {
        self.rehashed(mc)?;
        self.insert(mc, eq_hash(key), |candidate| Ok(candidate == key), key, value)
    }

    /// Removes the entry for `key` from an identity table, and returns its value.
    pub fn remove_eq(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, OutOfMemory> {
        self.rehashed(mc)?;
        Ok(self.remove(mc, eq_hash(key), |(candidate, _)| Ok::<_, OutOfMemory>(candidate == key))?.map(|(_, value)| value))
    }
}

#[cfg(test)]
impl<'gc, U: Object> Table<'gc, WeakObjects<U>> {
    /// Adds `object` to an identity table, unless the table already holds it.
    pub fn insert_eq(self, mc: &Mutation<'gc>, object: Gc<'gc, U>) -> Result<(), OutOfMemory> {
        self.rehashed(mc)?;
        let hash = eq_hash(Value::object(mc, object));
        self.find_or_insert(mc, hash, |candidate| Ok(candidate == object), || Ok(object)).map(drop)
    }

    /// Returns whether an identity table holds `object`.
    pub fn contains_eq(self, mc: &Mutation<'gc>, object: Gc<'gc, U>) -> Result<bool, OutOfMemory> {
        self.rehashed(mc)?;
        let hash = eq_hash(Value::object(mc, object));
        Ok(self.find(mc, hash, |candidate| Ok::<_, OutOfMemory>(candidate == object))?.is_some())
    }
}

/// Returns the probe key for `hash`. A probe key of 0 means an unused slot, so the low bit is always set.
fn key_of(hash: u64) -> u64 {
    hash | 1
}

/// Returns the slot where probes for `key` start. The low bit of `key` is always set, so it is shifted out.
fn home(key: u64, mask: usize) -> usize {
    (key >> 1) as usize & mask
}
