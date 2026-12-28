//! Interned symbols and keywords.
//!
//! [`string::intern`] keeps one symbol per name, so symbols compare equal iff they are the same
//! object. The intern table holds symbols weakly so unreferenced symbols can be collected;
//! re-interning the same name creates a new symbol. Keywords (`#:name`) are weakly interned the
//! same way, one per symbol.
//!
//! Uninterned symbols (created via [`Symbols::unique`], as in `gensym`) are equal only to
//! themselves:
//!
//! - They key tables by identity, like interned symbols.
//! - They print as their name; reading that text produces the interned symbol.

use std::hash::{BuildHasher, RandomState};

use crate::Error;
use crate::gc::table::{Table as GcTable, WeakObjects};
use crate::gc::{Gc, Mutation, OutOfMemory, Value};
use crate::objects::{self, Data, InternedFields, KeywordFields, SymFields};
use crate::string::{self, Str, Strings, Table};

#[cfg(test)]
#[path = "tests/symbol.rs"]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Symbol<'gc>(Gc<'gc, objects::Sym>);

impl<'gc> Symbol<'gc> {
    #[inline]
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::Sym(sym)) => Some(Self(sym)),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        Value::object(mc, self.0)
    }

    /// Returns the symbol's name, which is a flat string.
    pub fn name(self, mc: &Mutation<'gc>) -> Str<'gc> {
        Strings::new(mc).string(self.0.name(mc)).expect("a symbol's name is a string")
    }

    /// Returns the cached name hash (seeded by the intern table), or a unique per-arena word for uninterned symbols.
    pub fn hash(self, mc: &Mutation<'gc>) -> u64 {
        self.0.hash(mc)
    }

    /// Returns whether the symbol is interned (`false` for [`Symbols::unique`] symbols).
    #[inline]
    pub fn is_interned(self, mc: &Mutation<'gc>) -> bool {
        self.0.hash(mc) & UNIQUE == 0
    }

    /// Returns whether the symbol was made by [`Symbols::inherited_key`].
    #[inline]
    pub fn is_inherited(self, mc: &Mutation<'gc>) -> bool {
        self.0.hash(mc) & (UNIQUE | INHERITED) == UNIQUE | INHERITED
    }
}

/// A keyword. Keywords are interned, so two keywords are equal exactly when they are the same object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Keyword<'gc>(Gc<'gc, objects::Keyword>);

impl<'gc> Keyword<'gc> {
    #[inline]
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::Keyword(keyword)) => Some(Self(keyword)),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        Value::object(mc, self.0)
    }

    /// Returns the underlying symbol for this keyword.
    pub fn symbol(self, mc: &Mutation<'gc>) -> Symbol<'gc> {
        Symbol(self.0.symbol(mc).expect("a keyword has its symbol"))
    }
}

/// Per-arena intern table for symbols, keywords, and strings ([`string::intern`] drives probing).
/// Held alive by the arena so each name maps to a single symbol everywhere.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Symbols<'gc>(Gc<'gc, objects::Interned>);

impl<'gc> Symbols<'gc> {
    /// Returns the arena's intern table, creating it with a hash seed of its own if not yet initialized. The seed is random only on
    /// targets where [`RandomState`] is, so the Wasm runtime calls [`Symbols::with_seed`] first.
    #[inline]
    pub fn of_arena(mc: &Mutation<'gc>) -> Result<Self, OutOfMemory> {
        // Avoid constructing `RandomState` on the hot path when the table already exists.
        if let Some(symbols) = Self::of(Value::from_bits(mc.interned().get())) {
            return Ok(symbols);
        }
        Self::with_seed(mc, RandomState::new().hash_one(0u8))
    }

    /// Returns the arena's intern table, creating it with `seed` if not yet initialized.
    pub fn with_seed(mc: &Mutation<'gc>, seed: u64) -> Result<Self, OutOfMemory> {
        if let Some(symbols) = Self::of(Value::from_bits(mc.interned().get())) {
            return Ok(symbols);
        }
        let table = GcTable::<WeakObjects<objects::Sym>>::new(mc)?;
        let keywords = GcTable::<WeakObjects<objects::Keyword>>::new(mc)?;
        let symbols = Self(objects::Interned::new(mc, seed, Some(table.head()), Some(keywords.head()), None, None, 0, 0, Value::VOID)?);
        mc.interned().set(symbols.value(mc).to_bits());
        Ok(symbols)
    }

    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::Interned(interned)) => Some(Self(interned)),
            _ => None,
        }
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        Value::object(mc, self.0)
    }

    /// Returns the root of the arena's [`crate::table::Shape`] tree, if initialized.
    pub(crate) fn shapes(self, mc: &Mutation<'gc>) -> Option<Gc<'gc, objects::TableShape>> {
        self.0.shapes(mc)
    }

    pub(crate) fn set_shapes(self, mc: &Mutation<'gc>, root: Gc<'gc, objects::TableShape>) {
        self.0.set_shapes(mc, Some(root));
    }

    /// Returns the interned-string table slots, or `None` if unallocated.
    #[inline]
    pub(crate) fn strings(self, mc: &Mutation<'gc>) -> Option<Gc<'gc, objects::InternSlots>> {
        self.0.strings(mc)
    }

    /// Replaces the interned-string table array with `slots` and sets the used-slot count to `used`.
    pub(crate) fn set_strings(self, mc: &Mutation<'gc>, slots: Gc<'gc, objects::InternSlots>, used: usize) {
        self.0.set_strings(mc, Some(slots));
        self.0.set_used(mc, used as u64);
    }

    /// Returns the count of slots in the interned-string table used since its last rebuild (including tombstones).
    #[inline]
    pub(crate) fn strings_used(self, mc: &Mutation<'gc>) -> usize {
        self.0.used(mc) as usize
    }

    /// Increments the used-slot count of the interned-string table.
    pub(crate) fn count_string(self, mc: &Mutation<'gc>) {
        self.0.set_used(mc, self.0.used(mc) + 1);
    }

    /// Returns the hash seed for this intern table.
    #[inline]
    pub fn seed(self, mc: &Mutation<'gc>) -> u64 {
        self.0.seed(mc)
    }

    /// Returns the hash that the interned symbol named `name` has in this arena, whether or not there is such a symbol. A caller
    /// can look for a name by it without making the symbol.
    pub fn hash_of_str(self, mc: &Mutation<'gc>, name: &str) -> u64 {
        string::hash_str(name, self.seed(mc)) & !UNIQUE
    }

    pub fn intern(self, strings: &Strings<'_, 'gc>, name: Str<'gc>) -> Result<Symbol<'gc>, Error> {
        string::intern(strings, &self.interner(strings), name).map(Symbol)
    }

    /// Returns the interned symbol for `name`, allocating a string only if the symbol is new.
    #[inline]
    pub fn intern_str(self, strings: &Strings<'_, 'gc>, name: &str) -> Result<Symbol<'gc>, Error> {
        string::intern_str(strings, &self.interner(strings), name).map(Symbol)
    }

    /// Returns the strongly-held VM cache value stored in the intern table (default `Value::VOID`).
    #[inline]
    pub fn kept(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.0.kept(mc)
    }

    /// Sets the value returned by [`Symbols::kept`].
    pub fn set_kept(self, mc: &Mutation<'gc>, value: Value<'gc>) {
        self.0.set_kept(mc, value);
    }

    /// Returns the ID that will be assigned to the next [`Symbols::unique`] symbol (used by `gensym`).
    pub fn next_unique(self, mc: &Mutation<'gc>) -> u64 {
        self.0.uniques(mc) + 1
    }

    /// Creates an uninterned symbol named `name`, distinct from all other symbols. See the [module docs](self).
    pub fn unique(self, strings: &Strings<'_, 'gc>, name: Str<'gc>) -> Result<Symbol<'gc>, Error> {
        self.uninterned(strings, name, UNIQUE)
    }

    /// Creates an uninterned symbol named `name` that is a key of inherited continuation marks: a new coroutine starts with the
    /// marks for such keys that are in effect where it is made.
    pub fn inherited_key(self, strings: &Strings<'_, 'gc>, name: Str<'gc>) -> Result<Symbol<'gc>, Error> {
        self.uninterned(strings, name, UNIQUE | INHERITED)
    }

    fn uninterned(self, strings: &Strings<'_, 'gc>, name: Str<'gc>, flags: u64) -> Result<Symbol<'gc>, Error> {
        let mc = strings.mutation();
        let name = string::Host::known(strings, name).unwrap_or(name);
        let number = self.next_unique(mc);
        self.0.set_uniques(mc, number);
        // Uninterned symbols are never looked up by name, so store their unique ID in the hash slot.
        Ok(Symbol(objects::Sym::new(mc, name.value(), flags | number)?))
    }

    /// Like [`Symbols::unique`], taking a `&str` name.
    pub fn unique_str(self, strings: &Strings<'_, 'gc>, name: &str) -> Result<Symbol<'gc>, Error> {
        self.unique(strings, string::from_str(strings, name)?)
    }

    /// Returns the interned keyword for `symbol`, creating it if absent.
    pub fn keyword(self, mc: &Mutation<'gc>, symbol: Symbol<'gc>) -> Result<Keyword<'gc>, OutOfMemory> {
        let table = GcTable::<WeakObjects<objects::Keyword>>::of(self.0.keywords(mc).expect("an intern table has its keywords"));
        table
            .find_or_insert(
                mc,
                symbol.hash(mc),
                |keyword: Gc<'gc, objects::Keyword>| Ok::<_, OutOfMemory>(keyword.symbol(mc) == Some(symbol.0)),
                || objects::Keyword::new(mc, Some(symbol.0)),
            )
            .map(Keyword)
    }

    #[inline]
    fn interner<'a>(self, strings: &Strings<'a, 'gc>) -> Interner<'a, 'gc> {
        let mc = strings.mutation();
        let table = GcTable::of(self.0.table(mc).expect("an intern table has its table"));
        Interner { mc, seed: self.0.seed(mc), table }
    }

    #[cfg(test)]
    fn capacity(self, mc: &Mutation<'gc>) -> usize {
        self.interner(&Strings::new(mc)).table.capacity(mc)
    }
}

/// Returns the number of GC objects owned by the arena's intern record, for tests counting live objects.
#[cfg(test)]
pub(crate) fn objects_of(mc: &Mutation<'_>) -> usize {
    let Some(symbols) = Symbols::of(Value::from_bits(mc.interned().get())) else { return 0 };
    // A table head is 1 object, plus 2 backing arrays once allocated.
    fn objects<'gc, U: crate::gc::Object>(mc: &Mutation<'gc>, head: Option<Gc<'gc, crate::gc::table::TableHead>>) -> usize {
        match head {
            Some(head) if GcTable::<WeakObjects<U>>::of(head).capacity(mc) > 0 => 3,
            Some(_) => 1,
            None => 0,
        }
    }
    // The interned-string table is a single array.
    1 + objects::<objects::Sym>(mc, symbols.0.table(mc)) + objects::<objects::Keyword>(mc, symbols.0.keywords(mc)) + usize::from(symbols.0.strings(mc).is_some())
}

/// High bit in `Sym::hash` marking an uninterned symbol; the remaining bits hold its unique ID.
const UNIQUE: u64 = 1 << 63;
/// Bit in `Sym::hash` of an uninterned symbol that is a key of inherited marks. In an interned symbol it is part of the name hash.
const INHERITED: u64 = 1 << 62;

/// Private [`Table`] adapter so only interning can mutate the symbol table.
struct Interner<'a, 'gc> {
    mc: &'a Mutation<'gc>,
    seed: u64,
    table: GcTable<'gc, WeakObjects<objects::Sym>>,
}

impl<'gc> Table<Strings<'_, 'gc>> for Interner<'_, 'gc> {
    type Entry = Gc<'gc, objects::Sym>;

    fn seed(&self) -> u64 {
        self.seed
    }

    #[inline]
    fn find_or_insert(
        &self,
        _: &Strings<'_, 'gc>,
        hash: u64,
        same: impl Fn(Self::Entry) -> Result<bool, Error>,
        make: impl FnOnce() -> Result<Self::Entry, Error>,
    ) -> Result<Self::Entry, Error> {
        // Clear the `UNIQUE` bit so probe keys match the stored hash.
        self.table.find_or_insert(self.mc, hash & !UNIQUE, same, make)
    }

    fn make(&self, _: &Strings<'_, 'gc>, name: Str<'gc>, hash: u64) -> Result<Self::Entry, Error> {
        Ok(objects::Sym::new(self.mc, name.value(), hash & !UNIQUE)?)
    }

    #[inline]
    fn name(&self, strings: &Strings<'_, 'gc>, symbol: Self::Entry) -> Str<'gc> {
        strings.string(symbol.name(self.mc)).expect("a symbol's name is a string")
    }
}
