//! Symbols: interned strings. [`string::intern`] keeps one symbol per name, so two symbols are
//! equal exactly when they are the same object. Each symbol stores the hash of its name. The
//! intern table holds symbols weakly. So a symbol that nothing else references is collected, and
//! interning its name again creates a new symbol. Keywords, `#:name`, are interned the same way,
//! one per symbol.
//!
//! A symbol can also be made without being interned, as `gensym` does. See [`Symbols::unique`]. It is a symbol like any other, but
//! it is not the symbol that its name is interned as, so it is equal only to itself:
//!
//! - It is the key of a table by its identity, like any symbol.
//! - It is written as its name. Reading that text gives the interned symbol.
//! - An image saves it as a symbol of its own. Loading the image makes a new one.
//! - A table that a host owns takes keys as plain data, which cannot stand for one object. It has no entry for such a symbol.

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

    /// Returns the hash of the name, seeded with the seed of the intern table that created the symbol. For a symbol that is not
    /// interned, it is a word that no other symbol of the arena has. A table mixes it before use.
    pub fn hash(self, mc: &Mutation<'gc>) -> u64 {
        self.0.hash(mc)
    }

    /// Returns whether the symbol is the interned symbol of its name. A symbol that [`Symbols::unique`] made is not.
    #[inline]
    pub fn is_interned(self, mc: &Mutation<'gc>) -> bool {
        self.0.hash(mc) & UNIQUE == 0
    }

    /// Returns the number of a symbol that is not interned. No two such symbols of an arena have the same number.
    #[inline]
    pub fn unique_number(self, mc: &Mutation<'gc>) -> Option<u64> {
        let stored = self.0.hash(mc);
        if stored & UNIQUE == 0 {
            return None;
        }
        Some(stored & !UNIQUE)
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

    /// Returns the symbol that has the keyword's name.
    pub fn symbol(self, mc: &Mutation<'gc>) -> Symbol<'gc> {
        Symbol(self.0.symbol(mc).expect("a keyword has its symbol"))
    }
}

/// An arena's intern table. [`string::intern`] does the probing. Each arena has one intern table
/// and keeps it alive. So a name has one symbol wherever it is interned, including in the
/// program's code.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Symbols<'gc>(Gc<'gc, objects::Interned>);

impl<'gc> Symbols<'gc> {
    /// Returns the arena's intern table. If the arena has none yet, this creates it with a random
    /// hash seed, so that collisions between names cannot be predicted.
    #[inline]
    pub fn of_arena(mc: &Mutation<'gc>) -> Result<Self, OutOfMemory> {
        // A random seed is only made for the arena's first table. Making one takes far longer than finding the table.
        if let Some(symbols) = Self::of(Value::from_bits(mc.interned().get())) {
            return Ok(symbols);
        }
        Self::with_seed(mc, RandomState::new().hash_one(0u8))
    }

    /// Returns the arena's intern table. If the arena has none yet, this creates it with `seed`.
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

    /// Returns the root of the arena's tree of table shapes, or `None` if no shape has been made yet. See [`crate::table::Shape`].
    pub(crate) fn shapes(self, mc: &Mutation<'gc>) -> Option<Gc<'gc, objects::TableShape>> {
        self.0.shapes(mc)
    }

    pub(crate) fn set_shapes(self, mc: &Mutation<'gc>, root: Gc<'gc, objects::TableShape>) {
        self.0.set_shapes(mc, Some(root));
    }

    /// Returns the slots of the table of interned strings, or `None` if no string object has been made.
    #[inline]
    pub(crate) fn strings(self, mc: &Mutation<'gc>) -> Option<Gc<'gc, objects::InternSlots>> {
        self.0.strings(mc)
    }

    /// Sets the slots of the table of interned strings to `slots`, of which `used` hold a string.
    pub(crate) fn set_strings(self, mc: &Mutation<'gc>, slots: Gc<'gc, objects::InternSlots>, used: usize) {
        self.0.set_strings(mc, Some(slots));
        self.0.set_used(mc, used as u64);
    }

    /// Returns the number of slots of the table of interned strings that have held a string since its array was made.
    #[inline]
    pub(crate) fn strings_used(self, mc: &Mutation<'gc>) -> usize {
        self.0.used(mc) as usize
    }

    /// Counts one more used slot of the table of interned strings.
    pub(crate) fn count_string(self, mc: &Mutation<'gc>) {
        self.0.set_used(mc, self.0.used(mc) + 1);
    }

    /// Returns the seed of the hashes that the symbols store.
    #[inline]
    pub fn seed(self, mc: &Mutation<'gc>) -> u64 {
        self.0.seed(mc)
    }

    pub fn intern(self, strings: &Strings<'_, 'gc>, name: Str<'gc>) -> Result<Symbol<'gc>, Error> {
        string::intern(strings, &self.interner(strings), name).map(Symbol)
    }

    /// Returns the symbol named `name`. A string is allocated for the name only if the symbol is new.
    #[inline]
    pub fn intern_str(self, strings: &Strings<'_, 'gc>, name: &str) -> Result<Symbol<'gc>, Error> {
        string::intern_str(strings, &self.interner(strings), name).map(Symbol)
    }

    /// Returns the value that the VM keeps with the table, or void if it has set none. The table holds it strongly. The VM keeps
    /// the symbols that it returns often there, so that it does not look each one up by its name every time.
    #[inline]
    pub fn kept(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.0.kept(mc)
    }

    /// Sets the value that [`Symbols::kept`] returns.
    pub fn set_kept(self, mc: &Mutation<'gc>, value: Value<'gc>) {
        self.0.set_kept(mc, value);
    }

    /// Returns the number that the next symbol made by [`Symbols::unique`] gets. `gensym` puts it in the symbol's name.
    pub fn next_unique(self, mc: &Mutation<'gc>) -> u64 {
        self.0.uniques(mc) + 1
    }

    /// Returns a new symbol named `name` that is not interned. It is equal only to itself: no other symbol is the same object,
    /// also not the interned symbol of the same name or another such symbol of that name. See the [module docs](self).
    pub fn unique(self, strings: &Strings<'_, 'gc>, name: Str<'gc>) -> Result<Symbol<'gc>, Error> {
        let mc = strings.mutation();
        let name = string::flatten(strings, name)?;
        let number = self.next_unique(mc);
        self.0.set_uniques(mc, number);
        // The symbol is found by no name, so it needs no hash of its name. Its number stands in: a table mixes the word that it reads here.
        Ok(Symbol(objects::Sym::new(mc, name.value(), UNIQUE | number)?))
    }

    /// Works like [`Symbols::unique`], for a name given as text.
    pub fn unique_str(self, strings: &Strings<'_, 'gc>, name: &str) -> Result<Symbol<'gc>, Error> {
        self.unique(strings, string::from_str(strings, name)?)
    }

    /// Returns the keyword that has the name of `symbol`. Creates the keyword if it does not exist.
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

/// Returns the number of objects that the arena's intern record is made of: the record, its tables and their arrays. Returns 0 if the arena has no intern record. Tests that count the live objects of an arena use it.
#[cfg(test)]
pub(crate) fn objects_of(mc: &Mutation<'_>) -> usize {
    let Some(symbols) = Symbols::of(Value::from_bits(mc.interned().get())) else { return 0 };
    // A table of symbols or keywords is one object, and has two arrays once it has held an entry.
    fn objects<'gc, U: crate::gc::Object>(mc: &Mutation<'gc>, head: Option<Gc<'gc, crate::gc::table::TableHead>>) -> usize {
        match head {
            Some(head) if GcTable::<WeakObjects<U>>::of(head).capacity(mc) > 0 => 3,
            Some(_) => 1,
            None => 0,
        }
    }
    // The table of strings is one array.
    1 + objects::<objects::Sym>(mc, symbols.0.table(mc)) + objects::<objects::Keyword>(mc, symbols.0.keywords(mc)) + usize::from(symbols.0.strings(mc).is_some())
}

/// The bit of the word in a symbol's `hash` field that marks a symbol that is not interned. The other bits are then the symbol's
/// number. The hash of an interned symbol is stored without this bit.
const UNIQUE: u64 = 1 << 63;

/// The intern table as an implementation of [`Table`]. It is private, so that only interning can modify the table.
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
        // The table finds a symbol again by the hash that the symbol stores, which is without the mark.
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
