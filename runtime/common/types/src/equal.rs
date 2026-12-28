//! The `eqv?` and `equal?` comparisons, shared by every runtime that uses the arena.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

use crate::bytevector::AnyBytevector;
use crate::external::ExternalRef;
use crate::gc::{Charge, Error, Mutation, OutOfMemory, ScratchVec, Value};
use crate::num::{Complexes, Nums};
use crate::pair::Pair;
use crate::string::{self, Host, Strings};
use crate::symbol::Symbols;
use crate::table::{Columns, Entries, Table};
use crate::vector::AnyVector;

#[cfg(test)]
#[path = "tests/equal.rs"]
mod tests;

/// Threshold of compound value comparisons performed before activating union-find cycle detection
/// (avoiding hash table overhead when comparing small values). Corresponds to Chez Scheme's `k0`
/// and defines the mean length of fast comparison intervals.
const PRECHECK: u64 = 200;
/// Duration (in compound value comparisons) of each cycle-tracking interval, corresponding to Chez Scheme's `-kb`.
const SLOW: u64 = 20;

/// Memory allocation cost (in bytes) debited from the GC arena budget for each tracked compound value in [`Classes`].
const CLASS_COST: usize = size_of::<(u64, usize, usize, u32)>() + 16;

/// Objects of a runtime above this crate that `equal?` compares by content, such as boxes.
pub trait Content: Copy {
    /// Returns a shape key and the number of items if `equal?` compares `value` by content, or `None` if it compares
    /// `value` by identity. Two objects of the same type with the same shape and count compare item by item.
    fn shape<'gc>(self, mc: &Mutation<'gc>, value: Value<'gc>) -> Option<(u64, usize)>;

    /// Returns item `index` of `value`, below the count that [`Content::shape`] gave.
    fn item<'gc>(self, mc: &Mutation<'gc>, value: Value<'gc>, index: usize) -> Value<'gc>;
}

/// No objects besides this crate's own compare by content.
#[cfg(test)]
#[derive(Clone, Copy)]
pub struct NoContent;

#[cfg(test)]
impl Content for NoContent {
    fn shape<'gc>(self, _: &Mutation<'gc>, _: Value<'gc>) -> Option<(u64, usize)> {
        None
    }

    fn item<'gc>(self, _: &Mutation<'gc>, value: Value<'gc>, _: usize) -> Value<'gc> {
        value
    }
}

/// The `eqv?` and `equal?` comparisons: `Equality(mc).eqv(left, right)`.
#[derive(Clone, Copy)]
pub struct Equality<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Equality<'_, 'gc> {
    /// Implements Scheme `eqv?`: returns `true` if `left` and `right` are identical values/objects, or numbers with equal value and identical exactness.
    #[inline]
    pub fn eqv(self, left: Value<'gc>, right: Value<'gc>) -> bool {
        let mc = self.0;
        if left == right {
            return true;
        }
        // Two distinct fixnum bit patterns represent distinct integers and cannot be `eqv?`.
        if left.as_fixnum().is_some() && right.as_fixnum().is_some() {
            return false;
        }
        let nums = Nums::new(mc);
        match (nums.number(left), nums.number(right)) {
            (Some(first), Some(second)) => Complexes(&nums).eqv(first, second),
            _ => false,
        }
    }

    /// Compares as [`Equality::eqv`] does, and counts the digits of bignums it reads as work. Fails with
    /// [`Error::OutOfWork`] when the work allowance is spent. See [`Mutation::spend_work`].
    #[inline]
    pub fn eqv_charged(self, left: Value<'gc>, right: Value<'gc>) -> Result<bool, Error> {
        let mc = self.0;
        if left == right {
            return Ok(true);
        }
        if left.as_fixnum().is_some() && right.as_fixnum().is_some() {
            return Ok(false);
        }
        let nums = Nums::new(mc);
        match (nums.number(left), nums.number(right)) {
            (Some(first), Some(second)) => {
                nums.charge_compare(first, second)?;
                Ok(Complexes(&nums).eqv(first, second))
            }
            _ => Ok(false),
        }
    }

    /// Returns whether `left` and `right` are `equal?` if the value words decide that: the same value, two numbers in one word each, or two interned
    /// strings.
    #[inline]
    pub fn by_word(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool> {
        if left == right {
            return Some(true);
        }
        if left.as_fixnum().is_some() && right.as_fixnum().is_some() {
            return Some(false);
        }
        let strings = Strings::new(self.0);
        let (first, second) = (strings.string(left)?, strings.string(right)?);
        strings.known(first).and(strings.known(second)).map(|_| false)
    }

    /// Implements Scheme `equal?` structural comparison with cycle detection and a bound on the comparisons.
    ///
    /// Returns `Ok((true, compared_count))` if `left` and `right` are:
    /// - Equivalent under [`eqv?`](Self::eqv);
    /// - Strings with identical character sequences;
    /// - Bytevectors with identical byte sequences;
    /// - Pairs or vectors whose contents are recursively `equal?` (ignoring vector mutability, per Racket semantics);
    /// - Objects that `content` compares by content, with the same type and shape, whose items are pairwise `equal?`;
    /// - Tables of the same type, or without one, with the same keys, in any order, whose values are pairwise `equal?`. Keys are compared as a table lookup compares them.
    /// - External references of the same kind and number. See [`crate::external`].
    ///
    /// Counts comparisons (counting strings/bytevectors as 1 plus 1 per 8 characters or bytes)
    /// and fails with [`Error::OutOfWork`] if they exceed `most`.
    pub fn equal<C: Content>(self, content: C, left: Value<'gc>, right: Value<'gc>, most: u64) -> Result<(bool, u64), Error> {
        let mc = self.0;
        let strings = Strings::new(mc);
        let (mut next, mut todo, mut phases) = (Some((left, right)), ScratchVec::new(mc), Phases::new(mc));
        let mut compared = 0;
        loop {
            let (left, right) = match next.take().map(|(left, right)| Work::Values(left, right)).or_else(|| todo.pop()) {
                None => return Ok((true, compared)),
                Some(Work::Values(left, right)) => (left, right),
                Some(Work::Items(first, second, index)) => {
                    if index + 1 < first.len(mc) {
                        todo.push(Work::Items(first, second, index + 1))?;
                    }
                    let (Some(left), Some(right)) = (first.get(mc, index), second.get(mc, index)) else { return Ok((false, compared)) };
                    (left, right)
                }
                Some(Work::Fields(first, second, index, count)) => {
                    if index + 1 < count {
                        todo.push(Work::Fields(first, second, index + 1, count))?;
                    }
                    (content.item(mc, first, index), content.item(mc, second, index))
                }
                Some(Work::Columns(mut columns)) => {
                    let (passed, different) = columns.next_different();
                    compared += passed as u64;
                    let Some(different) = different else { continue };
                    todo.push(Work::Columns(columns))?;
                    different
                }
                Some(Work::Entries(mut entries, second)) => {
                    let Some((key, value)) = entries.next() else { continue };
                    todo.push(Work::Entries(entries, second))?;
                    // Finding a string key hashes and compares all its characters. A table with a stale index rebuilds it first, in time proportional to its entries.
                    if let Some(text) = strings.string(key) {
                        compared = compared.saturating_add(string::len(&strings, text) as u64 / 8);
                    }
                    if second.is_stale(mc) {
                        compared = compared.saturating_add(second.len(mc) as u64);
                    }
                    if compared > most {
                        return Err(Error::OutOfWork);
                    }
                    // The two tables have the same number of entries. So they have the same keys if the second table has every key of the first.
                    let Some(other) = second.get(mc, key)? else { return Ok((false, compared)) };
                    (value, other)
                }
            };
            compared += 1;
            if compared > most {
                return Err(Error::OutOfWork);
            }
            if self.eqv_charged(left, right)? {
                continue;
            }
            if let (Some(first), Some(second)) = (strings.string(left), strings.string(right)) {
                let (na, nb) = (string::len(&strings, first), string::len(&strings, second));
                if na != nb {
                    return Ok((false, compared));
                }
                compared = compared.saturating_add(na as u64 / 8);
                if compared > most {
                    return Err(Error::OutOfWork);
                }
                if !string::equal(&strings, first, second)? {
                    return Ok((false, compared));
                }
                continue;
            }
            if let (Some(first), Some(second)) = (AnyBytevector::of(left), AnyBytevector::of(right)) {
                let (na, nb) = (first.len(mc), second.len(mc));
                if na != nb {
                    return Ok((false, compared));
                }
                compared = compared.saturating_add(na as u64 / 8);
                if compared > most {
                    return Err(Error::OutOfWork);
                }
                if !first.same_bytes(mc, second) {
                    return Ok((false, compared));
                }
                continue;
            }
            if let (Some(first), Some(second)) = (ExternalRef::of(left), ExternalRef::of(right)) {
                if !first.same(mc, second) {
                    return Ok((false, compared));
                }
                continue;
            }
            let (Some(first), Some(second)) = (Compound::of(mc, content, left), Compound::of(mc, content, right)) else { return Ok((false, compared)) };
            let columns = match (first, second) {
                (Compound::Table(first), Compound::Table(second)) => first.columns(mc, second),
                _ => None,
            };
            let same_shape = match (first, second) {
                // Tables with the keys of one shape are of one type, or of none.
                (Compound::Table(_), Compound::Table(_)) if columns.is_some() => true,
                (Compound::Vector(first), Compound::Vector(second)) => first.len(mc) == second.len(mc),
                (Compound::Pair(_), Compound::Pair(_)) => true,
                (Compound::Object(first), Compound::Object(second)) => first == second,
                (Compound::Table(first), Compound::Table(second)) => first.len(mc) == second.len(mc) && first.type_of(mc) == second.type_of(mc),
                _ => false,
            };
            if !same_shape {
                return Ok((false, compared));
            }
            if phases.seen(mc, left, right)? {
                continue;
            }
            match (first, second) {
                (Compound::Pair(first), Compound::Pair(second)) => {
                    todo.push(Work::Values(first.tail(mc), second.tail(mc)))?;
                    next = Some((first.head(mc), second.head(mc)));
                }
                (Compound::Vector(first), Compound::Vector(second)) if !first.is_empty(mc) => todo.push(Work::Items(first, second, 0))?,
                (Compound::Object(shape), Compound::Object(_)) if shape.count > 0 => todo.push(Work::Fields(left, right, 0, shape.count))?,
                (Compound::Table(first), Compound::Table(second)) if !first.is_empty(mc) => {
                    match columns {
                        Some(columns) => todo.push(Work::Columns(columns))?,
                        None => todo.push(Work::Entries(first.entries(mc), second))?,
                    }
                }
                _ => {}
            }
        }
    }
}

/// Pending comparison tasks on the traversal stack: either a pair of arbitrary values,
/// or corresponding elements of two vectors or [`Content`] objects starting from a given index offset,
/// or the values of two tables with the same keys,
/// or the entries of a table that are still to be looked up in another table.
enum Work<'gc> {
    Values(Value<'gc>, Value<'gc>),
    Items(AnyVector<'gc>, AnyVector<'gc>, usize),
    Fields(Value<'gc>, Value<'gc>, usize, usize),
    Columns(Columns<'gc>),
    Entries(Entries<'gc>, Table<'gc>),
}

/// The type, shape key and item count of an object that a [`Content`] compares by content.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Shape {
    ty: u16,
    key: u64,
    count: usize,
}

/// A compound data type compared recursively by content in `equal?` (pair, vector, table, or a [`Content`] object).
#[derive(Clone, Copy)]
enum Compound<'gc> {
    Pair(Pair<'gc>),
    Vector(AnyVector<'gc>),
    Table(Table<'gc>),
    Object(Shape),
}

impl<'gc> Compound<'gc> {
    fn of<C: Content>(mc: &Mutation<'gc>, content: C, value: Value<'gc>) -> Option<Self> {
        if let Some(pair) = Pair::of(value) {
            return Some(Compound::Pair(pair));
        }
        if let Some(vector) = AnyVector::of(value) {
            return Some(Compound::Vector(vector));
        }
        if let Some(table) = Table::of(value) {
            return Some(Compound::Table(table));
        }
        let (ty, _) = value.object_parts()?;
        let (key, count) = content.shape(mc, value)?;
        Some(Compound::Object(Shape { ty, key, count }))
    }
}

/// Tracks comparison phases using Chez Scheme's `k` counter, decremented for each compound pair compared.
///
/// When `k >= 0` (fast phase), values are compared directly without cycle tracking.
/// When `-SLOW <= k < 0` (slow phase), values are merged into union-find equivalence classes
/// to detect cycles and terminate recursion on circular structures.
struct Phases<'gc> {
    k: i64,
    classes: Classes<'gc>,
    random: u64,
}

impl<'gc> Phases<'gc> {
    fn new(mc: &Mutation<'gc>) -> Self {
        Phases {
            k: PRECHECK as i64,
            classes: Classes { index: HashMap::default(), parent: Vec::new(), size: Vec::new(), charge: mc.charge() },
            random: 0,
        }
    }

    /// Checks whether compound values `left` and `right` have already been unified into the same equivalence class
    /// during cycle detection, returning `true` to avoid re-comparing cycles.
    fn seen(&mut self, mc: &Mutation<'gc>, left: Value<'_>, right: Value<'_>) -> Result<bool, OutOfMemory> {
        if self.k == -(SLOW as i64) {
            self.k = (self.next_random(mc)? % (2 * PRECHECK)) as i64;
        }
        self.k -= 1;
        if self.k >= 0 {
            return Ok(false);
        }
        if self.classes.union(left, right)? {
            self.k = 0;
            return Ok(true);
        }
        Ok(false)
    }

    /// A 64-bit xorshift pseudo-random number generator, initialized with the arena's hash seed
    /// on first access to randomize phase transitions and prevent adversarial inputs from triggering worst-case hashing behavior.
    fn next_random(&mut self, mc: &Mutation<'gc>) -> Result<u64, OutOfMemory> {
        if self.random == 0 {
            // The generator needs a state other than 0.
            self.random = Symbols::of_arena(mc)?.seed(mc) | 1;
        }
        let mut state = self.random;
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        self.random = state;
        Ok(state)
    }
}

/// Disjoint-set (union-find) data structure maintaining equivalence classes of visited compound values
/// by object address, using union-by-size and path halving.
struct Classes<'gc> {
    index: HashMap<u64, usize, BuildHasherDefault<WordHasher>>,
    parent: Vec<usize>,
    size: Vec<u32>,
    charge: Charge<'gc>,
}

impl Classes<'_> {
    /// Merges the equivalence classes of values `left` and `right`. Returns `true` if they were already in the same equivalence class.
    fn union(&mut self, left: Value<'_>, right: Value<'_>) -> Result<bool, OutOfMemory> {
        let (first, second) = (self.find(left)?, self.find(right)?);
        if first == second {
            return Ok(true);
        }
        let (small, large) = if self.size[first] < self.size[second] {
            (first, second)
        } else {
            (second, first)
        };
        self.parent[small] = large;
        self.size[large] += self.size[small];
        Ok(false)
    }

    fn find(&mut self, value: Value<'_>) -> Result<usize, OutOfMemory> {
        let mut node = match self.index.get(&value.to_bits()) {
            Some(&node) => node,
            None => {
                self.charge.grow(CLASS_COST)?;
                let fresh = self.parent.len();
                self.index.insert(value.to_bits(), fresh);
                self.parent.push(fresh);
                self.size.push(1);
                fresh
            }
        };
        while self.parent[node] != node {
            self.parent[node] = self.parent[self.parent[node]];
            node = self.parent[node];
        }
        Ok(node)
    }
}

/// A fast 64-bit word hasher for object references whose index bits reside in the upper half and whose
/// lower bits contain common type tags. Uses a 64-bit multiplicative constant with 128-bit XOR-folded products
/// to disperse both high and low bits uniformly.
#[derive(Default)]
struct WordHasher(u64);

impl Hasher for WordHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&byte| self.write_u64(u64::from(byte)));
    }

    #[inline]
    fn write_u64(&mut self, word: u64) {
        let product = u128::from(self.0 ^ word) * 0x9E37_79B9_7F4A_7C15;
        self.0 = (product >> 64) as u64 ^ product as u64;
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}
