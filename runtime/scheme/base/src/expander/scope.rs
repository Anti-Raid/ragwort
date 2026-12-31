//! Interned scope sets, and the operations that add, remove or flip a scope in a set. Syntax keeps
//! such operations pending until it is taken apart, so a macro step does not copy its input.

use std::collections::HashMap;
use std::hash::{BuildHasher, Hash, Hasher};

use ragwort_common_types::gc::{Charge, Mutation, OutOfMemory, ScratchVec};
use ragwort_common_types::symbol::Symbols;

#[cfg(test)]
#[path = "../tests/scope.rs"]
mod tests;

pub type Scope = u32;

/// The scope that every form read from source has.
pub const TOP: Scope = 0;
/// The scope of the identifiers that built-in macros introduce. No identifier read from source has it.
pub const BASE: Scope = 1;
/// The scope of the forms that only the expander generates. No syntax that a program receives
/// has this scope, so a program cannot name such a form.
pub const INTERNAL: Scope = 2;
/// The scope of the identifiers that the expander creates to name a core form. Such an identifier refers to the core form whatever the
/// language of the module is.
pub const CORE: Scope = 3;

/// An interned set of scopes, stored in sorted order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Set(u32);

/// The sets, operations and scopes that existed at one point. See [`Scopes::mark`].
#[derive(Clone, Copy)]
pub struct Mark {
    sets: u32,
    ops: u32,
    scope: Scope,
}

impl Mark {
    /// Returns whether `set` existed at the mark.
    pub fn keeps_set(&self, set: Set) -> bool {
        set.0 < self.sets
    }

    /// Returns whether `ops` existed at the mark.
    pub fn keeps_ops(&self, ops: Ops) -> bool {
        ops.single().is_some() || ops.0 < self.ops
    }

    /// Returns whether `scope` existed at the mark.
    pub fn keeps_scope(&self, scope: Scope) -> bool {
        scope < self.scope
    }
}

/// A sequence of scope operations, reduced to at most one operation per scope. A single operation is packed into the number: the top
/// bit is set, the scope is in the next 29 bits, and the operation is in the low 2 bits. A longer sequence is interned, and the number is its id.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Ops(u32);

/// The bit of an [`Ops`] that holds a single operation.
const SINGLE: u32 = 1 << 31;

/// The first scope that a single operation cannot hold.
const SINGLE_SCOPES: Scope = 1 << 29;

impl Ops {
    pub const NONE: Self = Self(0);

    fn one(scope: Scope, op: Op) -> Self {
        debug_assert!(scope < SINGLE_SCOPES);
        let code = match op {
            Op::Add => 0,
            Op::Remove => 1,
            Op::Flip => 2,
        };
        Self(SINGLE | scope << 2 | code)
    }

    /// Returns the operation if `self` holds a single one.
    fn single(self) -> Option<(Scope, Op)> {
        if self.0 & SINGLE == 0 {
            return None;
        }
        let op = match self.0 & 3 {
            0 => Op::Add,
            1 => Op::Remove,
            _ => Op::Flip,
        };
        Some(((self.0 & !SINGLE) >> 2, op))
    }
}

impl Set {
    pub const EMPTY: Self = Self(0);
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    Add,
    Remove,
    Flip,
}

impl Op {
    /// Returns the single operation equivalent to `first` followed by `self`, or `None` if the two cancel out.
    fn after(self, first: Option<Op>) -> Option<Op> {
        match (first, self) {
            (_, Op::Add) => Some(Op::Add),
            (_, Op::Remove) => Some(Op::Remove),
            (None, Op::Flip) => Some(Op::Flip),
            (Some(Op::Add), Op::Flip) => Some(Op::Remove),
            (Some(Op::Remove), Op::Flip) => Some(Op::Add),
            (Some(Op::Flip), Op::Flip) => None,
        }
    }
}

/// The hash map of the expander's tables. The keys are numbers: scopes, ids of interned sets,
/// and the raw bits of symbols.
pub type Map<K, V> = HashMap<K, V, Seeded>;

/// A hasher builder that multiplies and shifts. Each word takes one multiply of 64 bits, since wasm has no wider one and would call a function for it. It is far
/// cheaper than the standard library's default hasher on the long scope sets of deeply nested code. The seed is that of
/// the arena, so the program being expanded cannot choose keys that collide.
#[derive(Clone, Copy)]
pub struct Seeded(u64);

impl Seeded {
    /// Returns the hasher builder for the tables of an expansion in this arena.
    pub fn of(mc: &Mutation<'_>) -> Result<Self, OutOfMemory> {
        Ok(Self(Symbols::of_arena(mc)?.seed(mc)))
    }
}

impl BuildHasher for Seeded {
    type Hasher = Folded;

    fn build_hasher(&self) -> Folded {
        Folded(self.0)
    }
}

pub struct Folded(u64);

impl Hasher for Folded {
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        for &word in words {
            self.write_u64(u64::from_le_bytes(word));
        }
        if !rest.is_empty() {
            let mut last = [0; 8];
            last[..rest.len()].copy_from_slice(rest);
            self.write_u64(u64::from_le_bytes(last));
        }
    }

    fn write_u8(&mut self, value: u8) {
        self.write_u64(u64::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }

    fn write_u64(&mut self, value: u64) {
        // The high half of a product depends on every bit of the word, and the shift brings it to the low half.
        let product = (self.0 ^ value).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0 = product ^ (product >> 32);
    }

    fn finish(&self) -> u64 {
        let product = self.0.wrapping_mul(0xD6E8_FEB8_6659_FD93);
        product ^ (product >> 32)
    }
}

/// An interner that gives each distinct slice a small integer id. The slices are stored one after another in one vector. The vectors
/// are charged to the arena's budget, and so is each entry of the map. Lookup goes through a map from hash to id. So each slice is stored
/// and hashed once, and growing the map moves only integers.
struct Interned<'gc, T: Eq + Hash + Copy> {
    /// The items of every slice, one after another.
    items: ScratchVec<'gc, T>,
    /// Slice `id` is `items[ends[id]..ends[id + 1]]`.
    ends: ScratchVec<'gc, u32>,
    /// Maps a hash to the id of the last slice interned with that hash. `same[id]` is the id of the previous slice with the same hash, or `NO_MORE`.
    by_hash: Map<u64, u32>,
    same: ScratchVec<'gc, u32>,
    hasher: Seeded,
}

const NO_MORE: u32 = u32::MAX;

/// The bytes charged for each entry of an interner's map.
const MAP_ENTRY: usize = 24;

/// The bytes charged for each result that [`Scopes`] remembers.
const RESULT: usize = 32;

impl<'gc, T: Eq + Hash + Copy> Interned<'gc, T> {
    /// Creates an interner that holds the empty slice, with id 0.
    fn new(mc: &Mutation<'gc>, charge: &mut Charge<'gc>, hasher: Seeded) -> Result<Self, OutOfMemory> {
        let mut interned = Self { items: ScratchVec::new(mc), ends: ScratchVec::new(mc), by_hash: Map::with_hasher(hasher), same: ScratchVec::new(mc), hasher };
        interned.ends.push(0)?;
        let hash = interned.hasher.hash_one(&[] as &[T]);
        interned.add(charge, &[], hash, NO_MORE)?;
        Ok(interned)
    }

    fn get(&self, id: u32) -> &[T] {
        let id = id as usize;
        &self.items[self.ends[id] as usize..self.ends[id + 1] as usize]
    }

    /// Returns the id of `items`. The slice is copied only if it is not interned yet.
    fn intern(&mut self, charge: &mut Charge<'_>, items: &[T]) -> Result<u32, OutOfMemory> {
        let hash = self.hasher.hash_one(items);
        let first = self.by_hash.get(&hash).copied().unwrap_or(NO_MORE);
        let mut id = first;
        while id != NO_MORE {
            if self.get(id) == items {
                return Ok(id);
            }
            id = self.same[id as usize];
        }
        self.add(charge, items, hash, first)
    }

    /// Removes every slice added since the interner held `count` slices. The newest goes first, so each removed slice is the head of
    /// its hash's chain.
    fn roll_back(&mut self, charge: &mut Charge<'_>, count: u32) {
        while self.same.len() > count as usize {
            let id = (self.same.len() - 1) as u32;
            let hash = self.hasher.hash_one(self.get(id));
            match self.same.pop() {
                Some(NO_MORE) | None => self.by_hash.remove(&hash),
                Some(previous) => self.by_hash.insert(hash, previous),
            };
            self.ends.pop();
            charge.shrink(MAP_ENTRY);
        }
        let end = self.ends.last().copied().unwrap_or(0);
        self.items.truncate(end as usize);
    }

    /// Adds `items`, whose hash is `hash`, as a new slice. `previous` is the id of the last slice with the same hash.
    fn add(&mut self, charge: &mut Charge<'_>, items: &[T], hash: u64, previous: u32) -> Result<u32, OutOfMemory> {
        let id = u32::try_from(self.same.len()).ok().filter(|&id| id != NO_MORE).ok_or(OutOfMemory)?;
        self.items.extend_from_slice(items)?;
        let end = u32::try_from(self.items.len()).map_err(|_| OutOfMemory)?;
        self.ends.push(end)?;
        self.same.push(previous)?;
        charge.grow(MAP_ENTRY)?;
        self.by_hash.insert(hash, id);
        Ok(id)
    }
}

pub struct Scopes<'gc> {
    charge: Charge<'gc>,
    sets: Interned<'gc, Scope>,
    ops: Interned<'gc, (Scope, Op)>,
    applied: Map<(Set, Ops), Set>,
    composed: Map<(Ops, Ops), Ops>,
    /// The last result of [`Scopes::apply`]. Pieces of syntax that stand next to each other mostly have the same scopes.
    last_applied: Option<(Set, Ops, Set)>,
    /// The last result of [`Scopes::compose`].
    last_composed: Option<(Ops, Ops, Ops)>,
    next: Scope,
    /// Scratch buffers for building a set or a sequence of operations. They are kept between calls to reuse their capacity.
    scratch_set: Vec<Scope>,
    scratch_ops: Vec<(Scope, Op)>,
}

/// Returns the operations of `ops`, which `interned` holds unless it is a single operation. `one` holds a single operation while the slice
/// is used.
fn ops_of<'s>(interned: &'s Interned<'_, (Scope, Op)>, ops: Ops, one: &'s mut [(Scope, Op); 1]) -> &'s [(Scope, Op)] {
    match ops.single() {
        Some(single) => {
            one[0] = single;
            &one[..]
        }
        None => interned.get(ops.0),
    }
}

impl<'gc> Scopes<'gc> {
    pub fn new(mc: &Mutation<'gc>, hasher: Seeded) -> Result<Self, OutOfMemory> {
        let mut charge = mc.charge();
        let sets = Interned::new(mc, &mut charge, hasher)?;
        let ops = Interned::new(mc, &mut charge, hasher)?;
        Ok(Self { charge, sets, ops, applied: Map::with_hasher(hasher), composed: Map::with_hasher(hasher), last_applied: None, last_composed: None, next: CORE + 1, scratch_set: Vec::new(), scratch_ops: Vec::new() })
    }

    /// Returns a mark of the sets and operations interned so far, and of the next fresh scope.
    pub fn mark(&self) -> Mark {
        Mark { sets: self.sets.same.len() as u32, ops: self.ops.same.len() as u32, scope: self.next }
    }

    /// Removes the sets and operations interned since `mark`, and forgets every remembered result. A later set or sequence of
    /// operations can get the id of a removed one. Fresh scopes are not reused.
    pub fn roll_back(&mut self, mark: &Mark) {
        self.forget_results();
        self.sets.roll_back(&mut self.charge, mark.sets);
        self.ops.roll_back(&mut self.charge, mark.ops);
    }

    /// Refunds `bytes` charged with [`Scopes::charge`].
    pub fn refund(&mut self, bytes: usize) {
        self.charge.shrink(bytes);
    }

    /// Forgets the results of [`Scopes::apply`] and [`Scopes::compose`]. They are kept only to save work, so nothing else changes.
    /// The expander forgets them after each top-level form, so that they do not grow with the module.
    pub fn forget_results(&mut self) {
        self.charge.shrink((self.applied.len() + self.composed.len()) * RESULT);
        self.applied.clear();
        self.composed.clear();
        self.last_applied = None;
        self.last_composed = None;
    }

    pub fn charge(&mut self, bytes: usize) -> Result<(), OutOfMemory> {
        self.charge.grow(bytes)
    }

    /// Returns a new scope. Fails once every scope that a single operation can hold is used.
    pub fn fresh(&mut self) -> Result<Scope, OutOfMemory> {
        let scope = self.next;
        if scope >= SINGLE_SCOPES {
            return Err(OutOfMemory);
        }
        self.next = scope + 1;
        Ok(scope)
    }

    pub fn set(&mut self, mut scopes: Vec<Scope>) -> Result<Set, OutOfMemory> {
        scopes.sort_unstable();
        scopes.dedup();
        self.sets.intern(&mut self.charge, &scopes).map(Set)
    }

    pub fn scopes(&self, set: Set) -> &[Scope] {
        self.sets.get(set.0)
    }

    pub fn contains(&self, set: Set, scope: Scope) -> bool {
        self.scopes(set).binary_search(&scope).is_ok()
    }

    /// Returns whether every scope of `part` is in `whole`.
    pub fn subset(&self, part: Set, whole: Set) -> bool {
        let (part, whole) = (self.scopes(part), self.scopes(whole));
        let mut whole = whole.iter();
        part.len() <= whole.len() && part.iter().all(|scope| whole.by_ref().any(|other| other == scope))
    }

    pub fn op(&mut self, scope: Scope, op: Op) -> Result<Ops, OutOfMemory> {
        Ok(Ops::one(scope, op))
    }

    /// Returns the [`Ops`] of `items`. A single operation is packed, and any other sequence is interned.
    fn ops_for(&mut self, items: &[(Scope, Op)]) -> Result<Ops, OutOfMemory> {
        if let [(scope, op)] = *items {
            return Ok(Ops::one(scope, op));
        }
        let id = self.ops.intern(&mut self.charge, items)?;
        if id & SINGLE != 0 {
            return Err(OutOfMemory);
        }
        Ok(Ops(id))
    }

    /// Returns the operations equivalent to `first` followed by `then`.
    pub fn compose(&mut self, first: Ops, then: Ops) -> Result<Ops, OutOfMemory> {
        if first == Ops::NONE || then == Ops::NONE {
            let composed = if then == Ops::NONE {
                first
            } else {
                then
            };
            return Ok(composed);
        }
        if let Some((last_first, last_then, ops)) = self.last_composed
            && last_first == first
            && last_then == then
        {
            return Ok(ops);
        }
        if let Some(&ops) = self.composed.get(&(first, then)) {
            self.last_composed = Some((first, then, ops));
            return Ok(ops);
        }
        let (mut left_one, mut right_one) = ([(0, Op::Add)], [(0, Op::Add)]);
        let (left, right) = (ops_of(&self.ops, first, &mut left_one), ops_of(&self.ops, then, &mut right_one));
        let mut merged = std::mem::take(&mut self.scratch_ops);
        merged.clear();
        let (mut i, mut j) = (0, 0);
        while i < left.len() && j < right.len() {
            let ((left_scope, earlier), (right_scope, later)) = (left[i], right[j]);
            if left_scope < right_scope {
                merged.push(left[i]);
                i += 1;
            } else if right_scope < left_scope {
                merged.push(right[j]);
                j += 1;
            } else {
                merged.extend(later.after(Some(earlier)).map(|op| (left_scope, op)));
                (i, j) = (i + 1, j + 1);
            }
        }
        merged.extend_from_slice(&left[i..]);
        merged.extend_from_slice(&right[j..]);
        let ops = self.ops_for(&merged);
        self.scratch_ops = merged;
        let ops = ops?;
        self.charge.grow(RESULT)?;
        self.composed.insert((first, then), ops);
        self.last_composed = Some((first, then, ops));
        Ok(ops)
    }

    /// Returns `set` with `ops` applied.
    pub fn apply(&mut self, set: Set, ops: Ops) -> Result<Set, OutOfMemory> {
        if ops == Ops::NONE {
            return Ok(set);
        }
        if let Some((last_set, last_ops, applied)) = self.last_applied
            && last_set == set
            && last_ops == ops
        {
            return Ok(applied);
        }
        if let Some(&applied) = self.applied.get(&(set, ops)) {
            self.last_applied = Some((set, ops, applied));
            return Ok(applied);
        }
        let mut one = [(0, Op::Add)];
        let (have, changes) = (self.sets.get(set.0), ops_of(&self.ops, ops, &mut one));
        let mut scopes = std::mem::take(&mut self.scratch_set);
        scopes.clear();
        let (mut i, mut j) = (0, 0);
        // A scope in the set stays unless it is removed or flipped. A scope not in the set is
        // inserted if it is added or flipped.
        while i < have.len() && j < changes.len() {
            let (scope, (changed, op)) = (have[i], changes[j]);
            if scope < changed {
                scopes.push(scope);
                i += 1;
            } else if changed < scope {
                if op != Op::Remove {
                    scopes.push(changed);
                }
                j += 1;
            } else {
                if op == Op::Add {
                    scopes.push(scope);
                }
                (i, j) = (i + 1, j + 1);
            }
        }
        scopes.extend_from_slice(&have[i..]);
        scopes.extend(changes[j..].iter().filter(|&&(_, op)| op != Op::Remove).map(|&(changed, _)| changed));
        let applied = self.sets.intern(&mut self.charge, &scopes).map(Set);
        self.scratch_set = scopes;
        let applied = applied?;
        self.charge.grow(RESULT)?;
        self.applied.insert((set, ops), applied);
        self.last_applied = Some((set, ops, applied));
        Ok(applied)
    }
}
