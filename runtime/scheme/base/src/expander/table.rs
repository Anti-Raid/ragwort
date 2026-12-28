//! A table of bindings, keyed by name and scope set.

use ragwort_common_types::gc::OutOfMemory;

use crate::expander::scope::{Map, Scope, Scopes, Seeded, Set, TOP};

/// The error for an identifier with two candidate bindings, where neither binding's scope set is a subset of the other's.
#[derive(Debug)]
pub struct Ambiguous;

/// The bindings of one kind of name. `B` is what a name is bound to.
///
/// A binding is made for an identifier, and it records the identifier's scope set. An identifier refers to the binding of its name
/// whose scope set is the largest subset of the identifier's own.
///
/// An [`Engine`](crate::expander::Engine) has one table for the names of variables, keywords and macros. A front end can keep further tables for names of
/// other kinds, such as the labels of loops.
pub struct Table<B> {
    /// Maps a key to the first and last of the entries stored under it. The key of an entry is the newest scope of its set and the raw
    /// bits of the name's symbol. So every binding that an identifier can refer to is stored under one of the identifier's own scopes.
    bindings: Map<(Scope, u64), (u32, u32)>,
    /// Every binding, in the order they were made. The entries under one key form a chain from the first to the last.
    entries: Vec<Entry<B>>,
    /// For each name, the scopes that `bindings` has entries for the name under. When a name has fewer
    /// such scopes than an identifier has scopes, the lookup goes through this list instead of the identifier's scopes.
    bound_in: Map<u64, Vec<Scope>>,
}

/// A binding, the word of the bound name, and the scope set of the identifier that was bound. `next` is the index of the next entry
/// under the same key, or `NO_MORE`.
struct Entry<B> {
    set: Set,
    name: u64,
    binding: B,
    next: u32,
}

const NO_MORE: u32 = u32::MAX;

/// The entries of one chain, from the first to the last.
struct Chain<'s, B> {
    entries: &'s [Entry<B>],
    next: u32,
}

impl<B: Copy> Iterator for Chain<'_, B> {
    type Item = (Set, B);

    fn next(&mut self) -> Option<(Set, B)> {
        let entry = self.entries.get(self.next as usize)?;
        self.next = entry.next;
        Some((entry.set, entry.binding))
    }
}

impl<B: Copy> Table<B> {
    pub fn new(hasher: Seeded) -> Self {
        Self { bindings: Map::with_hasher(hasher), entries: Vec::new(), bound_in: Map::with_hasher(hasher) }
    }

    /// Binds the name with the word `name_key` to `binding`, for an identifier with the scope set `set`.
    pub fn bind(&mut self, scopes: &mut Scopes<'_>, name_key: u64, set: Set, binding: B) -> Result<(), OutOfMemory> {
        scopes.charge(size_of::<Entry<B>>())?;
        let id = u32::try_from(self.entries.len()).ok().filter(|&id| id != NO_MORE).ok_or(OutOfMemory)?;
        let key = (scopes.scopes(set).last().copied().unwrap_or(TOP), name_key);
        let chain = self.bindings.get(&key).copied();
        if chain.is_none() {
            scopes.charge(size_of::<Scope>())?;
        }
        self.entries.push(Entry { set, name: name_key, binding, next: NO_MORE });
        match chain {
            Some((first, last)) => {
                self.entries[last as usize].next = id;
                self.bindings.insert(key, (first, id));
            }
            None => {
                self.bindings.insert(key, (id, id));
                self.bound_in.entry(name_key).or_default().push(key.0);
            }
        }
        Ok(())
    }

    /// Returns the number of bindings made so far, as a mark for [`Table::roll_back`].
    pub fn mark(&self) -> u32 {
        self.entries.len() as u32
    }

    /// Removes the bindings made since the table held `mark` of them. Call it before the scope sets of those bindings are rolled back.
    pub fn roll_back(&mut self, scopes: &mut Scopes<'_>, mark: u32) {
        while self.entries.len() > mark as usize {
            let id = (self.entries.len() - 1) as u32;
            let Some(entry) = self.entries.pop() else { break };
            scopes.refund(size_of::<Entry<B>>());
            let key = (scopes.scopes(entry.set).last().copied().unwrap_or(TOP), entry.name);
            let Some(&(first, _)) = self.bindings.get(&key) else { continue };
            if first == id {
                // The key was made with this entry. Keys of one name are removed newest first, so its scope is the last in `bound_in`.
                self.bindings.remove(&key);
                scopes.refund(size_of::<Scope>());
                if let Some(bound_in) = self.bound_in.get_mut(&entry.name) {
                    bound_in.pop();
                    if bound_in.is_empty() {
                        self.bound_in.remove(&entry.name);
                    }
                }
                continue;
            }
            // The entry is the last of its chain. The one before it becomes the last.
            let mut before = first;
            while self.entries[before as usize].next != id {
                before = self.entries[before as usize].next;
            }
            self.entries[before as usize].next = NO_MORE;
            self.bindings.insert(key, (first, before));
        }
    }

    /// Returns the bindings of the name with the word `name_key` whose scopes are all in `set`. The bindings are looked up under the scopes of `bound_in` that are in `set`, then under the scopes of `own`.
    #[inline]
    fn candidates<'s>(&'s self, scopes: &'s Scopes<'_>, name_key: u64, set: Set, bound_in: &'s [Scope], own: &'s [Scope]) -> impl Iterator<Item = (Set, B)> {
        let under = bound_in.iter().filter(move |&&scope| scopes.contains(set, scope)).chain(own);
        let chains = under.filter_map(move |&scope| self.bindings.get(&(scope, name_key)));
        let entries = chains.flat_map(move |&(first, _)| Chain { entries: &self.entries, next: first });
        entries.filter(move |&(bound, _)| scopes.subset(bound, set))
    }

    /// Returns the binding that an identifier with the scope set `set` refers to, where `name_key` is the word of its name. Returns `None` if the table has no binding
    /// for it.
    pub fn resolve(&self, scopes: &Scopes<'_>, name_key: u64, set: Set) -> Result<Option<B>, Ambiguous> {
        // Every binding that the identifier can refer to is stored under one of the identifier's scopes. So iterate over the shorter
        // list: the identifier's scopes, or the scopes that the name has bindings under.
        let bound_in = self.bound_in.get(&name_key).map_or(&[][..], Vec::as_slice);
        let own = scopes.scopes(set);
        let (bound_in, own) = if bound_in.len() < own.len() {
            (bound_in, &[][..])
        } else {
            (&[][..], own)
        };
        let mut best: Option<(Set, B)> = None;
        // Whether a candidate was not comparable with the best one at the time. Only then can a candidate lie outside the final best.
        let mut unsure = false;
        for (bound, binding) in self.candidates(scopes, name_key, set, bound_in, own) {
            match best {
                Some((best_set, _)) if !scopes.subset(best_set, bound) => unsure |= !scopes.subset(bound, best_set),
                _ => best = Some((bound, binding)),
            }
        }
        let Some((best, binding)) = best else { return Ok(None) };
        if unsure && self.candidates(scopes, name_key, set, bound_in, own).any(|(bound, _)| !scopes.subset(bound, best)) {
            return Err(Ambiguous);
        }
        Ok(Some(binding))
    }
}
