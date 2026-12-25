//! Support shared by the IR tables of every pass: the `language!` table macro, the sizes a table starts
//! with, and the names and source sites that a compile records.
//!
//! - [`l0`]: the table that the `lower` pass makes of a top-level form, and that every back end reads.

mod language;
pub mod l0;

pub(crate) use language::language;

use ragwort_common_types::gc::Value;

use crate::front::hash::HashMap;
use crate::front::{Position, Var};

/// The number of nodes, functions and list elements of a table. The table of the next pass starts with room for as many, so it
/// rarely has to grow.
#[derive(Clone, Copy, Default)]
pub struct Sizes {
    pub nodes: usize,
    pub functions: usize,
    /// The length of the longest list. Lists differ between tables, so each list of the next table gets room for this many.
    pub items: usize,
}

/// The description of a lambda in an error report: the name that the lambda is bound to, and the position where its source form starts.
#[derive(Clone, Copy, Default)]
pub struct Described<'gc> {
    pub name: Option<Value<'gc>>,
    pub at: Option<Position<'gc>>,
    /// The inlined call whose expansion made the lambda, or 0. The sites of the lambda's body are code of the lambda. A pass that
    /// puts an unnamed lambda's body in place of a call moves them into this inlined call (see [`Sites::within`]).
    pub made: u32,
}

/// Information about the code being compiled that error reports need. `lambdas` maps each lambda ID to the description of the lambda. `sites` holds the source sites that IR nodes refer to. Passes identify a function by its lambda ID and a position by its site number. This information is therefore kept beside the IR tables instead of inside every record.
#[derive(Default)]
pub struct Origins<'gc> {
    lambdas: HashMap<u32, Described<'gc>>,
    pub sites: Sites<'gc>,
}

impl<'gc> Origins<'gc> {
    /// Records `name` and `at` for `lambda`. An argument that is `None` leaves the recorded value unchanged.
    pub fn describe(&mut self, lambda: u32, name: Option<Value<'gc>>, at: Option<Position<'gc>>) {
        if name.is_some() || at.is_some() {
            let entry = self.lambdas.entry(lambda).or_default();
            if name.is_some() {
                entry.name = name;
            }
            if at.is_some() {
                entry.at = at;
            }
        }
    }

    pub fn name(&mut self, lambda: u32, name: Value<'gc>) {
        self.lambdas.entry(lambda).or_default().name = Some(name);
    }

    /// Records that the expansion of the inlined call `inlined` made `lambda`.
    pub fn made_in(&mut self, lambda: u32, inlined: u32) {
        self.lambdas.entry(lambda).or_default().made = inlined;
    }

    /// Returns the inlined call that holds the body of `lambda` once the body is put in place of a call: a new one for a named
    /// lambda, called at `site`, or the one whose expansion made the lambda. Returns 0 if the body stays as it is.
    pub fn inlined_body(&mut self, lambda: u32, site: u32) -> u32 {
        let described = self.get(lambda);
        match described.name {
            Some(name) => self.sites.inline(name, site),
            None => described.made,
        }
    }

    pub fn get(&self, lambda: u32) -> Described<'gc> {
        self.lambdas.get(&lambda).copied().unwrap_or_default()
    }

    /// Copies the description of lambda `from` to lambda `to`. A pass calls this when `to` is a copy of `from`.
    pub fn copy(&mut self, from: u32, to: u32) {
        if let Some(&described) = self.lambdas.get(&from) {
            self.lambdas.insert(to, described);
        }
    }
}

/// A record of one inlined call: the name of the procedure whose body was copied into the caller, and the site of the call that the body replaced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inlined<'gc> {
    /// The procedure's name, a symbol.
    pub name: Value<'gc>,
    pub call: u32,
}

/// A source site: a position, and the inlined call it is part of. `inlined` is an index into [`Sites::inlined`] plus one, or 0 for code that was written in the function it belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Site<'gc> {
    pub at: Position<'gc>,
    pub inlined: u32,
}

/// The source sites of the code being compiled. IR nodes refer to a site by its index plus one, so that 0 can stand for "no known position".
#[derive(Default)]
pub struct Sites<'gc> {
    pub sites: Vec<Site<'gc>>,
    pub inlined: Vec<Inlined<'gc>>,
    /// Cache for [`Sites::within`]. Maps an original site and an inlined call to the site already created for that pair.
    moved: HashMap<(u32, u32), u32>,
    /// The keys of `moved` in the order they were added, so [`Sites::rewind`] drops only the newer ones.
    moved_keys: Vec<(u32, u32)>,
}

/// The lengths of a [`Sites`]'s lists at one point. See [`Sites::rewind`].
#[derive(Clone, Copy, Debug)]
pub struct SitesMark {
    sites: usize,
    inlined: usize,
    moved: usize,
}

impl<'gc> Sites<'gc> {
    /// Adds a site for code at `at` that is not part of an inlined call.
    pub fn add(&mut self, at: Position<'gc>) -> u32 {
        self.sites.push(Site { at, inlined: 0 });
        self.sites.len() as u32
    }

    pub fn get(&self, site: u32) -> Option<Site<'gc>> {
        self.sites.get((site as usize).checked_sub(1)?).copied()
    }

    /// Adds a site for code at `at` that is part of the inlined call numbered `inlined`.
    pub fn add_in(&mut self, at: Position<'gc>, inlined: u32) -> u32 {
        self.sites.push(Site { at, inlined });
        self.sites.len() as u32
    }

    /// Records that the call at site `call` was replaced by the body of the procedure named `name`. Returns the number of the new inlined call.
    pub fn inline(&mut self, name: Value<'gc>, call: u32) -> u32 {
        self.inlined.push(Inlined { name, call });
        self.inlined.len() as u32
    }

    /// Returns the site for code at `site` once it is part of the inlined call `within`. Code that was already part of an inlined call keeps that call, which itself becomes part of `within`.
    pub fn within(&mut self, site: u32, within: u32) -> u32 {
        let Some(original) = self.get(site) else { return 0 };
        if let Some(&moved) = self.moved.get(&(site, within)) {
            return moved;
        }
        let inlined = match self.inlined.get((original.inlined as usize).wrapping_sub(1)).copied() {
            Some(inner) => {
                let call = self.within(inner.call, within);
                self.inline(inner.name, call)
            }
            None => within,
        };
        self.sites.push(Site { at: original.at, inlined });
        let moved = self.sites.len() as u32;
        self.moved.insert((site, within), moved);
        self.moved_keys.push((site, within));
        moved
    }

    /// Returns the current lengths, for [`Sites::rewind`].
    pub fn mark(&self) -> SitesMark {
        SitesMark { sites: self.sites.len(), inlined: self.inlined.len(), moved: self.moved_keys.len() }
    }

    /// Drops the sites and inlined calls added since `mark`. A compiler pass calls this when it throws away the code that it made.
    pub fn rewind(&mut self, mark: SitesMark) {
        self.sites.truncate(mark.sites);
        self.inlined.truncate(mark.inlined);
        for key in self.moved_keys.drain(mark.moved..) {
            self.moved.remove(&key);
        }
    }
}

/// Generates fresh variable and lambda identifiers, threaded across compiler passes.
#[derive(Clone, Copy, Debug)]
pub struct Supply {
    pub next_var: u32,
    pub next_lambda: u32,
}

impl Supply {
    pub fn fresh_var(&mut self) -> Var {
        let var = Var(self.next_var);
        self.next_var = self.next_var.checked_add(1).expect("fewer than 2^32 variables");
        var
    }

    pub fn fresh_lambda(&mut self) -> u32 {
        let id = self.next_lambda;
        self.next_lambda = self.next_lambda.checked_add(1).expect("fewer than 2^32 lambdas");
        id
    }
}
