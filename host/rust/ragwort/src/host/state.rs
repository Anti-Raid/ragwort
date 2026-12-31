//! What the host keeps for a runtime ([`State`]).

use std::cell::Cell;

use crate::host::base::RootSlot;
use crate::host::linked::LinkedModules;
use crate::host::{Externals, Roots};

/// What the host keeps for one runtime. Every [`Host`](crate::host::Host) of that runtime borrows it.
pub struct State {
    roots: Roots,
    externals: Externals,
    linked: LinkedModules,
    /// How many calls that run code are under way, each one inside a host function that the one before it called.
    runs: Cell<u32>,
}

impl State {
    /// Creates the state of a new runtime. The root slots below `first` are for other uses.
    pub fn new(first: RootSlot) -> Self {
        Self { roots: Roots::new(first), externals: Externals::default(), linked: LinkedModules::default(), runs: Cell::new(0) }
    }

    /// Returns which root slots of the runtime are taken.
    #[inline]
    pub fn roots(&self) -> &Roots {
        &self.roots
    }

    /// Returns the values that the externals of the runtime stand for.
    #[inline]
    pub fn externals(&self) -> &Externals {
        &self.externals
    }

    /// Returns which compiled modules the runtime has linked.
    #[inline]
    pub fn linked(&self) -> &LinkedModules {
        &self.linked
    }

    /// Returns how many calls that run code are under way.
    #[inline]
    pub fn runs(&self) -> u32 {
        self.runs.get()
    }

    /// Sets how many calls that run code are under way. Whoever makes one adds it, and takes it away once it has returned.
    pub fn set_runs(&self, runs: u32) {
        self.runs.set(runs);
    }
}
