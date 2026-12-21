//! The compiler options record that `gc_load_module` reads at `gc_compiler_options_addr()`. See
//! `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20. Every bit and offset is a fact of the layout JSON.

use crate::layout::{
    COMPILER_OPTIONS_ABORT_TRIALS, COMPILER_OPTIONS_BYTES, COMPILER_OPTIONS_CP0, COMPILER_OPTIONS_FLAGS, COMPILER_OPTIONS_NO_LIMIT,
    COMPILER_OPTIONS_OWN_INLINE_LIMIT, COMPILER_OPTIONS_PASSES, CP0_BETA, CP0_BRANCHES, CP0_FACTS, CP0_FOLD, CP0_INLINE, CP0_OWN, CP0_PROPAGATE,
    CP0_REWRITE, CP0_WRAPPERS, PASSES_CASES, PASSES_CONTIFY, PASSES_CP0, PASSES_ESCAPES, PASSES_LICM, PASSES_LOCALS, PASSES_MERGE,
    PASSES_PRUNE, PASSES_SPLIT, PASSES_TYPES,
};

/// How the runtime compiles a module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompilerOptions {
    /// The optional passes that run.
    pub passes: Passes,
    /// The optional parts of cp0 that run. With none, cp0 still copies the code and drops what is plainly dead.
    pub cp0: Cp0Passes,
    /// Aborts every inlining trial and turns off [`Cp0Passes::WRAPPERS`]. The code must be the same as without `INLINE` and
    /// `WRAPPERS`; a difference means that an abort left a change behind.
    pub abort_trials: bool,
    /// The most template nodes that cp0 may expand in one module for calls of the module's own procedures. Every try counts,
    /// also one that aborts. `None` sets no limit, and `Some(0)` turns such inlining off, as clearing [`Cp0Passes::OWN`] does.
    pub own_inline_limit: Option<u32>,
}

impl CompilerOptions {
    pub const DEFAULT: CompilerOptions = CompilerOptions { passes: Passes::all(), cp0: Cp0Passes::all(), abort_trials: false, own_inline_limit: None };

    /// Returns the record of these options, as `gc_load_module` reads it.
    pub(crate) fn record(&self) -> [u8; COMPILER_OPTIONS_BYTES as usize] {
        let flags = if self.abort_trials {
            COMPILER_OPTIONS_ABORT_TRIALS
        } else {
            0
        };
        // The largest limit would read as none; one less is as good as none.
        let limit = match self.own_inline_limit {
            Some(limit) => limit.min(COMPILER_OPTIONS_NO_LIMIT - 1),
            None => COMPILER_OPTIONS_NO_LIMIT,
        };
        let words = [
            (COMPILER_OPTIONS_PASSES, u32::from(self.passes.bits())),
            (COMPILER_OPTIONS_CP0, u32::from(self.cp0.bits())),
            (COMPILER_OPTIONS_FLAGS, flags),
            (COMPILER_OPTIONS_OWN_INLINE_LIMIT, limit),
        ];
        let mut record = [0; COMPILER_OPTIONS_BYTES as usize];
        for (offset, word) in words {
            let start = offset as usize;
            record[start..start + 4].copy_from_slice(&word.to_le_bytes());
        }
        record
    }
}

impl Default for CompilerOptions {
    fn default() -> Self {
        CompilerOptions::DEFAULT
    }
}

bitflags::bitflags! {
    /// A set of the optional passes (`passes.*` of the layout JSON). A pass that is not in the set is not run. Every set gives
    /// code that runs the same.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct Passes: u16 {
        /// `cp0`, the optimizer that runs first. Without it, [`Cp0Passes`] does nothing.
        const CP0 = PASSES_CP0;
        /// Turns escape-only continuations into local jumps.
        const ESCAPES = PASSES_ESCAPES;
        /// Replaces local structs, boxes and table literals with their fields.
        const LOCALS = PASSES_LOCALS;
        /// Removes bindings that nothing uses.
        const PRUNE = PASSES_PRUNE;
        /// Recovers the kinds of values and removes the tests they decide.
        const TYPES = PASSES_TYPES;
        /// Turns local procedures whose calls all return to one place into jumps.
        const CONTIFY = PASSES_CONTIFY;
        /// Turns a chain of tests of one variable into one jump.
        const CASES = PASSES_CASES;
        /// Reuses earlier reads and calls.
        const MERGE = PASSES_MERGE;
        /// Moves code that gives the same value in every round of a loop to before the loop.
        const LICM = PASSES_LICM;
        /// Splits a local `case-lambda` procedure into one procedure per clause when every call picks a clause.
        const SPLIT = PASSES_SPLIT;
    }
}

bitflags::bitflags! {
    /// A set of the optional parts of cp0 (`cp0.*` of the layout JSON).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct Cp0Passes: u16 {
        /// Inlines calls of known procedures, imported, own or local, by trials.
        const INLINE = CP0_INLINE;
        /// Turns a call of a procedure that only wraps one operation, such as `car`, into that operation, without a trial.
        const WRAPPERS = CP0_WRAPPERS;
        /// Runs an intrinsic call whose arguments are all constants at compile time.
        const FOLD = CP0_FOLD;
        /// Picks the branch of an `if` or a `switch` whose test is known, and learns facts from tests.
        const BRANCHES = CP0_BRANCHES;
        /// Replaces a variable bound to a constant or to another variable with that value.
        const PROPAGATE = CP0_PROPAGATE;
        /// Inlines a `lambda` in call position, and a procedure that is called once and used nowhere else.
        const BETA = CP0_BETA;
        /// Rewrites an intrinsic call by the shapes of its arguments, such as `(car (cons a b))` to `a`.
        const REWRITE = CP0_REWRITE;
        /// Learns what variables hold and uses it in intrinsic calls, such as a field read of a known struct.
        const FACTS = CP0_FACTS;
        /// Lets [`Cp0Passes::INLINE`] inline calls of the module's own procedures.
        const OWN = CP0_OWN;
    }
}
