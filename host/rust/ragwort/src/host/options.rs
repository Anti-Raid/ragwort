//! The compiler options record that `gch_load_module` reads at `gch_compiler_options_addr()`. See
//! `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20. Every bit and offset is a fact of the layout JSON.

use ragwort_wasm_engine::layout::{
    COMPILER_OPTIONS_ABORT_TRIALS, COMPILER_OPTIONS_AUTO, COMPILER_OPTIONS_BYTES, COMPILER_OPTIONS_CP0, COMPILER_OPTIONS_FLAGS, COMPILER_OPTIONS_LITE, COMPILER_OPTIONS_NO_UNSAFE, COMPILER_OPTIONS_NO_LIMIT,
    COMPILER_OPTIONS_OWN_INLINE_LIMIT, COMPILER_OPTIONS_PASSES, CP0_BETA, CP0_BRANCHES, CP0_EXPORT, CP0_FACTS, CP0_FOLD, CP0_INLINE, CP0_OWN, CP0_PROPAGATE,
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
    /// also one that aborts, since those cost compile time too. A call whose template no longer fits compiles as a plain call.
    /// The calls are counted in compile order, which is the same for the same source. `None` sets no limit, and `Some(0)` turns
    /// such inlining off, as clearing [`Cp0Passes::OWN`] does.
    pub own_inline_limit: Option<u32>,
    /// What the code of the load runs as. Code of all tiers can call each other, so each load can choose.
    pub tier: Tier,
    /// Compiles the safe version of each `(rg/unsafe fast safe)`, for a host whose scripts must not damage the memory of their runtime. Set it for
    /// each load, also for the modules that scripts require.
    pub no_unsafe: bool,
}

/// What a load compiles to.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Tier {
    /// Wasm modules, which the engine compiles to machine code before the first form runs.
    #[default]
    Compiled,
    /// Bytecode, which loads faster and runs slower. Experimental.
    Bytecode,
    /// Bytecode, of which [`Host::hot_code`](crate::host::Host::hot_code) compiles what runs often. The host has to call it now and then. Experimental.
    Auto,
}

impl CompilerOptions {
    pub const DEFAULT: CompilerOptions = CompilerOptions { passes: Passes::all(), cp0: Cp0Passes::all(), abort_trials: false, own_inline_limit: None, tier: Tier::Compiled, no_unsafe: false };

    /// Returns the record of these options, as `gch_load_module` reads it.
    pub fn record(&self) -> [u8; COMPILER_OPTIONS_BYTES as usize] {
        let mut flags = 0;
        if self.abort_trials {
            flags |= COMPILER_OPTIONS_ABORT_TRIALS;
        }
        if self.no_unsafe {
            flags |= COMPILER_OPTIONS_NO_UNSAFE;
        }
        flags |= match self.tier {
            Tier::Compiled => 0,
            Tier::Bytecode => COMPILER_OPTIONS_LITE,
            Tier::Auto => COMPILER_OPTIONS_LITE | COMPILER_OPTIONS_AUTO,
        };
        // The largest limit would read as none; one less is as good as none.
        let limit = match self.own_inline_limit {
            Some(limit) => limit.min(COMPILER_OPTIONS_NO_LIMIT - 1),
            None => COMPILER_OPTIONS_NO_LIMIT,
        };
        let words = [
            (COMPILER_OPTIONS_PASSES, self.passes.bits()),
            (COMPILER_OPTIONS_CP0, self.cp0.bits()),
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
    pub struct Passes: u32 {
        /// `cp0`, the optimizer that runs first. Without it, [`Cp0Passes`] does nothing.
        const CP0 = PASSES_CP0;
        /// `escapes`: turns escape-only continuations into local jumps.
        const ESCAPES = PASSES_ESCAPES;
        /// `locals`: replaces local boxes and tables with their fields.
        const LOCALS = PASSES_LOCALS;
        /// `prune`: removes bindings that nothing uses.
        const PRUNE = PASSES_PRUNE;
        /// `types`: recovers the kinds of values and removes the tests they decide.
        const TYPES = PASSES_TYPES;
        /// `contify`: turns local procedures whose calls all return to one place into jumps.
        const CONTIFY = PASSES_CONTIFY;
        /// `cases`: turns a chain of tests of one variable into one jump.
        const CASES = PASSES_CASES;
        /// `merge`: reuses earlier reads and calls.
        const MERGE = PASSES_MERGE;
        /// `licm`: moves code that gives the same value in every round of a loop to before the loop.
        const LICM = PASSES_LICM;
        /// `split`: splits a local `case-lambda` procedure into one procedure per clause when every call picks a clause. It runs
        /// before cp0.
        const SPLIT = PASSES_SPLIT;
    }
}

bitflags::bitflags! {
    /// A set of the parts of cp0, the optimizer that runs first (`cp0.*` of the layout JSON). Every set gives code that runs the
    /// same.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct Cp0Passes: u32 {
        /// Inlines calls of known procedures, imported, own or local, by trials.
        const INLINE = CP0_INLINE;
        /// Turns a call of a procedure that only wraps one operation, such as `car`, into that operation, without a trial.
        const WRAPPERS = CP0_WRAPPERS;
        /// Runs an intrinsic call whose arguments are all constants at compile time, and joins the constant parts of an
        /// interpolated string.
        const FOLD = CP0_FOLD;
        /// Picks the branch of an `if` or a `switch` whose test is known, and learns facts from tests.
        const BRANCHES = CP0_BRANCHES;
        /// Replaces a variable bound to a constant or to another variable with that value.
        const PROPAGATE = CP0_PROPAGATE;
        /// Inlines a `lambda` in call position, and a procedure that is called once and used nowhere else. Neither needs a trial.
        /// It costs no compile time: without it, the later passes compile more closures.
        const BETA = CP0_BETA;
        /// Rewrites an intrinsic call by the shapes of its arguments, such as `(car (cons a b))` to `a` and `(pair? (cons a b))`
        /// to `#t`, by the rules of the intrinsics.
        const REWRITE = CP0_REWRITE;
        /// Learns what variables hold, such as the parts of a pair or table built in place, and uses it and the facts of tests
        /// in intrinsic calls, such as a read of a known table.
        const FACTS = CP0_FACTS;
        /// Lets [`Cp0Passes::INLINE`] inline calls of the module's own procedures. Without it, a loader need not wait for a
        /// form's callees before compiling it, which saves compile time on large modules.
        const OWN = CP0_OWN;
        /// Keeps the templates of the exported procedures, so that modules that import them can inline their calls. A template takes
        /// memory for as long as its module lives. Without it, calls inside the module and the procedures of table types are still inlined.
        const EXPORT = CP0_EXPORT;
    }
}
