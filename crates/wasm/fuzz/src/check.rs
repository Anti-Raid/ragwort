//! Runs a case in every configuration and compares what they observed.
//!
//! There are two rounds. Between them the guarded region gives a range of words back to the system, and the other
//! configurations zero the same range by hand, so the second round checks stores made over released pages.

use ragwort_wasm_memory::wasmtime::Module;
#[cfg(unix)]
use ragwort_wasm_memory::{ArenaStore, GuardedRegion, PAGE_WORDS, SharedRegion};

use crate::case::Case;
use crate::run::{self, Engines, Outcome, Run};

/// How a case ended.
pub enum Verdict {
    Passed,
    /// A stack overflow, whose depth may differ between configurations, cut the comparison short.
    Inconclusive,
    /// The input gave no usable module, for the reason given.
    Rejected(&'static str),
    Finding(Finding),
}

/// A broken rule.
pub struct Finding {
    pub rule: &'static str,
    pub detail: String,
}

impl Verdict {
    fn finding(rule: &'static str, detail: String) -> Verdict {
        Verdict::Finding(Finding { rule, detail })
    }
}

/// A compared configuration and what it observed.
struct Observed<'r> {
    name: &'static str,
    run: &'r Run,
}

pub fn check(bytes: &[u8], engines: &Engines) -> Verdict {
    let case = match Case::new(bytes, &engines.reference) {
        Ok(case) => case,
        Err(reason) => return Verdict::Rejected(reason),
    };
    let plain_module = match Module::new(engines.arena.engine(), &case.wasm) {
        Ok(module) => module,
        Err(error) => return Verdict::finding("compile", format!("the arena engine rejected a module the reference compiled: {error}")),
    };
    check_rounds(&case, engines, &plain_module)
}

#[cfg(unix)]
fn check_rounds(case: &Case, engines: &Engines, plain_module: &Module) -> Verdict {
    let guarded_module = match Module::new(engines.guarded.engine(), &case.wasm) {
        Ok(module) => module,
        Err(error) => return Verdict::finding("compile", format!("the guarded engine rejected a module the reference compiled: {error}")),
    };
    let words = case.pages as usize * PAGE_WORDS;
    let Some(mut guarded) = filled_region(words, &case.initial) else {
        return Verdict::finding("region", format!("GuardedRegion::new({words}) failed"));
    };
    let Some(unguarded) = filled_region(words, &case.initial) else {
        return Verdict::finding("region", format!("GuardedRegion::new({words}) failed"));
    };
    let Some(shared) = filled_shared_region(words, &case.initial) else {
        return Verdict::finding("region", format!("SharedRegion::new_guarded({words}) failed"));
    };
    let Ok(mut shared_store) = ArenaStore::from_shared(&engines.guarded, shared.clone()) else {
        return Verdict::finding("region", format!("ArenaStore::from_shared({words}) failed"));
    };

    let reference = run::reference(&engines.reference, case, &case.initial);
    let plain = run::plain(&engines.arena, plain_module, case, &case.initial);
    let on_guarded = run::region(&engines.guarded, &guarded_module, case, &guarded);
    let on_unguarded = run::region(&engines.arena, plain_module, case, &unguarded);
    let on_shared = run::shared_round(&engines.guarded, &mut shared_store, &shared, &guarded_module, case);
    let others = [
        Observed { name: "plain slice", run: &plain },
        Observed { name: "guarded region", run: &on_guarded },
        Observed { name: "region on the unguarded engine", run: &on_unguarded },
        Observed { name: "shared guarded store", run: &on_shared },
    ];
    let first = compare_all(&reference, &others, "round 1");
    if !matches!(first, Verdict::Passed) {
        return first;
    }
    if let Some(verdict) = canaries(&plain) {
        return verdict;
    }

    let released = guarded.release(case.release.clone());
    let shared_released = shared.release(case.release.clone());
    if shared_released != released {
        return Verdict::finding("release", format!("SharedRegion::release returned {shared_released:?}, GuardedRegion::release returned {released:?}"));
    }
    let mut expected = reference.words.clone();
    for (index, cell) in guarded.words().iter().enumerate() {
        let inside = released.contains(&index);
        let want = if inside {
            0
        } else {
            expected[index]
        };
        if cell.get() != want {
            return Verdict::finding(
                "release",
                format!("release({:?}) returned {released:?}; word {index} reads {:#x}, expected {want:#x}", case.release, cell.get()),
            );
        }
    }
    for index in released {
        expected[index] = 0;
    }
    let reference = run::reference(&engines.reference, case, &expected);
    let plain = run::plain(&engines.arena, plain_module, case, &expected);
    let on_guarded = run::region(&engines.guarded, &guarded_module, case, &guarded);
    let on_shared = run::shared_round(&engines.guarded, &mut shared_store, &shared, &guarded_module, case);
    let others = [
        Observed { name: "plain slice", run: &plain },
        Observed { name: "guarded region", run: &on_guarded },
        Observed { name: "shared guarded store", run: &on_shared },
    ];
    let second = compare_all(&reference, &others, "round 2");
    if !matches!(second, Verdict::Passed) {
        return second;
    }
    match canaries(&plain) {
        Some(verdict) => verdict,
        None => Verdict::Passed,
    }
}

#[cfg(not(unix))]
fn check_rounds(case: &Case, engines: &Engines, plain_module: &Module) -> Verdict {
    let reference = run::reference(&engines.reference, case, &case.initial);
    let plain = run::plain(&engines.arena, plain_module, case, &case.initial);
    let verdict = compare_all(&reference, &[Observed { name: "plain slice", run: &plain }], "round 1");
    if !matches!(verdict, Verdict::Passed) {
        return verdict;
    }
    match canaries(&plain) {
        Some(verdict) => verdict,
        None => Verdict::Passed,
    }
}

#[cfg(unix)]
fn filled_region(words: usize, initial: &[u64]) -> Option<GuardedRegion> {
    let region = GuardedRegion::new(words)?;
    for (cell, word) in region.words().iter().zip(initial) {
        cell.set(*word);
    }
    Some(region)
}

#[cfg(unix)]
fn filled_shared_region(words: usize, initial: &[u64]) -> Option<SharedRegion> {
    let region = SharedRegion::new_guarded(words)?;
    for (cell, word) in region.words().iter().zip(initial) {
        cell.set(*word);
    }
    Some(region)
}

fn canaries(plain: &Run) -> Option<Verdict> {
    if !plain.changed_canaries.is_empty() {
        return Some(Verdict::finding("canary", format!("words around the plain slice changed at positions {:?}", plain.changed_canaries)));
    }
    if plain.outside_panicked {
        return Some(Verdict::finding("outside-enter", "a call made outside ArenaStore::enter panicked".to_owned()));
    }
    None
}

fn compare_all(reference: &Run, others: &[Observed<'_>], round: &str) -> Verdict {
    for other in others {
        let verdict = compare(reference, other, round);
        if !matches!(verdict, Verdict::Passed) {
            return verdict;
        }
    }
    Verdict::Passed
}

fn compare(reference: &Run, other: &Observed<'_>, round: &str) -> Verdict {
    let name = other.name;
    let run = other.run;
    if reference.instantiated.is_stack_overflow() || run.instantiated.is_stack_overflow() {
        return Verdict::Inconclusive;
    }
    if reference.instantiated != run.instantiated {
        return Verdict::finding("mismatch", format!("{round}, {name}: instantiation {:?}, reference {:?}", run.instantiated, reference.instantiated));
    }
    let count = reference.calls.len().max(run.calls.len());
    for index in 0..count {
        let expected = reference.calls.get(index).unwrap_or(&Outcome::Skipped);
        let observed = run.calls.get(index).unwrap_or(&Outcome::Skipped);
        if expected.is_stack_overflow() || observed.is_stack_overflow() {
            return Verdict::Inconclusive;
        }
        if expected != observed {
            return Verdict::finding("mismatch", format!("{round}, {name}: call {index} gave {observed:?}, reference {expected:?}"));
        }
    }
    if reference.globals != run.globals {
        return Verdict::finding("mismatch", format!("{round}, {name}: globals {:?}, reference {:?}", run.globals, reference.globals));
    }
    if reference.words.len() != run.words.len() {
        return Verdict::finding("mismatch", format!("{round}, {name}: {} words, reference {}", run.words.len(), reference.words.len()));
    }
    for (index, (observed, expected)) in run.words.iter().zip(&reference.words).enumerate() {
        if observed != expected {
            return Verdict::finding("mismatch", format!("{round}, {name}: word {index} is {observed:#x}, reference {expected:#x}"));
        }
    }
    Verdict::Passed
}
