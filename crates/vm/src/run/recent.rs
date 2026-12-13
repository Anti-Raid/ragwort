//! The inner loop's cache of the closures it loaded last.

use super::*;

/// The parts of a closure's code in a [`Procedure`].
#[derive(Clone, Copy)]
struct Parts<'gc> {
    code: Gc<'gc, Bytecode>,
    ops: &'gc [Op],
    constants: Constants<'gc>,
    variables: Option<Slots<'gc>>,
    arity: i64,
    link: u8,
    clauses: Option<&'gc Clauses>,
}

/// The number of closures that [`Recent`] keeps loaded, in sets of [`WAYS`] entries.
/// The cache is built at the start of each run, so a larger one costs more than it saves.
pub(super) const LOADED: usize = 16;
const WAYS: usize = 4;
/// The number of codes whose parts [`Recent`] keeps.
const CODES: usize = 4;

/// Per-run inner-loop cache: the closures loaded last and coroutine idle-list parameters.
/// The closures are in sets of [`WAYS`] entries, chosen by a hash of the closure.
///
/// The context refers to the entry of the running closure. Neither a closure's code nor its upvalue slots change, so an entry stays
/// right for the whole step. An entry is loaded again in place, through its cells, and never while the context refers to it.
pub(crate) struct Recent<'gc> {
    loaded: [OnceCell<Loaded<'gc>>; LOADED],
    /// Counts the closures loaded, to pick the entry that the next one replaces in its set.
    turn: Cell<usize>,
    /// The parts of the codes that were loaded last.
    codes: [Cell<Option<Parts<'gc>>>; CODES],
    /// Root task owning the idle coroutine list (see [`Coroutine::keep_idle`]).
    pub(super) root: Gc<'gc, Task>,
    /// Max idle coroutines retained.
    pub(super) idle: usize,
}

impl<'gc> Recent<'gc> {
    pub(crate) fn new(root: Gc<'gc, Task>, idle: usize) -> Self {
        Recent { loaded: [const { OnceCell::new() }; LOADED], turn: Cell::new(0), codes: [const { Cell::new(None) }; CODES], root, idle }
    }

    /// Returns the entry that holds `closure`, loading it first if needed. A load never replaces entry `keep`.
    #[inline(always)]
    pub(super) fn find(&self, mc: &Mutation<'gc>, closure: Gc<'gc, Closure>, keep: usize) -> Result<usize, Fault> {
        // Fibonacci hashing spreads closures that were allocated one after another.
        let set = (closure.region_index().wrapping_mul(0x9E37_79B9) >> 30) as usize * WAYS;
        let ways = self.loaded.get(set..set + WAYS).unwrap_or_default();
        for (way, entry) in ways.iter().enumerate() {
            if let Some(loaded) = entry.get()
                && loaded.closure() == closure.region_index()
            {
                return Ok(set + way);
            }
        }
        self.fill(mc, closure, set, keep)
    }

    /// Returns entry `at`, which [`Recent::find`] gave.
    #[inline(always)]
    pub(super) fn at(&self, at: usize) -> Result<&Loaded<'gc>, Fault> {
        self.loaded[at % LOADED].get().ok_or(Fault::Malformed)
    }

    /// Loads `closure` into an entry of the set that starts at `set` other than `keep`, and returns the entry.
    #[inline(never)]
    fn fill(&self, mc: &Mutation<'gc>, closure: Gc<'gc, Closure>, set: usize, keep: usize) -> Result<usize, Fault> {
        let code = closure.code(mc).ok_or(Fault::Malformed)?;
        let Parts { ops, constants, variables, arity, link, clauses, .. } = self.parts(mc, code)?;
        let turn = self.turn.get();
        self.turn.set(turn.wrapping_add(1));
        let mut at = (set + turn % WAYS) % LOADED;
        if at == keep {
            at = (set + (turn + 1) % WAYS) % LOADED;
        }
        let procedure = Procedure { closure: closure.region_index(), code, ops, constants, variables, upvalues: closure.items(mc), arity, link, clauses };
        match self.loaded[at].get() {
            Some(loaded) => loaded.set(procedure),
            None => {
                self.loaded[at].get_or_init(|| Loaded::new(procedure));
            }
        }
        Ok(at)
    }

    /// Returns the parts of `code`. Code that is not among the last [`CODES`] is loaded, and it replaces one of them.
    /// Closures made by one lambda share their code, such as the bodies of many coroutines, so this hits where [`Recent::find`] misses.
    fn parts(&self, mc: &Mutation<'gc>, code: Gc<'gc, Bytecode>) -> Result<Parts<'gc>, Fault> {
        for parts in &self.codes {
            if let Some(parts) = parts.get()
                && parts.code == code
            {
                return Ok(parts);
            }
        }
        let ops = code.ops(mc).ok_or(Fault::Malformed)?;
        let constants = Constants::of(code.constants(mc)).ok_or(Fault::Malformed)?;
        let clauses = Linkage(mc).clauses_of(code)?;
        let arity = code.arity(mc);
        let link = match clauses {
            Some(clauses) => clauses.link(),
            None => frame::Link::slot(arity),
        };
        let variables = code.module(mc).map(|module| module.items(mc));
        let parts = Parts { code, ops, constants, variables, arity, link, clauses };
        self.codes[self.turn.get() % CODES].set(Some(parts));
        Ok(parts)
    }
}
