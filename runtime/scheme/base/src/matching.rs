//! Racket-style `match` macro.
//!
//! `(match e clause ...)` evaluates `e` and runs the first matching clause body (supporting
//! `[pattern body ...+]`, `[pattern #:when test body ...+]`, and `[pattern (=> id) body ...+]`),
//! raising an error if none match. Unreachable clauses and capitalized non-variant pattern
//! variables trigger warnings; enum matches must be exhaustive (see `structs`).
//!
//! Patterns compile to a sequence of [`Step`]s, which [`Matching::emit`] lowers to `if`/`let`
//! forms with failure thunks (contified into jumps by the compiler). Adjacent clauses sharing a
//! pure leading step are grouped so tests and reads are shared.

use std::collections::HashMap;

use ragwort_common_front::module::WarningKind;
use ragwort_common_types::gc::Gc;
use ragwort_common_core::objects::{Struct, StructFields, StructType, StructTypeFields};
use ragwort_common_core::structs::Structs;
use ragwort_common_front::steps::{self, Step as Next};
use ragwort_common_types::gc::Value;
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbol;

use crate::expand::{Aux, Expander};
use crate::scope::Set;
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

/// Temporary variable identified by unique index `n`.
#[derive(Clone, Copy)]
struct Temp {
    n: u32,
    stx: Stx,
}

/// Pure shape predicate tested on a temporary.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Pair,
    Null,
    List,
    Vector,
    Length(usize),
    /// Struct type at this index in `Matcher::structs`.
    Struct(usize),
    /// Unit variant instance at this index in `Matcher::units`.
    Unit(usize),
}

/// Extracted component of a value; `Field(of, index)` is field `index` of `Matcher::structs[of]`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Part {
    Car,
    Cdr,
    Item(usize),
    Field(usize, usize),
}

/// Sub-pattern of a struct pattern with its target field indices (multiple if followed by `...`).
#[derive(Clone)]
struct FieldPat {
    pat: Stx,
    fields: Vec<usize>,
    repeats: bool,
}

/// Struct type referenced by a pattern: syntax expression and GC type descriptor.
struct Named<'gc> {
    kind: Stx,
    key: Value<'gc>,
}

/// Single step in a compiled pattern, executed in order.
enum Step {
    /// Fails unless the temporary satisfies `Shape`.
    Is(Shape, Temp),
    /// Binds the first temporary to a component of the second (memoized per `(target, Part)`).
    Get(Temp, Part, Temp),
    /// Fails unless the expression evaluates to truthy.
    Test(Stx),
    /// Binds a temporary to an expression for subsequent steps.
    Bind(Temp, Stx),
    /// Binds a pattern variable to an expression.
    Var(Stx, Stx),
    /// Succeeds on the first matching alternative, binding `results` to its `values`.
    Or { alts: Vec<Vec<Step>>, values: Vec<Vec<Stx>>, results: Vec<Stx> },
    /// Succeeds if the nested steps fail.
    Not(Vec<Step>),
    /// Matches each element of `list` (bound to `item`) against `steps`, collecting `values` into `results`.
    Each { list: Temp, item: Temp, steps: Vec<Step>, values: Vec<Stx>, results: Vec<Stx> },
}

impl Step {
    /// Returns `true` if `self` and `other` are identical pure steps that adjacent clauses can share.
    fn shares(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Is(shape, temp), Self::Is(other, other_temp)) => shape == other && temp.n == other_temp.n,
            (Self::Get(temp, ..), Self::Get(other_temp, ..)) => temp.n == other_temp.n,
            _ => false,
        }
    }
}

/// Parsed clause body with optional `#:when` guard and `(=> id)` failure continuation.
struct Body {
    clause: Stx,
    guard: Option<Stx>,
    escape: Option<Stx>,
    body: Vec<Stx>,
}

/// Hygienic pattern variable key: `(symbol, scope_set)`.
type Key<'gc> = (Symbol<'gc>, Set);

/// Per-`match` expansion state: temporary counter, memoized part reads, current pattern bindings, and referenced struct/unit types.
struct Matcher<'gc> {
    at: Stx,
    temps: u32,
    parts: HashMap<(u32, Part), Temp>,
    seen: Vec<Seen<'gc>>,
    structs: Vec<Named<'gc>>,
    units: Vec<Value<'gc>>,
    /// The number of the temporary that holds the subject, if the subject is the name of a kind. See `Expander::names_kind`.
    kind_subject: Option<u32>,
}

/// Bound pattern variable with its identifier, hygienic key, and bound value expression.
#[derive(Clone, Copy)]
struct Seen<'gc> {
    id: Stx,
    symbol: Symbol<'gc>,
    set: Set,
    value: Stx,
}

impl<'gc> Seen<'gc> {
    fn key(&self) -> Key<'gc> {
        (self.symbol, self.set)
    }
}

// Iterative drop to avoid stack overflow on deeply nested patterns.
impl Drop for Step {
    fn drop(&mut self) {
        let mut todo = Vec::new();
        self.take_inner(&mut todo);
        while let Some(steps) = todo.pop() {
            for mut step in steps {
                step.take_inner(&mut todo);
            }
        }
    }
}

impl Step {
    fn take_inner(&mut self, todo: &mut Vec<Vec<Step>>) {
        match self {
            Step::Or { alts, .. } => todo.append(alts),
            Step::Not(steps) | Step::Each { steps, .. } => todo.push(std::mem::take(steps)),
            _ => {}
        }
    }
}

/// Active `match` expander; `out` is a stack of step lists for nested pattern compilation.
struct Matching<'e, 'a, 'gc> {
    ex: &'e mut Expander<'a, 'gc>,
    m: Matcher<'gc>,
    out: Vec<Vec<Step>>,
}

/// Trampoline step for pattern compilation (see [`steps`]).
type Pat<'e, 'a, 'gc> = Next<'e, Matching<'e, 'a, 'gc>, (Temp, Stx), (), ExpandError>;

/// Trampoline step for `match` code generation.
type Em<'s, 'e, 'a, 'gc> = Next<'s, Matching<'e, 'a, 'gc>, Code<'s>, Stx, ExpandError>;

/// Remaining steps of a clause paired with its body.
type Clause<'s> = (&'s [Step], &'s Body);

/// Dispatch tag for `match` code generation.
enum Code<'s> {
    /// Arguments to [`Matching::emit`].
    Emit(&'s [Step], Stx, Stx),
    /// Arguments to [`Matching::tries`].
    Tries(Vec<Clause<'s>>, Stx),
    /// Arguments to [`Matching::match_run`].
    Run(Vec<Clause<'s>>, Stx),
}

/// State while compiling an `or` pattern (`before` snapshots `Matcher::seen` prior to the pattern).
struct Or<'gc> {
    x: Temp,
    alts: Vec<Stx>,
    before: Vec<Seen<'gc>>,
    steps: Vec<Vec<Step>>,
    bound: Vec<Vec<Seen<'gc>>>,
}

/// State while emitting an `or` step in reverse order from last alternative to first.
struct Alternatives<'s> {
    alts: &'s [Vec<Step>],
    values: &'s [Vec<Stx>],
    left: usize,
    next: Option<Stx>,
    k: Stx,
    lambda: Stx,
    fail: Stx,
}

/// Coverage summary for a clause pattern, used for enum exhaustiveness checking.
enum Cover<'gc> {
    /// Matches every value.
    All,
    /// Matches `(variant_index, irrefutable)` pairs of the given enum.
    Variants(Gc<'gc, StructType>, Vec<(usize, bool)>),
    /// Non-variant pattern; disables strict exhaustiveness checking.
    Other,
}

/// Result of classifying one pattern for [`Matching::cover`].
enum Covering<'gc> {
    Done(Cover<'gc>),
    /// Nested `and` (`true`) or `or` (`false`) sub-patterns.
    Nested(bool, Vec<Stx>),
}

/// Stack frame for iteratively combining `and`/`or` coverage in [`Matching::cover`].
struct Combine<'gc> {
    and: bool,
    /// Remaining sub-patterns in reverse order.
    rest: Vec<Stx>,
    /// Accumulated coverage so far (`None` before the first sub-pattern).
    found: Option<Cover<'gc>>,
    /// Number of bound variables before this pattern (restored between `or` branches).
    seen: usize,
    /// Whether an `and` contains a refutable sub-pattern that narrows variant coverage.
    refined: bool,
}

impl<'gc> Combine<'gc> {
    /// Incorporates the next sub-pattern's coverage, returning early if the combined result is already determined.
    fn add(&mut self, cover: Cover<'gc>) -> Option<Cover<'gc>> {
        let found = self.found.take();
        match (self.and, cover, found) {
            (true, Cover::Other, found) => {
                self.refined = true;
                self.found = found;
                None
            }
            (false, Cover::Other, _) => Some(Cover::Other),
            (true, Cover::All, found) => {
                self.found = found;
                None
            }
            (true, Cover::Variants(kind, variants), None | Some(Cover::All)) => {
                self.found = Some(Cover::Variants(kind, variants));
                None
            }
            (true, Cover::Variants(..), Some(_)) => Some(Cover::Other),
            (false, Cover::All, _) => Some(Cover::All),
            (false, Cover::Variants(kind, variants), None) => {
                self.found = Some(Cover::Variants(kind, variants));
                None
            }
            (false, Cover::Variants(kind, variants), Some(Cover::Variants(base, mut all))) => {
                if base != kind {
                    return Some(Cover::Other);
                }
                all.extend(variants);
                self.found = Some(Cover::Variants(base, all));
                None
            }
            (false, Cover::Variants(..), Some(_)) => Some(Cover::Other),
        }
    }

    /// Finalizes the combined coverage (empty `and` matches everything; empty `or` matches nothing).
    fn finish(self) -> Cover<'gc> {
        match (self.and, self.found) {
            (true, Some(Cover::Variants(kind, variants))) if self.refined => Cover::Variants(kind, variants.into_iter().map(|(position, _)| (position, false)).collect()),
            (_, Some(found)) => found,
            (true, None) if self.refined => Cover::Other,
            (true, None) => Cover::All,
            (false, None) => Cover::Other,
        }
    }
}

/// Minimum distinct enum variants in leading clauses before [`Matching::dispatch`] emits a jump-table `switch`.
const MIN_VARIANTS: usize = 3;

/// Returns `true` if the clause matches every value unconditionally (making all following clauses unreachable).
fn matches_all(steps: &[Step], body: &Body) -> bool {
    body.guard.is_none() && body.escape.is_none() && steps.iter().all(|step| matches!(step, Step::Var(..)))
}

impl<'gc> Expander<'_, 'gc> {
    /// Expands `match` to `(let ((x expr)) (let ((none (lambda () (error ...)))) clauses))`.
    /// [`Matching::tries`] generates the code of the clauses.
    pub(crate) fn match_form(&mut self, stx: Stx, expr: Stx, clauses: &[Stx]) -> Result<Stx, ExpandError> {
        let matcher = Matcher { at: stx, temps: 0, parts: HashMap::new(), seen: Vec::new(), structs: Vec::new(), units: Vec::new(), kind_subject: None };
        Matching { ex: self, m: matcher, out: Vec::new() }.form(stx, expr, clauses)
    }
}

impl<'e, 'a, 'gc> Matching<'e, 'a, 'gc> {
    fn form(&mut self, stx: Stx, expr: Stx, clauses: &[Stx]) -> Result<Stx, ExpandError> {
        let target = self.temp()?;
        if self.ex.names_kind(expr)? {
            self.m.kind_subject = Some(target.n);
        }
        let none = self.temp()?.stx;
        let mut parsed = Vec::with_capacity(clauses.len());
        let mut covered = false;
        for &clause in clauses {
            self.m.seen.clear();
            if covered {
                self.ex.engine.warn(WarningKind::UnreachableClause, clause);
            }
            let (steps, body) = self.clause(target, clause)?;
            covered |= matches_all(&steps, &body);
            parsed.push((steps, body));
        }
        self.check_variants(stx, &parsed)?;
        let code = match self.dispatch(target, &parsed, none)? {
            Some(code) => code,
            None => {
                let parsed: Vec<_> = parsed.iter().map(|(steps, body)| (steps.as_slice(), body)).collect();
                steps::run(self, Code::Tries(parsed, none), Self::code)?
            }
        };
        let message = string::from_str(&Strings::new(self.ex.engine.mc), "match: no matching clause for")?.value();
        let message = self.ex.value(message, stx)?;
        let error = self.ex.build(stx, "error", &[&[message, target.stx]])?;
        let code = self.let_thunk(stx, none, error, code)?;
        self.ex.with_temp(stx, target.stx, expr, code)
    }

    /// Emits a jump-table `(switch (variant-index target 'enum) ... #:else (rest))` when at least
    /// [`MIN_VARIANTS`] distinct variants of a single enum lead `parsed`, grouping clauses by variant.
    /// Intervening clauses for other variants are safely skipped because variant tests are pure.
    fn dispatch(&mut self, target: Temp, parsed: &[(Vec<Step>, Body)], none: Stx) -> Result<Option<Stx>, ExpandError> {
        let at = self.m.at;
        let mut base = None;
        let mut groups: Vec<(usize, Vec<Clause<'_>>)> = Vec::new();
        let mut grouped = 0;
        for (steps, body) in parsed {
            let Some((kind, position)) = self.variant(steps, target) else { break };
            if base.is_some_and(|base| base != kind) {
                break;
            }
            base = Some(kind);
            // Variant check is already performed by the switch.
            let clause = (&steps[1..], body);
            match groups.iter_mut().find(|(seen, _)| *seen == position) {
                Some((_, clauses)) => clauses.push(clause),
                None => groups.push((position, vec![clause])),
            }
            grouped += 1;
        }
        let Some(base) = base else { return Ok(None) };
        if groups.len() < MIN_VARIANTS {
            return Ok(None);
        }
        let mut rest = Vec::new();
        for (steps, body) in &parsed[grouped..] {
            rest.push((steps.as_slice(), body));
        }
        let fail = if rest.is_empty() {
            none
        } else {
            self.temp()?.stx
        };
        let failed = self.ex.list(&[fail], at)?;
        let count = groups.iter().map(|&(position, _)| position + 1).max().unwrap_or(0);
        let mut arms = vec![failed; count];
        for (position, clauses) in groups {
            arms[position] = steps::run(self, Code::Tries(clauses, fail), Self::code)?;
        }
        let kind = self.ex.value(Value::object(self.ex.engine.mc, base), at)?;
        let kind = self.ex.quoted(kind, at)?;
        let index = self.ex.build(at, "variant-index", &[&[target.stx, kind]])?;
        let mut code = self.ex.switch(at, index, &arms, Some(failed))?;
        if !rest.is_empty() {
            let rest = steps::run(self, Code::Tries(rest, none), Self::code)?;
            code = self.let_thunk(at, fail, rest, code)?;
        }
        Ok(Some(code))
    }

    /// Returns `(enum_type, variant_index)` if `steps` begins with a variant check on `target`.
    fn variant(&self, steps: &[Step], target: Temp) -> Option<(Gc<'gc, StructType>, usize)> {
        let mc = self.ex.engine.mc;
        let kind = match *steps.first()? {
            Step::Is(Shape::Struct(of), temp) if temp.n == target.n => self.m.structs[of].key.downcast::<StructType>(mc)?,
            Step::Is(Shape::Unit(of), temp) if temp.n == target.n => self.m.units[of].downcast::<Struct>(mc)?.kind(mc)?,
            _ => return None,
        };
        Structs(mc).variant_of(kind)
    }

    /// Checks enum exhaustiveness for `match` form `stx`, failing with [`ExpandErrorKind::MissingVariant`]
    /// when a pure single-enum match omits any variant (guarded/escaped clauses and refutable sub-patterns
    /// do not count as covering a variant). Mixed or multi-enum matches emit [`WarningKind::UncheckedMatch`] instead.
    fn check_variants(&mut self, stx: Stx, parsed: &[(Vec<Step>, Body)]) -> Result<(), ExpandError> {
        let mut enums: Vec<(Gc<'gc, StructType>, Vec<usize>)> = Vec::new();
        let mut unchecked = false;
        for (_, body) in parsed {
            let pattern = self.ex.proper(body.clause)?[0];
            let guarded = body.guard.is_some() || body.escape.is_some();
            let (kind, variants) = match self.cover(pattern)? {
                Cover::All if guarded => continue,
                Cover::All => return Ok(()),
                Cover::Other => {
                    unchecked = true;
                    continue;
                }
                Cover::Variants(kind, variants) => (kind, variants),
            };
            let at = match enums.iter().position(|&(seen, _)| seen == kind) {
                Some(at) => at,
                None => {
                    enums.push((kind, Vec::new()));
                    enums.len() - 1
                }
            };
            if enums.len() > 1 {
                unchecked = true;
            }
            for (position, whole) in variants {
                if whole && !guarded {
                    enums[at].1.push(position);
                }
            }
        }
        let mc = self.ex.engine.mc;
        let mut missing = Vec::new();
        for (base, covered) in &enums {
            for (position, variant) in Structs(mc).variants(*base).into_iter().enumerate() {
                if !covered.contains(&position) {
                    let name = Symbol::of(variant.name(mc)).map(|name| string::chars(&Strings::new(mc), name.name(mc)).collect::<String>());
                    missing.push(format!("`{}`", name.unwrap_or_default()));
                }
            }
        }
        if missing.is_empty() {
            return Ok(());
        }
        if unchecked {
            self.ex.engine.warn(WarningKind::UncheckedMatch, stx);
            return Ok(());
        }
        Err(self.ex.error(ExpandErrorKind::MissingVariant { missing: missing.join(", ").into() }, stx))
    }

    /// Computes coverage of `pattern` iteratively via [`Combine`] frames (see [`Matching::check_variants`]).
    fn cover(&mut self, pattern: Stx) -> Result<Cover<'gc>, ExpandError> {
        let mut frames: Vec<Combine<'gc>> = Vec::new();
        let mut seen = Vec::new();
        let mut next = pattern;
        loop {
            let mut found = match self.cover_one(next, &mut seen)? {
                Covering::Done(cover) => cover,
                Covering::Nested(and, mut patterns) => {
                    patterns.reverse();
                    let first = patterns.pop();
                    let frame = Combine { and, rest: patterns, found: None, seen: seen.len(), refined: false };
                    match first {
                        Some(first) => {
                            frames.push(frame);
                            next = first;
                            continue;
                        }
                        None => frame.finish(),
                    }
                }
            };
            loop {
                let Some(frame) = frames.last_mut() else { return Ok(found) };
                if let Some(done) = frame.add(found) {
                    frames.pop();
                    found = done;
                    continue;
                }
                if let Some(pattern) = frame.rest.pop() {
                    if !frame.and {
                        seen.truncate(frame.seen);
                    }
                    next = pattern;
                    break;
                }
                found = frames.pop().expect("a frame").finish();
            }
        }
    }

    /// Classifies a single `pattern` node for [`Matching::cover`], tracking bound variables in `seen`.
    fn cover_one(&mut self, pattern: Stx, seen: &mut Vec<Key<'gc>>) -> Result<Covering<'gc>, ExpandError> {
        let mc = self.ex.engine.mc;
        let items = match self.ex.engine.tree.view(pattern)? {
            View::Id if self.ex.is_aux(pattern, Aux::Underscore)? => return Ok(Covering::Done(Cover::All)),
            View::Id => {
                let Some(unit) = self.ex.unit_variant(pattern)? else {
                    let fresh = self.irrefutable(pattern, seen)?;
                    return Ok(Covering::Done(if fresh { Cover::All } else { Cover::Other }));
                };
                let kind = unit.downcast::<Struct>(mc).and_then(|made| made.kind(mc));
                let Some((base, position)) = kind.and_then(|kind| Structs(mc).variant_of(kind)) else { return Ok(Covering::Done(Cover::Other)) };
                return Ok(Covering::Done(Cover::Variants(base, vec![(position, true)])));
            }
            View::List(items, None) if !items.is_empty() => items,
            _ => return Ok(Covering::Done(Cover::Other)),
        };
        let args = &items[1..];
        match self.ex.text(items[0]).as_deref() {
            Some("var") => {
                let fresh = self.irrefutable(pattern, seen)?;
                return Ok(Covering::Done(if fresh { Cover::All } else { Cover::Other }));
            }
            Some("and") => return Ok(Covering::Nested(true, args.to_vec())),
            Some("or") => return Ok(Covering::Nested(false, args.to_vec())),
            _ => {}
        }
        let Some(info) = self.ex.struct_info(items[0])? else { return Ok(Covering::Done(Cover::Other)) };
        let Some(kind) = info.kind.downcast::<StructType>(mc) else { return Ok(Covering::Done(Cover::Other)) };
        // `(Shape)` names the enum itself, and matches each of its variants.
        let count = Structs(mc).variants(kind).len();
        if count > 0 {
            return Ok(Covering::Done(Cover::Variants(kind, (0..count).map(|position| (position, true)).collect())));
        }
        let Some((base, position)) = Structs(mc).variant_of(kind) else { return Ok(Covering::Done(Cover::Other)) };
        let mut whole = true;
        for &arg in args {
            whole &= self.irrefutable(arg, seen)?;
        }
        Ok(Covering::Done(Cover::Variants(base, vec![(position, whole)])))
    }

    /// Returns `true` if `pattern` matches every value (`_`, `...`, or a fresh variable / `(var id)`), recording new variables in `seen`.
    fn irrefutable(&mut self, pattern: Stx, seen: &mut Vec<Key<'gc>>) -> Result<bool, ExpandError> {
        let id = match self.ex.engine.tree.view(pattern)? {
            View::Id if self.ex.is_aux(pattern, Aux::Underscore)? || self.ex.is_aux(pattern, Aux::Ellipsis)? => return Ok(true),
            View::Id if self.ex.unit_variant(pattern)?.is_some() => return Ok(false),
            View::Id => pattern,
            View::List(items, None) => match *items {
                [head, id] if self.ex.text(head).as_deref() == Some("var") && self.ex.is_id(id) => id,
                _ => return Ok(false),
            },
            _ => return Ok(false),
        };
        let key = (self.ex.engine.tree.symbol(id).expect("an identifier"), self.ex.engine.tree.scopes_of(id)?);
        if seen.contains(&key) {
            return Ok(false);
        }
        seen.push(key);
        Ok(true)
    }

    /// Builds `(let ((name (lambda () body))) code)`.
    fn let_thunk(&mut self, at: Stx, name: Stx, body: Stx, code: Stx) -> Result<Stx, ExpandError> {
        let none = self.ex.list(&[], at)?;
        let lambda = self.ex.build(at, "lambda", &[&[none, body]])?;
        self.ex.with_temp(at, name, lambda, code)
    }

    fn temp(&mut self) -> Result<Temp, ExpandError> {
        self.m.temps += 1;
        Ok(Temp { n: self.m.temps, stx: self.ex.introduce(&format!("x{}", self.m.temps), self.m.at)? })
    }

    /// Returns the memoized temporary for `part` of `target`.
    fn part(&mut self, target: Temp, part: Part) -> Result<Temp, ExpandError> {
        if let Some(&temp) = self.m.parts.get(&(target.n, part)) {
            return Ok(temp);
        }
        let temp = self.temp()?;
        self.m.parts.insert((target.n, part), temp);
        Ok(temp)
    }

    fn code<'s>(&mut self, code: Code<'s>) -> Result<Em<'s, 'e, 'a, 'gc>, ExpandError> {
        match code {
            Code::Emit(steps, done, fail) => self.emit(steps, done, fail),
            Code::Tries(clauses, fail) => self.tries(clauses, fail),
            Code::Run(run, fail) => self.match_run(run, fail),
        }
    }

    /// Emits code for `clauses` (falling back to `(fail)`), grouping adjacent clauses that share a pure
    /// leading step. Runs starting with a shape test split into a small dispatcher `(if test (matched) (next))`
    /// so `cp0` can skip subsequent clauses whose test is already decided.
    fn tries<'s>(&mut self, clauses: Vec<Clause<'s>>, fail: Stx) -> Result<Em<'s, 'e, 'a, 'gc>, ExpandError> {
        let mut runs = Vec::new();
        let mut rest = clauses.as_slice();
        while let Some(((steps, _), others)) = rest.split_first() {
            let count = match steps.first() {
                Some(first) => 1 + others.iter().take_while(|(other, _)| other.first().is_some_and(|step| first.shares(step))).count(),
                None => 1,
            };
            let (run, after) = rest.split_at(count);
            runs.push(run.to_vec());
            rest = after;
        }
        if runs.is_empty() {
            return Ok(Next::Done(self.ex.list(&[fail], self.m.at)?));
        }
        self.runs(runs, Vec::new(), fail)
    }

    /// Emits `runs` from last to first, binding each run's failure thunk in `later` around earlier runs.
    fn runs<'s>(&mut self, mut runs: Vec<Vec<Clause<'s>>>, mut later: Vec<(Stx, Stx)>, next: Stx) -> Result<Em<'s, 'e, 'a, 'gc>, ExpandError> {
        let at = self.m.at;
        let run = runs.pop().expect("a run left");
        // Emit the first run inline without a wrapper thunk.
        if runs.is_empty() {
            return Ok(Next::then(Code::Run(run, next), move |this: &mut Self, mut code| {
                for (name, body) in later.into_iter().rev() {
                    code = this.let_thunk(at, name, body, code)?;
                }
                Ok(Next::Done(code))
            }));
        }
        let tries = self.temp()?.stx;
        let Some(&Step::Is(shape, temp)) = run[0].0.first() else {
            return Ok(Next::then(Code::Run(run, next), move |matching: &mut Self, this| {
                later.push((tries, this));
                matching.runs(runs, later, tries)
            }));
        };
        // Split test-headed runs into a small dispatcher thunk and a body thunk for `cp0` resolution.
        let matched = self.temp()?.stx;
        let test = self.shape_test(shape, temp)?;
        let (to_matched, to_next) = (self.ex.list(&[matched], at)?, self.ex.list(&[next], at)?);
        let pick = self.ex.build(at, "if", &[&[test, to_matched, to_next]])?;
        let rest = match *run.as_slice() {
            [(steps, body)] => Code::Emit(&steps[1..], self.match_body(body, next)?, to_next),
            _ => Code::Tries(run.iter().map(|&(steps, body)| (&steps[1..], body)).collect(), next),
        };
        Ok(Next::then(rest, move |this: &mut Self, rest| {
            later.extend([(matched, rest), (tries, pick)]);
            this.runs(runs, later, tries)
        }))
    }

    /// Builds the expression that tests whether `target` has `shape`.
    fn shape_test(&mut self, shape: Shape, target: Temp) -> Result<Stx, ExpandError> {
        let at = self.m.at;
        Ok(match shape {
            Shape::Pair => self.ex.build(at, "pair?", &[&[target.stx]])?,
            Shape::Null => self.ex.build(at, "null?", &[&[target.stx]])?,
            Shape::List => self.ex.build(at, "list?", &[&[target.stx]])?,
            Shape::Vector => self.ex.build(at, "vector?", &[&[target.stx]])?,
            Shape::Length(count) => {
                let count = Value::fixnum(count as i64).ok_or_else(|| self.ex.error(ExpandErrorKind::BadSyntax, at))?;
                let count = self.ex.value(count, at)?;
                let len = self.ex.build(at, "vector-length", &[&[target.stx]])?;
                self.ex.build(at, "eqv?", &[&[len, count]])?
            }
            Shape::Struct(of) => {
                let kind = self.m.structs[of].kind;
                self.ex.build(at, "struct-derived-from?", &[&[target.stx, kind]])?
            }
            Shape::Unit(of) => {
                let unit = self.ex.value(self.m.units[of], at)?;
                let quoted = self.ex.quoted(unit, at)?;
                self.ex.build(at, "eq?", &[&[target.stx, quoted]])?
            }
        })
    }

    /// Generates the code of `run`. If `run` has more than one clause, all of its clauses start with the same step.
    fn match_run<'s>(&mut self, run: Vec<Clause<'s>>, fail: Stx) -> Result<Em<'s, 'e, 'a, 'gc>, ExpandError> {
        let failed = self.ex.list(&[fail], self.m.at)?;
        if let [(steps, body)] = *run.as_slice() {
            let done = self.match_body(body, fail)?;
            return Ok(Next::Tail(Code::Emit(steps, done, failed)));
        }
        let shared: &'s [Step] = run[0].0;
        let rest = run.iter().map(|&(steps, body)| (&steps[1..], body)).collect();
        Ok(Next::then(Code::Tries(rest, fail), move |_, done| Ok(Next::Tail(Code::Emit(&shared[..1], done, failed)))))
    }

    /// Parses `clause`. Returns the steps that match its pattern against `target`, and its body.
    fn clause(&mut self, target: Temp, clause: Stx) -> Result<(Vec<Step>, Body), ExpandError> {
        let parts = self.ex.proper(clause)?;
        let Some((&pattern, rest)) = parts.split_first() else { return Err(self.ex.error(ExpandErrorKind::BadSyntax, clause)) };
        let steps = self.match_pattern(target, pattern)?;
        let when_ = self.ex.symbol("when")?;
        let when = rest.first().is_some_and(|&first| self.ex.engine.tree.keyword(first).is_some_and(|keyword| keyword.symbol(self.ex.engine.mc) == when_));
        let escape = match rest.first() {
            Some(&first) => self.escape(first)?,
            None => None,
        };
        let (guard, escape, body) = match (when, escape, rest) {
            (true, _, &[_, test, ref body @ ..]) if !body.is_empty() => (Some(test), None, body),
            (false, Some(id), &[_, ref body @ ..]) if !body.is_empty() => (None, Some(id), body),
            (false, None, body) if !body.is_empty() => (None, None, body),
            _ => return Err(self.ex.error(ExpandErrorKind::BadSyntax, clause)),
        };
        Ok((steps, Body { clause, guard, escape, body: body.to_vec() }))
    }

    /// Builds the code of `body`. The code calls `fail` if the guard is false.
    fn match_body(&mut self, body: &Body, fail: Stx) -> Result<Stx, ExpandError> {
        let Body { clause, guard, escape, ref body } = *body;
        let none = self.ex.list(&[], clause)?;
        let code = self.ex.build(clause, "let", &[&[none], body])?;
        match (guard, escape) {
            (Some(test), _) => {
                let failed = self.ex.list(&[fail], clause)?;
                self.ex.build(clause, "if", &[&[test, code, failed]])
            }
            (None, Some(id)) => self.ex.with_temp(clause, id, fail, code),
            (None, None) => Ok(code),
        }
    }

    /// Returns `id` if `stx` is `(=> id)`.
    fn escape(&mut self, stx: Stx) -> Result<Option<Stx>, ExpandError> {
        let View::List(items, None) = self.ex.engine.tree.view(stx)? else { return Ok(None) };
        Ok(match *items {
            [arrow, id] if self.ex.is_aux(arrow, Aux::Arrow)? && self.ex.is_id(id) => Some(id),
            _ => None,
        })
    }

    /// Returns the steps that match `pattern` against `target`. The steps that bind the pattern's variables come last.
    fn match_pattern(&mut self, target: Temp, pattern: Stx) -> Result<Vec<Step>, ExpandError> {
        self.out.push(Vec::new());
        steps::run(self, (target, pattern), Self::pattern)?;
        let steps = self.out.pop().expect("a pattern's steps");
        let (mut steps, vars): (Vec<_>, Vec<_>) = steps.into_iter().partition(|step| !matches!(step, Step::Var(..)));
        steps.extend(vars);
        Ok(steps)
    }

    /// Compiles a sub-pattern against `target` without emitting `Step::Var` bindings (leaving bindings in `m.seen`).
    fn inner_pattern(&mut self, target: Temp, pattern: Stx, then: impl FnOnce(&mut Self, Vec<Step>) -> Result<Pat<'e, 'a, 'gc>, ExpandError> + 'e) -> Result<Pat<'e, 'a, 'gc>, ExpandError> {
        self.out.push(Vec::new());
        Ok(Next::then((target, pattern), move |this: &mut Self, ()| {
            let mut steps = this.out.pop().expect("an inner pattern's steps");
            steps.retain(|step| !matches!(step, Step::Var(..)));
            then(this, steps)
        }))
    }

    fn push(&mut self, step: Step) {
        self.out.last_mut().expect("a pattern's steps").push(step);
    }

    /// Binds `m.seen[first..]` to `results` after an `or` or repeat step matches.
    fn bind_results(&mut self, first: usize, results: &[Stx]) {
        let out = self.out.last_mut().expect("a pattern's steps");
        for (seen, &result) in self.m.seen[first..].iter_mut().zip(results) {
            seen.value = result;
            out.push(Step::Var(seen.id, result));
        }
    }

    /// Adds the steps that match `pattern` against `target` to the step list being built.
    fn pattern(&mut self, (target, pattern): (Temp, Stx)) -> Result<Pat<'e, 'a, 'gc>, ExpandError> {
        let (items, tail) = match self.ex.engine.tree.view(pattern)? {
            View::Id if self.ex.is_aux(pattern, Aux::Underscore)? => return Ok(Next::Done(())),
            View::Id if self.ex.is_aux(pattern, Aux::Ellipsis)? => return Err(self.ex.error(ExpandErrorKind::BadSyntax, pattern)),
            View::Id => {
                if let Some(unit) = self.ex.unit_variant(pattern)? {
                    let known = self.m.units.iter().position(|&seen| seen == unit);
                    let of = match known {
                        Some(of) => of,
                        None => {
                            self.m.units.push(unit);
                            self.m.units.len() - 1
                        }
                    };
                    self.push(Step::Is(Shape::Unit(of), target));
                    return Ok(Next::Done(()));
                }
                self.named(target, pattern)?;
                return Ok(Next::Done(()));
            }
            View::Datum(value) => {
                if self.m.kind_subject == Some(target.n) {
                    self.ex.check_kind_name(pattern);
                }
                let same = if value.immediate().is_some() {
                    "eqv?"
                } else {
                    "equal?"
                };
                let quoted = self.ex.quoted(pattern, pattern)?;
                let test = self.ex.build(pattern, same, &[&[target.stx, quoted]])?;
                self.push(Step::Test(test));
                return Ok(Next::Done(()));
            }
            View::Vector(_) => {
                let quoted = self.ex.quoted(pattern, pattern)?;
                let test = self.ex.build(pattern, "equal?", &[&[target.stx, quoted]])?;
                self.push(Step::Test(test));
                return Ok(Next::Done(()));
            }
            View::List(items, None) if items.is_empty() => {
                self.push(Step::Is(Shape::Null, target));
                return Ok(Next::Done(()));
            }
            View::List(items, tail) => (items, tail),
        };
        let name = match self.ex.engine.tree.symbol(items[0]) {
            Some(symbol) if tail.is_none() => string::chars(&Strings::new(self.ex.engine.mc), symbol.name(self.ex.engine.mc)).collect::<String>(),
            _ => return Err(self.ex.error(ExpandErrorKind::BadSyntax, pattern)),
        };
        let args = &items[1..];
        let step = match (name.as_str(), args) {
            ("quote", &[datum]) => {
                if self.m.kind_subject == Some(target.n) {
                    self.ex.check_kind_name(datum);
                }
                Step::Test(self.ex.build(pattern, "equal?", &[&[target.stx, pattern]])?)
            }
            ("var", &[id]) if self.ex.is_id(id) => {
                self.variable(target, id)?;
                return Ok(Next::Done(()));
            }
            ("quasiquote", _) => return Err(self.ex.error(ExpandErrorKind::Unsupported, pattern)),
            ("list", _) => return self.list_pattern(target, args.to_vec(), 0, None),
            ("list-rest", &[ref init @ .., rest]) => return self.list_pattern(target, init.to_vec(), 0, Some(rest)),
            ("cons", &[head, rest]) => return self.list_pattern(target, vec![head], 0, Some(rest)),
            ("vector", _) => {
                self.push(Step::Is(Shape::Vector, target));
                self.push(Step::Is(Shape::Length(args.len()), target));
                return self.vector_pattern(target, args.to_vec(), 0);
            }
            ("?", &[pred, ref pats @ ..]) => {
                let test = self.ex.list(&[pred, target.stx], pattern)?;
                self.push(Step::Test(test));
                return self.each_pattern(target, pats.to_vec(), 0);
            }
            ("and", pats) => return self.each_pattern(target, pats.to_vec(), 0),
            ("or", []) => Step::Test(self.ex.value(Value::FALSE, pattern)?),
            ("or", alts) => {
                let before = self.m.seen.clone();
                return self.or_pattern(Or { x: target, alts: alts.to_vec(), before, steps: Vec::with_capacity(alts.len()), bound: Vec::with_capacity(alts.len()) });
            }
            ("not", pats) => return self.not_pattern(target, pats.to_vec(), 0),
            ("app", &[function, pat]) => {
                let result = self.temp()?;
                let value = self.ex.list(&[function, target.stx], pattern)?;
                self.push(Step::Bind(result, value));
                return Ok(Next::Tail((result, pat)));
            }
            ("==", &[expected]) => Step::Test(self.ex.build(pattern, "equal?", &[&[expected, target.stx]])?),
            ("==", &[expected, same]) => Step::Test(self.ex.list(&[same, expected, target.stx], pattern)?),
            _ => {
                let Some(info) = self.ex.struct_info(items[0])? else { return Err(self.ex.error(ExpandErrorKind::BadSyntax, pattern)) };
                // The sub-patterns stand for the fields that the module sees. Private fields of other modules' types are skipped.
                let visible = self.ex.visible_fields(&info)?;
                let pats = self.field_pats(pattern, args, &visible)?;
                let key = info.kind;
                let known = self.m.structs.iter().position(|named| named.key == key);
                let of = match known {
                    Some(of) => of,
                    None => {
                        let kind = self.ex.struct_type(&info, pattern)?;
                        self.m.structs.push(Named { kind, key });
                        self.m.structs.len() - 1
                    }
                };
                self.push(Step::Is(Shape::Struct(of), target));
                return self.field_pattern(target, of, pats, 0);
            }
        };
        self.push(step);
        Ok(Next::Done(()))
    }

    /// Matches `target` against each of `pats` from index `i` on.
    fn each_pattern(&mut self, target: Temp, pats: Vec<Stx>, i: usize) -> Result<Pat<'e, 'a, 'gc>, ExpandError> {
        let Some(&pat) = pats.get(i) else { return Ok(Next::Done(())) };
        Ok(Next::then((target, pat), move |this: &mut Self, ()| this.each_pattern(target, pats, i + 1)))
    }

    /// Assigns visible `fields` to struct sub-patterns `pats` (at most one may be followed by `...`).
    fn field_pats(&mut self, pattern: Stx, pats: &[Stx], fields: &[usize]) -> Result<Vec<FieldPat>, ExpandError> {
        const BAD: ExpandErrorKind = ExpandErrorKind::BadSyntax;
        let mut dots = None;
        for (i, &pat) in pats.iter().enumerate() {
            if self.ex.is_aux(pat, Aux::Ellipsis)? {
                if i == 0 || dots.is_some() {
                    return Err(self.ex.error(BAD, pat));
                }
                dots = Some(i);
            }
        }
        let single = pats.len() - if dots.is_some() {
            2
        } else {
            0
        };
        let spare = match fields.len().checked_sub(single) {
            Some(spare) if spare == 0 || dots.is_some() => spare,
            _ => return Err(self.ex.error(BAD, pattern)),
        };
        let mut out = Vec::with_capacity(pats.len());
        let mut first = 0;
        for (i, &pat) in pats.iter().enumerate() {
            if dots == Some(i) {
                continue;
            }
            let repeats = dots == Some(i + 1);
            let count = if repeats {
                spare
            } else {
                1
            };
            out.push(FieldPat { pat, fields: fields[first..first + count].to_vec(), repeats });
            first += count;
        }
        Ok(out)
    }

    /// Emits a read of field `index` of struct `target` (`m.structs[of]`) and returns its temporary.
    fn field(&mut self, target: Temp, of: usize, index: usize) -> Result<Temp, ExpandError> {
        let field = self.part(target, Part::Field(of, index))?;
        self.push(Step::Get(field, Part::Field(of, index), target));
        Ok(field)
    }

    /// Matches struct `target` (`m.structs[of]`) against `pats[i..]`; `_ ...` skips field reads.
    fn field_pattern(&mut self, target: Temp, of: usize, pats: Vec<FieldPat>, i: usize) -> Result<Pat<'e, 'a, 'gc>, ExpandError> {
        let Some(FieldPat { pat, fields, repeats }) = pats.get(i).cloned() else { return Ok(Next::Done(())) };
        if !repeats {
            let field = self.field(target, of, fields[0])?;
            return Ok(Next::then((field, pat), move |this: &mut Self, ()| this.field_pattern(target, of, pats, i + 1)));
        }
        if self.ex.is_aux(pat, Aux::Underscore)? {
            return self.field_pattern(target, of, pats, i + 1);
        }
        let mut values = Vec::with_capacity(fields.len());
        for index in fields {
            values.push(self.field(target, of, index)?.stx);
        }
        let all = self.temp()?;
        let list = self.ex.build(pat, "list", &[&values])?;
        self.push(Step::Bind(all, list));
        if self.ex.is_id(pat) && self.ex.unit_variant(pat)?.is_none() {
            self.not_bound(pat)?;
            self.named(all, pat)?;
            return self.field_pattern(target, of, pats, i + 1);
        }
        self.repeat_pattern(all, pat, move |this| this.field_pattern(target, of, pats, i + 1))
    }

    /// Fails with `Duplicate` if `id` is already bound (repeated bindings cannot act as equality tests).
    fn not_bound(&mut self, id: Stx) -> Result<(), ExpandError> {
        let key = (self.ex.engine.tree.symbol(id).expect("an identifier"), self.ex.engine.tree.scopes_of(id)?);
        if self.m.seen.iter().any(|seen| seen.key() == key) {
            return Err(self.ex.error(ExpandErrorKind::Duplicate, id));
        }
        Ok(())
    }

    /// Matches each element of the list `list` against the pattern `item`. Binds each variable of `item`
    /// to the list of its values, one for each element. Then continues with `then`.
    fn repeat_pattern(&mut self, list: Temp, item: Stx, then: impl FnOnce(&mut Self) -> Result<Pat<'e, 'a, 'gc>, ExpandError> + 'e) -> Result<Pat<'e, 'a, 'gc>, ExpandError> {
        let element = self.temp()?;
        let before = std::mem::take(&mut self.m.seen);
        self.inner_pattern(element, item, move |this, steps| {
            let inner = std::mem::replace(&mut this.m.seen, before);
            if let Some(seen) = inner.iter().find(|seen| this.m.seen.iter().any(|other| other.key() == seen.key())) {
                return Err(this.ex.error(ExpandErrorKind::Duplicate, seen.id));
            }
            let values = inner.iter().map(|seen| seen.value).collect();
            let results = inner.iter().map(|_| Ok(this.temp()?.stx)).collect::<Result<Vec<_>, ExpandError>>()?;
            let first = this.m.seen.len();
            this.m.seen.extend(inner);
            this.push(Step::Each { list, item: element, steps, values, results: results.clone() });
            this.bind_results(first, &results);
            then(this)
        })
    }

    /// Matches the elements of the vector `target` from index `i` on against `pats`.
    fn vector_pattern(&mut self, target: Temp, pats: Vec<Stx>, i: usize) -> Result<Pat<'e, 'a, 'gc>, ExpandError> {
        let Some(&pat) = pats.get(i) else { return Ok(Next::Done(())) };
        if self.ex.is_aux(pat, Aux::Ellipsis)? {
            return Err(self.ex.error(ExpandErrorKind::Unsupported, pat));
        }
        let item = self.part(target, Part::Item(i))?;
        self.push(Step::Get(item, Part::Item(i), target));
        Ok(Next::then((item, pat), move |this: &mut Self, ()| this.vector_pattern(target, pats, i + 1)))
    }

    /// Compiles the alternatives of `or` that are not compiled yet. Each alternative must bind the same variables.
    fn or_pattern(&mut self, mut or: Or<'gc>) -> Result<Pat<'e, 'a, 'gc>, ExpandError> {
        if let Some(&alt) = or.alts.get(or.steps.len()) {
            self.m.seen.clone_from(&or.before);
            return self.inner_pattern(or.x, alt, move |this, steps| {
                or.steps.push(steps);
                let vars = this.m.seen[or.before.len()..].to_vec();
                // Each alternative must bind the same variables. Their order can differ.
                if let Some(first) = or.bound.first()
                    && (first.len() != vars.len() || !vars.iter().all(|var| first.iter().any(|other| other.key() == var.key())))
                {
                    return Err(this.ex.error(ExpandErrorKind::BadSyntax, alt));
                }
                or.bound.push(vars);
                this.or_pattern(or)
            });
        }
        let Or { before, steps, bound, .. } = or;
        let results = (before.len()..self.m.seen.len()).map(|_| Ok(self.temp()?.stx)).collect::<Result<Vec<_>, ExpandError>>()?;
        let values = bound
            .iter()
            .map(|vars| self.m.seen[before.len()..].iter().map(|seen| vars.iter().find(|var| var.key() == seen.key()).expect("checked").value).collect())
            .collect();
        self.push(Step::Or { alts: steps, values, results: results.clone() });
        self.bind_results(before.len(), &results);
        Ok(Next::Done(()))
    }

    /// Adds steps that require `target` to match none of `pats` from index `i` on. The steps bind nothing.
    fn not_pattern(&mut self, target: Temp, pats: Vec<Stx>, i: usize) -> Result<Pat<'e, 'a, 'gc>, ExpandError> {
        let Some(&pat) = pats.get(i) else { return Ok(Next::Done(())) };
        let before = self.m.seen.clone();
        self.inner_pattern(target, pat, move |this, steps| {
            this.m.seen = before;
            this.push(Step::Not(steps));
            this.not_pattern(target, pats, i + 1)
        })
    }

    /// Binds pattern variable `id` (or tests `equal?` if already bound), warning on fresh capitalized names that may be misspelled unit variants.
    fn named(&mut self, target: Temp, id: Stx) -> Result<(), ExpandError> {
        let fresh = self.variable(target, id)?;
        if fresh && self.ex.text(id).is_some_and(|name| name.starts_with(char::is_uppercase)) {
            self.ex.engine.warn(WarningKind::CapitalizedVariable, id);
        }
        Ok(())
    }

    fn variable(&mut self, target: Temp, id: Stx) -> Result<bool, ExpandError> {
        let seen = Seen { id, symbol: self.ex.engine.tree.symbol(id).expect("an identifier"), set: self.ex.engine.tree.scopes_of(id)?, value: target.stx };
        match self.m.seen.iter().find(|other| other.key() == seen.key()) {
            Some(first) => {
                let test = self.ex.build(id, "equal?", &[&[first.value, target.stx]])?;
                self.push(Step::Test(test));
                Ok(false)
            }
            None => {
                self.m.seen.push(seen);
                self.push(Step::Var(id, target.stx));
                Ok(true)
            }
        }
    }

    /// Matches list remainder `at` against `items[i..]` (allowing `...` on the last item) and optional tail `rest`.
    fn list_pattern(&mut self, at: Temp, items: Vec<Stx>, i: usize, rest: Option<Stx>) -> Result<Pat<'e, 'a, 'gc>, ExpandError> {
        let Some(&item) = items.get(i) else {
            return match rest {
                Some(rest) => Ok(Next::Tail((at, rest))),
                None => {
                    self.push(Step::Is(Shape::Null, at));
                    Ok(Next::Done(()))
                }
            };
        };
        if self.ex.is_aux(item, Aux::Ellipsis)? {
            return Err(self.ex.error(ExpandErrorKind::BadSyntax, item));
        }
        if let Some(&next) = items.get(i + 1)
            && self.ex.is_aux(next, Aux::Ellipsis)?
        {
            // Only the last pattern can repeat. A repeat anywhere else would need the length of the list
            // before the list could be split.
            if i + 2 != items.len() || rest.is_some() {
                return Err(self.ex.error(ExpandErrorKind::Unsupported, next));
            }
            // An identifier followed by `...` matches each element of any list. So the identifier is bound to the list itself.
            if self.ex.is_id(item) && self.ex.unit_variant(item)?.is_none() {
                self.push(Step::Is(Shape::List, at));
                if !self.ex.is_aux(item, Aux::Underscore)? {
                    self.not_bound(item)?;
                }
                return Ok(Next::Tail((at, item)));
            }
            return self.repeat_pattern(at, item, |_| Ok(Next::Done(())));
        }
        self.push(Step::Is(Shape::Pair, at));
        let head = self.part(at, Part::Car)?;
        self.push(Step::Get(head, Part::Car, at));
        let tail = self.part(at, Part::Cdr)?;
        self.push(Step::Get(tail, Part::Cdr, at));
        Ok(Next::then((head, item), move |this: &mut Self, ()| this.list_pattern(tail, items, i + 1, rest)))
    }

    /// Generates the code of `steps`. The code evaluates `done` if the steps match, and `fail` if they do not.
    fn emit<'s>(&mut self, steps: &'s [Step], done: Stx, fail: Stx) -> Result<Em<'s, 'e, 'a, 'gc>, ExpandError> {
        let Some((step, rest)) = steps.split_first() else { return Ok(Next::Done(done)) };
        let at = self.m.at;
        let rest = Code::Emit(rest, done, fail);
        Ok(match *step {
            Step::Is(shape, target) => {
                let test = self.shape_test(shape, target)?;
                Next::then(rest, move |this: &mut Self, rest| Ok(Next::Done(this.ex.build(at, "if", &[&[test, rest, fail]])?)))
            }
            Step::Get(temp, part, target) => {
                let value = match part {
                    Part::Car => self.ex.build(at, "car", &[&[target.stx]])?,
                    Part::Cdr => self.ex.build(at, "cdr", &[&[target.stx]])?,
                    Part::Item(index) => {
                        let index = self.ex.value(Value::fixnum(index as i64).ok_or_else(|| self.ex.error(ExpandErrorKind::BadSyntax, at))?, at)?;
                        self.ex.build(at, "vector-ref", &[&[target.stx, index]])?
                    }
                    Part::Field(of, index) => {
                        let kind = self.m.structs[of].kind;
                        let index = self.ex.value(Value::fixnum(index as i64).ok_or_else(|| self.ex.error(ExpandErrorKind::BadSyntax, at))?, at)?;
                        let get = self.ex.internal("struct-ref", at)?;
                        self.ex.list(&[get, target.stx, kind, index], at)?
                    }
                };
                Next::then(rest, move |this: &mut Self, rest| Ok(Next::Done(this.ex.with_temp(at, temp.stx, value, rest)?)))
            }
            Step::Test(test) => Next::then(rest, move |this: &mut Self, rest| Ok(Next::Done(this.ex.build(at, "if", &[&[test, rest, fail]])?))),
            Step::Bind(temp, value) => Next::then(rest, move |this: &mut Self, rest| Ok(Next::Done(this.ex.with_temp(at, temp.stx, value, rest)?))),
            Step::Var(var, value) => Next::then(rest, move |this: &mut Self, rest| Ok(Next::Done(this.ex.with_temp(at, var, value, rest)?))),
            Step::Not(ref steps) => {
                let (yes, no) = (self.ex.value(Value::TRUE, at)?, self.ex.value(Value::FALSE, at)?);
                Next::then(Code::Emit(steps, yes, no), move |_, test| {
                    Ok(Next::then(rest, move |this: &mut Self, rest| Ok(Next::Done(this.ex.build(at, "if", &[&[test, fail, rest]])?))))
                })
            }
            // Expands to `(let ((k (lambda (result ...) rest))) alt)`. Each alternative calls `k` with its values.
            // Each alternative but the last tries the next alternative if it fails.
            Step::Or { ref alts, ref values, ref results } => {
                let join = self.temp()?.stx;
                let formals = self.ex.list(results, at)?;
                Next::then(rest, move |this: &mut Self, rest| {
                    let lambda = this.ex.build(at, "lambda", &[&[formals, rest]])?;
                    this.alternatives(Alternatives { alts, values, left: alts.len(), next: None, k: join, lambda, fail })
                })
            }
            // Expands to `(let loop ((xs list) (acc '()) ...) (if (null? xs) (let ((result (reverse acc)) ...)
            // rest) (if (pair? xs) (let ((item (car xs))) steps, then (loop (cdr xs) (cons value
            // acc) ...)) fail)))`.
            Step::Each { list, item, ref steps, ref values, ref results } => {
                let (again, xs) = (self.temp()?.stx, self.temp()?.stx);
                let accs = values.iter().map(|_| Ok(self.temp()?.stx)).collect::<Result<Vec<_>, ExpandError>>()?;
                Next::then(rest, move |this: &mut Self, mut finished| {
                    for (&result, &acc) in results.iter().zip(&accs).rev() {
                        let reversed = this.ex.build(at, "reverse", &[&[acc]])?;
                        finished = this.ex.with_temp(at, result, reversed, finished)?;
                    }
                    let mut next = vec![again, this.ex.build(at, "cdr", &[&[xs]])?];
                    for (&value, &acc) in values.iter().zip(&accs) {
                        next.push(this.ex.build(at, "cons", &[&[value, acc]])?);
                    }
                    let next = this.ex.list(&next, at)?;
                    Ok(Next::then(Code::Emit(steps, next, fail), move |this: &mut Self, each| {
                        let first = this.ex.build(at, "car", &[&[xs]])?;
                        let each = this.ex.with_temp(at, item.stx, first, each)?;
                        let is_pair = this.ex.build(at, "pair?", &[&[xs]])?;
                        let more = this.ex.build(at, "if", &[&[is_pair, each, fail]])?;
                        let is_null = this.ex.build(at, "null?", &[&[xs]])?;
                        let body = this.ex.build(at, "if", &[&[is_null, finished, more]])?;
                        let mut binds = vec![this.ex.list(&[xs, list.stx], at)?];
                        for &acc in &accs {
                            let empty = this.ex.value(Value::NULL, at)?;
                            let empty = this.ex.quoted(empty, at)?;
                            binds.push(this.ex.list(&[acc, empty], at)?);
                        }
                        let binds = this.ex.list(&binds, at)?;
                        Ok(Next::Done(this.ex.build(at, "let", &[&[again, binds, body]])?))
                    }))
                })
            }
        })
    }

    /// Generates the code of the remaining alternatives of an `or` step. Each alternative calls `k` with its values.
    fn alternatives<'s>(&mut self, mut alternatives: Alternatives<'s>) -> Result<Em<'s, 'e, 'a, 'gc>, ExpandError> {
        let at = self.m.at;
        let Some(left) = alternatives.left.checked_sub(1) else {
            let alts = alternatives.next.expect("an `or` of no patterns is a test");
            return Ok(Next::Done(self.ex.with_temp(at, alternatives.k, alternatives.lambda, alts)?));
        };
        alternatives.left = left;
        let (alts, values) = (alternatives.alts, alternatives.values);
        let matched = self.ex.list(&[&[alternatives.k], values[left].as_slice()].concat(), at)?;
        Ok(match alternatives.next {
            None => Next::then(Code::Emit(&alts[left], matched, alternatives.fail), move |this: &mut Self, code| {
                alternatives.next = Some(code);
                this.alternatives(alternatives)
            }),
            Some(next) => {
                let other = self.temp()?.stx;
                let tried = self.ex.list(&[other], at)?;
                Next::then(Code::Emit(&alts[left], matched, tried), move |this: &mut Self, code| {
                    let none = this.ex.list(&[], at)?;
                    let thunk = this.ex.build(at, "lambda", &[&[none, next]])?;
                    alternatives.next = Some(this.ex.with_temp(at, other, thunk, code)?);
                    this.alternatives(alternatives)
                })
            }
        })
    }
}
