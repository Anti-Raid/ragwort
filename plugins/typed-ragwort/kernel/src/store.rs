//! Storage for terms and contexts, with renaming and substitution. See `Syntax.lean`.


use crate::hash::HashMap;
use crate::count::Count;
use crate::integer::Integer;
use crate::refusal::{Limits, Refusal};
use crate::term::{Base, Level, Lit, Mode, NumOp, NumRow, Prim, Term, TermId, TextId};

/// The variables in scope, in a [`Store`]. Equal contexts have equal ids.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Context(u32);

impl Context {
    pub const EMPTY: Self = Self(0);
}

/// A variable in scope. The type and the value are in terms of the variables outside this one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Entry {
    pub count: Count,
    pub ty: TermId,
    /// The value of a definition or a total `let`.
    pub value: Option<TermId>,
    /// Whether reading the variable is not total. No type can mention it.
    pub late: bool,
    /// Whether this is a type parameter that stands only for types whose values untyped code can use.
    pub safe: bool,
}

impl Entry {
    /// Returns a variable without a known value.
    pub fn plain(count: Count, ty: TermId) -> Self {
        Self { count, ty, value: None, late: false, safe: false }
    }

    /// Returns a variable that programs can read and assign.
    pub fn late(ty: TermId) -> Self {
        Self { count: Count::Many, ty, value: None, late: true, safe: false }
    }
}

/// Facts about a term that are computed when it is stored.
#[derive(Clone, Copy, Debug)]
struct Facts {
    /// One more than the largest free variable, or 0 if there is none.
    free: u32,
    depth: u32,
}

/// All terms and contexts of a check. Each is stored once, so comparing two of them is comparing their ids.
#[derive(Clone, Debug)]
pub struct Store {
    terms: Vec<Term>,
    facts: Vec<Facts>,
    ids: HashMap<Term, TermId>,
    texts: Vec<String>,
    text_ids: std::collections::HashMap<String, TextId>,
    /// The values of the texts that were read as integers, or nothing for a text that is none.
    pub(crate) integers: HashMap<TextId, Option<Integer>>,
    contexts: Vec<(Entry, Context)>,
    /// For each context, the number of its variables and a context further out. With these links, [`Store::entry`] finds a variable without a walk through all that are inside of it.
    links: Vec<(u32, Context)>,
    context_ids: HashMap<(Entry, Context), Context>,
    /// Results of [`Store::shift_from`] and [`Store::replace`]. Without them, a term with shared parts could take exponential time.
    shifted: HashMap<(TermId, u32, u32), TermId>,
    replaced: HashMap<(TermId, u32, TermId), TermId>,
    limits: Limits,
    depth: u32,
}

impl Store {
    pub fn new(limits: Limits) -> Self {
        let mut store = Self {
            terms: Vec::new(),
            facts: Vec::new(),
            ids: HashMap::default(),
            texts: Vec::new(),
            text_ids: std::collections::HashMap::new(),
            integers: HashMap::default(),
            contexts: Vec::new(),
            links: Vec::new(),
            context_ids: HashMap::default(),
            shifted: HashMap::default(),
            replaced: HashMap::default(),
            limits,
            depth: 0,
        };
        // `Done` is always the term 0, which also fills the unused parts of a term.
        store.terms.push(Term::Done);
        store.facts.push(Facts { free: 0, depth: 1 });
        store.ids.insert(Term::Done, TermId(0));
        store
    }

    // Limits

    /// Charges one step.
    pub(crate) fn step(&mut self) -> Result<(), Refusal> {
        self.limits.steps = self.limits.steps.checked_sub(1).ok_or(Refusal::Limit)?;
        Ok(())
    }

    /// Charges `steps` steps.
    pub(crate) fn charge(&mut self, steps: usize) -> Result<(), Refusal> {
        let steps = u64::try_from(steps).map_err(|_| Refusal::Limit)?;
        self.limits.steps = self.limits.steps.checked_sub(steps).ok_or(Refusal::Limit)?;
        Ok(())
    }

    /// Returns the number of steps that are left.
    pub fn steps_left(&self) -> u64 {
        self.limits.steps
    }

    /// Starts a nested call. Each call needs a matching [`Store::leave`], also if it is refused.
    pub(crate) fn enter(&mut self) -> Result<(), Refusal> {
        self.step()?;
        self.depth += 1;
        if self.depth > self.limits.depth {
            self.depth -= 1;
            return Err(Refusal::Limit);
        }
        Ok(())
    }

    pub(crate) fn leave(&mut self) {
        self.depth -= 1;
    }

    // Terms

    /// Stores a term.
    pub fn add(&mut self, term: Term) -> Result<TermId, Refusal> {
        if let Some(id) = self.ids.get(&term) {
            return Ok(*id);
        }
        self.step()?;
        let mut facts = Facts { free: 0, depth: 1 };
        if let Term::Var(index) = term {
            facts.free = index.checked_add(1).ok_or(Refusal::Limit)?;
        }
        for (part, below) in term.parts().iter() {
            let inside = self.facts[part.0 as usize];
            facts.free = facts.free.max(inside.free.saturating_sub(below));
            facts.depth = facts.depth.max(inside.depth + 1);
        }
        if facts.depth > self.limits.depth {
            return Err(Refusal::Limit);
        }
        let id = TermId(u32::try_from(self.terms.len()).map_err(|_| Refusal::Limit)?);
        self.terms.push(term);
        self.facts.push(facts);
        self.ids.insert(term, id);
        Ok(id)
    }

    /// Returns whether a term has no free variables.
    pub fn is_closed(&self, term: TermId) -> bool {
        self.free(term) == 0
    }

    /// Returns a number that is larger than the index of each free variable of a term.
    pub fn free(&self, term: TermId) -> u32 {
        self.facts[term.0 as usize].free
    }

    pub fn get(&self, id: TermId) -> Term {
        self.terms[id.0 as usize]
    }

    /// Stores a string literal.
    pub fn text(&mut self, text: &str) -> Result<TermId, Refusal> {
        let id = self.text_id(text)?;
        self.add(Term::Lit(Lit::String(id)))
    }

    /// Stores a text for a literal. It costs a step for each 16 bytes.
    pub fn text_id(&mut self, text: &str) -> Result<TextId, Refusal> {
        if let Some(id) = self.text_ids.get(text) {
            return Ok(*id);
        }
        self.charge(text.len() / 16 + 1)?;
        let id = TextId(self.texts.len() as u32);
        self.texts.push(text.to_string());
        self.text_ids.insert(text.to_string(), id);
        Ok(id)
    }

    pub fn get_text(&self, id: TextId) -> &str {
        &self.texts[id.0 as usize]
    }

    // Renaming and substitution

    /// Moves a term below `by` more binders.
    pub fn shift(&mut self, term: TermId, by: u32) -> Result<TermId, Refusal> {
        self.shift_from(term, 0, by)
    }

    /// Adds `by` to all variables from `from` on.
    pub fn shift_from(&mut self, term: TermId, from: u32, by: u32) -> Result<TermId, Refusal> {
        if by == 0 || self.facts[term.0 as usize].free <= from {
            return Ok(term);
        }
        if let Some(result) = self.shifted.get(&(term, from, by)) {
            return Ok(*result);
        }
        self.step()?;
        let shape = self.get(term);
        let result = if let Term::Var(index) = shape {
            self.add(Term::Var(index.checked_add(by).ok_or(Refusal::Limit)?))?
        } else {
            let mut parts = [TermId(0); 5];
            for (position, (part, below)) in shape.parts().iter().enumerate() {
                parts[position] = self.shift_from(part, from + below, by)?;
            }
            self.add(shape.with_parts(parts))?
        };
        self.shifted.insert((term, from, by), result);
        Ok(result)
    }

    /// Replaces the innermost variable of `term` by `value`, and removes its binder.
    pub fn inst(&mut self, term: TermId, value: TermId) -> Result<TermId, Refusal> {
        self.replace(term, 0, value)
    }

    /// Replaces the variable `index`, and moves the variables outside of it one binder up.
    fn replace(&mut self, term: TermId, index: u32, value: TermId) -> Result<TermId, Refusal> {
        if self.facts[term.0 as usize].free <= index {
            return Ok(term);
        }
        if let Some(result) = self.replaced.get(&(term, index, value)) {
            return Ok(*result);
        }
        self.step()?;
        let shape = self.get(term);
        let result = if let Term::Var(variable) = shape {
            if variable == index {
                self.shift(value, index)?
            } else {
                self.add(Term::Var(variable - 1))?
            }
        } else {
            let mut parts = [TermId(0); 5];
            for (position, (part, below)) in shape.parts().iter().enumerate() {
                parts[position] = self.replace(part, index + below, value)?;
            }
            self.add(shape.with_parts(parts))?
        };
        self.replaced.insert((term, index, value), result);
        Ok(result)
    }

    /// Returns whether `term` uses the variable `index`.
    pub(crate) fn mentions(&mut self, term: TermId, index: u32) -> Result<bool, Refusal> {
        Ok(self.shift_from(term, index, 1)? != self.shift_from(term, index + 1, 1)?)
    }

    /// Returns `term` without the innermost variable, or nothing if it uses that variable.
    pub fn lower(&mut self, term: TermId) -> Result<Option<TermId>, Refusal> {
        let done = self.done();
        let lowered = self.inst(term, done)?;
        if self.shift(lowered, 1)? == term {
            Ok(Some(lowered))
        } else {
            Ok(None)
        }
    }

    // Contexts

    pub(crate) fn push(&mut self, context: Context, entry: Entry) -> Result<Context, Refusal> {
        if let Some(id) = self.context_ids.get(&(entry, context)) {
            return Ok(*id);
        }
        self.step()?;
        self.contexts.push((entry, context));
        let (size, far) = self.link(context);
        let (far_size, farther) = self.link(far);
        // Two links of the same length become one of twice that length.
        let link = if size > 0 && size - far_size == far_size - self.link(farther).0 {
            farther
        } else {
            context
        };
        self.links.push((size + 1, link));
        let id = Context(u32::try_from(self.contexts.len()).map_err(|_| Refusal::Limit)?);
        self.context_ids.insert((entry, context), id);
        Ok(id)
    }

    /// Returns the number of variables of a context, and a context further out.
    fn link(&self, context: Context) -> (u32, Context) {
        match context.0.checked_sub(1) {
            Some(index) => self.links[index as usize],
            None => (0, Context::EMPTY),
        }
    }

    /// Returns the variable `index`.
    pub fn entry(&self, context: Context, index: u32) -> Option<Entry> {
        let (mut size, mut far) = self.link(context);
        let wanted = size.checked_sub(index).filter(|wanted| *wanted > 0)?;
        let mut context = context;
        while size > wanted {
            context = if self.link(far).0 >= wanted {
                far
            } else {
                self.contexts[context.0 as usize - 1].1
            };
            (size, far) = self.link(context);
        }
        Some(self.contexts[context.0 as usize - 1].0)
    }

    /// Returns the variables in scope, from the innermost one on.
    pub fn entries(&self, context: Context) -> impl Iterator<Item = Entry> {
        let mut context = context;
        std::iter::from_fn(move || {
            if context == Context::EMPTY {
                return None;
            }
            let (entry, outside) = self.contexts[context.0 as usize - 1];
            context = outside;
            Some(entry)
        })
    }

    /// Returns the type of the variable `index` in terms of all variables in scope.
    pub fn entry_type(&mut self, context: Context, index: u32) -> Result<Option<TermId>, Refusal> {
        match self.entry(context, index) {
            Some(entry) => Ok(Some(self.shift(entry.ty, index + 1)?)),
            None => Ok(None),
        }
    }

    // Short names for common terms

    pub fn done(&self) -> TermId {
        TermId(0)
    }

    pub fn var(&mut self, index: u32) -> Result<TermId, Refusal> {
        self.add(Term::Var(index))
    }

    pub fn base(&mut self, base: Base) -> Result<TermId, Refusal> {
        self.add(Term::Base(base))
    }

    pub fn sort(&mut self, level: Level) -> Result<TermId, Refusal> {
        self.add(Term::Sort(level))
    }

    pub fn bool(&mut self, value: bool) -> Result<TermId, Refusal> {
        self.add(Term::Lit(Lit::Bool(value)))
    }

    /// Returns `(function arguments ...)` as a total call. Each argument has the count [`Count::Many`].
    pub fn call(&mut self, function: TermId, arguments: &[TermId]) -> Result<TermId, Refusal> {
        let mut list = self.done();
        for argument in arguments.iter().rev() {
            list = self.add(Term::Arg(Count::Many, *argument, list))?;
        }
        self.add(Term::App(Mode::Total, function, list))
    }

    /// Returns the statement that the test `test` gives `value`.
    pub fn gives(&mut self, test: TermId, value: bool) -> Result<TermId, Refusal> {
        let bool_type = self.base(Base::Bool)?;
        let value = self.bool(value)?;
        self.add(Term::Eq(bool_type, test, value))
    }

    /// Returns the test `(op left right)` for two `Int`s.
    pub fn compare_ints(&mut self, op: NumOp, left: TermId, right: TermId) -> Result<TermId, Refusal> {
        let function = self.add(Term::Prim(Prim::Arith(op, NumRow::Fixed)))?;
        self.call(function, &[left, right])
    }
}
