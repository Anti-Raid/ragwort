//! Host side of the Ragwort Wasm runtime (`ragwort_wasm_gc.wasm`), on any engine.
//!
//! - [`base`] has the primitives: the stack, export calls, and views of linear memory.
//! - [`Runtime`] is a running instance of the runtime. A host works on it in steps ([`Step`]).
//! - [`Host`] builds on them. It works in linear memory where it can and calls the runtime otherwise.
//! - [`Fault`] says why an operation failed.
//! - [`Root`] keeps a value alive across steps. [`Roots`] tracks which root slots of a runtime are taken.
//! - [`Host::push_external`] gives a program a token for a value of the host.
//! - [`HostFunction`] is a Rust function that a program calls.
//! - [`ExternalTable`] and [`ExternalVector`] are tables and vectors whose data the host keeps, and
//!   [`Host::make_external_string`] makes a string whose text it keeps. [`Externals`] holds those of a runtime.

use ragwort_wasm_engine::layout::{PAIR_HEAD_OFFSET, PAIR_LENGTH_OFFSET, PAIR_TAIL_OFFSET, VALUE_NULL};

use base::{BaseHost, Export, GcRef, Slot, Word, objects};

pub mod base;
mod code;
mod coroutines;
mod errors;
mod external;
mod fault;
mod functions;
mod immediate;
mod load;
mod numbers;
mod options;
mod held;
mod roots;
mod runtime;
#[cfg(test)]
#[path = "tests/support.rs"]
mod support;
#[cfg(test)]
#[path = "tests/chunks.rs"]
mod chunks;
#[cfg(test)]
#[path = "tests/errors.rs"]
mod error_objects;
#[cfg(test)]
#[path = "tests/externals.rs"]
mod externals;
#[cfg(test)]
#[path = "tests/host.rs"]
mod tests;
#[cfg(test)]
#[path = "tests/loading.rs"]
mod loading;
#[cfg(test)]
#[path = "tests/printing.rs"]
mod printing;
#[cfg(test)]
#[path = "tests/programs.rs"]
mod programs;
#[cfg(test)]
#[path = "tests/spills.rs"]
mod spills;
#[cfg(test)]
#[path = "tests/strings.rs"]
mod strings;
#[cfg(test)]
#[path = "tests/traps.rs"]
mod traps;
#[cfg(test)]
#[path = "tests/values.rs"]
mod values;
#[cfg(test)]
#[path = "tests/vm_recorded.rs"]
mod vm_recorded;

pub use code::Code;
pub use coroutines::{MAX_NESTED_RUNS, Resumed};
pub use errors::{ErrorKind, TraceCall};
pub use external::{CACHE_LIMIT, EXTERNAL_TEXT, ExternalTable, ExternalValue, ExternalVector, Externals, PlainValue, Refused};
pub use fault::Fault;
pub use functions::{Args, Arity, Failure, Functions, HostFlags, HostFunction, Reply};
pub use immediate::Immediate;
pub use load::{LoadProblem, Loaded, Place, PrintMode, REPORT_LIMIT};
pub use options::{CompilerOptions, Cp0Passes, Passes};
pub use held::{EXTERNAL_COST, Held, HeldList, Size};
pub use roots::{Root, Roots};
pub use runtime::{Runtime, Step};

// `Host::cons` lists the fields of a pair in this order.
const _: () = assert!(PAIR_HEAD_OFFSET == 8 && PAIR_TAIL_OFFSET == 16 && PAIR_LENGTH_OFFSET == 24);

/// The most items of a vector that a host may allocate in linear memory: `MAX_INLINE_ITEMS` of the ABI.
const MAX_INLINE_ITEMS: usize = 16;

/// Fast host operations on a runtime instance, built on a [`BaseHost`].
///
/// Each operation first tries to work directly in linear memory, and calls the runtime's export if it cannot. Both ways give
/// the same result.
///
/// ```
/// use ragwort::host::{Fault, Host};
/// use ragwort::host::base::{Slot, Word};
///
/// /// Pushes the list `(first second)` and returns its slot.
/// fn push_two(host: &mut Host<'_>, first: Slot, second: Slot, empty: Word) -> Result<Slot, Fault> {
///     let end = host.base_mut().push_args(&[empty])?;
///     let rest = host.push_cons(second, end)?;
///     host.push_cons(first, rest)
/// }
/// ```
///
/// A new value borrows the host, so it cannot be used after a call that may collect it:
///
/// ```compile_fail,E0499
/// use ragwort::host::{Fault, Host};
/// use ragwort::host::base::Word;
///
/// fn stale(host: &mut Host<'_>, head: Word, tail: Word) -> Result<(), Fault> {
///     let first = host.cons(head, tail)?;
///     host.cons(head, tail)?;
///     let _bits = first.word();
///     Ok(())
/// }
/// ```
///
/// A stack slot keeps a value until it is popped. A [`Root`] keeps it across steps, and can be stored anywhere:
///
/// ```
/// use ragwort::host::base::Slot;
/// use ragwort::host::{Fault, Host, Root};
///
/// /// Moves the value on top of the stack into `kept`, in place of the one that was there.
/// fn keep(host: &mut Host<'_>, top: Slot, kept: &mut Root) -> Result<(), Fault> {
///     *kept = host.root_slot(top)?;
///     host.base_mut().pop_args(1)?;
///     // Lets the old value go now. Otherwise the next `Host` of this runtime does.
///     host.clear_roots()
/// }
/// ```
pub struct Host<'a> {
    base: BaseHost<'a>,
    roots: &'a Roots,
    externals: &'a Externals,
    /// How many runs of code are under way around this host.
    runs: u32,
}

impl<'a> Host<'a> {
    /// Creates a `Host` over `base`, and clears the dropped roots: see [`Host::clear_roots`]. `roots` and `externals` must be the
    /// ones of the runtime of `base`.
    pub fn new(base: BaseHost<'a>, roots: &'a Roots, externals: &'a Externals) -> Result<Self, Fault> {
        let mut host = Self { base, roots, externals, runs: 0 };
        host.clear_roots()?;
        Ok(host)
    }

    /// Returns this host for a [`HostFunction`] that code calls, with `runs` runs of code under way.
    pub fn inside(self, runs: u32) -> Self {
        Self { runs, ..self }
    }

    /// Returns the primitive operations that only read.
    pub fn base(&self) -> &BaseHost<'a> {
        &self.base
    }

    /// Returns the primitive operations.
    pub fn base_mut(&mut self) -> &mut BaseHost<'a> {
        &mut self.base
    }

    /// Returns a new pair `(head . tail)`. May collect. The pair is not rooted: see [`BaseHost::call_value`].
    ///
    /// Calls `gc_cons` only while a major collection marks, or if the allocation window has no room.
    pub fn cons(&mut self, head: Word, tail: Word) -> Result<GcRef<'_>, Fault> {
        let memory = self.base.view()?;
        let length = Self::length_with(GcRef::new(tail, memory))?;
        if !self.base.has_room::<objects::Pair>(memory, 0)? {
            return self.base.call_value(Export::Cons, &[head.bits(), tail.bits()]);
        }
        self.base.allocate::<objects::Pair>(&[head.bits().to_le_bytes(), tail.bits().to_le_bytes(), length.to_le_bytes()], &[])
    }

    /// Pushes a new pair of the values at `head` and `tail`, and returns its slot. May collect.
    ///
    /// The stack keeps the pair and both values alive, so no [`Word`] of theirs can go stale. Otherwise like [`Host::cons`].
    pub fn push_cons(&mut self, head: Slot, tail: Slot) -> Result<Slot, Fault> {
        let head = self.base.slot(head)?.word();
        let tail = self.base.slot(tail)?.word();
        // A push never collects, so the pair is still there when it reaches the stack.
        let pair = self.cons(head, tail)?.word();
        self.base.push_args(&[pair])
    }

    /// Returns a new box that holds `value`. May collect. The box is not rooted: see [`BaseHost::call_value`].
    ///
    /// Calls `gc_make_box` only when [`Host::cons`] would call its export.
    pub fn make_box(&mut self, value: Word) -> Result<GcRef<'_>, Fault> {
        if !self.base.has_room::<objects::Box>(self.base.view()?, 0)? {
            return self.base.call_value(Export::MakeBox, &[value.bits()]);
        }
        self.base.allocate::<objects::Box>(&[value.bits().to_le_bytes()], &[])
    }

    /// Pushes a new box that holds the value at `value`, and returns its slot. Otherwise like [`Host::make_box`].
    pub fn push_box(&mut self, value: Slot) -> Result<Slot, Fault> {
        let value = self.base.slot(value)?.word();
        let made = self.make_box(value)?.word();
        self.base.push_args(&[made])
    }

    /// Returns a new vector of `items`, which programs can change. May collect. The vector is not rooted: see
    /// [`BaseHost::call_value`].
    ///
    /// Calls the runtime for more than 16 items, and when [`Host::cons`] would call its export.
    pub fn make_vector(&mut self, items: &[Word]) -> Result<GcRef<'_>, Fault> {
        if items.len() <= MAX_INLINE_ITEMS && self.base.has_room::<objects::Vector>(self.base.view()?, items.len())? {
            return self.base.allocate::<objects::Vector>(&[], items);
        }
        let count = u32::try_from(items.len()).map_err(|_| Fault::OutOfMemory)?;
        self.base.push_args(items)?;
        // The export pops the items, also if it fails.
        self.base.call_value(Export::Vector, &[u64::from(count)])
    }

    /// Pushes a new vector of the values at `items`, and returns its slot. Otherwise like [`Host::make_vector`].
    ///
    /// ```
    /// use ragwort::host::base::Slot;
    /// use ragwort::host::{Fault, Host};
    ///
    /// /// Pushes the vector `#("ada" "grace")`.
    /// fn push_names(host: &mut Host<'_>) -> Result<Slot, Fault> {
    ///     let ada = host.push_string("ada")?;
    ///     let grace = host.push_string("grace")?;
    ///     host.push_vector(&[ada, grace])
    /// }
    /// ```
    pub fn push_vector(&mut self, items: &[Slot]) -> Result<Slot, Fault> {
        let mut words = Vec::with_capacity(items.len());
        for item in items {
            words.push(self.base.slot(*item)?.word());
        }
        let vector = self.make_vector(&words)?.word();
        self.base.push_args(&[vector])
    }

    /// Keeps the value at `slot` alive until the returned [`Root`] is dropped, also after the slot is popped.
    ///
    /// Grows the table of root slots if all are taken. Fails with [`Fault::OutOfMemory`], and keeps nothing, if the table does
    /// not fit the arena budget.
    pub fn root_slot(&mut self, slot: Slot) -> Result<Root, Fault> {
        let root = match self.roots.take(self.base.root_count()?) {
            Some(root) => root,
            None => {
                self.base.grow_roots(self.roots.wanted()?)?;
                self.roots.take(self.base.root_count()?).ok_or(Fault::Malformed)?
            }
        };
        let word = self.base.slot(slot)?.word();
        self.base.set_root(self.roots.slot(&root)?, word)?;
        Ok(root)
    }

    /// Returns a borrowed view of the value of `root`, or [`Fault::WrongType`] if `root` belongs to another runtime.
    pub fn read_root(&self, root: &Root) -> Result<GcRef<'_>, Fault> {
        self.base.read_root(self.roots.slot(root)?)
    }

    /// Pushes the value of `root` and returns its slot. Fails as [`Host::read_root`] and [`BaseHost::push_args`] do.
    pub fn push_root(&mut self, root: &Root) -> Result<Slot, Fault> {
        let word = self.read_root(root)?.word();
        self.base.push_args(&[word])
    }

    /// Clears the root slots of all dropped [`Root`]s, so that the next collection can free their values.
    pub fn clear_roots(&mut self) -> Result<(), Fault> {
        while let Some(slot) = self.roots.dropped() {
            self.base.set_root(slot, Word::from_bits(VALUE_NULL))?;
            self.roots.cleared();
        }
        Ok(())
    }

    /// Returns the items of the proper list `list`, which the stack must keep alive: nothing else does.
    fn items(&self, mut list: Word) -> Result<Vec<Word>, Fault> {
        let mut items = Vec::new();
        while let Some(pair) = self.base.value(list)?.view_cells::<objects::Pair>()? {
            // The runtime makes the lists that are read here. A length of 0 means that this one is not proper.
            if pair.length() == 0 {
                return Err(Fault::Malformed);
            }
            items.push(pair.head().word());
            list = pair.tail().word();
        }
        Ok(items)
    }

    /// Keeps `word` alive until the returned [`Root`] is dropped.
    fn root_word(&mut self, word: Word) -> Result<Root, Fault> {
        let slot = self.base.push_args(&[word])?;
        let root = self.root_slot(slot)?;
        self.base.pop_args(1)?;
        Ok(root)
    }

    /// Returns the length of the list that a pair with this `tail` heads, or 0 if that is no proper list.
    fn length_with(tail: GcRef<'_>) -> Result<u64, Fault> {
        if tail.word().bits() == VALUE_NULL {
            return Ok(1);
        }
        let Some(rest) = tail.view_cells::<objects::Pair>()? else { return Ok(0) };
        match rest.length() {
            0 => Ok(0),
            length => Ok(length.saturating_add(1)),
        }
    }
}
