//! Host side of the Ragwort Wasm runtime (`ragwort_wasm_gc.wasm`), on any engine.
//!
//! - [`base`] has the primitives: the stack, export calls, and views of linear memory.
//! - [`Runtime`] is a running instance of the runtime. A host works on it in steps ([`Step`]).
//! - [`Host`] builds on them. It works in linear memory where it can and calls the runtime otherwise.
//! - [`Fault`] says why an operation failed.
//! - [`Root`] keeps a value alive across steps. [`Roots`] tracks which root slots of a runtime are taken.

use ragwort_wasm_engine::layout::{PAIR_HEAD_OFFSET, PAIR_LENGTH_OFFSET, PAIR_TAIL_OFFSET, VALUE_NULL};

use base::{BaseHost, Export, GcRef, Slot, Word, objects};

pub mod base;
mod code;
mod coroutines;
mod errors;
mod fault;
mod load;
mod options;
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
pub use coroutines::Resumed;
pub use errors::{ErrorKind, TraceCall};
pub use fault::Fault;
pub use load::{LoadProblem, Loaded, Place, PrintMode, REPORT_LIMIT};
pub use options::{CompilerOptions, Cp0Passes, Passes};
pub use roots::{Root, Roots};
pub use runtime::{Runtime, Step};

// `Host::cons` lists the fields of a pair in this order.
const _: () = assert!(PAIR_HEAD_OFFSET == 8 && PAIR_TAIL_OFFSET == 16 && PAIR_LENGTH_OFFSET == 24);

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
}

impl<'a> Host<'a> {
    /// Creates a `Host` over `base`, and clears the dropped roots: see [`Host::clear_roots`]. `roots` must be the one of the
    /// runtime of `base`.
    pub fn new(base: BaseHost<'a>, roots: &'a Roots) -> Result<Self, Fault> {
        let mut host = Self { base, roots };
        host.clear_roots()?;
        Ok(host)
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
        if !self.base.has_room::<objects::Pair>(memory)? {
            return self.base.call_value(Export::Cons, &[head.bits(), tail.bits()]);
        }
        self.base.allocate::<objects::Pair>(&[head.bits().to_le_bytes(), tail.bits().to_le_bytes(), length.to_le_bytes()])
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
