//! Host side of the Ragwort Wasm runtime (`ragwort_wasm_gc.wasm`), on any engine.
//!
//! - [`base`] has the primitives: the stack, export calls, and views of linear memory.
//! - [`Runtime`] is a running instance of the runtime.
//! - [`Host`] builds on them. It works in linear memory where it can and calls the runtime otherwise. What it makes goes on the stack,
//!   which keeps it alive.
//! - [`Fault`] says why an operation failed.
//! - [`Root`] keeps a value alive after its stack slot is popped. [`Roots`] tracks which root slots of a runtime are taken.
//! - [`State`] is what the host keeps for a runtime: its [`Roots`], its [`Externals`], its [`LinkedModules`] and how many runs of code are
//!   under way.
//! - [`Shape`] is the keys of tables that a host makes many of.
//! - [`Host::push_external`] gives a program a token for a value of the host. [`Externals`] holds those values for a runtime.
//! - [`HostFunctions`] are the Rust functions that programs call. [`HostCall`] is one call.
//! - [`modules`] has the sources of Scheme's libraries.
//! - [`expanded`] has the code of a module after its macros are expanded, for programs that check or show code.

use ragwort_wasm_engine::layout::{PAIR_HEAD_OFFSET, PAIR_TAIL_OFFSET, VALUE_NULL};

use base::{BaseHost, Export, GcRef, Slot, Word, objects};

pub mod base;
mod code;
mod coroutines;
mod errors;
pub mod expanded;
mod fault;
mod functions;
mod immediate;
mod load;
pub mod modules;
mod numbers;
mod options;
mod held;
mod linked;
mod roots;
mod runtime;
mod shapes;
mod state;
#[cfg(test)]
#[path = "tests/support.rs"]
mod support;
#[cfg(test)]
#[path = "tests/chunks.rs"]
mod chunks;
#[cfg(test)]
#[path = "tests/collected.rs"]
mod collected_tests;
#[cfg(test)]
#[path = "tests/errors.rs"]
mod error_objects;
#[cfg(test)]
#[path = "tests/expanded.rs"]
mod expanded_tests;
#[cfg(test)]
#[path = "tests/traces.rs"]
mod traces;
#[cfg(test)]
#[path = "tests/host.rs"]
mod tests;
#[cfg(test)]
#[path = "tests/continuations.rs"]
mod continuations;
#[cfg(test)]
#[path = "tests/linking.rs"]
mod linking;
#[cfg(test)]
#[path = "tests/loading.rs"]
mod loading;
#[cfg(test)]
#[path = "tests/packed.rs"]
mod packed;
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
pub use code::call::{HostCall, Values};
pub use coroutines::{MAX_NESTED_RUNS, Raised, RunResult};
pub use errors::{ErrorKind, TraceCall};
pub use fault::Fault;
pub use functions::{Args, Arity, Defined, Failure, HostFlags, HostFunctions, Reply};
pub use immediate::Immediate;
pub use linked::{DeadCode, LinkedForm, LinkedModule, LinkedModules};
pub use load::{Chunk, Expanded, LoadProblem, Loaded, Place, PrintMode, REPORT_LIMIT};
pub use options::{CompilerOptions, Cp0Passes, Passes, Tier};
pub use held::{EXTERNAL_COST, Externals, Held, Size};
pub use roots::{Root, Roots};
pub use runtime::Runtime;
pub use shapes::{Constructors, Shape};
pub use state::State;

// `Host::push_cons` lists the fields of a pair in this order.
const _: () = assert!(PAIR_HEAD_OFFSET == 8 && PAIR_TAIL_OFFSET == 16);

/// The most items of a vector, or values of a table with a shape, that a host may allocate in linear memory: `MAX_INLINE_ITEMS` of the ABI.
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
/// The stack keeps a value until it is popped: at the latest by the next [`Runtime::host`], or when the
/// [host function](HostCall) that pushed it returns. A loop that pushes many values pops them itself:
///
/// ```
/// use ragwort::host::{Fault, Host};
///
/// fn report(host: &mut Host<'_>, lines: &[&str]) -> Result<(), Fault> {
///     for line in lines {
///         let line = host.push_string(line)?;
///         // Uses the line.
///         host.base_mut().pop_to(line)?;
///     }
///     Ok(())
/// }
/// ```
///
/// A value that is read in place borrows the host, so it cannot be used after a call that may collect it:
///
/// ```compile_fail,E0499
/// use ragwort::host::{Fault, Host};
/// use ragwort::host::base::Slot;
///
/// fn stale(host: &mut Host<'_>, error: Slot) -> Result<(), Fault> {
///     let message = host.error_message(error)?;
///     host.push_table()?;
///     let _bits = message.word();
///     Ok(())
/// }
/// ```
///
/// A [`Root`] keeps a value for as long as the host wants, and can be stored anywhere:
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
    state: &'a State,
}

impl<'a> Host<'a> {
    /// Creates a `Host` over `base`, and clears the dropped roots: see [`Host::clear_roots`]. `state` must be the one of the runtime
    /// of `base`.
    #[inline]
    pub fn new(base: BaseHost<'a>, state: &'a State) -> Result<Self, Fault> {
        let mut host = Self { base, state };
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

    /// Returns how much compiled code of scripts that nothing can run any more the engine still holds, as of the last full collection. The
    /// runtime frees everything else of such a script by itself. [`Runtime::compact`] frees the code.
    ///
    /// Reads one word for each top-level form that is loaded, and does not call the runtime.
    pub fn dead_code(&self) -> Result<DeadCode, Fault> {
        self.state.linked().dead(&self.base, self.state.roots())
    }

    /// Pushes a new pair of the values at `head` and `tail`, and returns its slot. May collect.
    ///
    /// Calls `gc_cons` only while a major collection marks, or if the allocation window has no room.
    pub fn push_cons(&mut self, head: Slot, tail: Slot) -> Result<Slot, Fault> {
        let mut stack = self.base.stack()?;
        let head = stack.slot(head)?.word().bits();
        let tail = stack.slot(tail)?;
        let length = Self::length_with(tail)?;
        let tail = tail.word().bits();
        if let Some(pair) = stack.push_object::<objects::Pair>([length], &[head.to_le_bytes(), tail.to_le_bytes()], &[])? {
            return Ok(pair);
        }
        self.base.call_push(Export::Cons, &[head, tail])
    }

    /// Pushes a new box that holds the value at `value`, and returns its slot. May collect.
    ///
    /// Calls `gc_make_box` only when [`Host::push_cons`] would call its export.
    pub fn push_box(&mut self, value: Slot) -> Result<Slot, Fault> {
        let mut stack = self.base.stack()?;
        let value = stack.slot(value)?.word().bits();
        if let Some(made) = stack.push_object::<objects::Box>([], &[value.to_le_bytes()], &[])? {
            return Ok(made);
        }
        self.base.call_push(Export::MakeBox, &[value])
    }

    /// Pushes a new vector of the values at `items`, which programs can change, and returns its slot. May collect.
    ///
    /// Calls the runtime for more than 16 items, and when [`Host::push_cons`] would call its export.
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
        let mut few = [Word::from_u32(0); MAX_INLINE_ITEMS];
        if let Some(words) = few.get_mut(..items.len()) {
            let mut stack = self.base.stack()?;
            stack.read_slots(items, words)?;
            if let Some(vector) = stack.push_object::<objects::Vector>([], &[], words)? {
                return Ok(vector);
            }
        }
        self.base.push_slots(items)?;
        // The export pops the items, also if it fails.
        self.base.call_push(Export::Vector, &[items.len() as u64])
    }

    /// Keeps the value at `slot` alive until the returned [`Root`] is dropped, also after the slot is popped.
    ///
    /// Grows the table of root slots if all are taken. Fails with [`Fault::OutOfMemory`], and keeps nothing, if the table does
    /// not fit the arena budget.
    pub fn root_slot(&mut self, slot: Slot) -> Result<Root, Fault> {
        let roots = self.state.roots();
        let root = match roots.take(self.base.root_count()?) {
            Some(root) => root,
            None => {
                self.base.grow_roots(roots.wanted()?)?;
                roots.take(self.base.root_count()?).ok_or(Fault::Malformed)?
            }
        };
        let word = self.base.slot(slot)?.word();
        self.base.set_root(roots.slot(&root)?, word)?;
        Ok(root)
    }

    /// Returns a borrowed view of the value of `root`, or [`Fault::WrongType`] if `root` belongs to another runtime.
    pub fn read_root(&self, root: &Root) -> Result<GcRef<'_>, Fault> {
        self.base.read_root(self.state.roots().slot(root)?)
    }

    /// Pushes the value of `root` and returns its slot. Fails as [`Host::read_root`] and [`BaseHost::push_args`] do.
    pub fn push_root(&mut self, root: &Root) -> Result<Slot, Fault> {
        self.base.push_root(self.state.roots().slot(root)?)
    }

    /// Clears the root slots of all dropped [`Root`]s, so that the next collection can free their values.
    #[inline]
    pub fn clear_roots(&mut self) -> Result<(), Fault> {
        let roots = self.state.roots();
        while let Some(slot) = roots.dropped() {
            self.base.set_root(slot, Word::from_bits(VALUE_NULL))?;
            roots.cleared();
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
    fn length_with(tail: GcRef<'_>) -> Result<u32, Fault> {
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
