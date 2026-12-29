//! The code of a function of the lite tier, which [`LiteCode`](crate::objects::LiteCode) holds outside the arena.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

use crate::{ARITY_OPTIONAL_SHIFT, ARITY_REST, PARAMS_MAX, RECORD_HEADER_SLOTS, RECORD_KIND_SHIFT, Support};

/// The slot of the record of a bytecode function that holds its closure. The registers come after it.
pub const FRAME_CLOSURE: u32 = RECORD_HEADER_SLOTS;

/// Shift of the operation that a bytecode function goes on with in the size word of its record, above the kind.
pub const FRAME_PC_SHIFT: u32 = RECORD_KIND_SHIFT + 5;

/// The bit of the size word of such a record which says that a return into it runs that operation and drops the value. A raise sets it, for the
/// handler of a guard.
pub const FRAME_GOES_ON: u64 = 1 << (FRAME_PC_SHIFT - 1);

/// The bit of the size word which says that the call in progress wants exactly one value. Without it, the operation of the call says how many.
pub const FRAME_WANTS_ONE: u64 = 1 << (FRAME_PC_SHIFT - 2);

/// A function's operations, packed (`ragwort_compiler::lite::Op`), and the tables that go with them. Only the cells change.
pub struct LiteBody {
    pub ops: Box<[u32]>,
    pub clauses: Box<[LiteClause]>,
    /// The guards, an inner one before those around it.
    pub guards: Box<[LiteGuard]>,
    /// The registers of a frame, enough for every clause with its parameters.
    pub registers: u16,
    /// The upvalues of a closure of the function.
    pub upvalues: u16,
    /// The number of arguments of the first clause if it takes exactly that many, or `u32::MAX`. It is `u32::MAX` too once the function
    /// is `replaced`, so that the quick path of a call needs no other test.
    pub exact: Cell<u32>,
    /// The first operation of the first clause.
    pub entry: u32,
    /// Whether calls run compiled code in place of these operations. Frames from before go on with the operations.
    pub replaced: Cell<bool>,
    /// How often the loop found the function running when it looked. It counts only while the host asks for hot code.
    pub heat: Cell<u32>,
    /// One for each table operation with a constant key.
    pub cells: Box<[LiteCell]>,
    /// `None` for code that no source describes. Its calls are in no traceback.
    pub sites: Option<LiteSites>,
    /// The slots of the function table of its clauses, in order.
    pub slots: LiteSlots,
}

thread_local! {
    /// The slots of the function table that belong to the runtime and that no function has: ranges by their first slot, with their lengths.
    /// No range touches the next one. It outlives the arena, as the function table does.
    static FREE: RefCell<BTreeMap<u32, u32>> = const { RefCell::new(BTreeMap::new()) };
}

/// Slots of the function table that follow each other and belong to one owner. Dropping it frees them.
#[derive(Debug, PartialEq, Eq)]
pub struct LiteSlots {
    first: u32,
    count: u32,
}

impl LiteSlots {
    /// Owns no slot.
    pub const NONE: LiteSlots = LiteSlots { first: 0, count: 0 };

    /// Takes over `count` slots from `first` on, which the runtime got by growing the table.
    pub fn grown(first: u32, count: u32) -> Self {
        LiteSlots { first, count }
    }

    /// Takes `count` free slots, or returns `None` if there are not as many that follow each other.
    pub fn take(count: u32) -> Option<Self> {
        FREE.with(|free| {
            let mut free = free.borrow_mut();
            let (&first, &length) = free.iter().find(|&(_, &length)| length >= count)?;
            free.remove(&first);
            if length > count {
                free.insert(first + count, length - count);
            }
            Some(LiteSlots { first, count })
        })
    }

    /// Splits off the first `count` slots, or all if there are fewer.
    pub fn split(&mut self, count: u32) -> LiteSlots {
        let count = count.min(self.count);
        let taken = LiteSlots { first: self.first, count };
        self.first += count;
        self.count -= count;
        taken
    }

    pub fn first(&self) -> u32 {
        self.first
    }

    pub fn count(&self) -> u32 {
        self.count
    }
}

impl Drop for LiteSlots {
    fn drop(&mut self) {
        let (mut first, mut count) = (self.first, self.count);
        if count == 0 {
            return;
        }
        // While the thread ends, the list may be gone. Nobody takes a slot then.
        let _ = FREE.try_with(|free| {
            let mut free = free.borrow_mut();
            if let Some(after) = free.remove(&(first + count)) {
                count += after;
            }
            if let Some((&before, &length)) = free.range(..first).next_back()
                && before + length == first
            {
                first = before;
                count += length;
            }
            free.insert(first, count);
        });
    }
}

/// Where a function and its operations are in the source. Only error reports and the debug library read it.
///
/// The names and sources are values, so they are among the items of the code, after the constants. The fields here give their positions
/// from item `values` on. The first one is the name of the function: a symbol, `#f` for none, or void for a top-level form. The second one
/// is the source of its definition.
pub struct LiteSites {
    pub values: u32,
    /// The byte offset of the definition in its source.
    pub offset: u32,
    /// In the order of the operations. Operations that cannot raise may be missing.
    pub rows: Box<[LiteSite]>,
    pub inlined: Box<[LiteInlined]>,
}

/// The source site of the operations from `start` up to that of the next row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiteSite {
    pub start: u32,
    pub offset: u32,
    pub source: u16,
    /// The inlined call that the operations are part of, as its position in [`LiteSites::inlined`] plus 1, or 0 for none.
    pub inlined: u16,
}

/// A call that the compiler replaced with the body of the called procedure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiteInlined {
    /// The offset of the call in its source.
    pub offset: u32,
    pub name: u16,
    pub source: u16,
    /// The inlined call around this one, as in [`LiteSite::inlined`]. It has a lower number.
    pub outer: u16,
}

impl LiteSites {
    /// The position of the name of the function among the values.
    pub const NAME: u16 = 0;
    /// The position of the source of the definition among the values.
    pub const SOURCE: u16 = 1;

    /// Returns the row of operation `at`, or that of the definition if it has none.
    pub fn row(&self, at: u32) -> LiteSite {
        let after = self.rows.partition_point(|row| row.start <= at);
        match after.checked_sub(1).and_then(|index| self.rows.get(index)) {
            Some(row) => *row,
            None => LiteSite { start: 0, offset: self.offset, source: Self::SOURCE, inlined: 0 },
        }
    }
}

/// What a table operation remembers about the last table that it met, so that it finds the value there without a search.
///
/// The collector does not see the shape. A shape can die, and another one can take its address, so the cell counts only while
/// `Mutation::hint_changes` stays the same.
pub struct LiteCell {
    /// The constant that is the key.
    pub key: u16,
    /// `Mutation::hint_changes` plus 1 when the cell was filled, or 0 if it never was.
    pub changes: Cell<u64>,
    /// The word of the table's shape, or of `()` for a table without one.
    pub shape: Cell<u64>,
    /// The position of the value, or [`LiteCell::ABSENT`].
    pub position: Cell<u32>,
}

impl LiteCell {
    /// The position in a cell whose shape does not have the key.
    pub const ABSENT: u32 = u32::MAX;

    /// Returns an empty cell for the key in constant `key`.
    pub fn new(key: u16) -> Self {
        Self { key, changes: Cell::new(0), shape: Cell::new(0), position: Cell::new(0) }
    }
}

/// A clause of a function. A call runs the first one that takes its number of arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiteClause {
    pub required: u16,
    pub optional: u16,
    /// Whether the register after the parameters gets the other arguments as a list.
    pub rest: bool,
    /// Its first operation.
    pub entry: u32,
}

/// A range of operations that a guard covers. A guard that jumps leave has several.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiteGuard {
    pub start: u32,
    pub end: u32,
    /// The first operation of the handler.
    pub handler: u32,
    /// The register that gets the raised value.
    pub caught: u16,
    /// The register that holds the winders at the guard's start. A guard whose body makes no calls does not save them.
    pub winders: Option<u16>,
    /// Whether an error object that it catches gets the calls that led to the raise.
    pub traced: bool,
    /// Whether the handler takes these calls for any other value.
    pub takes_trace: bool,
}

impl LiteClause {
    /// Returns the arity word of a closure or of a [`WasmClauses`](crate::objects::WasmClauses) entry.
    pub fn arity(self) -> u32 {
        let mut arity = u32::from(self.required) | u32::from(self.optional) << ARITY_OPTIONAL_SHIFT;
        if self.rest {
            arity |= ARITY_REST;
        }
        arity
    }

    /// Returns the function that goes into its slot of the function table.
    pub fn entered_through(self) -> Support {
        let positional = u32::from(self.required) + u32::from(self.optional);
        let (params, rest) = if positional >= PARAMS_MAX && (self.rest || positional > PARAMS_MAX) {
            (PARAMS_MAX, true)
        } else {
            (positional + u32::from(self.rest), self.rest)
        };
        // Every shape within the limits has its function.
        Support::call(params, rest).unwrap_or(Support::Call0)
    }
}

impl LiteBody {
    /// The bytes that count for a slot of the function table, which the host pays for, and for what the runtime keeps about it.
    const SLOT: usize = 16;

    /// Returns the value of `exact` for `clauses`.
    pub fn exact_of(clauses: &[LiteClause]) -> u32 {
        match clauses.first() {
            Some(clause) if clause.optional == 0 && !clause.rest => u32::from(clause.required),
            _ => u32::MAX,
        }
    }

    /// Returns the bytes that the body holds outside itself.
    pub fn bytes(&self) -> usize {
        let mut bytes = size_of_val(&*self.ops) + size_of_val(&*self.clauses) + size_of_val(&*self.guards) + size_of_val(&*self.cells);
        bytes += self.clauses.len() * Self::SLOT;
        if let Some(sites) = &self.sites {
            bytes += size_of_val(&*sites.rows) + size_of_val(&*sites.inlined);
        }
        bytes
    }
}
