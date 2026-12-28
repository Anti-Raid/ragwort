//! The code of a function of the lite tier, which [`LiteCode`](crate::objects::LiteCode) holds outside the arena.

use std::cell::Cell;

/// A function's operations, packed (`ragwort_compiler::lite::Op`), and the tables that go with them. Only the cells change.
pub struct LiteBody {
    pub ops: Box<[u32]>,
    pub clauses: Box<[LiteClause]>,
    /// The guards, an inner one before those around it.
    pub guards: Box<[LiteGuard]>,
    /// The registers of a frame, enough for every clause.
    pub registers: u16,
    /// The upvalues of a closure of the function.
    pub upvalues: u16,
    /// The number of arguments of the first clause if it takes exactly that many, or `u32::MAX`.
    pub exact: u32,
    /// One for each table operation with a constant key.
    pub cells: Box<[LiteCell]>,
    /// `None` for code that no source describes. Its calls are in no traceback.
    pub sites: Option<LiteSites>,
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
    /// Whether an error object that it catches gets the calls that led to the raise.
    pub traced: bool,
    /// Whether the handler takes these calls for any other value.
    pub takes_trace: bool,
}

impl LiteBody {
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
        if let Some(sites) = &self.sites {
            bytes += size_of_val(&*sites.rows) + size_of_val(&*sites.inlined);
        }
        bytes
    }
}
