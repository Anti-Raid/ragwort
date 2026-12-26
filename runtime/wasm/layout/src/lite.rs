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
    pub required: u8,
    pub optional: u8,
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
    pub caught: u8,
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
        size_of_val(&*self.ops) + size_of_val(&*self.clauses) + size_of_val(&*self.guards) + size_of_val(&*self.cells)
    }
}
