//! The parts of writing bytecode that every back end shares.
//!
//! A back end chooses the instructions of each function its own way. A [`Pool`] then holds what the functions of one form share:
//! - the constant pool, and the functions waiting to be written into it ([`Pending`]);
//! - the position table;
//! - the closures that the top level stores in module variables.
//!
//! [`Pool::bytecode`] makes the bytecode object of one function from its [`Emitting`], and [`Pool::finish`] makes the thunk of the form.

use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_types::string::Strings;
use ragwort_types::table::Tables;
use ragwort_types::vector::Vectors;
use ragwort_vm_core::objects::{self, Bytecode, BytecodeFields, ClauseTable, Closure, GuardTable, HINT_KEY, HINT_SLOTS, Hints, HintsFields, Sites, SitesFields};
use ragwort_vm_core::positions::{Line, Scope, Table};
use ragwort_vm_core::{Capture, Clause, Clauses, GuardRange};

use crate::CompileError;
use crate::hash::HashMap;
use crate::ir::{Inlined, Origins, Site};

/// The code of a form.
pub struct Emitted<'gc> {
    /// The procedure of no parameters that runs the form.
    pub thunk: Value<'gc>,
    /// The constant closures that the form's top level stores in module variables, as pairs of a slot and a closure. A later pair for
    /// the same slot replaces an earlier one.
    pub stored: Vec<(u32, Value<'gc>)>,
    /// The code of every function, for the bytecode check.
    pub codes: Vec<Gc<'gc, Bytecode>>,
}

/// A function whose code is written later into constant `slot`: as its bytecode, or as a closure if `closure` is set and it
/// captures nothing.
pub struct Pending<F> {
    pub slot: u32,
    pub function: F,
    pub captures: Vec<Capture>,
    pub closure: bool,
}

/// The code of one procedure as it is written: the code of each clause follows the code of the clause before it.
#[derive(Default)]
pub struct Emitting<'gc> {
    pub ops: Vec<ragwort_vm_core::Op>,
    /// The key of each hint, by hint number.
    pub hint_keys: Vec<Value<'gc>>,
    /// The owner token of each dot instruction, by owner number.
    pub owners: Vec<Value<'gc>>,
    pub ranges: Vec<GuardRange>,
    /// The arity of each clause, and where its code starts.
    pub table: Vec<Clause>,
}

/// What the functions of one form share. `F` names a function that is written later.
pub struct Pool<'a, 'gc, F> {
    pub mc: &'a Mutation<'gc>,
    /// The module whose variables the code reads.
    pub owner: Option<Gc<'gc, objects::Module>>,
    pub names: &'a Origins<'gc>,
    /// The position table rows of every function written so far. The rows refer to sources and procedure names by index into `items`.
    lines: Vec<Line>,
    items: Vec<Value<'gc>>,
    item_index: HashMap<u64, u32>,
    constants: Vec<Value<'gc>>,
    index: HashMap<u64, u32>,
    codes: Vec<Gc<'gc, Bytecode>>,
    /// The functions waiting to be written, as a stack.
    pub pending: Vec<Pending<F>>,
    /// The stores of constant closures in module variables, as pairs of a slot and the closure's index in the constant pool.
    pub stored: Vec<(u32, u32)>,
}

/// The sizes of a [`Pool`]'s lists at one point, so that [`Pool::rewind`] can drop what a failed attempt added.
#[derive(Clone, Copy)]
pub struct Mark {
    constants: usize,
    codes: usize,
    pending: usize,
    stored: usize,
}

impl<'a, 'gc, F> Pool<'a, 'gc, F> {
    pub fn new(mc: &'a Mutation<'gc>, owner: Option<Gc<'gc, objects::Module>>, names: &'a Origins<'gc>) -> Self {
        Pool { mc, owner, names, lines: Vec::new(), items: Vec::new(), item_index: HashMap::default(), constants: Vec::new(), index: HashMap::default(), codes: Vec::new(), pending: Vec::new(), stored: Vec::new() }
    }

    /// Returns the index of `value` in the constant pool, adding it if it is new.
    pub fn constant(&mut self, value: Value<'gc>) -> Result<u32, CompileError> {
        if let Some(&index) = self.index.get(&value.to_bits()) {
            return Ok(index);
        }
        let index = u32::try_from(self.constants.len()).map_err(|_| CompileError::TooManyConstants)?;
        self.constants.push(value);
        self.index.insert(value.to_bits(), index);
        Ok(index)
    }

    /// Adds `keys` to the constant pool one after another, and returns the index of the first. If `equal` is set, a string is added as
    /// the interned string with its characters. See `Op::SwitchKeys`.
    pub fn keys(&mut self, keys: &[Value<'gc>], equal: bool) -> Result<u32, CompileError> {
        let first = u32::try_from(self.constants.len()).map_err(|_| CompileError::TooManyConstants)?;
        let strings = Strings::new(self.mc);
        for &key in keys {
            let mut key = key;
            if equal && let Some(string) = strings.string(key) {
                key = strings.intern(string).map_err(|_| CompileError::OutOfMemory)?.value();
            }
            self.constants.push(key);
        }
        u32::try_from(self.constants.len()).map_err(|_| CompileError::TooManyConstants)?;
        Ok(first)
    }

    /// Adds a frozen table that maps each of `keys` to one more than its position, and returns its index in the constant pool. A key
    /// that the table already has keeps the position it has. See `Op::SwitchTable`.
    pub fn table(&mut self, keys: &[Value<'gc>]) -> Result<u32, CompileError> {
        let mc = self.mc;
        let table = Tables::new(mc).make().map_err(|_| CompileError::OutOfMemory)?;
        for (position, &key) in keys.iter().enumerate() {
            if table.get(mc, key).map_err(|_| CompileError::OutOfMemory)?.is_some() {
                continue;
            }
            let entry = i64::try_from(position + 1).ok().and_then(Value::fixnum).ok_or(CompileError::TooManyConstants)?;
            table.set(mc, key, entry).map_err(|_| CompileError::OutOfMemory)?;
        }
        table.freeze(mc)?;
        let index = u32::try_from(self.constants.len()).map_err(|_| CompileError::TooManyConstants)?;
        self.constants.push(table.value(mc));
        Ok(index)
    }

    /// Reserves a constant for the code of `function`, which is written later. The closures of a group get consecutive constants,
    /// as `Op::NewClosure` reads them.
    pub fn defer(&mut self, function: F, captures: Vec<Capture>, closure: bool) -> Result<u32, CompileError> {
        let slot = u32::try_from(self.constants.len()).map_err(|_| CompileError::TooManyConstants)?;
        self.constants.push(Value::VOID);
        self.pending.push(Pending { slot, function, captures, closure });
        Ok(slot)
    }

    /// Records the stored closure in constant `index` for module variable `slot`. See [`Emitted::stored`].
    pub fn store(&mut self, slot: u32, index: u32) {
        self.stored.push((slot, index));
    }

    /// Writes the code of a pending function into its constant `slot`.
    pub fn fill(&mut self, slot: u32, bytecode: Gc<'gc, Bytecode>, closure: bool) -> Result<(), CompileError> {
        let mc = self.mc;
        let value = if closure {
            Value::object(mc, Closure::new(mc, Some(bytecode), 0, Value::VOID)?)
        } else {
            Value::object(mc, bytecode)
        };
        self.constants[slot as usize] = value;
        self.index.insert(value.to_bits(), slot);
        Ok(())
    }

    /// Returns the sizes of the lists, for [`Pool::rewind`].
    pub fn mark(&self) -> Mark {
        Mark { constants: self.constants.len(), codes: self.codes.len(), pending: self.pending.len(), stored: self.stored.len() }
    }

    /// Drops what was added since `mark`.
    pub fn rewind(&mut self, mark: Mark) {
        for constant in self.constants.drain(mark.constants..) {
            let bits = constant.to_bits();
            if self.index.get(&bits).is_some_and(|&index| index as usize >= mark.constants) {
                self.index.remove(&bits);
            }
        }
        self.codes.truncate(mark.codes);
        self.pending.truncate(mark.pending);
        self.stored.truncate(mark.stored);
    }

    /// Returns the number of position table rows so far. A function's rows start there.
    pub fn line_count(&self) -> usize {
        self.lines.len()
    }

    /// Adds the position table rows of a clause whose code starts at `offset` in its procedure. `sited` holds the pc in the clause and
    /// the site of each instruction that starts a new position.
    pub fn lines(&mut self, offset: usize, sited: &[(usize, u32)]) {
        // A later clause may start with ops that have no position, such as its prologue. A row without a position at its start keeps them
        // out of the last range of the clause before it.
        if offset > 0 && sited.first().is_none_or(|&(pc, _)| pc != 0) {
            self.lines.push(Line { pc: offset as u32, source: u32::MAX, offset: 0, inlined: 0 });
        }
        for &(pc, site) in sited {
            // A row without a position ends the range of the row before it.
            let (source, at, inlined) = self.located(site).unwrap_or((u32::MAX, 0, 0));
            self.lines.push(Line { pc: (offset + pc) as u32, source, offset: at, inlined });
        }
    }

    /// Returns the index of `value` among the items of the position table, adding it if it is new.
    fn item(&mut self, value: Value<'gc>) -> u32 {
        let next = self.items.len() as u32;
        let index = *self.item_index.entry(value.to_bits()).or_insert(next);
        if index == next {
            self.items.push(value);
        }
        index
    }

    /// Returns the source index, byte offset and inlined-call number of `site`, or `None` for a site without a position.
    fn located(&mut self, site: u32) -> Option<(u32, u32, u32)> {
        let Site { at, inlined } = self.names.sites.get(site)?;
        Some((self.item(at.source), at.offset, inlined))
    }

    /// Makes the bytecode of a procedure from its code. `id` is its lambda ID, or `None` for the code of a top-level form. Its position
    /// table rows start at row `lines_start`.
    pub fn bytecode(&mut self, code: Emitting<'gc>, id: Option<u32>, arity: i64, captures: &[Capture], lines_start: usize) -> Result<Gc<'gc, Bytecode>, CompileError> {
        let mc = self.mc;
        // The code of a top-level form has no lambda ID. Its name is void, so that a traceback can tell it apart from a procedure.
        let described = id.map(|id| self.names.get(id)).unwrap_or_default();
        let name = match id {
            Some(_) => described.name.unwrap_or(Value::FALSE),
            None => Value::VOID,
        };
        let (source, start) = described.at.map_or((Value::FALSE, 0), |at| (at.source, at.offset));
        let (lines_start, lines_len) = (lines_start as u32, (self.lines.len() - lines_start) as u32);
        // Each hint remembers a few places where its instruction found its key, all unused at first. It also holds the key. The owner tokens
        // of the dot instructions follow the hints. Owner number `n` is in slot `n` counted from the end, as `Op::DotRefHinted` reads it.
        let hints = if code.hint_keys.is_empty() {
            None
        } else {
            let len = HINT_SLOTS * code.hint_keys.len() + code.owners.len();
            let hints = Hints::new(mc, len, Value::FALSE)?;
            for (number, &key) in code.hint_keys.iter().enumerate() {
                hints.items(mc).set(mc, HINT_SLOTS * number + HINT_KEY, key);
            }
            for (number, &owner) in code.owners.iter().enumerate() {
                hints.items(mc).set(mc, len - 1 - number, owner);
            }
            Some(hints)
        };
        let guards = if code.ranges.is_empty() {
            None
        } else {
            Some(GuardTable::new(mc, mc.frozen(code.ranges.into_boxed_slice())?)?)
        };
        let table = if code.table.len() > 1 {
            Some(ClauseTable::new(mc, mc.frozen(Clauses::new(code.table.into_boxed_slice()))?)?)
        } else {
            None
        };
        let ops = mc.frozen(Box::from(code.ops))?;
        let bytecode = Bytecode::new(mc, ops, Value::VOID, mc.frozen(Box::from(captures))?, arity, self.owner, name, source, start, Value::FALSE, lines_start, lines_len, hints, guards, table)?;
        self.codes.push(bytecode);
        Ok(bytecode)
    }

    /// Builds the object that holds the position table of the functions written.
    fn sites(&mut self) -> Result<Value<'gc>, CompileError> {
        let mc = self.mc;
        // Each inlined call keeps its number, because rows refer to inlined calls by number. The compiler numbers an inlined call after
        // the call that encloses it, so the enclosing call always has the smaller number.
        let mut scopes = Vec::with_capacity(self.names.sites.inlined.len());
        for index in 0..self.names.sites.inlined.len() {
            let Inlined { name, call } = self.names.sites.inlined[index];
            let name = self.item(name);
            let (source, offset, inlined) = self.located(call).unwrap_or((u32::MAX, 0, 0));
            scopes.push(Scope { name, source, offset, inlined });
        }
        let table = Table { lines: std::mem::take(&mut self.lines).into(), scopes: scopes.into() };
        let sites = Sites::new(mc, mc.frozen(table)?, self.items.len(), Value::FALSE)?;
        let items = sites.items(mc);
        for (index, &item) in self.items.iter().enumerate() {
            items.set(mc, index, item);
        }
        Ok(Value::object(mc, sites))
    }

    /// Finishes the form whose top-level code is `code`: gives every function the constant pool and the position table. `stored` are
    /// the stores of the top level. See [`Emitted::stored`].
    pub fn finish(mut self, code: Gc<'gc, Bytecode>, stored: &[(u32, u32)]) -> Result<Emitted<'gc>, CompileError> {
        let mc = self.mc;
        let table = Vectors::new(mc).immutable_from_slice(&self.constants)?.value(mc);
        for &bytecode in &self.codes {
            bytecode.set_constants(mc, table);
        }
        if !self.lines.is_empty() {
            let sites = self.sites()?;
            for &bytecode in &self.codes {
                bytecode.set_sites(mc, sites);
            }
        }
        let thunk = Value::object(mc, Closure::new(mc, Some(code), 0, Value::VOID)?);
        let mut kept = Vec::with_capacity(stored.len());
        for &(slot, index) in stored {
            kept.push((slot, self.constants[index as usize]));
        }
        Ok(Emitted { thunk, stored: kept, codes: self.codes })
    }
}
