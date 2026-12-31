//! Table operations with a constant key, which remember where they found it in a [`LiteCell`].

use super::*;

/// How many misses of an operation that meets several shapes there are for each new shape in its cell. A power of two.
const MISSES_KEPT: u32 = 64;

impl<'gc> Machine<'_, 'gc> {
    /// Returns the key of `cell`, a cell of `code`.
    #[inline(always)]
    pub(super) fn key(&self, code: Gc<'gc, LiteCode>, cell: &LiteCell) -> Value<'gc> {
        code.items(self.mc).get(cell.key as usize)
    }

    /// Reads the key of `cell` from `table` where the cell remembers it, or returns `default` if it remembers that the key is absent.
    /// Returns `None` if the cell does not know this table.
    #[inline(always)]
    pub(super) fn remembered(&self, code: Gc<'gc, LiteCode>, cell: &LiteCell, table: Value<'gc>, default: Value<'gc>) -> Option<Value<'gc>> {
        if cell.changes.get() != self.mc.hint_changes().wrapping_add(1) {
            return None;
        }
        let table = Table::of(table)?;
        let shape = Value::from_bits(cell.shape.get());
        if cell.position.get() == LiteCell::ABSENT {
            if table.is_shaped(self.mc, shape) {
                return Some(default);
            }
            return None;
        }
        table.get_hinted(self.mc, self.key(code, cell), cell.position.get() as usize, shape)
    }

    /// Runs `intrinsic`, a read of the key of `cell`, on `args`, and fills the cell.
    #[inline(never)]
    pub(super) fn table_ref(&mut self, code: Gc<'gc, LiteCode>, cell: &LiteCell, intrinsic: Intrinsic, args: &[Value<'gc>]) -> Run<'gc, Value<'gc>> {
        if intrinsic == Intrinsic::TableRef && Table::of(args[0]).is_none() {
            // As on the full tier, the error does not name the default.
            return Err(self.failed(intrinsic, Fault::WrongType, &args[..2]));
        }
        let mut found = None;
        if self.knows_another(cell) {
            found = match *args {
                [table, key, default] => self.searched(table, key).map(|value| value.unwrap_or(default)),
                _ => self.read_key(args[0], args[1]),
            };
        }
        let value = match found {
            Some(value) => value,
            None => self.intrinsic(intrinsic, args)?,
        };
        self.fill_cell(code, cell, args[0]);
        Ok(value)
    }

    /// Sets the key of `cell` in `table` to `value`.
    #[inline]
    pub(super) fn table_set(&mut self, code: Gc<'gc, LiteCode>, cell: &LiteCell, table: Value<'gc>, value: Value<'gc>) -> Run<'gc, ()> {
        let key = self.key(code, cell);
        if cell.changes.get() == self.mc.hint_changes().wrapping_add(1)
            && cell.position.get() != LiteCell::ABSENT
            && let Some(table) = Table::of(table)
            && table.set_hinted(self.mc, key, cell.position.get() as usize, Value::from_bits(cell.shape.get()), value)
        {
            return Ok(());
        }
        if !self.knows_another(cell) || self.write_key(table, key, value).is_none() {
            self.intrinsic(Intrinsic::TableSet, &[table, key, value])?;
        }
        self.fill_cell(code, cell, table);
        Ok(())
    }

    /// Returns whether `cell`, which did not know the table of an operation, knows another one. Such an operation meets several shapes, so it searches without
    /// the cost of a call of the intrinsic.
    fn knows_another(&self, cell: &LiteCell) -> bool {
        cell.changes.get() == self.mc.hint_changes().wrapping_add(1)
    }

    /// Makes `cell` remember where `table` has its key.
    ///
    /// This is another search. A cell that knows another table changes at one call in [`MISSES_KEPT`], so an operation that meets several shapes in
    /// turn does not search twice each time.
    fn fill_cell(&self, code: Gc<'gc, LiteCode>, cell: &LiteCell, table: Value<'gc>) {
        let mc = self.mc;
        let changes = mc.hint_changes().wrapping_add(1);
        if cell.changes.get() == changes && !crate::hints::one_in(MISSES_KEPT) {
            return;
        }
        let Some(table) = Table::of(table) else { return };
        let key = self.key(code, cell);
        // The search has succeeded just before. A failure here only leaves the cell as it was.
        let Ok(found) = table.find(mc, key) else { return };
        let (shape, position) = match found {
            Some((place, _)) => {
                // This also makes sure that `hint_changes` counts the death of the shape.
                let Ok(Some((_, position))) = table.inline_place(mc, key, place.position) else { return };
                (place.shape, position)
            }
            None => match (table.inline_absent(mc, key), table.shape(mc)) {
                (Ok(Some(_)), Some(shape)) => (Some(shape), LiteCell::ABSENT),
                _ => return,
            },
        };
        cell.changes.set(changes);
        cell.shape.set(shape.map_or(Value::NULL, |shape| shape.value(mc)).to_bits());
        cell.position.set(position);
    }
}
