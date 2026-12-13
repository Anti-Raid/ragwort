//! Slow paths of the hinted table and dot instructions, and the inline cache of their hints.

use super::*;

impl<'s, 'gc> Run<'s, 'gc> {
    /// Returns the hint slots of the running code and the index of the first slot of hint `hint`. Fails with [`Fault::Malformed`] if the code has no such hint. See [`crate::objects::Hints`].
    pub(super) fn hints(&self, hint: u16) -> Result<(Slots<'gc>, usize), Fault> {
        self.cx.hint(hint).ok_or(Fault::Malformed)
    }

    /// Records in the hint at `slot` that the running instruction found its key at `found`, the place that the lookup returned. The new place becomes the first place of the hint.
    ///
    /// It replaces a place that is not used yet, or the place remembered for the same shape, which is now out of date. If there is neither, the oldest place is dropped.
    pub(super) fn cache_place(&self, hints: Slots<'gc>, slot: usize, found: Place<'gc>) {
        let mc = self.cx.mc;
        let shape = found.shape.map_or(Value::FALSE, |shape| shape.value(mc));
        let position = Value::fixnum(found.position as i64).unwrap_or(Value::FALSE);
        self.cache_hint_entry(hints, slot, shape, position);
    }

    /// Makes `shape` and `position` the first place of the hint at `slot`, as [`Run::cache_place`] describes. `position` is a position, or
    /// [`Hints::absent`] for a shape that does not have the key.
    pub(super) fn cache_hint_entry(&self, hints: Slots<'gc>, slot: usize, shape: Value<'gc>, position: Value<'gc>) {
        let mc = self.cx.mc;
        // Nothing is written if the first place already holds this shape and position.
        if hints.get(slot) == shape && hints.get(slot + 1) == position {
            return;
        }
        let mut replaced = HINT_WAYS - 1;
        for way in 0..HINT_WAYS {
            let place = slot + 2 * way;
            let unused = hints.get(place + 1) == Value::FALSE;
            let same_shape = shape != Value::FALSE && hints.get(place) == shape;
            let same_place = hints.get(place) == shape && hints.get(place + 1) == position;
            if unused || same_shape || same_place {
                replaced = way;
                break;
            }
        }
        // The places before the replaced one move down by one.
        for way in (1..=replaced).rev() {
            let place = slot + 2 * way;
            hints.set(mc, place, hints.get(place - 2));
            hints.set(mc, place + 1, hints.get(place - 1));
        }
        hints.set(mc, slot, shape);
        hints.set(mc, slot + 1, position);
    }

    /// Slow path for [`Op::TableRefHinted`]: validates the table and delegates to [`Run::table_ref_missed`].
    #[inline(never)]
    pub(super) fn table_ref(&mut self, dst: u8, table: u8, default: Option<u8>, hint: u16) -> Result<(), Fault> {
        let frame = self.cx.frame;
        let table = Table::of(frame.get(table)).ok_or(Fault::WrongType)?;
        let (hints, slot) = self.hints(hint)?;
        let missing = default.map_or(Value::FALSE, |default| frame.get(default));
        self.table_ref_missed(dst, table, hints.get(slot + HINT_KEY), missing, hints, slot)
    }

    /// Probes remaining hint ways, falls back to searching `table` (returning `missing` if absent),
    /// and updates the inline cache.
    pub(super) fn table_ref_missed(&mut self, dst: u8, table: Table<'gc>, key: Value<'gc>, missing: Value<'gc>, hints: Slots<'gc>, slot: usize) -> Result<(), Fault> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        // A table without a shape is `#f` here, as a place without a shape is.
        let shape = table.shape(mc).map_or(Value::FALSE, |shape| shape.value(mc));
        // The position that the hint remembers for the shape of this table. A new external table of that shape has the key there, though its value has not been read yet. For a table without a shape, it is the position where the key was in the last such table. The search tries it first and compares the key by value, so a long string key that is another object than the constant is found without hashing.
        let mut known = None;
        for way in 0..HINT_WAYS {
            let place = slot + 2 * way;
            // Places are filled from the first on, so the places after an unused one are unused too.
            if hints.get(place + 1) == Value::FALSE {
                break;
            }
            let position = Hints::position(hints.get(place + 1));
            if way > 0
                && let Some(value) = table.get_hinted(mc, key, position, hints.get(place))
            {
                frame.set(dst, value);
                return Ok(());
            }
            if hints.get(place) == shape {
                known = Some(position);
                break;
            }
        }
        self.charge_rebuild(table)?;
        let value = match table.find_from(mc, key, known.unwrap_or(0))? {
            Some((found, value)) => {
                // A place that already has this position for the table's shape is left as it is. Every place of a hint came from a lookup, so a place that is left costs at most a search later.
                if known != Some(found.position) {
                    self.cache_place(hints, slot, found);
                }
                value
            }
            None => missing,
        };
        // The search can allocate. A table rebuilds a stale index, and an external table caches each value it reads from its host.
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        frame.set(dst, value);
        Ok(())
    }

    /// Slow path for [`Op::TableHasHinted`]: probes remaining hint ways, then searches `table` and
    /// caches either the found slot or an [`absent`] negative entry for shapes that lack the key.
    /// External tables use `table.has` directly to avoid fetching the value from the host.
    #[inline(never)]
    pub(super) fn table_has(&mut self, dst: u8, table: u8, hint: u16) -> Result<(), Fault> {
        let (mc, frame) = (self.cx.mc, self.cx.frame);
        let table = Table::of(frame.get(table)).ok_or(Fault::WrongType)?;
        let (hints, slot) = self.hints(hint)?;
        let key = hints.get(slot + HINT_KEY);
        for way in 1..HINT_WAYS {
            let place = slot + 2 * way;
            // Places are filled from the first on, so the places after an unused one are unused too.
            if hints.get(place + 1) == Value::FALSE {
                break;
            }
            if hints.get(place + 1) == Hints::absent() {
                if table.is_shaped(mc, hints.get(place)) {
                    frame.set(dst, Value::FALSE);
                    return Ok(());
                }
            } else if table.get_hinted(mc, key, Hints::position(hints.get(place + 1)), hints.get(place)).is_some() {
                frame.set(dst, Value::TRUE);
                return Ok(());
            }
        }
        self.charge_rebuild(table)?;
        let has = if table.is_external() {
            table.has(mc, key)?
        } else {
            match table.find(mc, key)? {
                Some((found, _)) => {
                    self.cache_place(hints, slot, found);
                    true
                }
                None => {
                    // A table can lack a key that its shape has: the key was removed from the table. Only a key that the shape itself lacks is
                    // remembered as absent, because that holds for every table of the shape.
                    if let Some(shape) = table.shape(mc)
                        && shape.position(mc, key)?.is_none()
                    {
                        self.cache_hint_entry(hints, slot, shape.value(mc), Hints::absent());
                    }
                    false
                }
            }
        };
        // The search can allocate: a table rebuilds a stale index.
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        let result = if has {
            Value::TRUE
        } else {
            Value::FALSE
        };
        frame.set(dst, result);
        Ok(())
    }

    /// Finishes a table write for [`Op::TableSetHinted`], as [`Run::table_ref`] finishes a read.
    #[inline(never)]
    pub(super) fn table_set(&mut self, dst: u8, table: u8, value: u8, hint: u16) -> Result<(), Fault> {
        let frame = self.cx.frame;
        let (table, value) = (Table::of(frame.get(table)).ok_or(Fault::WrongType)?, frame.get(value));
        let (hints, slot) = self.hints(hint)?;
        self.table_set_missed(table, hints.get(slot + HINT_KEY), value, hints, slot)?;
        frame.set(dst, Value::VOID);
        Ok(())
    }

    /// Does the work of [`Run::table_set`]. The other places of the hint are tried, then the key is set as a field, and the hint is set to where the key is.
    pub(super) fn table_set_missed(&mut self, table: Table<'gc>, key: Value<'gc>, value: Value<'gc>, hints: Slots<'gc>, slot: usize) -> Result<(), Fault> {
        let mc = self.cx.mc;
        for way in 1..HINT_WAYS {
            let place = slot + 2 * way;
            // Places are filled from the first on, so the places after an unused one are unused too.
            if hints.get(place + 1) == Value::FALSE {
                break;
            }
            if table.set_hinted(mc, key, Hints::position(hints.get(place + 1)), hints.get(place), value) {
                return Ok(());
            }
        }
        self.charge_rebuild(table)?;
        // The key of a hinted write is a constant, so it is a field name even if it is not a symbol. A table with a shape that lacks the key moves to the shape with the key added, and the hint then remembers that shape. An external table returns no position.
        if let Some(found) = table.set_field(mc, key, value)? {
            self.cache_place(hints, slot, found);
        }
        if mc.step_due() {
            self.cx.fuel.pause();
        }
        Ok(())
    }

    /// Finishes a dot read for [`Op::DotRefHinted`]. The instruction tried the first place of its hint, and that place did not have the field.
    /// A table is searched as [`Run::table_ref`] searches it, with `#nil` for a key that it does not have. A struct's field is found as
    /// [`Run::dot_field`] finds it.
    #[inline(never)]
    pub(super) fn dot_ref(&mut self, dst: u8, object: u8, hint: u16, owner: u16) -> Result<(), Fault> {
        let value = self.cx.frame.get(object);
        let (hints, slot) = self.hints(hint)?;
        if let Some(table) = Table::of(value) {
            return self.table_ref_missed(dst, table, hints.get(slot + HINT_KEY), Value::NIL, hints, slot);
        }
        let (instance, field) = self.dot_field(value, hints, slot, owner, false)?;
        self.cx.frame.set(dst, instance.items(self.cx.mc).get(field));
        Ok(())
    }

    /// Finishes [`Op::StructMetaRefHinted`] after a miss in the first way. A later way that has the type moves to the front. Otherwise
    /// the entry is looked up and, if final, takes the front way, and the last way is dropped.
    ///
    /// The entry for an instance is always final: a struct form sets the meta table before it defines the constructors.
    #[inline(never)]
    pub(super) fn meta_ref(&mut self, dst: u8, object: u8, hint: u16) -> Result<(), Fault> {
        let mc = self.cx.mc;
        let (hints, slot) = self.hints(hint)?;
        let value = self.cx.frame.get(object);
        let instance = value.downcast::<Struct>(mc).is_some();
        let kind = Structs(mc).meta_type(value)?;
        let tag = Value::object(mc, kind);
        let mut from = HINT_WAYS - 1;
        let mut found = None;
        for way in 0..HINT_WAYS {
            if hints.get(slot + 2 * way) == tag {
                (from, found) = (way, Some(hints.get(slot + 2 * way + 1)));
                break;
            }
        }
        let (entry, last) = match found {
            Some(entry) => (entry, true),
            None => Structs(mc).meta_entry(kind, hints.get(slot + HINT_KEY))?,
        };
        if last || instance {
            for way in (0..from).rev() {
                let place = slot + 2 * way;
                hints.set(mc, place + 2, hints.get(place));
                hints.set(mc, place + 3, hints.get(place + 1));
            }
            hints.set(mc, slot, tag);
            hints.set(mc, slot + 1, entry);
        }
        self.cx.frame.set(dst, entry);
        Ok(())
    }

    /// Finishes a dot write for [`Op::DotSetHinted`], as [`Run::dot_ref`] finishes a read.
    #[inline(never)]
    pub(super) fn dot_set(&mut self, dst: u8, object: u8, value: u8, hint: u16, owner: u16) -> Result<(), Fault> {
        let frame = self.cx.frame;
        let (target, value) = (frame.get(object), frame.get(value));
        let (hints, slot) = self.hints(hint)?;
        if let Some(table) = Table::of(target) {
            self.table_set_missed(table, hints.get(slot + HINT_KEY), value, hints, slot)?;
        } else {
            let (instance, field) = self.dot_field(target, hints, slot, owner, true)?;
            instance.items(self.cx.mc).set(self.cx.mc, field, value);
        }
        frame.set(dst, Value::VOID);
        Ok(())
    }

    /// Resolves the struct field named by the hint at `slot` after a way-0 miss: checks remaining
    /// ways, then looks up by name via [`structs::Structs::field_named`] using the owner token at `owner`
    /// (offset from the end of `hints`), checking mutability when `set` is true, and caches the hit.
    pub(super) fn dot_field(&self, value: Value<'gc>, hints: Slots<'gc>, slot: usize, owner: u16, set: bool) -> Result<(Gc<'gc, Struct>, usize), Fault> {
        let mc = self.cx.mc;
        let instance = value.downcast::<Struct>(mc).ok_or(Fault::WrongType)?;
        let kind = instance.kind(mc).ok_or(Fault::WrongType)?;
        let shape = Value::object(mc, kind);
        let mut found = None;
        for way in 1..HINT_WAYS {
            let place = slot + 2 * way;
            if hints.get(place) == shape {
                found = Some(Hints::position(hints.get(place + 1)));
                break;
            }
        }
        let field = match found {
            Some(field) => field,
            None => {
                let token = hints.len().checked_sub(1 + usize::from(owner)).map(|at| hints.get(at)).ok_or(Fault::Malformed)?;
                let field = Structs(mc).field_named(kind, hints.get(slot + HINT_KEY), token).ok_or(Fault::NoField)?;
                if set {
                    Structs(mc).dot_assignable(kind, field)?;
                }
                field
            }
        };
        if field >= instance.items(mc).len() {
            return Err(Fault::Malformed);
        }
        self.cache_hint_entry(hints, slot, shape, Value::fixnum(field as i64).ok_or(Fault::OutOfRange)?);
        Ok((instance, field))
    }

    /// Spends the fuel for rebuilding the index of `table`, if the next access will rebuild it. See `Table::is_stale`.
    pub(super) fn charge_rebuild(&mut self, table: Table<'gc>) -> Result<(), Fault> {
        if table.is_stale(self.cx.mc) {
            self.cx.fuel.spend_work(self.cx.mc, table.len(self.cx.mc) as u64)?;
        }
        Ok(())
    }
}
