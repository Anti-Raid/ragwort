//! Tables in cp0: the shapes of table literals, and reads of frozen tables whose entries are known.

use super::*;

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Returns a cached [`Shape`] for a `table` literal's alternating key/value `args`, or `None` if any key is non-constant, duplicated, or identity-hashed.
    pub(super) fn shape_of(&mut self, args: &[Id<'d>]) -> Option<Value<'gc>> {
        if !args.len().is_multiple_of(2) {
            return None;
        }
        let mut keys = Vec::with_capacity(args.len() / 2);
        for &key in args.iter().step_by(2) {
            let Node::Quote(key) = self.out[key] else { return None };
            keys.push(key);
        }
        let words: Vec<u64> = keys.iter().map(|key| key.to_bits()).collect();
        if let Some(&shape) = self.shapes.get(&words) {
            return Some(shape);
        }
        let shape = Tables::new(self.mc).shape(&keys).ok()?.value(self.mc);
        self.shapes.insert(words, shape);
        Some(shape)
    }

    /// Makes the call that makes a table of the constant shape `parts[0]` from the other `parts`.
    pub(super) fn make_shaped(&mut self, parts: Vec<Id<'d>>) -> Id<'d> {
        let maker = match parts.first().map(|&shape| self.out[shape]) {
            Some(Node::Quote(shape)) => Shape::of(shape).map(|shape| Intrinsic::maker_of(self.mc, shape)),
            _ => None,
        };
        self.make(Prim::Intrinsic(maker.unwrap_or(Intrinsic::MakeShapedTable)), parts)
    }

    /// Extracts `(shape, value_exprs)` from `(table-freeze! (make-shaped-table shape value ...))`.
    pub(super) fn frozen_literal(&self, expr: Id<'d>) -> Option<(Value<'gc>, Vec<Id<'d>>)> {
        let (true, args) = self.out.made_table(self.mc, expr)? else { return None };
        let (&shape, values) = self.out[args].split_first()?;
        let Node::Quote(shape) = self.out[shape] else { return None };
        Some((shape, values.to_vec()))
    }

    /// Returns the arguments of the `make-shaped-table` that makes the table of `(table-freeze-keys! table key ...)`, if `table` is a new table of a
    /// constant shape and the keys are constants that it has.
    pub(super) fn locked_literal(&mut self, args: &[Id<'d>]) -> Option<Vec<Id<'d>>> {
        let (&table, keys) = args.split_first()?;
        let (false, made) = self.out.made_table(self.mc, table)? else { return None };
        let mut made = self.out[made].to_vec();
        let Node::Quote(shape) = self.out[*made.first()?] else { return None };
        let shape = Shape::of(shape)?;
        let mut locked = shape.locked(self.mc);
        for &key in keys {
            let Node::Quote(key) = self.out[key] else { return None };
            locked |= 1 << shape.position(self.mc, key).ok()??;
        }
        *made.first_mut()? = self.quote(shape.with_locked(self.mc, locked).ok()?.value(self.mc));
        Some(made)
    }

    /// Returns the arguments of the `make-shaped-table` that makes the table of `(table-seal! table)` or `(table-strict! table)`, if `intrinsic` is one
    /// of these and `table` is a new table of a constant shape.
    pub(super) fn ruled_literal(&mut self, intrinsic: Intrinsic, args: &[Id<'d>]) -> Option<Vec<Id<'d>>> {
        if !matches!(intrinsic, Intrinsic::TableSeal | Intrinsic::TableStrict) {
            return None;
        }
        let (false, made) = self.out.made_table(self.mc, *args.first()?)? else { return None };
        let mut made = self.out[made].to_vec();
        let Node::Quote(shape) = self.out[*made.first()?] else { return None };
        let shape = Shape::of(shape)?;
        let shape = if intrinsic == Intrinsic::TableSeal {
            shape.sealed(self.mc)
        } else {
            shape.strict(self.mc)
        };
        *made.first_mut()? = self.quote(shape.ok()?.value(self.mc));
        Some(made)
    }

    /// Registers a constant frozen table stored in module `slot` for folding in subsequent forms (see [`Unit::defines_frozen_table`]).
    pub(super) fn stored(&mut self, slot: u32, stored: Id<'d>) {
        let Some(unit) = self.unit else { return };
        let Some((shape, values)) = self.frozen_literal(stored) else { return };
        let mut constants = Vec::with_capacity(values.len());
        for value in values {
            let Node::Quote(constant) = self.out[value] else { return };
            constants.push(constant);
        }
        unit.defines_frozen_table(slot, shape, constants);
    }

    /// Resolves `expr` to a statically known frozen table (effect-free, so rules may drop `expr`):
    /// a frozen constant table (see [`ragwort_common_types::table`]), a variable in
    /// [`Cp0::known_tables`], or an unchecked `SlotOp::Load` of a module-level frozen table constant.
    pub(super) fn frozen(&self, expr: Id<'d>) -> Option<Frozen<'d, 'gc>> {
        match self.out[expr] {
            Node::Quote(value) => {
                let table = Table::of(value)?;
                if !table.is_frozen(self.mc) {
                    return None;
                }
                Some(Frozen::Table(table))
            }
            Node::Ref(var) => {
                let (shape, parts) = self.known_tables.get(&var)?;
                Some(Frozen::Made(*shape, parts.clone()))
            }
            Node::Intrinsic(Prim::Slot(SlotOp::Load, slot), _) => {
                let table = self.unit?.frozen_table(slot)?;
                Some(Frozen::Made(table.shape, table.values.iter().map(|&value| Node::Quote(value)).collect()))
            }
            _ => None,
        }
    }

    /// Looks up constant `key` in `known`, returning `Some(Some(node))` if present, `Some(None)` if absent, or `None` on lookup error.
    pub(super) fn entry(&self, known: &Frozen<'d, 'gc>, key: Value<'gc>) -> Option<Option<Node<'d, 'gc>>> {
        match known {
            Frozen::Table(table) => Some(table.get(self.mc, key).ok()?.map(Node::Quote)),
            Frozen::Made(shape, parts) => {
                let position = Shape::of(*shape)?.position(self.mc, key).ok()?;
                Some(position.and_then(|position| parts.get(position).copied()))
            }
        }
    }

    /// Folds `table-ref`, `table-has?`, `table-length`, and `table-frozen?` on statically known
    /// frozen tables (see [`Cp0::frozen`]), preserving evaluation of `table-ref`'s `default` argument.
    pub(super) fn frozen_rules(&mut self, intrinsic: Intrinsic, args: &[Id<'d>]) -> Option<Id<'d>> {
        if !matches!(intrinsic, Intrinsic::TableRef | Intrinsic::TableHas | Intrinsic::TableLength | Intrinsic::IsTableFrozen) {
            return None;
        }
        let known = self.frozen(*args.first()?)?;
        match (intrinsic, args) {
            (Intrinsic::IsTableFrozen, [_]) => Some(self.truth(true)),
            (Intrinsic::TableLength, [_]) => {
                let length = match &known {
                    Frozen::Table(table) => table.len(self.mc),
                    Frozen::Made(_, parts) => parts.len(),
                };
                let length = Value::fixnum(i64::try_from(length).ok()?)?;
                Some(self.quote(length))
            }
            (Intrinsic::TableHas, &[_, key]) => {
                let Node::Quote(key) = self.out[key] else { return None };
                let found = self.entry(&known, key)?;
                Some(self.truth(found.is_some()))
            }
            (Intrinsic::TableRef, &[_, key, default]) => {
                let Node::Quote(key) = self.out[key] else { return None };
                match self.entry(&known, key)? {
                    Some(value) => {
                        let value = self.out.add(value);
                        Some(self.seq(default, value))
                    }
                    None => Some(default),
                }
            }
            (Intrinsic::TableRef, &[_, key]) => {
                let Node::Quote(key) = self.out[key] else { return None };
                match self.entry(&known, key)? {
                    Some(value) => Some(self.out.add(value)),
                    None => {
                        let strict = match known {
                            Frozen::Table(table) => table.is_strict(self.mc),
                            Frozen::Made(shape, _) => Shape::of(shape)?.is_strict(self.mc),
                        };
                        if strict {
                            return None;
                        }
                        Some(self.quote(Value::NIL))
                    }
                }
            }
            _ => None,
        }
    }
}
