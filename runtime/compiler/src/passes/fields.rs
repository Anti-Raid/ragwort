//! Optional pass (`L5 -> L5`, after `merge`): reuses the fields of tables that the function read or wrote before.
//!
//! ```text
//! (if (> t.xp (* 100 t.level)) (set! t.level (+ t.level 1)))
//! ```
//!
//! The second `t.level` is the first one. A write tells what the field holds after it, and says nothing about fields with another name, whichever table they
//! are in: names are symbols, which are equal only if they are the same. Anything else that may write forgets every field.
//!
//! What is known holds where every path provides the same value. Nothing is known where a jump goes back, as in `merge`.

use ragwort_common_core::kind::Kind;
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::Value;
use ragwort_wasm_layout::KINDS;

use crate::passes::Prim;
use crate::passes::l5::{End, Flow, Function, Inst, Val};

#[cfg(test)]
#[path = "tests/fields.rs"]
mod tests;

/// The most fields that are known at a time.
const MOST: usize = 16;

/// Where a table comes from. Each load of a captured variable gives the same table.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Table {
    Val(Val),
    Upvalue(u32),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Field {
    table: Table,
    /// The bits of the symbol.
    name: u64,
}

/// What a field holds.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Held {
    field: Field,
    value: Val,
    /// The bits of the default of the read, `None` for a read without one, or `ANY` if the table has the field, so that no default matters.
    default: Option<u64>,
}

/// No constant has these bits.
const ANY: Option<u64> = Some(Value::BROKEN.to_bits());

/// The fields that are known, the oldest first.
#[derive(Clone, Default)]
struct Fields(Vec<Held>);

impl Fields {
    fn find(&self, field: Field, default: Option<u64>) -> Option<Val> {
        let held = self.0.iter().find(|held| held.field == field && (held.default == default || held.default == ANY))?;
        Some(held.value)
    }

    fn add(&mut self, held: Held) {
        if self.0.len() == MOST {
            self.0.remove(0);
        }
        self.0.push(held);
    }

    /// Notes that a table has `field` now. Another name for the same table can hold the field too.
    fn write(&mut self, field: Field, value: Val) {
        self.0.retain(|held| held.field.name != field.name);
        self.add(Held { field, value, default: ANY });
    }
}

/// What the pass knows of the values of a function.
struct Values<'gc> {
    constants: Vec<Option<Value<'gc>>>,
    upvalues: Vec<Option<u32>>,
    /// The values that take the place of reads.
    same: Vec<Option<Val>>,
}

impl<'gc> Values<'gc> {
    /// Returns the values of `function`, or `None` if it reads no fields.
    fn of(function: &Function<'_, 'gc>) -> Option<Values<'gc>> {
        let count = function.values as usize;
        let mut values = Values { constants: vec![None; count], upvalues: vec![None; count], same: vec![None; count] };
        let mut reads = false;
        for inst in function.blocks.iter().flat_map(|block| block.insts.iter()) {
            match inst {
                Inst::Const(dst, value) => values.constants[dst.0 as usize] = Some(*value),
                Inst::Upvalue(dst, index) => values.upvalues[dst.0 as usize] = Some(*index),
                Inst::Prim { prim: Prim::Intrinsic(Intrinsic::TableRef), .. } => reads = true,
                _ => {}
            }
        }
        if !reads {
            return None;
        }
        Some(values)
    }

    fn field(&self, table: Val, name: Val) -> Option<Field> {
        let name = self.constants[name.0 as usize].filter(|name| Kind::of_in(*name, &KINDS) == Kind::Symbol)?;
        let mut from = Table::Val(table.replaced(&self.same));
        if let Some(index) = self.upvalues[table.0 as usize] {
            from = Table::Upvalue(index);
        }
        Some(Field { table: from, name: name.to_bits() })
    }

    /// Updates `fields` for `inst`. Returns whether it is a read that is not needed, whose value is then in `same`.
    fn update(&mut self, fields: &mut Fields, inst: &Inst<'_, 'gc>) -> bool {
        if let Inst::Prim { dst, prim: Prim::Intrinsic(intrinsic), args, spread: false } = inst {
            match (intrinsic, args.as_slice()) {
                (Intrinsic::TableRef, [table, name, default @ ..]) => {
                    let default = default.first().map(|default| self.constants[default.0 as usize]);
                    if let (Some(field), None | Some(Some(_))) = (self.field(*table, *name), default) {
                        let default = default.flatten().map(|default| default.to_bits());
                        let found = fields.find(field, default);
                        self.same[dst.0 as usize] = found;
                        if found.is_none() {
                            fields.add(Held { field, value: *dst, default });
                        }
                        return found.is_some();
                    }
                }
                (Intrinsic::TableSet, [table, name, value]) => {
                    if let Some(field) = self.field(*table, *name) {
                        fields.write(field, value.replaced(&self.same));
                        return false;
                    }
                }
                _ => {}
            }
        }
        if inst.changes_tables() {
            fields.0.clear();
        }
        false
    }
}

impl Inst<'_, '_> {
    /// Returns whether `self` can change a table that exists already.
    pub(crate) fn changes_tables(&self) -> bool {
        if let Inst::Prim { prim: Prim::Intrinsic(Intrinsic::Cons | Intrinsic::MakeTable | Intrinsic::MakeTableOf | Intrinsic::MakeShapedTable | Intrinsic::MakeCheckedTable | Intrinsic::VectorSet | Intrinsic::SetBox), .. } = self {
            return false;
        }
        self.writes()
    }
}

impl<'gc> Function<'_, 'gc> {
    /// Reuses the fields that `self`, whose control flow is `flow`, knows. Each block comes after the blocks that lead to it, but for jumps back, so one
    /// pass is enough.
    pub(crate) fn reuse_fields(&mut self, flow: &Flow) {
        let Some(mut values) = Values::of(self) else { return };
        let mut merged = Vec::new();
        let mut after: Vec<Option<Fields>> = vec![None; self.blocks.len()];
        for &block in &flow.order {
            let mut fields = self.fields_before(block, flow, &after);
            for (at, inst) in self.blocks[block].insts.iter().enumerate() {
                if values.update(&mut fields, inst) {
                    merged.push((block, at));
                }
            }
            after[block] = Some(fields);
        }
        self.replace_merged(&values.same, merged);
    }

    /// Returns what every way into `block` knows. `after` has what is known at the end of each block that was done before.
    fn fields_before(&self, block: usize, flow: &Flow, after: &[Option<Fields>]) -> Fields {
        let mut fields: Option<Fields> = None;
        for &pred in &flow.preds[block] {
            // The body of a guard can write before it raises.
            let raises = matches!(self.blocks[pred].end, End::Guard { handler, .. } if handler.0 as usize == block);
            let Some(known) = after[pred].as_ref().filter(|_| !raises) else { return Fields::default() };
            if let Some(fields) = &mut fields {
                fields.0.retain(|held| known.0.contains(held));
            } else {
                fields = Some(known.clone());
            }
        }
        fields.unwrap_or_default()
    }
}
