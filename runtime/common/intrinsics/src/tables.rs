//! Table intrinsics.

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::table::{Place, Shape, Table, Tables};
use ragwort_common_types::vector::Vectors;
use ragwort_common_core::HostContext;

use crate::Fuel;
use crate::Fault;


use super::{Operands, Argument};
use crate::Intrinsic;

impl TablesArea {
    /// Evaluates a table intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn table<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakeTableOf => {
                let count = operands.count();
                if count % 2 != 0 {
                    return Err(Fault::Arity);
                }
                fuel.spend_work(mc, count as u64)?;
                // A table whose first key is a symbol is likely a record, so it starts with a shape, which it keeps while its keys are symbols. Any other table gets room for its entries as a map.
                let tables = Tables::new(mc);
                let table = if count > 0 && Symbol::of(operands.get(0)).is_some() {
                    tables.make()?
                } else {
                    tables.with_room(count / 2)?
                };
                for position in (0..count).step_by(2) {
                    let key = operands.get(position);
                    TablesArea::charge(mc, table, key, fuel)?;
                    table.set(mc, key, operands.get(position + 1))?;
                }
                fuel.made(mc, table.value(mc))
            }
            Intrinsic::MakeShapedTable => {
                let count = operands.count();
                if count == 0 {
                    return Err(Fault::Arity);
                }
                let shape = Shape::of(operands.get(0)).ok_or(Fault::WrongType)?;
                // The compiler passes exactly one value for each key of the shape.
                if shape.len(mc) != count - 1 {
                    return Err(Fault::Arity);
                }
                fuel.spend_work(mc, count as u64)?;
                let table = Tables::new(mc).shaped(shape, (1..count).map(|position| Some(operands.get(position))))?;
                fuel.made(mc, table.value(mc))
            }
            Intrinsic::TableRef | Intrinsic::TableSet | Intrinsic::TableHas => {
                let table = TablesArea::table_of(operands.get(0))?;
                let key = operands.get(1);
                if op == Intrinsic::TableSet {
                    Intrinsic::table_set(mc, fuel, table, key, operands.get(2))?;
                    return Ok(Value::VOID);
                }
                TablesArea::charge(mc, table, key, fuel)?;
                let result = match op {
                    Intrinsic::TableRef => match table.get(mc, key)? {
                        Some(value) => value,
                        None if operands.count() == 3 => operands.get(2),
                        None if table.is_strict(mc) => return Err(Fault::NoField),
                        None => Value::FALSE,
                    },
                    _ => Value::boolean(table.has(mc, key)?),
                };
                // Each of these operations can allocate: a table rebuilds a stale index.
                fuel.made(mc, result)
            }
            Intrinsic::TableFreeze => {
                TablesArea::table_of(operands.get(0))?.freeze(mc)?;
                operands.get(0)
            }
            _ => return Err(Fault::Malformed),
        })
    }
}

impl TablesArea {
    fn table_of(value: Value<'_>) -> Result<Table<'_>, Fault> {
        Table::of(value).ok_or(Fault::WrongType)
    }

    /// Returns the number of entries of the table `value`, for `table-length`.
    #[inline(never)]
    pub(super) fn length<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
        Ok(Value::fixnum(TablesArea::table_of(value)?.len(mc) as i64).expect("lengths are fixnums"))
    }

    /// Returns whether the table `value` is frozen, for `table-frozen?`.
    #[inline(never)]
    pub(super) fn frozen<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
        Ok(Value::boolean(TablesArea::table_of(value)?.is_frozen(mc)))
    }

    /// Spends the fuel that a lookup of `key` in `table` costs beyond one step. Hashing and comparing
    /// a string key reads all its characters. A table with a stale index rebuilds the index first,
    /// in time proportional to the number of entries.
    pub(super) fn charge<'gc>(mc: &Mutation<'gc>, table: Table<'gc>, key: Value<'gc>, fuel: &mut Fuel) -> Result<(), Fault> {
        let strings = Strings::new(mc);
        if let Some(text) = strings.string(key) {
            fuel.spend_work(mc, string::len(&strings, text) as u64)?;
        }
        if table.is_stale(mc) {
            fuel.spend_work(mc, table.len(mc) as u64)?;
        }
        Ok(())
    }
}

impl Intrinsic {
    /// Sets `key` of `table` to `value` as `table-set!` does, with its charges, and returns where the value is.
    #[inline(always)]
    pub fn table_set<'gc>(mc: &Mutation<'gc>, fuel: &mut Fuel, table: Table<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Place<'gc>, Fault> {
        TablesArea::charge(mc, table, key, fuel)?;
        let place = table.set_finding(mc, key, value)?;
        fuel.made(mc, Value::VOID);
        Ok(place)
    }
}

/// Runs the operations of the area `tables`.
pub(crate) struct TablesArea;

impl TablesArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            Intrinsic::IsTable => Ok(Value::boolean(Table::of(operands.get(0)).is_some())),
            // The two reads that take a table and nothing else are short, and do not go through the handler of the other table operations.
            Intrinsic::TableLength => TablesArea::length(cx.mc, operands.get(0)),
            Intrinsic::IsTableFrozen => TablesArea::frozen(cx.mc, operands.get(0)),
            Intrinsic::MakeTableOf | Intrinsic::MakeShapedTable | Intrinsic::TableRef | Intrinsic::TableSet | Intrinsic::TableHas | Intrinsic::TableFreeze => Self::table(op, cx.mc, operands, &mut *cx.fuel),
            _ => Self::run_table(op, cx.mc, operands, &mut *cx.fuel),
        }
    }

    /// Evaluates a table intrinsic on `operands`.
    #[inline(always)]
    fn run_table<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::MakeTable => {
                let room = match operands.count() {
                    0 => 0,
                    1 => operands.get(0).as_index()?,
                    _ => return Err(Fault::Arity),
                };
                fuel.made(mc, Tables::new(mc).with_room(room)?.value(mc))
            }
            Intrinsic::TableDelete => {
                let table = TablesArea::table_of(operands.get(0))?;
                let key = operands.get(1);
                TablesArea::charge(mc, table, key, fuel)?;
                // Deleting can allocate: a table rebuilds a stale index.
                fuel.made(mc, Value::boolean(table.delete(mc, key)?))
            }
            Intrinsic::TableFreezeKeys => {
                let table = TablesArea::table_of(operands.get(0))?;
                let mut keys = Vec::with_capacity(operands.count());
                for position in 1..operands.count() {
                    let key = operands.get(position);
                    // Each key is searched for twice.
                    TablesArea::charge(mc, table, key, fuel)?;
                    TablesArea::charge(mc, table, key, fuel)?;
                    fuel.spend_work(mc, 1)?;
                    keys.push(key);
                }
                if !table.freeze_keys(mc, &keys)? {
                    return Err(Fault::NoField);
                }
                fuel.made(mc, operands.get(0))
            }
            Intrinsic::IsTableKeyFrozen => {
                let table = TablesArea::table_of(operands.get(0))?;
                let key = operands.get(1);
                TablesArea::charge(mc, table, key, fuel)?;
                fuel.made(mc, Value::boolean(table.is_key_frozen(mc, key)?))
            }
            Intrinsic::TableSeal => {
                TablesArea::table_of(operands.get(0))?.seal(mc)?;
                fuel.made(mc, operands.get(0))
            }
            Intrinsic::IsTableSealed => Value::boolean(TablesArea::table_of(operands.get(0))?.is_sealed(mc)),
            Intrinsic::TableStrict => {
                TablesArea::table_of(operands.get(0))?.make_strict(mc)?;
                fuel.made(mc, operands.get(0))
            }
            Intrinsic::IsTableStrict => Value::boolean(TablesArea::table_of(operands.get(0))?.is_strict(mc)),
            Intrinsic::TableClear => {
                TablesArea::table_of(operands.get(0))?.clear(mc)?;
                Value::VOID
            }
            Intrinsic::TableToVector => {
                let table = TablesArea::table_of(operands.get(0))?;
                fuel.spend_work(mc, table.len(mc) as u64)?;
                let count = table.len(mc);
                let vector = Vectors::new(mc).make(2 * count, Value::VOID)?;
                let items = vector.items(mc);
                for (position, (key, value)) in table.entries(mc).take(count).enumerate() {
                    items.set(mc, 2 * position, key);
                    items.set(mc, 2 * position + 1, value);
                }
                fuel.made(mc, vector.value(mc))
            }
            Intrinsic::TableCopy => {
                let table = TablesArea::table_of(operands.get(0))?;
                fuel.spend_work(mc, table.len(mc) as u64)?;
                // A table with a shape is copied without a look at its keys. Any other copy hashes every key, and hashing a string key reads all its characters.
                if table.shape(mc).is_none() {
                    let strings = Strings::new(mc);
                    for (key, _) in table.entries(mc) {
                        if let Some(text) = strings.string(key) {
                            fuel.spend_work(mc, string::len(&strings, text) as u64)?;
                        }
                    }
                }
                fuel.made(mc, table.copy(mc)?.value(mc))
            }
            Intrinsic::TableMeta => TablesArea::table_of(operands.get(0))?.meta(mc),
            Intrinsic::SetTableMeta => {
                let table = TablesArea::table_of(operands.get(0))?;
                let meta = operands.get(1);
                let meta = if meta == Value::FALSE {
                    None
                } else {
                    Some(TablesArea::table_of(meta)?)
                };
                table.set_meta(mc, meta)?;
                Value::VOID
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
