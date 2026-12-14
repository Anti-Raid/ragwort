//! Table intrinsics.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbol;
use ragwort_types::table::{Shape, Table, Tables};
use ragwort_types::vector::Vectors;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::Fault;

use ragwort_vm_core::kind::Kind;

use super::{Operands, Argument, facts};

impl TablesGroup {
    /// Evaluates a table intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn table<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            TablesGroup::MakeTableOf => {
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
                    TablesGroup::charge(mc, table, key, fuel)?;
                    table.set(mc, key, operands.get(position + 1))?;
                }
                fuel.made(mc, table.value(mc))
            }
            TablesGroup::MakeShapedTable => {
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
            TablesGroup::TableRef | TablesGroup::TableSet | TablesGroup::TableHas => {
                let table = TablesGroup::table_of(operands.get(0))?;
                let key = operands.get(1);
                TablesGroup::charge(mc, table, key, fuel)?;
                let result = match self {
                    TablesGroup::TableRef => table.get(mc, key)?.unwrap_or(operands.get(2)),
                    TablesGroup::TableSet => {
                        table.set(mc, key, operands.get(2))?;
                        Value::VOID
                    }
                    _ => Value::boolean(table.has(mc, key)?),
                };
                // Each of these operations can allocate. A table rebuilds a stale index, and an external table caches the values it reads from its host.
                fuel.made(mc, result)
            }
            TablesGroup::TableFreeze => {
                TablesGroup::table_of(operands.get(0))?.freeze(mc)?;
                operands.get(0)
            }
            _ => return Err(Fault::Malformed),
        })
    }
}

impl TablesGroup {
    fn table_of(value: Value<'_>) -> Result<Table<'_>, Fault> {
        Table::of(value).ok_or(Fault::WrongType)
    }

    /// Returns the number of entries of the table `value`, for `table-length`.
    #[inline(never)]
    pub(super) fn length<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
        Ok(Value::fixnum(TablesGroup::table_of(value)?.len(mc) as i64).expect("lengths are fixnums"))
    }

    /// Returns whether the table `value` is frozen, for `table-frozen?`.
    #[inline(never)]
    pub(super) fn frozen<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
        Ok(Value::boolean(TablesGroup::table_of(value)?.is_frozen(mc)))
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

/// The operations of the group `tables`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "tables", number = 6, calls = TablesGroup::dispatch)]
pub enum TablesGroup {
    /// `(make-table [room])`: allocates an empty table. With `room`, the table can take that many
    /// entries before it has to grow.
    #[op("make-table", ragwort_vm_core::frame::Shape::between(0, 1), TRUTHY)] MakeTable,
    /// `(table-delete! t key)`: removes the entry of `key` from table `t`. Returns `#t` if `t` had
    /// one, and `#f` otherwise.
    #[op("table-delete!", 2)] TableDelete,
    /// `(table-clear! t)`: removes every entry from table `t`, returning `#<void>`.
    #[op("table-clear!", 1, TRUTHY)] TableClear,
    /// `(table->vector t)`: allocates a mutable vector of the keys and values of table `t`: each key
    /// followed by its value, in the order the entries were added.
    #[op("table->vector", 1, TRUTHY)] TableToVector,
    /// `(table-copy t)`: allocates a table with the entries of table `t`, in the same order. The new
    /// table can be changed, whatever `t` is. If `t` has a shape or a meta table, the new table has it too.
    #[op("table-copy", 1, TRUTHY)] TableCopy,
    /// `(table-meta t)`: returns the meta table of table `t`, or `#f` if it has none.
    #[op("table-meta", 1)] TableMeta,
    /// `(table-set-meta! t meta)`: sets the meta table of table `t` to the table `meta`, or clears it with `#f`. A
    /// frozen table keeps its meta table.
    #[op("table-set-meta!", 2, TRUTHY)] SetTableMeta,
    /// `(table? x)`: returns `#t` if `x` is a table, and `#f` otherwise.
    #[op("table?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Table))] IsTable,
    /// `(table key value ...)`: allocates a table with an entry for each `key` and `value`, in that
    /// order. A key given twice keeps its first position and takes its last value.
    #[op("table", ragwort_vm_core::frame::Shape::EVEN, TRUTHY)] MakeTableOf,
    /// `(make-shaped-table shape value ...)`: allocates a table with the keys of `shape` and corresponding `value ...` in key order. Compiler-emitted for `table` calls with constant keys; see `ragwort_types::table::Shape`.
    #[op("make-shaped-table", -2, TRUTHY | COMPILER_ONLY)] MakeShapedTable,
    /// `(table-ref t key default)`: returns the value of `key` in table `t`, or `default` if `t` has
    /// no such key.
    #[op("table-ref", 3, REORDER)] TableRef,
    /// `(table-set! t key value)`: sets `key` to `value` in table `t` (appending new keys at the end), returning `#<void>`.
    #[op("table-set!", 3, TRUTHY)] TableSet,
    /// `(table-has? t key)`: returns `#t` if table `t` has an entry for `key`, and `#f` otherwise.
    #[op("table-has?", 2, REORDER)] TableHas,
    /// `(table-length t)`: returns the number of entries in table `t`.
    #[op("table-length", 1, REORDER | TRUTHY)] TableLength,
    /// `(table-freeze! t)`: permanently freezes table `t` against further mutation and returns it.
    #[op("table-freeze!", 1, TRUTHY)] TableFreeze,
    /// `(table-frozen? t)`: returns `#t` if table `t` is frozen, and `#f` otherwise.
    #[op("table-frozen?", 1, REORDER)] IsTableFrozen,
}

impl TablesGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match self {
            TablesGroup::IsTable => Ok(Value::boolean(Table::of(operands.get(0)).is_some())),
            // The two reads that take a table and nothing else are short, and do not go through the handler of the other table operations.
            TablesGroup::TableLength => TablesGroup::length(cx.mc, operands.get(0)),
            TablesGroup::IsTableFrozen => TablesGroup::frozen(cx.mc, operands.get(0)),
            TablesGroup::MakeTableOf | TablesGroup::MakeShapedTable | TablesGroup::TableRef | TablesGroup::TableSet | TablesGroup::TableHas | TablesGroup::TableFreeze => self.table(cx.mc, operands, &mut *cx.fuel),
            _ => self.run_table(cx.mc, operands, &mut *cx.fuel),
        }
    }

    /// Evaluates a table intrinsic on `operands`.
    #[inline(always)]
    fn run_table<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            TablesGroup::MakeTable => {
                let room = match operands.count() {
                    0 => 0,
                    1 => operands.get(0).as_index()?,
                    _ => return Err(Fault::Arity),
                };
                fuel.made(mc, Tables::new(mc).with_room(room)?.value(mc))
            }
            TablesGroup::TableDelete => {
                let table = TablesGroup::table_of(operands.get(0))?;
                let key = operands.get(1);
                TablesGroup::charge(mc, table, key, fuel)?;
                // Deleting can allocate. A table rebuilds a stale index, and an external table caches the values it reads from its host.
                fuel.made(mc, Value::boolean(table.delete(mc, key)?))
            }
            TablesGroup::TableClear => {
                TablesGroup::table_of(operands.get(0))?.clear(mc)?;
                Value::VOID
            }
            TablesGroup::TableToVector => {
                let table = TablesGroup::table_of(operands.get(0))?;
                Fault::check_room(mc, ragwort_types::vector::Vectors::room(table.len(mc).saturating_mul(2)))?;
                fuel.spend_work(mc, table.len(mc) as u64)?;
                let entries = table.entries(mc)?;
                // The host of an external table can list fewer entries than the table's length, so the listed entries are counted.
                let count = if table.is_external() {
                    entries.count()
                } else {
                    table.len(mc)
                };
                let vector = Vectors::new(mc).make(2 * count, Value::VOID)?;
                let items = vector.items(mc);
                for (position, (key, value)) in entries.take(count).enumerate() {
                    items.set(mc, 2 * position, key);
                    items.set(mc, 2 * position + 1, value);
                }
                fuel.made(mc, vector.value(mc))
            }
            TablesGroup::TableCopy => {
                let table = TablesGroup::table_of(operands.get(0))?;
                // A hash table keeps about twice as many slots as entries, each with a key and a value.
                Fault::check_room(mc, ragwort_types::vector::Vectors::room(table.len(mc).saturating_mul(4)))?;
                fuel.spend_work(mc, table.len(mc) as u64)?;
                // A table with a shape is copied without a look at its keys. Any other copy hashes every key, and hashing a string key reads all its characters.
                if table.is_external() || table.shape(mc).is_none() {
                    let strings = Strings::new(mc);
                    for (key, _) in table.entries(mc)? {
                        if let Some(text) = strings.string(key) {
                            fuel.spend_work(mc, string::len(&strings, text) as u64)?;
                        }
                    }
                }
                fuel.made(mc, table.copy(mc)?.value(mc))
            }
            TablesGroup::TableMeta => TablesGroup::table_of(operands.get(0))?.meta(mc),
            TablesGroup::SetTableMeta => {
                let table = TablesGroup::table_of(operands.get(0))?;
                let meta = operands.get(1);
                let meta = if meta == Value::FALSE {
                    None
                } else {
                    Some(TablesGroup::table_of(meta)?)
                };
                table.set_meta(mc, meta)?;
                Value::VOID
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
