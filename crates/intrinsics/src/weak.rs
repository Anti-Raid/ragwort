//! The group `weak`: weak references and ephemeron tables. Neither keeps what it refers to alive.
//!
//! - A weak reference holds one value. `weak/upgrade` returns it, or `#nil` once a collection has freed it.
//! - An ephemeron table maps keys to values, comparing keys by identity. An entry stays while its key is alive. Its value does not
//!   keep the key alive, even if the value refers to the key.
//! - A value that is not an object, such as a fixnum, never dies. So a weak reference to it always upgrades, and an entry with it as
//!   its key stays until it is deleted.
//!
//! The entries of an ephemeron table are in no particular order. `ephemeron-table->vector` lists the entries alive when it is
//! called. The vector holds them, so they stay alive while it is used.

use ragwort_types::gc::table::{Ephemerons, Table};
use ragwort_types::gc::{Mutation, Value};
use ragwort_types::vector::Vectors;
use ragwort_vm_core::HostContext;
use ragwort_vm_core::simplify::{Known, Rewrite, Simplify};
use crate::objects::{self, EphemeronTableFields, WeakRefFields};

use crate::{Fault, equal};

use super::{Operands};

ragwort_vm_core::group! {
    /// The operations of the group `weak`.
    pub enum WeakGroup in "weak" calls WeakGroup::dispatch {
        /// `(weak? x)`: returns `#t` if `x` is a weak reference, and `#f` otherwise.
        IsWeak = value("weak?", 1, FOLD | DISCARD | PREDICATE) rule WeakGroup::is_weak,
        /// `(ephemeron-table? x)`: returns `#t` if `x` is an ephemeron table, and `#f` otherwise.
        IsEphemeronTable = value("ephemeron-table?", 1, FOLD | DISCARD | PREDICATE) rule WeakGroup::is_ephemeron_table,
        /// `(make-weak x)`: allocates a weak reference to `x`. It does not keep `x` alive. A value that is not an object, such as a
        /// fixnum, is held as it is.
        MakeWeak = value("make-weak", 1, DISCARD | TRUTHY | CONSTRUCTS) makes Weak,
        /// `(weak/upgrade w)`: returns the value of weak reference `w`, or `#nil` once a collection has freed it. The result depends on
        /// when collections run, so calls are not folded or reordered.
        WeakUpgrade = value("weak/upgrade", 1, DISCARD),
        /// `(make-ephemeron-table)`: allocates an empty ephemeron table. It compares keys by identity, and an entry stays only while
        /// its key is alive.
        MakeEphemeronTable = value("make-ephemeron-table", 0, DISCARD | TRUTHY | CONSTRUCTS) makes EphemeronTable,
        /// `(ephemeron-table-ref t key default)`: returns the value for `key` in ephemeron table `t`, or `default` if it has none.
        EphemeronTableRef = value("ephemeron-table-ref", 3, REORDER),
        /// `(ephemeron-table-set! t key value)`: sets the value for `key` in ephemeron table `t`, returning `#<void>`.
        EphemeronTableSet = value("ephemeron-table-set!", 3, TRUTHY),
        /// `(ephemeron-table-delete! t key)`: removes the entry for `key` from ephemeron table `t`. Returns whether it had one.
        EphemeronTableDelete = value("ephemeron-table-delete!", 2),
        /// `(ephemeron-table-has? t key)`: returns `#t` if ephemeron table `t` has an entry for `key`, and `#f` otherwise.
        EphemeronTableHas = value("ephemeron-table-has?", 2, REORDER),
        /// `(ephemeron-table-length t)`: returns the number of entries alive in ephemeron table `t`.
        EphemeronTableLength = value("ephemeron-table-length", 1, REORDER | TRUTHY),
        /// `(ephemeron-table->vector t)`: allocates a vector of the keys and values of the entries alive in ephemeron table `t`: each
        /// key followed by its value. The vector holds them, so they stay alive while it does.
        EphemeronTableToVector = value("ephemeron-table->vector", 1, TRUTHY),
    }
}

impl WeakGroup {
    /// Runs this operation with `args`.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, args: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = cx.mc;
        Ok(match self {
            WeakGroup::IsWeak => Value::boolean(args.get(0).downcast::<objects::WeakRef>(mc).is_some()),
            WeakGroup::IsEphemeronTable => Value::boolean(args.get(0).downcast::<objects::EphemeronTable>(mc).is_some()),
            WeakGroup::MakeWeak => WeakGroup::make_weak(mc, args.get(0))?,
            WeakGroup::WeakUpgrade => WeakGroup::upgrade(mc, args.get(0))?,
            WeakGroup::MakeEphemeronTable => {
                let table = Table::<Ephemerons>::new_eq(mc)?;
                Value::object(mc, objects::EphemeronTable::new(mc, Some(table.head()))?)
            }
            WeakGroup::EphemeronTableRef => WeakGroup::table_of(mc, args.get(0))?.get_eq(mc, args.get(1))?.unwrap_or(args.get(2)),
            WeakGroup::EphemeronTableSet => {
                WeakGroup::table_of(mc, args.get(0))?.insert_eq(mc, args.get(1), args.get(2))?;
                Value::VOID
            }
            WeakGroup::EphemeronTableDelete => Value::boolean(WeakGroup::table_of(mc, args.get(0))?.remove_eq(mc, args.get(1))?.is_some()),
            WeakGroup::EphemeronTableHas => Value::boolean(WeakGroup::table_of(mc, args.get(0))?.get_eq(mc, args.get(1))?.is_some()),
            WeakGroup::EphemeronTableLength => {
                // Counting reads every slot.
                let table = WeakGroup::table_of(mc, args.get(0))?;
                cx.fuel.spend(table.capacity(mc) as u64 / equal::PER_FUEL)?;
                Value::fixnum(table.count(mc) as i64).expect("lengths are fixnums")
            }
            WeakGroup::EphemeronTableToVector => {
                let table = WeakGroup::table_of(mc, args.get(0))?;
                cx.fuel.spend(table.capacity(mc) as u64 / equal::PER_FUEL)?;
                let count = table.count(mc);
                let vector = Vectors::new(mc).make(2 * count, Value::VOID)?;
                let items = vector.items(mc);
                for (position, (key, value)) in table.entries(mc).take(count).enumerate() {
                    items.set(mc, 2 * position, key);
                    items.set(mc, 2 * position + 1, value);
                }
                vector.value(mc)
            }
        })
    }

    /// Returns a new weak reference to `value`. An object is held weakly. Any other value never dies, so it is held as it is.
    fn make_weak<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let weak = if value.object_parts().is_some() {
            objects::WeakRef::new(mc, (Some(value), objects::HELD), Value::FALSE)?
        } else {
            objects::WeakRef::new(mc, (None, 0), value)?
        };
        Ok(Value::object(mc, weak))
    }

    /// Returns the value of the weak reference `weak`, or `#nil` if it held an object that has died.
    fn upgrade<'gc>(mc: &Mutation<'gc>, weak: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let weak = weak.downcast::<objects::WeakRef>(mc).ok_or(Fault::WrongType)?;
        Ok(match weak.target(mc) {
            (Some(target), _) => target,
            (None, objects::HELD) => Value::NIL,
            (None, _) => weak.value(mc),
        })
    }

    /// Returns the table of the ephemeron table `value`.
    fn table_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Table<'gc, Ephemerons>, Fault> {
        let table = value.downcast::<objects::EphemeronTable>(mc).ok_or(Fault::WrongType)?;
        table.table(mc).map(Table::of).ok_or(Fault::Malformed)
    }

    /// `weak?` of a new weak reference is `#t`.
    fn is_weak<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        WeakGroup::MakeWeak.made_by(call)
    }

    /// `ephemeron-table?` of a new ephemeron table is `#t`.
    fn is_ephemeron_table<'gc>(call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        WeakGroup::MakeEphemeronTable.made_by(call)
    }

    /// Rewrites a test to `#t` if its argument is a new object that this operation made.
    fn made_by<'gc>(self, call: &mut Simplify<'_, 'gc>) -> Option<Rewrite<'gc>> {
        let Known::Made { callee, .. } = call.arg(0) else { return None };
        if Some(callee) == call.sibling(self.op()) {
            Some(Rewrite::to_constant(Value::TRUE))
        } else {
            None
        }
    }
}
