//! Host calls on the machine: the libraries that it runs them from, and [`VmCx`], the context that a call gets. See
//! [`ragwort_common_core::host`].

use std::any::Any;
use std::cell::RefCell;
use std::ops::Range;

use ragwort_common_types::Error;
use ragwort_common_types::external::{ExternalKind, ExternalRef, ExternalRefs};
use ragwort_common_types::gc::{Handle, Mutation, Value};
use ragwort_common_types::num::{Ints, Nums};
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::{self, COPY_EXTERNAL, Str, Strings, from_str, to_string};
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_types::table::{ExternalTable, KeyCopy, Shape, ShapeError, Table, Tables};
use ragwort_common_types::vector::{EveryVector, ExternalVector, Vectors};
// What host calls name, so that code which depends on this crate alone can write them with `#[host_call(crate = ragwort_bytecode_vm::host)]`.
pub use ragwort_common_core::host::*;
use ragwort_common_core::runner::Outcome;

use ragwort_common_core::CancelToken;
use crate::machine::Machine;
use crate::{Fuel, HostArgs};

/// The deepest that host calls can nest calls into the program. Each nested call runs on the host's stack.
pub const MAX_NESTED: u8 = 8;

/// The fuel for the `dynamic-wind` exits of a nested call that stopped with a fault.
const NESTED_CLEANUP_FUEL: u64 = 10_000;

/// The items that a list or vector read pays one unit of work for, as bytes of text are paid for.
const ITEM_BYTES: usize = 8;

/// The function that runs an entry of a library on the machine.
type RunEntry = for<'a, 's, 'gc> fn(u16, &'a mut VmCx<'s, 'gc>) -> Result<Reply<Value<'gc>>, Fault>;

/// A [`HostLibrary`] as the machine runs it. The machine numbers host calls across its libraries in order, as
/// `ragwort_common_front::Callable` does.
#[derive(Clone, Copy)]
pub struct HostLib {
    pub defs: &'static [HostDef],
    run: RunEntry,
}

impl HostLib {
    /// Returns the library of `L`.
    pub const fn of<L: HostLibrary>() -> HostLib {
        HostLib { defs: L::DEFS, run: run_entry::<L> }
    }

    /// Returns the library and the entry in it of host call `index`, numbered across `hosts` in order.
    #[inline]
    pub(crate) fn locate(hosts: &[HostLib], index: u16) -> Option<(&HostLib, u16)> {
        let mut rest = index;
        for library in hosts {
            if usize::from(rest) < library.defs.len() {
                return Some((library, rest));
            }
            rest -= library.defs.len() as u16;
        }
        None
    }

    /// Runs entry `entry` on the arguments in `cx`.
    #[inline]
    pub(crate) fn run<'gc>(&self, entry: u16, cx: &mut VmCx<'_, 'gc>) -> Result<Reply<Value<'gc>>, Fault> {
        (self.run)(entry, cx)
    }
}

impl std::fmt::Debug for HostLib {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_struct("HostLib").field("defs", &self.defs).finish_non_exhaustive()
    }
}

/// Runs entry `entry` of `L`. Its lifetimes are late-bound, so it is a [`RunEntry`].
fn run_entry<'s, 'gc, L: HostLibrary>(entry: u16, cx: &mut VmCx<'s, 'gc>) -> Result<Reply<Value<'gc>>, Fault> {
    L::run(entry, cx)
}

/// What a host call needs of its machine to call into the program.
#[derive(Clone, Copy)]
pub(crate) struct Hosting<'s> {
    pub(crate) hosts: &'static [HostLib],
    /// How deep the machine is nested in host calls. See [`MAX_NESTED`].
    pub(crate) depth: u8,
    pub(crate) cancel: Option<&'s CancelToken>,
    pub(crate) segment: usize,
    /// The machine of the last nested call that finished, kept for the next one. A new machine is a stack segment that nothing
    /// collects until the step ends.
    pub(crate) spare: &'s RefCell<Option<Box<Machine>>>,
}

/// The arguments of a host call.
#[derive(Clone, Copy)]
pub(crate) enum Args<'s, 'gc> {
    Registers(HostArgs<'s, 'gc>),
    /// The arguments of an `apply`, with the list spread.
    Listed(&'s [Value<'gc>]),
}

/// The context of a host call on the machine.
pub struct VmCx<'s, 'gc> {
    mc: &'s Mutation<'gc>,
    fuel: &'s mut Fuel,
    args: Args<'s, 'gc>,
    hosting: Hosting<'s>,
}

impl<'s, 'gc> VmCx<'s, 'gc> {
    pub(crate) fn new(mc: &'s Mutation<'gc>, fuel: &'s mut Fuel, args: Args<'s, 'gc>, hosting: Hosting<'s>) -> Self {
        VmCx { mc, fuel, args, hosting }
    }

    /// Takes fuel for reading or making `items` list or vector items.
    fn charge_items(&mut self, items: usize) -> Result<(), Fault> {
        self.fuel.spend_bytes(self.mc, items.saturating_mul(ITEM_BYTES))
    }

    /// Takes fuel for copying `bytes` bytes of text.
    fn charge_bytes(&mut self, bytes: usize) -> Result<(), Fault> {
        self.fuel.spend_bytes(self.mc, bytes)
    }

    /// Runs the `dynamic-wind` exits of the nested `machine`, which stopped with a fault. Returns whether they all ran, so the
    /// machine finished and can run again.
    fn clean_up(&self, machine: &mut Machine) -> bool {
        let mut outcome = machine.unwind(self.mc, NESTED_CLEANUP_FUEL);
        while outcome == Ok(Outcome::Paused) {
            outcome = machine.run(self.mc);
        }
        matches!(outcome, Ok(Outcome::Raised(_)))
    }
}

/// Declares the typed values of [`VmCx`]: a newtype over the object of the types crate for each.
macro_rules! typed_values {
    ($($(#[$doc:meta])* $name:ident($object:ident) = $kind:ident;)*) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct $name<'gc>($object<'gc>);

        impl Typed for $name<'_> {
            type Kind = $kind;
        }
    )*};
}

typed_values! {
    /// A table on the VM: [`HostCx::Table`] of [`VmCx`].
    VmTable(Table) = AsTable;
    /// A shape on the VM: [`HostCx::Shape`] of [`VmCx`].
    VmShape(Shape) = AsShape;
    /// A symbol on the VM: [`HostCx::Symbol`] of [`VmCx`].
    VmSymbol(Symbol) = AsSymbol;
    /// A vector on the VM, in the arena or the host's: [`HostCx::Vector`] of [`VmCx`].
    VmVector(EveryVector) = AsVector;
    /// A string on the VM: [`HostCx::Str`] of [`VmCx`].
    VmStr(Str) = AsStr;
}

/// Returns the fault for a shape that [`Tables::shape`] refused.
fn shape_fault(error: ShapeError) -> Fault {
    match error {
        ShapeError::Duplicate(_) | ShapeError::Identity(_) => Fault::WrongType,
        ShapeError::TooMany(_) => Fault::OutOfRange,
        ShapeError::Arena(error) => error.into(),
    }
}

/// Makes the values that a [`HostTable`] or [`HostVector`] returns in the arena. It keeps the first failure.
struct VmOut<'m, 'gc> {
    mc: &'m Mutation<'gc>,
    made: Result<Value<'gc>, Error>,
}

impl<'m, 'gc> VmOut<'m, 'gc> {
    fn new(mc: &'m Mutation<'gc>) -> Self {
        Self { mc, made: Ok(Value::VOID) }
    }

    /// Keeps `made`, unless an earlier value failed.
    fn put(&mut self, made: Result<Value<'gc>, Error>) {
        if self.made.is_ok() {
            self.made = made;
        }
    }
}

impl HostOut for VmOut<'_, '_> {
    fn void(&mut self) {
        self.put(Ok(Value::VOID));
    }

    fn none(&mut self) {
        self.put(Ok(Value::NONE));
    }

    fn boolean(&mut self, boolean: bool) {
        self.put(Ok(Value::boolean(boolean)));
    }

    fn char(&mut self, character: char) {
        self.put(Ok(Value::char(character)));
    }

    fn integer(&mut self, integer: i64) {
        let nums = Nums::new(self.mc);
        let made = Ints(&nums).from_i64(integer).map(|made| made.value());
        self.put(made);
    }

    fn real(&mut self, real: f64) {
        let made = Value::flonum(self.mc, real).map_err(Error::from);
        self.put(made);
    }

    fn string(&mut self, text: &str) {
        let made = from_str(&Strings::new(self.mc), text).map(|made| made.value());
        self.put(made);
    }

    fn symbol(&mut self, name: &str) {
        let made = Symbols::of_arena(self.mc).map_err(Error::from).and_then(|symbols| Ok(symbols.intern_str(&Strings::new(self.mc), name)?.value(self.mc)));
        self.put(made);
    }

    fn table(&mut self, table: Box<dyn HostTable>, bytes: usize) {
        let made = hosted_table(self.mc, table, None, bytes).map(|made| made.value(self.mc));
        self.put(made);
    }

    fn vector(&mut self, vector: Box<dyn HostVector>, bytes: usize) {
        let made = hosted_vector(self.mc, vector, bytes).map(|made| made.value(self.mc));
        self.put(made);
    }
}

/// A [`HostTable`] as an [`ExternalTable`] of the arena. `WRITABLE` is [`HostTable::writable`], read when the table was made.
struct HostedTable<const WRITABLE: bool>(Box<dyn HostTable>);

impl<const WRITABLE: bool> ExternalTable for HostedTable<WRITABLE> {
    const WRITABLE: bool = WRITABLE;

    fn len(&self) -> usize {
        self.0.len()
    }

    fn has(&self, key: Key<'_>) -> bool {
        self.0.has(key)
    }

    fn get<'gc>(&self, mc: &Mutation<'gc>, key: Key<'_>) -> Result<Option<Value<'gc>>, Error> {
        let mut out = VmOut::new(mc);
        if !self.0.get(key, &mut out) {
            return Ok(None);
        }
        out.made.map(Some)
    }

    fn keys(&self) -> impl Iterator<Item = Key<'_>> {
        self.0.keys().into_iter()
    }

    fn get_at<'gc>(&self, mc: &Mutation<'gc>, position: usize) -> Option<Result<Option<Value<'gc>>, Error>> {
        let mut out = VmOut::new(mc);
        let found = self.0.get_at(position, &mut out)?;
        if !found {
            return Some(Ok(None));
        }
        Some(out.made.map(Some))
    }

    fn set<'gc>(&mut self, mc: &Mutation<'gc>, key: Key<'_>, value: Value<'gc>) -> Result<(), Refused> {
        let copy = KeyCopy::of(mc, value).ok_or(Refused)?;
        self.0.set(key, copy.key())
    }

    fn delete(&mut self, key: Key<'_>) -> bool {
        self.0.delete(key)
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn cache_limit(&self) -> Option<usize> {
        self.0.cache_limit()
    }
}

/// A [`HostVector`] as an [`ExternalVector`] of the arena. `WRITABLE` is [`HostVector::writable`], read when the vector was made.
struct HostedVector<const WRITABLE: bool>(Box<dyn HostVector>);

impl<const WRITABLE: bool> ExternalVector for HostedVector<WRITABLE> {
    const WRITABLE: bool = WRITABLE;

    fn len(&self) -> usize {
        self.0.len()
    }

    fn get<'gc>(&self, mc: &Mutation<'gc>, index: usize) -> Result<Value<'gc>, Error> {
        let mut out = VmOut::new(mc);
        self.0.get(index, &mut out);
        out.made
    }

    fn set<'gc>(&mut self, mc: &Mutation<'gc>, index: usize, value: Value<'gc>) -> Result<(), Refused> {
        let copy = KeyCopy::of(mc, value).ok_or(Refused)?;
        self.0.set(index, copy.key())
    }

    fn cache_limit(&self) -> Option<usize> {
        self.0.cache_limit()
    }
}

/// Makes an external table of the arena whose entries `table` keeps.
fn hosted_table<'gc>(mc: &Mutation<'gc>, table: Box<dyn HostTable>, shape: Option<Shape<'gc>>, bytes: usize) -> Result<Table<'gc>, Error> {
    let tables = Tables::new(mc);
    let writable = table.writable();
    match (shape, writable) {
        (Some(shape), true) => tables.external_shaped(shape, HostedTable::<true>(table), bytes),
        (Some(shape), false) => tables.external_shaped(shape, HostedTable::<false>(table), bytes),
        (None, true) => tables.external(HostedTable::<true>(table), bytes),
        (None, false) => tables.external(HostedTable::<false>(table), bytes),
    }
}

/// Makes an external vector of the arena whose items `vector` keeps.
fn hosted_vector<'gc>(mc: &Mutation<'gc>, vector: Box<dyn HostVector>, bytes: usize) -> Result<EveryVector<'gc>, Error> {
    let vectors = Vectors::new(mc);
    let made = if vector.writable() {
        vectors.external(HostedVector::<true>(vector), bytes)?
    } else {
        vectors.external(HostedVector::<false>(vector), bytes)?
    };
    Ok(EveryVector::External(made))
}

impl<'gc> HostCx<'gc> for VmCx<'_, 'gc> {
    type Value = Value<'gc>;
    type Handle = Handle;
    type Table = VmTable<'gc>;
    type Shape = VmShape<'gc>;
    type Symbol = VmSymbol<'gc>;
    type Vector = VmVector<'gc>;
    type Str = VmStr<'gc>;

    #[inline]
    fn len(&self) -> usize {
        match self.args {
            Args::Registers(registers) => registers.len(),
            Args::Listed(listed) => listed.len(),
        }
    }

    #[inline]
    fn arg(&self, position: usize) -> Option<Value<'gc>> {
        match self.args {
            Args::Registers(registers) => registers.get(position),
            Args::Listed(listed) => listed.get(position).copied(),
        }
    }

    #[inline]
    fn charge(&mut self, units: u64) -> Result<(), Fault> {
        self.fuel.spend(units)
    }

    fn void(&self) -> Value<'gc> {
        Value::VOID
    }

    fn boolean(&self, boolean: bool) -> Value<'gc> {
        if boolean {
            Value::TRUE
        } else {
            Value::FALSE
        }
    }

    fn as_boolean(&self, value: Value<'gc>) -> Option<bool> {
        if value == Value::TRUE {
            Some(true)
        } else if value == Value::FALSE {
            Some(false)
        } else {
            None
        }
    }

    fn is_true(&self, value: Value<'gc>) -> bool {
        !value.is_false()
    }

    fn char(&self, character: char) -> Value<'gc> {
        Value::char(character)
    }

    fn as_char(&self, value: Value<'gc>) -> Option<char> {
        value.as_char()
    }

    fn integer(&mut self, integer: i64) -> Result<Value<'gc>, Fault> {
        let nums = Nums::new(self.mc);
        Ok(Ints(&nums).from_i64(integer)?.value())
    }

    fn as_integer(&mut self, value: Value<'gc>) -> Option<i64> {
        if let Some(fixnum) = value.as_fixnum() {
            return Some(fixnum);
        }
        let nums = Nums::new(self.mc);
        let integer = nums.integer(value)?;
        Ints(&nums).to_i64(integer)
    }

    fn real(&mut self, real: f64) -> Result<Value<'gc>, Fault> {
        Ok(Value::flonum(self.mc, real)?)
    }

    fn as_real(&mut self, value: Value<'gc>) -> Option<f64> {
        if let Some(flonum) = value.as_flonum(self.mc) {
            return Some(flonum);
        }
        self.as_integer(value).map(|integer| integer as f64)
    }

    fn string(&mut self, text: &str) -> Result<VmStr<'gc>, Fault> {
        self.charge_bytes(text.len())?;
        Ok(VmStr(from_str(&Strings::new(self.mc), text)?))
    }

    fn as_string(&mut self, value: Value<'gc>) -> Result<Option<String>, Fault> {
        let strings = Strings::new(self.mc);
        let Some(string) = strings.string(value) else { return Ok(None) };
        let text = to_string(&strings, string);
        self.fuel.spend_bytes(self.mc, text.len())?;
        Ok(Some(text))
    }

    fn as_str(&mut self, value: Value<'gc>) -> Option<VmStr<'gc>> {
        Strings::new(self.mc).string(value).map(VmStr)
    }

    fn str_value(&self, string: VmStr<'gc>) -> Value<'gc> {
        string.0.value()
    }

    fn str_len(&mut self, string: VmStr<'gc>) -> Result<usize, Fault> {
        Ok(string::len(&Strings::new(self.mc), string.0))
    }

    fn str_byte_len(&mut self, string: VmStr<'gc>) -> Result<usize, Fault> {
        Ok(string::byte_len(&Strings::new(self.mc), string.0))
    }

    fn str_text(&mut self, string: VmStr<'gc>) -> Result<String, Fault> {
        let strings = Strings::new(self.mc);
        self.charge_bytes(string::byte_len(&strings, string.0))?;
        Ok(to_string(&strings, string.0))
    }

    fn external_string<T: HostText>(&mut self, text: T) -> Result<VmStr<'gc>, Fault> {
        let bytes = text.text().len();
        // Short text is copied, which costs as a string does.
        if bytes < COPY_EXTERNAL {
            self.charge_bytes(bytes)?;
        }
        Ok(VmStr(Strings::new(self.mc).external(HostedText(text))?))
    }

    fn host_text<T: HostText + Clone>(&mut self, string: VmStr<'gc>) -> Option<(T, Range<usize>)> {
        let (external, start, len) = Strings::new(self.mc).external_of(string.0)?;
        let text = external.as_any()?.downcast_ref::<T>()?;
        Some((text.clone(), start..start + len))
    }

    fn symbol(&mut self, name: &str) -> Result<VmSymbol<'gc>, Fault> {
        self.charge_bytes(name.len())?;
        Ok(VmSymbol(Symbols::of_arena(self.mc)?.intern_str(&Strings::new(self.mc), name)?))
    }

    fn as_symbol(&mut self, value: Value<'gc>) -> Option<VmSymbol<'gc>> {
        Symbol::of(value).map(VmSymbol)
    }

    fn symbol_value(&self, symbol: VmSymbol<'gc>) -> Value<'gc> {
        symbol.0.value(self.mc)
    }

    fn symbol_text(&mut self, symbol: VmSymbol<'gc>) -> Result<String, Fault> {
        let strings = Strings::new(self.mc);
        let name = symbol.0.name(self.mc);
        self.charge_bytes(string::byte_len(&strings, name))?;
        Ok(to_string(&strings, name))
    }

    fn list(&mut self, items: &[Value<'gc>]) -> Result<Value<'gc>, Fault> {
        self.charge_items(items.len())?;
        Ok(Pairs::new(self.mc).list(items)?)
    }

    fn list_items(&mut self, value: Value<'gc>) -> Result<Option<Vec<Value<'gc>>>, Fault> {
        let mut items = Vec::new();
        let mut rest = value;
        while let Some(pair) = Pair::of(rest) {
            // A cycle never ends the list, so each item pays as it is read.
            self.charge_items(1)?;
            items.push(pair.head(self.mc));
            rest = pair.tail(self.mc);
        }
        if rest == Value::NULL {
            Ok(Some(items))
        } else {
            Ok(None)
        }
    }

    fn vector(&mut self, items: &[Value<'gc>]) -> Result<VmVector<'gc>, Fault> {
        self.charge_items(items.len())?;
        let made = Vectors::new(self.mc).from_slice(items)?.value(self.mc);
        EveryVector::of(made).map(VmVector).ok_or(Fault::Malformed)
    }

    fn as_vector(&mut self, value: Value<'gc>) -> Option<VmVector<'gc>> {
        EveryVector::of(value).map(VmVector)
    }

    fn vector_value(&self, vector: VmVector<'gc>) -> Value<'gc> {
        vector.0.value(self.mc)
    }

    fn vector_len(&mut self, vector: VmVector<'gc>) -> Result<usize, Fault> {
        Ok(vector.0.len(self.mc))
    }

    fn vector_ref(&mut self, vector: VmVector<'gc>, index: usize) -> Result<Value<'gc>, Fault> {
        vector.0.get(self.mc, index)?.ok_or(Fault::OutOfRange)
    }

    fn vector_items(&mut self, vector: VmVector<'gc>) -> Result<Vec<Value<'gc>>, Fault> {
        let len = vector.0.len(self.mc);
        self.charge_items(len)?;
        let mut items = Vec::with_capacity(len);
        for index in 0..len {
            items.push(vector.0.get(self.mc, index)?.ok_or(Fault::OutOfRange)?);
        }
        Ok(items)
    }

    fn table(&mut self, entries: &[(Value<'gc>, Value<'gc>)]) -> Result<VmTable<'gc>, Fault> {
        self.charge_items(entries.len())?;
        let table = Tables::new(self.mc).with_room(entries.len())?;
        for &(key, value) in entries {
            table.set(self.mc, key, value)?;
        }
        Ok(VmTable(table))
    }

    fn as_table(&mut self, value: Value<'gc>) -> Option<VmTable<'gc>> {
        Table::of(value).map(VmTable)
    }

    fn table_value(&self, table: VmTable<'gc>) -> Value<'gc> {
        table.0.value(self.mc)
    }

    fn table_len(&mut self, table: VmTable<'gc>) -> Result<usize, Fault> {
        Ok(table.0.len(self.mc))
    }

    fn table_get(&mut self, table: VmTable<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Fault> {
        Ok(table.0.get(self.mc, key)?)
    }

    fn table_set(&mut self, table: VmTable<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<(), Fault> {
        Ok(table.0.set(self.mc, key, value)?)
    }

    fn table_keys(&mut self, table: VmTable<'gc>) -> Result<Vec<Value<'gc>>, Fault> {
        self.charge_items(table.0.len(self.mc))?;
        let mut keys = Vec::with_capacity(table.0.len(self.mc));
        for (key, _value) in table.0.entries(self.mc)? {
            keys.push(key);
        }
        Ok(keys)
    }

    fn shape(&mut self, keys: &[Value<'gc>]) -> Result<VmShape<'gc>, Fault> {
        self.charge_items(keys.len())?;
        Tables::new(self.mc).shape(keys).map(VmShape).map_err(shape_fault)
    }

    fn as_shape(&mut self, value: Value<'gc>) -> Option<VmShape<'gc>> {
        Shape::of(value).map(VmShape)
    }

    fn shape_value(&self, shape: VmShape<'gc>) -> Value<'gc> {
        shape.0.value(self.mc)
    }

    fn shaped_table(&mut self, shape: VmShape<'gc>, values: &[Value<'gc>]) -> Result<VmTable<'gc>, Fault> {
        self.charge_items(values.len())?;
        Ok(VmTable(Tables::new(self.mc).shaped(shape.0, values.iter().copied().map(Some))?))
    }

    fn external_table<T: HostTable>(&mut self, table: T, shape: Option<VmShape<'gc>>, bytes: usize) -> Result<VmTable<'gc>, Fault> {
        let shape = shape.map(|shape| shape.0);
        Ok(VmTable(hosted_table(self.mc, Box::new(table), shape, bytes)?))
    }

    fn external_vector<T: HostVector>(&mut self, vector: T, bytes: usize) -> Result<VmVector<'gc>, Fault> {
        Ok(VmVector(hosted_vector(self.mc, Box::new(vector), bytes)?))
    }

    fn external<T: Any>(&mut self, kind: &'static ExternalKind<T>, data: T, bytes: usize) -> Result<Value<'gc>, Fault> {
        Ok(ExternalRefs::new(self.mc).make(kind, data, bytes, Value::NULL)?.value(self.mc))
    }

    fn as_external<T: Any>(&mut self, value: Value<'gc>) -> Option<&T> {
        ExternalRef::of(value)?.data::<T>(self.mc)
    }

    fn root(&mut self, value: Value<'gc>) -> Result<Handle, Fault> {
        Ok(Handle::new(self.mc, value)?)
    }

    fn root_value(&mut self, handle: &Handle) -> Result<Value<'gc>, Fault> {
        // A handle of another arena is no value of this one.
        handle.get(self.mc).map_err(|_| Fault::WrongType)
    }

    /// Runs `procedure` in a machine nested in this one, on the same arena. A deeper call than [`MAX_NESTED`] fails with
    /// [`Fault::OutOfRange`].
    ///
    /// A nested machine that stops with a fault runs its `dynamic-wind` exits before the fault returns. A machine whose run did
    /// not end would leave the coroutines that it runs `running` for good.
    fn call(&mut self, procedure: Value<'gc>, args: &[Value<'gc>]) -> Result<Called<Value<'gc>>, Fault> {
        let hosting = self.hosting;
        if hosting.depth >= MAX_NESTED {
            return Err(Fault::OutOfRange);
        }
        let mc = self.mc;
        let spare = hosting.spare.borrow_mut().take();
        let mut machine = match spare {
            Some(mut machine) => {
                machine.restart(mc, procedure, args)?;
                machine
            }
            None => {
                let mut machine = Box::new(Machine::start(mc, hosting.segment, procedure, args)?);
                machine.set_hosts(hosting.hosts);
                machine.set_depth(hosting.depth + 1);
                machine
            }
        };
        machine.set_cancel(hosting.cancel.cloned());
        let granted = self.fuel.left();
        machine.set_fuel(granted);
        let mut outcome = machine.run(mc);
        while outcome == Ok(Outcome::Paused) {
            outcome = machine.run(mc);
        }
        let used = granted.saturating_sub(machine.fuel());
        let called = match outcome {
            Ok(Outcome::Done(value)) => Ok(Called::Done(value)),
            Ok(Outcome::Raised(raised)) => Ok(Called::Raised(raised)),
            // The first task of a machine never yields.
            Ok(Outcome::Yielded(_) | Outcome::Paused) => Err(Fault::NoCoroutine),
            Err(fault) => Err(fault),
        };
        let finished = match called {
            Ok(_) => true,
            Err(_) => self.clean_up(&mut machine),
        };
        if finished {
            *hosting.spare.borrow_mut() = Some(machine);
        }
        self.fuel.spend(used)?;
        called
    }
}
