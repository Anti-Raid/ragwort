//! [`WasmCx`], the context of a host call on the wasm runtime. Immediates are decoded from their bits, as compiled code decodes
//! them. Everything else is an export call.

use std::any::Any;

use ragwort_common_types::external::ExternalKind;
use ragwort_common_types::gc::Value;
use ragwort_common_core::host::{AsShape, AsStr, AsSymbol, AsTable, AsValue, AsVector, Called, HostCx, HostTable, HostVector, Typed};
use ragwort_common_core::kind::Kind;
use ragwort_common_core::Fault;
use ragwort_common_core::equal::PER_FUEL;

use crate::engine::{Access, Export};
use crate::hosted::{self, Made, Owned, WasmOut};
use crate::state::{HOST_EXTERNAL_KIND, HOST_TABLE_KIND, HOST_VECTOR_KIND, HostState, WasmHandle};

/// What an export that returns a value returns when it fails. `gc_last_error` gives the status.
pub(crate) const ERROR_SENTINEL: u64 = 1;

/// The status of a table read that found no entry.
const ERR_NOT_FOUND: i64 = 7;
/// The status of a shape that the runtime refused for a duplicate key or one that compares by identity.
const ERR_INVALID_ARG: i64 = 6;

/// The work that a list or vector read pays for each item, as for 8 bytes of text. The VM charges the same.
const ITEM_WORK: u64 = 8;

/// The object kinds that the checks here read: none. They ask only for kinds that no object of the runtime has.
const NO_OBJECTS: &[Kind] = &[];

/// A value of the runtime: its bits. It stays valid until the step that it was read in ends.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct WasmValue(pub u64);

impl WasmValue {
    /// Returns the value with these bits, for the readers of the value encoding, which this build shares with the runtime.
    fn decoded(self) -> Value<'static> {
        Value::from_bits(self.0)
    }
}

impl Typed for WasmValue {
    type Kind = AsValue;
}

/// Declares the typed values of [`WasmCx`]: checked bits, with the handle of the host's object for a table or vector that the
/// host keeps.
macro_rules! typed_values {
    ($($(#[$doc:meta])* $name:ident { $($field:ident: $ty:ty),* } = $kind:ident;)*) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct $name {
            bits: u64,
            $($field: $ty),*
        }

        impl Typed for $name {
            type Kind = $kind;
        }
    )*};
}

typed_values! {
    /// A table on wasm: [`HostCx::Table`] of [`WasmCx`]. `host` is the handle of a table that the host keeps.
    WasmTable { host: Option<u64> } = AsTable;
    /// A shape on wasm: [`HostCx::Shape`] of [`WasmCx`].
    WasmShape {} = AsShape;
    /// A symbol on wasm: [`HostCx::Symbol`] of [`WasmCx`].
    WasmSymbol {} = AsSymbol;
    /// A vector on wasm: [`HostCx::Vector`] of [`WasmCx`]. `host` is the handle of a vector that the host keeps.
    WasmVector { host: Option<u64> } = AsVector;
    /// A string on wasm: [`HostCx::Str`] of [`WasmCx`]. Its text stays in the runtime until it is read.
    WasmStr {} = AsStr;
}

impl From<Value<'_>> for WasmValue {
    fn from(value: Value<'_>) -> Self {
        Self(value.to_bits())
    }
}

/// Returns the fault for status code `status` of the runtime. See `ABI.md`, section 2.
pub(crate) fn fault_of(status: i64) -> Fault {
    match status {
        2 => Fault::OutOfMemory,
        3 => Fault::WrongType,
        4 => Fault::OutOfRange,
        5 => Fault::Immutable,
        8 => Fault::OutOfFuel,
        _ => Fault::Malformed,
    }
}

/// Calls of the runtime's exports, with their failures as faults.
pub(crate) struct Calls<'a> {
    pub(crate) access: &'a mut dyn Access,
}

impl Calls<'_> {
    /// Calls `export` and returns its result. A trap is [`Fault::Malformed`]: the runtime broke its contract.
    pub(crate) fn raw(&mut self, export: Export, args: &[u64]) -> Result<u64, Fault> {
        let mut results = [0];
        self.access.call(export, args, &mut results).map_err(|_| Fault::Malformed)?;
        Ok(results[0])
    }

    /// Calls `export`, which returns a value, [`ERROR_SENTINEL`] with the status `missing` for no value, or [`ERROR_SENTINEL`]
    /// for a failure.
    fn optional(&mut self, export: Export, args: &[u64], missing: i64) -> Result<Option<u64>, Fault> {
        let bits = self.raw(export, args)?;
        if bits != ERROR_SENTINEL {
            return Ok(Some(bits));
        }
        let status = self.last_error()?;
        if status == missing {
            return Ok(None);
        }
        Err(fault_of(status))
    }

    /// Returns the status of the last export call.
    fn last_error(&mut self) -> Result<i64, Fault> {
        Ok(self.raw(Export::LastError, &[])? as i64)
    }

    /// Calls `export`, which returns a value or [`ERROR_SENTINEL`].
    pub(crate) fn value(&mut self, export: Export, args: &[u64]) -> Result<u64, Fault> {
        let bits = self.raw(export, args)?;
        if bits == ERROR_SENTINEL {
            return Err(fault_of(self.last_error()?));
        }
        Ok(bits)
    }

    /// Calls `export`, which returns a plain number or [`ERROR_SENTINEL`]. The number 1 is also a success if the status is `OK`.
    pub(crate) fn number(&mut self, export: Export, args: &[u64]) -> Result<u64, Fault> {
        let number = self.raw(export, args)?;
        if number == ERROR_SENTINEL {
            let status = self.last_error()?;
            if status != 0 {
                return Err(fault_of(status));
            }
        }
        Ok(number)
    }

    /// Calls `export`, which returns a status or count, negative on failure.
    pub(crate) fn status(&mut self, export: Export, args: &[u64]) -> Result<u32, Fault> {
        let status = self.raw(export, args)? as i64;
        if status < 0 {
            return Err(fault_of(-status));
        }
        Ok(status as u32)
    }

    /// Returns the address of the runtime's work counter.
    pub(crate) fn work_address(&mut self, state: &mut HostState) -> Result<u32, Fault> {
        if let Some(address) = state.work_address {
            return Ok(address);
        }
        let address = self.raw(Export::WorkAddr, &[])? as u32;
        state.work_address = Some(address);
        Ok(address)
    }

    /// Returns the work left of the runtime's allowance.
    pub(crate) fn work_left(&mut self, state: &mut HostState) -> Result<u64, Fault> {
        let address = self.work_address(state)?;
        let mut bytes = [0; 8];
        self.access.read(address, &mut bytes).map_err(|_| Fault::Malformed)?;
        Ok(u64::from_le_bytes(bytes))
    }

    /// Spends `work` of the runtime's allowance, which compiled code and the runtime's operations share. Fails with
    /// [`Fault::OutOfFuel`], and spends nothing, if less is left.
    pub(crate) fn spend(&mut self, state: &mut HostState, work: u64) -> Result<(), Fault> {
        let left = self.work_left(state)?;
        let Some(rest) = left.checked_sub(work) else { return Err(Fault::OutOfFuel) };
        let address = self.work_address(state)?;
        self.access.write(address, &rest.to_le_bytes()).map_err(|_| Fault::Malformed)
    }

    /// Writes `value` to root slot `slot`.
    pub(crate) fn set_root(&mut self, slot: u32, value: WasmValue) -> Result<(), Fault> {
        self.status(Export::SetRoot, &[u64::from(slot), value.0]).map(drop)
    }
}

/// The context of a host call on the wasm runtime: its arguments, and the runtime that it reads and makes values in.
pub struct WasmCx<'a> {
    calls: Calls<'a>,
    state: &'a mut HostState,
    args: Vec<WasmValue>,
}

impl<'a> WasmCx<'a> {
    pub(crate) fn new(access: &'a mut dyn Access, state: &'a mut HostState, args: Vec<WasmValue>) -> Self {
        Self { calls: Calls { access }, state, args }
    }

    /// Spends one unit of work for each item of `items`, as [`ITEM_WORK`] says.
    fn spend_items(&mut self, items: usize) -> Result<(), Fault> {
        let work = (items as u64).saturating_mul(ITEM_WORK);
        self.calls.spend(self.state, work)
    }

    /// Writes `text` to the start of the runtime's scratch buffer and returns its length.
    fn text_to_scratch(&mut self, text: &str) -> Result<u64, Fault> {
        let len = u32::try_from(text.len()).map_err(|_| Fault::OutOfRange)?;
        let address = self.calls.raw(Export::ScratchReserve, &[u64::from(len)])? as u32;
        if address == 0 {
            return Err(Fault::Malformed);
        }
        self.calls.access.write(address, text.as_bytes()).map_err(|_| Fault::Malformed)?;
        Ok(u64::from(len))
    }

    /// Reads `len` bytes of text from the start of the runtime's scratch buffer.
    fn text_from_scratch(&mut self, len: u32) -> Result<String, Fault> {
        let address = self.calls.raw(Export::ScratchReserve, &[0])? as u32;
        let mut bytes = vec![0; len as usize];
        self.calls.access.read(address, &mut bytes).map_err(|_| Fault::Malformed)?;
        String::from_utf8(bytes).map_err(|_| Fault::Malformed)
    }

    /// Returns the handle of the host's object `value` of kind `kind_id`, if it is one.
    fn host_object(&mut self, value: WasmValue, kind_id: u32) -> Option<u64> {
        if Kind::of_in(value.decoded(), NO_OBJECTS) != Kind::External {
            return None;
        }
        let kind = self.calls.status(Export::ExternalKind, &[value.0]).ok()?;
        if kind != kind_id {
            return None;
        }
        self.calls.number(Export::ExternalHandle, &[value.0]).ok()
    }

    /// Makes a reference to the host's object `handle` of kind `kind_id`. The host drops the object if that fails.
    fn host_reference(&mut self, kind_id: u32, handle: u64) -> Result<WasmValue, Fault> {
        let made = self.calls.value(Export::MakeExternal, &[u64::from(kind_id), handle]);
        if made.is_err() {
            self.state.externals.drop_handle(handle);
        }
        Ok(WasmValue(made?))
    }

    /// Copies `value` as a host object reads a key or a stored value, or returns `None` if a key cannot say it.
    fn owned(&mut self, value: WasmValue) -> Result<Option<Owned>, Fault> {
        let decoded = value.decoded();
        if let Some(fixnum) = decoded.as_fixnum() {
            return Ok(Some(Owned::Integer(fixnum)));
        }
        if let Some(character) = decoded.as_char() {
            return Ok(Some(Owned::Char(character)));
        }
        if let Some(boolean) = self.as_boolean(value) {
            return Ok(Some(Owned::Boolean(boolean)));
        }
        match Kind::of_in(decoded, NO_OBJECTS) {
            Kind::String => Ok(self.as_string(value)?.map(Owned::String)),
            Kind::Symbol => {
                let symbol = WasmSymbol { bits: value.0 };
                Ok(Some(Owned::Symbol(self.symbol_text(symbol)?)))
            }
            Kind::Number => Ok(self.as_real(value).map(Owned::Float)),
            _ => Ok(None),
        }
    }

    /// Makes the value that a host object returned.
    fn made(&mut self, made: Made) -> Result<WasmValue, Fault> {
        match made {
            Made::Void => Ok(self.void()),
            Made::None => Ok(Value::NONE.into()),
            Made::Boolean(boolean) => Ok(self.boolean(boolean)),
            Made::Char(character) => Ok(self.char(character)),
            Made::Integer(integer) => self.integer(integer),
            Made::Real(real) => self.real(real),
            Made::String(text) => {
                let made = self.string(&text)?;
                Ok(self.str_value(made))
            }
            Made::Symbol(name) => {
                let made = self.symbol(&name)?;
                Ok(self.symbol_value(made))
            }
            Made::Table(table) => {
                let handle = hosted::keep_table(self.state, table);
                self.host_reference(HOST_TABLE_KIND, handle)
            }
            Made::Vector(vector) => {
                let handle = hosted::keep_vector(self.state, vector);
                self.host_reference(HOST_VECTOR_KIND, handle)
            }
        }
    }

    /// Fills `vector` from `items`.
    fn filled(&mut self, items: &[WasmValue]) -> Result<u64, Fault> {
        let len = u32::try_from(items.len()).map_err(|_| Fault::OutOfRange)?;
        let vector = self.calls.value(Export::MakeVector, &[u64::from(len), Value::FALSE.to_bits()])?;
        for (index, item) in (0..len).zip(items) {
            self.calls.status(Export::VectorSet, &[vector, u64::from(index), item.0])?;
        }
        Ok(vector)
    }
}

impl<'gc> HostCx<'gc> for WasmCx<'_> {
    type Value = WasmValue;
    type Handle = WasmHandle;
    type Table = WasmTable;
    type Shape = WasmShape;
    type Symbol = WasmSymbol;
    type Vector = WasmVector;
    type Str = WasmStr;

    fn len(&self) -> usize {
        self.args.len()
    }

    fn arg(&self, position: usize) -> Option<WasmValue> {
        self.args.get(position).copied()
    }

    fn charge(&mut self, units: u64) -> Result<(), Fault> {
        self.calls.spend(self.state, units.saturating_mul(PER_FUEL))
    }

    fn void(&self) -> WasmValue {
        Value::VOID.into()
    }

    fn boolean(&self, boolean: bool) -> WasmValue {
        Value::boolean(boolean).into()
    }

    fn as_boolean(&self, value: WasmValue) -> Option<bool> {
        let decoded = value.decoded();
        if decoded == Value::TRUE {
            Some(true)
        } else if decoded == Value::FALSE {
            Some(false)
        } else {
            None
        }
    }

    fn is_true(&self, value: WasmValue) -> bool {
        value.decoded().is_true()
    }

    fn char(&self, character: char) -> WasmValue {
        Value::char(character).into()
    }

    fn as_char(&self, value: WasmValue) -> Option<char> {
        value.decoded().as_char()
    }

    fn integer(&mut self, integer: i64) -> Result<WasmValue, Fault> {
        if let Some(fixnum) = Value::fixnum(integer) {
            return Ok(fixnum.into());
        }
        Ok(WasmValue(self.calls.value(Export::NumFromI64, &[integer as u64])?))
    }

    fn as_integer(&mut self, value: WasmValue) -> Option<i64> {
        // A bignum that fits an `i64` has no export that reads it, so only fixnums are read.
        value.decoded().as_fixnum()
    }

    fn real(&mut self, real: f64) -> Result<WasmValue, Fault> {
        if let Some(inline) = Value::inline_flonum(real) {
            return Ok(inline.into());
        }
        Ok(WasmValue(self.calls.value(Export::Flonum, &[real.to_bits()])?))
    }

    fn as_real(&mut self, value: WasmValue) -> Option<f64> {
        if let Some(fixnum) = value.decoded().as_fixnum() {
            return Some(fixnum as f64);
        }
        if Kind::of_in(value.decoded(), NO_OBJECTS) != Kind::Number {
            return None;
        }
        let real = f64::from_bits(self.calls.raw(Export::AsFlonum, &[value.0]).ok()?);
        // A NaN is also the answer for a number that is no flonum, such as a ratio. The status tells them apart.
        if real.is_nan() && self.calls.last_error().ok()? != 0 {
            return None;
        }
        Some(real)
    }

    fn string(&mut self, text: &str) -> Result<WasmStr, Fault> {
        let len = self.text_to_scratch(text)?;
        Ok(WasmStr { bits: self.calls.value(Export::StringFromScratch, &[len])? })
    }

    fn as_string(&mut self, value: WasmValue) -> Result<Option<String>, Fault> {
        let Some(string) = HostCx::as_str(self, value) else { return Ok(None) };
        Ok(Some(self.str_text(string)?))
    }

    fn as_str(&mut self, value: WasmValue) -> Option<WasmStr> {
        if Kind::of_in(value.decoded(), NO_OBJECTS) != Kind::String {
            return None;
        }
        Some(WasmStr { bits: value.0 })
    }

    fn str_value(&self, string: WasmStr) -> WasmValue {
        WasmValue(string.bits)
    }

    fn str_len(&mut self, string: WasmStr) -> Result<usize, Fault> {
        Ok(self.calls.status(Export::StringLen, &[string.bits])? as usize)
    }

    fn str_byte_len(&mut self, string: WasmStr) -> Result<usize, Fault> {
        Ok(self.calls.status(Export::StringByteLen, &[string.bits])? as usize)
    }

    /// The runtime spends work by the length as it copies the text to its scratch buffer.
    fn str_text(&mut self, string: WasmStr) -> Result<String, Fault> {
        let len = self.calls.status(Export::StringToScratch, &[string.bits])?;
        self.text_from_scratch(len)
    }

    fn symbol(&mut self, name: &str) -> Result<WasmSymbol, Fault> {
        let len = self.text_to_scratch(name)?;
        Ok(WasmSymbol { bits: self.calls.value(Export::InternFromScratch, &[len])? })
    }

    fn as_symbol(&mut self, value: WasmValue) -> Option<WasmSymbol> {
        if Kind::of_in(value.decoded(), NO_OBJECTS) != Kind::Symbol {
            return None;
        }
        Some(WasmSymbol { bits: value.0 })
    }

    fn symbol_value(&self, symbol: WasmSymbol) -> WasmValue {
        WasmValue(symbol.bits)
    }

    /// The runtime spends work by the length as it copies the name to its scratch buffer.
    fn symbol_text(&mut self, symbol: WasmSymbol) -> Result<String, Fault> {
        let len = self.calls.status(Export::SymbolToScratch, &[symbol.bits])?;
        self.text_from_scratch(len)
    }

    fn list(&mut self, items: &[WasmValue]) -> Result<WasmValue, Fault> {
        self.spend_items(items.len())?;
        let mut list = Value::NULL.to_bits();
        for item in items.iter().rev() {
            list = self.calls.value(Export::Cons, &[item.0, list])?;
        }
        Ok(WasmValue(list))
    }

    fn list_items(&mut self, value: WasmValue) -> Result<Option<Vec<WasmValue>>, Fault> {
        let mut items = Vec::new();
        let mut rest = value;
        while Kind::of_in(rest.decoded(), NO_OBJECTS) == Kind::Pair {
            // A cycle never ends the list, so each item pays as it is read.
            self.spend_items(1)?;
            items.push(WasmValue(self.calls.value(Export::Car, &[rest.0])?));
            rest = WasmValue(self.calls.value(Export::Cdr, &[rest.0])?);
        }
        if rest.decoded() == Value::NULL {
            Ok(Some(items))
        } else {
            Ok(None)
        }
    }

    fn vector(&mut self, items: &[WasmValue]) -> Result<WasmVector, Fault> {
        self.spend_items(items.len())?;
        Ok(WasmVector { bits: self.filled(items)?, host: None })
    }

    fn as_vector(&mut self, value: WasmValue) -> Option<WasmVector> {
        if Kind::of_in(value.decoded(), NO_OBJECTS) == Kind::Vector {
            return Some(WasmVector { bits: value.0, host: None });
        }
        let host = self.host_object(value, HOST_VECTOR_KIND)?;
        Some(WasmVector { bits: value.0, host: Some(host) })
    }

    fn vector_value(&self, vector: WasmVector) -> WasmValue {
        WasmValue(vector.bits)
    }

    fn vector_len(&mut self, vector: WasmVector) -> Result<usize, Fault> {
        match vector.host {
            Some(handle) => Ok(hosted::vector(self.state, handle).ok_or(Fault::WrongType)?.len),
            None => Ok(self.calls.status(Export::VectorLen, &[vector.bits])? as usize),
        }
    }

    fn vector_ref(&mut self, vector: WasmVector, index: usize) -> Result<WasmValue, Fault> {
        let Some(handle) = vector.host else {
            let index = u32::try_from(index).map_err(|_| Fault::OutOfRange)?;
            return Ok(WasmValue(self.calls.value(Export::VectorRef, &[vector.bits, u64::from(index)])?));
        };
        let kept = hosted::vector(self.state, handle).ok_or(Fault::WrongType)?;
        if index >= kept.len {
            return Err(Fault::OutOfRange);
        }
        let mut out = WasmOut::new();
        kept.vector.get(index, &mut out);
        self.made(out.made)
    }

    fn vector_items(&mut self, vector: WasmVector) -> Result<Vec<WasmValue>, Fault> {
        let len = self.vector_len(vector)?;
        self.spend_items(len)?;
        let mut items = Vec::with_capacity(len);
        for index in 0..len {
            items.push(self.vector_ref(vector, index)?);
        }
        Ok(items)
    }

    fn table(&mut self, entries: &[(WasmValue, WasmValue)]) -> Result<WasmTable, Fault> {
        self.spend_items(entries.len())?;
        let table = self.calls.value(Export::MakeTable, &[])?;
        for (key, value) in entries {
            self.calls.status(Export::TableSet, &[table, key.0, value.0])?;
        }
        Ok(WasmTable { bits: table, host: None })
    }

    fn as_table(&mut self, value: WasmValue) -> Option<WasmTable> {
        if Kind::of_in(value.decoded(), NO_OBJECTS) == Kind::Table {
            return Some(WasmTable { bits: value.0, host: None });
        }
        let host = self.host_object(value, HOST_TABLE_KIND)?;
        Some(WasmTable { bits: value.0, host: Some(host) })
    }

    fn table_value(&self, table: WasmTable) -> WasmValue {
        WasmValue(table.bits)
    }

    fn table_len(&mut self, table: WasmTable) -> Result<usize, Fault> {
        match table.host {
            Some(handle) => Ok(hosted::table(self.state, handle).ok_or(Fault::WrongType)?.table.len()),
            None => Ok(self.calls.status(Export::TableLen, &[table.bits])? as usize),
        }
    }

    fn table_get(&mut self, table: WasmTable, key: WasmValue) -> Result<Option<WasmValue>, Fault> {
        let Some(handle) = table.host else {
            let found = self.calls.optional(Export::TableGet, &[table.bits, key.0], ERR_NOT_FOUND)?;
            return Ok(found.map(WasmValue));
        };
        let Some(key) = self.owned(key)? else { return Ok(None) };
        let kept = hosted::table(self.state, handle).ok_or(Fault::WrongType)?;
        let mut out = WasmOut::new();
        if !kept.table.get(key.key(), &mut out) {
            return Ok(None);
        }
        Ok(Some(self.made(out.made)?))
    }

    fn table_set(&mut self, table: WasmTable, key: WasmValue, value: WasmValue) -> Result<(), Fault> {
        let Some(handle) = table.host else {
            return self.calls.status(Export::TableSet, &[table.bits, key.0, value.0]).map(drop);
        };
        // The VM refuses what a key cannot say as a wrong type, and so does this.
        let key = self.owned(key)?.ok_or(Fault::WrongType)?;
        let value = self.owned(value)?.ok_or(Fault::WrongType)?;
        let kept = hosted::table_mut(self.state, handle).ok_or(Fault::WrongType)?;
        if !kept.writable {
            return Err(Fault::Immutable);
        }
        kept.table.set(key.key(), value.key()).map_err(|_| Fault::WrongType)
    }

    fn table_keys(&mut self, table: WasmTable) -> Result<Vec<WasmValue>, Fault> {
        let Some(handle) = table.host else {
            let len = self.table_len(table)?;
            self.spend_items(len)?;
            let keys = self.calls.value(Export::TableKeys, &[table.bits])?;
            return self.vector_items(WasmVector { bits: keys, host: None });
        };
        let mut owned = Vec::new();
        for key in hosted::table(self.state, handle).ok_or(Fault::WrongType)?.table.keys() {
            owned.push(Owned::of_key(key));
        }
        self.spend_items(owned.len())?;
        let mut keys = Vec::with_capacity(owned.len());
        for key in owned {
            keys.push(self.made(key.made())?);
        }
        Ok(keys)
    }

    fn shape(&mut self, keys: &[WasmValue]) -> Result<WasmShape, Fault> {
        self.spend_items(keys.len())?;
        let listed = self.filled(keys)?;
        let bits = self.calls.raw(Export::MakeShape, &[listed])?;
        if bits == ERROR_SENTINEL {
            let status = self.calls.last_error()?;
            if status == ERR_INVALID_ARG {
                return Err(Fault::WrongType);
            }
            return Err(fault_of(status));
        }
        Ok(WasmShape { bits })
    }

    fn as_shape(&mut self, value: WasmValue) -> Option<WasmShape> {
        let shape = self.calls.status(Export::IsShape, &[value.0]).ok()?;
        if shape == 1 {
            Some(WasmShape { bits: value.0 })
        } else {
            None
        }
    }

    fn shape_value(&self, shape: WasmShape) -> WasmValue {
        WasmValue(shape.bits)
    }

    fn shaped_table(&mut self, shape: WasmShape, values: &[WasmValue]) -> Result<WasmTable, Fault> {
        self.spend_items(values.len())?;
        let listed = self.filled(values)?;
        Ok(WasmTable { bits: self.calls.value(Export::MakeShapedTable, &[shape.bits, listed])?, host: None })
    }

    /// The runtime asks the host on every access, so it reads no shape, and it counts no bytes for the table.
    fn external_table<T: HostTable>(&mut self, table: T, _shape: Option<WasmShape>, _bytes: usize) -> Result<WasmTable, Fault> {
        let handle = hosted::keep_table(self.state, Box::new(table));
        let made = self.host_reference(HOST_TABLE_KIND, handle)?;
        Ok(WasmTable { bits: made.0, host: Some(handle) })
    }

    /// The runtime counts no bytes for the vector.
    fn external_vector<T: HostVector>(&mut self, vector: T, _bytes: usize) -> Result<WasmVector, Fault> {
        let handle = hosted::keep_vector(self.state, Box::new(vector));
        let made = self.host_reference(HOST_VECTOR_KIND, handle)?;
        Ok(WasmVector { bits: made.0, host: Some(handle) })
    }

    /// The runtime compares the reference by identity: `kind`'s equality and hash are not used on wasm, and the arena does not
    /// count `bytes`.
    fn external<T: Any>(&mut self, _kind: &'static ExternalKind<T>, data: T, _bytes: usize) -> Result<WasmValue, Fault> {
        let handle = self.state.externals.keep(Box::new(data));
        let made = self.calls.value(Export::MakeExternal, &[u64::from(HOST_EXTERNAL_KIND), handle]);
        if made.is_err() {
            self.state.externals.drop_handle(handle);
        }
        Ok(WasmValue(made?))
    }

    fn as_external<T: Any>(&mut self, value: WasmValue) -> Option<&T> {
        if Kind::of_in(value.decoded(), NO_OBJECTS) != Kind::External {
            return None;
        }
        let kind = self.calls.status(Export::ExternalKind, &[value.0]).ok()?;
        if kind != HOST_EXTERNAL_KIND {
            return None;
        }
        let handle = self.calls.number(Export::ExternalHandle, &[value.0]).ok()?;
        self.state.externals.get(handle)?.downcast_ref::<T>()
    }

    fn root(&mut self, value: WasmValue) -> Result<WasmHandle, Fault> {
        let handle = self.state.roots.take()?;
        let slot = self.state.roots.slot(&handle)?;
        self.calls.set_root(slot, value)?;
        Ok(handle)
    }

    fn root_value(&mut self, handle: &WasmHandle) -> Result<WasmValue, Fault> {
        let slot = self.state.roots.slot(handle)?;
        Ok(WasmValue(self.calls.value(Export::GetRoot, &[u64::from(slot)])?))
    }

    /// Fails with [`Fault::NotPending`]: compiled code runs procedures on wasm, and there is no wasm compiler yet.
    fn call(&mut self, _procedure: WasmValue, _args: &[WasmValue]) -> Result<Called<WasmValue>, Fault> {
        Err(Fault::NotPending)
    }
}
