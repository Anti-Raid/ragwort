//! Zero-copy views of values and GC heap objects in linear memory.
//! See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.14.

use std::fmt;

use ragwort_wasm_engine::layout::{
    FLAT_STRING_UNUSED_SHIFT, INDEX_MASK, INDEX_SHIFT, LENGTH_SHIFT, ObjectType, TAG_MASK, TYPE_MASK, TYPE_SHIFT,
};

use crate::host::Fault;
use super::host::Word;
use super::kind::Kind;

/// Borrowed slice of linear memory valid between runtime calls. Out-of-bounds or layout-violating reads return
/// [`Fault::Malformed`].
#[derive(Clone, Copy)]
pub struct MemoryView<'h> {
    memory: &'h [u8],
    heap_base: u32,
}

impl<'h> MemoryView<'h> {
    /// Creates a view of `memory`, the runtime's whole linear memory. `heap_base` must be what `gc_heap_base` returns.
    pub fn new(memory: &'h [u8], heap_base: u32) -> Self {
        Self { memory, heap_base }
    }

    /// Returns the `u64` at `address`.
    pub fn word(self, address: u64) -> Result<u64, Fault> {
        Ok(u64::from_le_bytes(*self.from(address)?.first_chunk().ok_or(Fault::Malformed)?))
    }

    /// Returns the `u32` at `address`.
    pub fn half(self, address: u64) -> Result<u32, Fault> {
        Ok(u32::from_le_bytes(*self.from(address)?.first_chunk().ok_or(Fault::Malformed)?))
    }

    /// Returns the memory from `address` to its end.
    pub fn from(self, address: u64) -> Result<&'h [u8], Fault> {
        let start = usize::try_from(address).map_err(|_| Fault::Malformed)?;
        self.memory.get(start..).ok_or(Fault::Malformed)
    }

    /// Returns the `count` words at `address`.
    fn words(self, address: u64, count: u32) -> Result<&'h [[u8; 8]], Fault> {
        let count = usize::try_from(count).map_err(|_| Fault::Malformed)?;
        self.from(address)?.as_chunks::<8>().0.get(..count).ok_or(Fault::Malformed)
    }
}

/// Borrowed view of a Scheme value in linear memory. Tied to `&BaseHost`, so it cannot outlive any call that could
/// collect or grow memory.
#[derive(Clone, Copy)]
pub struct GcRef<'h> {
    word: Word,
    view: MemoryView<'h>,
}

impl<'h> GcRef<'h> {
    /// Creates a view of the value `word`. It must come from the runtime of `view`, and no call since may have collected it.
    pub fn new(word: Word, view: MemoryView<'h>) -> Self {
        Self { word, view }
    }

    /// Extracts the unrooted [`Word`] bits (e.g. to push onto the stack).
    pub fn word(self) -> Word {
        self.word
    }

    /// Returns the value's [`Kind`] (matching Scheme's `type-of`) without reading linear memory.
    ///
    /// Multiple internal object representations may share a kind: for example, host-backed vectors also report
    /// [`Kind::Vector`], and all struct instances report [`Kind::Struct`].
    pub fn kind(self) -> Kind {
        Kind::of(self.word.bits())
    }

    /// Returns a zero-copy [`Cells`] view if this value is a heap object of type `T`, or `None` otherwise.
    ///
    /// Note that host-backed vectors are not [`objects::Vector`]s and must be read through the runtime.
    pub fn view_cells<T: InlineObj>(self) -> Result<Option<Cells<'h, T>>, Fault> {
        let bits = self.word.bits();
        for ty in T::TYPES {
            if bits & (TAG_MASK | TYPE_MASK << TYPE_SHIFT) == ty.reference_bits() {
                return Ok(Some(Cells::read(self.view, bits >> INDEX_SHIFT, &[*ty])?));
            }
        }
        Ok(None)
    }

    /// Returns the text of a string without calling the runtime, or `None` if this is no string or its text is out of reach: the
    /// runtime keeps the text of a string over 512 bytes outside the arena, and [`Host::read_string`] copies that out.
    ///
    /// The text borrows this `GcRef`, since a string of up to 7 bytes has its text in the value word.
    ///
    /// [`Host::read_string`]: crate::host::Host::read_string
    pub fn text(&self) -> Result<Option<&str>, Fault> {
        if let Some(string) = self.view_cells::<objects::FlatString>()? {
            return Ok(Some(string.text()?));
        }
        self.word.short_text()
    }
}

impl fmt::Debug for GcRef<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_tuple("GcRef").field(&self.word).finish()
    }
}

/// Marker trait for a heap object layout readable via [`GcRef::view_cells`]. Concrete types live in [`objects`].
pub trait InlineObj: sealed::Sealed + Sized {
    /// Runtime object type tags sharing this identical field and item layout. A new object gets the first.
    const TYPES: &'static [ObjectType];
    /// Fixed-size array of 8-byte little-endian field words.
    type Fields: AsRef<[[u8; 8]]>;
    /// Fixed-size array of the fields that the header holds, that with the lowest bits first.
    type Header;

    /// Slices the leading field words, or returns `None` if fewer words are present than expected.
    fn fields(words: &[[u8; 8]]) -> Option<&Self::Fields>;

    /// Returns the header bits that hold the fields `header`, without the bits of a field that do not fit.
    fn header_bits(header: Self::Header) -> u64;
}

mod sealed {
    pub trait Sealed {}
}

/// Heap object types generated from `ragwort_wasm_gc.layout.json`, with typed accessors for each host-visible field.
///
/// Value fields return a [`GcRef`], scalar fields return Rust integers/floats/bools, and internal heap-object references
/// resolve directly to a [`Cells`] view:
///
/// ```
/// use ragwort::host::Fault;
/// use ragwort::host::base::{BaseHost, GcRef, Slot, objects};
///
/// fn second(host: &BaseHost<'_>, slot: Slot) -> Result<Option<u64>, Fault> {
///     let Some(pair) = host.view_cells::<objects::Pair>(slot)? else { return Ok(None) };
///     let length: u32 = pair.length();
///     let rest: GcRef<'_> = pair.tail();
///     let Some(next) = rest.view_cells::<objects::Pair>()? else { return Ok(Some(u64::from(length))) };
///     Ok(Some(next.head().word().bits()))
/// }
/// ```
pub mod objects {
    use crate::host::Fault;
    use ragwort_wasm_engine::layout;

    use super::sealed::Sealed;
    use super::{Cells, GcRef, InlineObj};

    include!(concat!(env!("OUT_DIR"), "/objects.rs"));
}

/// Zero-copy view of a heap object `T`'s fields and trailing items in linear memory.
pub struct Cells<'h, T: InlineObj> {
    header: u64,
    fields: &'h T::Fields,
    items: &'h [[u8; 8]],
    view: MemoryView<'h>,
}

impl<T: InlineObj> Clone for Cells<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: InlineObj> Copy for Cells<'_, T> {}

impl<'h, T: InlineObj> Cells<'h, T> {
    /// Reads the object at heap word `index`, validating that its header tag matches one of `types`.
    fn read(view: MemoryView<'h>, index: u64, types: &[ObjectType]) -> Result<Self, Fault> {
        let address = u64::from(view.heap_base) + 8 * (index & INDEX_MASK);
        let header = view.word(address)?;
        for ty in types {
            if header & TYPE_MASK == u64::from(ty.number) {
                let fields = T::fields(view.words(address + 8, ty.items_offset / 8 - 1)?).ok_or(Fault::Malformed)?;
                let mut count = 0;
                if ty.items {
                    count = (header >> LENGTH_SHIFT) as u32;
                }
                let items = view.words(address + u64::from(ty.items_offset), count)?;
                return Ok(Self { header, fields, items, view });
            }
        }
        Err(Fault::Malformed)
    }

    fn value_in(&self, word: [u8; 8]) -> GcRef<'h> {
        GcRef::new(Word::from_bits(u64::from_le_bytes(word)), self.view)
    }

    /// Resolves an internal heap-word reference field (`0` means unset/`None`) into a typed [`Cells`] view.
    fn object_in<U: InlineObj>(&self, word: [u8; 8]) -> Result<Option<Cells<'h, U>>, Fault> {
        let index = u64::from_le_bytes(word);
        if index == 0 {
            return Ok(None);
        }
        Ok(Some(Cells::read(self.view, index, U::TYPES)?))
    }
}

impl<'h> Cells<'h, objects::FlatString> {
    /// Returns the text of the string.
    pub fn text(&self) -> Result<&'h str, Fault> {
        let bytes = self.items.as_flattened();
        // The last item may have unused bytes at its end.
        let unused = (self.chars() >> FLAT_STRING_UNUSED_SHIFT & 7) as usize;
        let len = bytes.len().checked_sub(unused).ok_or(Fault::Malformed)?;
        std::str::from_utf8(&bytes[..len]).map_err(|_| Fault::Malformed)
    }
}
