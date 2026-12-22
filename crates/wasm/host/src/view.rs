//! Values and objects read in place, in the runtime's memory. See
//! `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.14.

use std::fmt;

use ragwort_common_shared::Fault;
use ragwort_wasm_engine::layout::{INDEX_MASK, INDEX_SHIFT, LENGTH_SHIFT, ObjectType, TAG_MASK, TYPE_MASK, TYPE_SHIFT};

use crate::base::Word;
use crate::kind::Kind;

/// The runtime's memory between two calls into it. Every read is bounds-checked, and memory that breaks the layout gives
/// [`Fault::Malformed`].
#[derive(Clone, Copy)]
pub(crate) struct MemoryView<'h> {
    memory: &'h [u8],
    heap_base: u32,
}

impl<'h> MemoryView<'h> {
    pub(crate) fn new(memory: &'h [u8], heap_base: u32) -> Self {
        Self { memory, heap_base }
    }

    /// Returns the `u64` at `address`.
    pub(crate) fn word(self, address: u64) -> Result<u64, Fault> {
        Ok(u64::from_le_bytes(*self.from(address)?.first_chunk().ok_or(Fault::Malformed)?))
    }

    /// Returns the `u32` at `address`.
    pub(crate) fn half(self, address: u64) -> Result<u32, Fault> {
        Ok(u32::from_le_bytes(*self.from(address)?.first_chunk().ok_or(Fault::Malformed)?))
    }

    pub(crate) fn from(self, address: u64) -> Result<&'h [u8], Fault> {
        let start = usize::try_from(address).map_err(|_| Fault::Malformed)?;
        self.memory.get(start..).ok_or(Fault::Malformed)
    }

    /// Returns the `count` words at `address`.
    fn words(self, address: u64, count: u32) -> Result<&'h [[u8; 8]], Fault> {
        let count = usize::try_from(count).map_err(|_| Fault::Malformed)?;
        self.from(address)?.as_chunks::<8>().0.get(..count).ok_or(Fault::Malformed)
    }
}

/// A value, read in place. It borrows the host, so it ends before anything can free or move its object.
#[derive(Clone, Copy)]
pub struct GcRef<'h> {
    word: Word,
    view: MemoryView<'h>,
}

impl<'h> GcRef<'h> {
    pub(crate) fn new(word: Word, view: MemoryView<'h>) -> Self {
        Self { word, view }
    }

    /// Returns the value without the borrow, to push it.
    pub fn word(self) -> Word {
        self.word
    }

    /// Returns the kind of the value, as `type-of` does. It reads no memory.
    ///
    /// Several types of object can be of one kind. A vector that the host keeps is a [`Kind::Vector`] too, and every instance of a
    /// struct is a [`Kind::Struct`].
    pub fn kind(self) -> Kind {
        Kind::of(self.word.bits())
    }

    /// Reads the object, or returns `None` if the value is no `T`. It copies nothing.
    ///
    /// A vector that the host keeps is no [`objects::Vector`]: only the runtime can read it.
    pub fn view_cells<T: InlineObj>(self) -> Result<Option<Cells<'h, T>>, Fault> {
        let bits = self.word.bits();
        for ty in T::TYPES {
            if bits & (TAG_MASK | TYPE_MASK << TYPE_SHIFT) == ty.reference_bits() {
                return Ok(Some(Cells::read(self.view, bits >> INDEX_SHIFT, &[*ty])?));
            }
        }
        Ok(None)
    }
}

impl fmt::Debug for GcRef<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_tuple("GcRef").field(&self.word).finish()
    }
}

/// A type of object that a host reads in place with [`GcRef::view_cells`]. The types are in [`objects`].
pub trait InlineObj: sealed::Sealed + Sized {
    /// The types of the runtime that an object may be of. They have the same fields and items.
    const TYPES: &'static [ObjectType];
    /// The words of the fields.
    type Fields;

    /// Returns `words` as the fields, or `None` if they are too few.
    fn fields(words: &[[u8; 8]]) -> Option<&Self::Fields>;
}

mod sealed {
    pub trait Sealed {}
}

/// The object types of the runtime, with a read for each field that a host can use. The build script generates them from the
/// layout JSON, so they are what the runtime declares.
///
/// Only a field that holds a value gives a [`GcRef`]; a length or a count is a number, and a reference of the runtime's own is the
/// object that it refers to:
///
/// ```
/// use ragwort_common_shared::Fault;
/// use ragwort_wasm_host::{BaseHost, GcRef, Slot, objects};
///
/// fn second(host: &BaseHost<'_>, slot: Slot) -> Result<Option<u64>, Fault> {
///     let Some(pair) = host.view_cells::<objects::Pair>(slot)? else { return Ok(None) };
///     let length: u64 = pair.length();
///     let rest: GcRef<'_> = pair.tail();
///     let Some(next) = rest.view_cells::<objects::Pair>()? else { return Ok(Some(length)) };
///     Ok(Some(next.head().word().bits()))
/// }
/// ```
pub mod objects {
    use ragwort_common_shared::Fault;
    use ragwort_wasm_engine::layout;

    use super::sealed::Sealed;
    use super::{Cells, GcRef, InlineObj};

    include!(concat!(env!("OUT_DIR"), "/objects.rs"));
}

/// The words of an object of type `T`, read in place.
pub struct Cells<'h, T: InlineObj> {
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
    /// Reads the object whose header is word `index` of the heap and must name one of `types`. One that does not is broken memory.
    fn read(view: MemoryView<'h>, index: u64, types: &[ObjectType]) -> Result<Self, Fault> {
        let address = u64::from(view.heap_base) + 8 * (index & INDEX_MASK);
        let header = view.word(address)?;
        for ty in types {
            if header & TYPE_MASK == u64::from(ty.number) {
                let fields = T::fields(view.words(address + 8, ty.items_offset / 8 - 1)?).ok_or(Fault::Malformed)?;
                let items = view.words(address + u64::from(ty.items_offset), (header >> LENGTH_SHIFT) as u32)?;
                return Ok(Self { fields, items, view });
            }
        }
        Err(Fault::Malformed)
    }

    fn value_in(&self, word: [u8; 8]) -> GcRef<'h> {
        GcRef::new(Word::from_bits(u64::from_le_bytes(word)), self.view)
    }

    /// Reads the object that `word`, a reference of the runtime's own, refers to.
    fn object_in<U: InlineObj>(&self, word: [u8; 8]) -> Result<Option<Cells<'h, U>>, Fault> {
        let index = u64::from_le_bytes(word);
        if index == 0 {
            return Ok(None);
        }
        Ok(Some(Cells::read(self.view, index, U::TYPES)?))
    }
}
