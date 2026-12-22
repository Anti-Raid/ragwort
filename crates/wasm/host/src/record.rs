//! The runtime's records, read in place: its fixed areas outside the heap, such as the bump-allocation window. See
//! `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.6.

use ragwort_common_shared::Fault;

use crate::base::{Addresses, Word};
use crate::view::{GcRef, MemoryView};

/// A type of record. The types are in [`records`].
pub trait InlineRecord: sealed::Sealed + Sized {
    /// The bytes of the record.
    type Bytes;

    /// Returns the start of `memory` as the record, or `None` if it is too short.
    fn bytes(memory: &[u8]) -> Option<&Self::Bytes>;
}

/// A record that an instance has one of, at an address that never changes.
pub trait FixedRecord: InlineRecord {
    /// Returns the record's address.
    fn address(addresses: &Addresses) -> u32;
}

mod sealed {
    pub trait Sealed {}
}

/// The records of the runtime, with a read for each field. The build script generates them from the layout JSON, so they are what
/// the runtime declares.
///
/// ```
/// use ragwort_common_shared::Fault;
/// use ragwort_wasm_host::{BaseHost, records};
///
/// /// Returns the number of words that fit in the free space that the runtime allocates from.
/// fn free_words(host: &BaseHost<'_>) -> Result<u32, Fault> {
///     let window = host.view_record::<records::Alloc>()?;
///     Ok(window.end().saturating_sub(window.cursor()))
/// }
/// ```
// The field `len` of a record is no length of the view.
#[allow(clippy::len_without_is_empty)]
pub mod records {
    use ragwort_common_shared::Fault;

    use super::sealed::Sealed;
    use super::{InlineRecord, RecordView};
    use crate::view::GcRef;

    include!(concat!(env!("OUT_DIR"), "/records.rs"));
}

impl FixedRecord for records::Alloc {
    fn address(addresses: &Addresses) -> u32 {
        addresses.alloc_window
    }
}

impl FixedRecord for records::Window {
    fn address(addresses: &Addresses) -> u32 {
        addresses.stack_window
    }
}

impl FixedRecord for records::Roots {
    fn address(addresses: &Addresses) -> u32 {
        addresses.root_window
    }
}

impl FixedRecord for records::CompilerOptions {
    fn address(addresses: &Addresses) -> u32 {
        addresses.compiler_options
    }
}

impl FixedRecord for records::HostText {
    fn address(addresses: &Addresses) -> u32 {
        addresses.host_text
    }
}

/// A record of type `T`, read in place. It borrows the host, so none is used after a call that may change the record.
pub struct RecordView<'h, T: InlineRecord> {
    bytes: &'h T::Bytes,
    view: MemoryView<'h>,
}

impl<T: InlineRecord> Clone for RecordView<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: InlineRecord> Copy for RecordView<'_, T> {}

impl<'h, T: InlineRecord> RecordView<'h, T> {
    /// Reads the record at `address`. One that does not fit in memory is broken memory.
    pub(crate) fn read(view: MemoryView<'h>, address: u32) -> Result<Self, Fault> {
        Self::start_of(view.from(u64::from(address))?, view)
    }

    fn start_of(memory: &'h [u8], view: MemoryView<'h>) -> Result<Self, Fault> {
        Ok(Self { bytes: T::bytes(memory).ok_or(Fault::Malformed)?, view })
    }

    fn value_in(&self, bytes: [u8; 8]) -> GcRef<'h> {
        GcRef::new(Word::from_bits(u64::from_le_bytes(bytes)), self.view)
    }

    /// Returns the record in place at the start of `memory`, the bytes of this one from a field on.
    fn record_in<U: InlineRecord>(&self, memory: &'h [u8]) -> Result<RecordView<'h, U>, Fault> {
        RecordView::start_of(memory, self.view)
    }
}
