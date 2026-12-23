//! Zero-copy views of fixed runtime records in linear memory (e.g. allocation window, stack window).
//! See `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.6.

use crate::host::Fault;
use super::host::{Addresses, Word};
use super::view::{GcRef, MemoryView};

/// Marker trait for a runtime record layout readable via [`RecordView`]. Concrete types live in [`records`].
pub trait InlineRecord: sealed::Sealed + Sized {
    /// Fixed-size byte array matching the record's layout.
    type Bytes;

    /// Slices the leading bytes of `memory` as this record, or returns `None` if `memory` is too short.
    fn bytes(memory: &[u8]) -> Option<&Self::Bytes>;
}

/// A singleton runtime record located at a fixed address in linear memory.
pub trait FixedRecord: InlineRecord {
    /// Returns this record's cached linear-memory byte address.
    fn address(addresses: &Addresses) -> u32;
}

mod sealed {
    pub trait Sealed {}
}

/// Runtime record types generated from `ragwort_wasm_gc.layout.json`, with typed accessors for each field.
///
/// ```
/// use ragwort::host::Fault;
/// use ragwort::host::base::{BaseHost, records};
///
/// /// Returns the number of free words remaining in the bump-allocation window.
/// fn free_words(host: &BaseHost<'_>) -> Result<u32, Fault> {
///     let window = host.view_record::<records::Alloc>()?;
///     Ok(window.end().saturating_sub(window.cursor()))
/// }
/// ```
// Generated record accessors may expose a `len()` field without an `is_empty()` method.
#[allow(clippy::len_without_is_empty)]
pub mod records {
    use crate::host::Fault;

    use super::sealed::Sealed;
    use super::{InlineRecord, RecordView};
    use crate::host::base::GcRef;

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

impl FixedRecord for records::ExternalMarks {
    fn address(addresses: &Addresses) -> u32 {
        addresses.external_marks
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

impl FixedRecord for records::Scratch {
    fn address(addresses: &Addresses) -> u32 {
        addresses.scratch_window
    }
}

/// Zero-copy view of a runtime record `T` in linear memory. Borrows `BaseHost` so it cannot outlive a mutating call.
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
    /// Reads a record of type `T` at byte `address`, returning [`Fault::Malformed`] if it extends past linear memory.
    pub fn read(view: MemoryView<'h>, address: u32) -> Result<Self, Fault> {
        Self::start_of(view.from(u64::from(address))?, view)
    }

    fn start_of(memory: &'h [u8], view: MemoryView<'h>) -> Result<Self, Fault> {
        Ok(Self { bytes: T::bytes(memory).ok_or(Fault::Malformed)?, view })
    }

    fn value_in(&self, bytes: [u8; 8]) -> GcRef<'h> {
        GcRef::new(Word::from_bits(u64::from_le_bytes(bytes)), self.view)
    }

    /// Wraps a nested sub-record starting at `memory` within this record's bytes.
    fn record_in<U: InlineRecord>(&self, memory: &'h [u8]) -> Result<RecordView<'h, U>, Fault> {
        RecordView::start_of(memory, self.view)
    }
}
