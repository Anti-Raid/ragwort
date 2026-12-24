//! The layout facts of the runtime, generated at build time from `assets/ragwort_wasm_gc.layout.json` (see `build.rs`). See
//! `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.6.
//!
//! The runtime returns the stamp of the facts it was built with from `gc_layout_stamp()`, and the host refuses a runtime
//! whose stamp is not [`STAMP`], so every fact here is the runtime's.

/// A type of object, as a host needs it to read one in place: an entry of `objects` in the JSON.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ObjectType {
    /// The number that references and headers name the type by.
    pub number: u16,
    /// Byte offset from the header of the end of the fields, where the items start if the type has any.
    pub items_offset: u32,
    /// Whether the type has items. The header then holds their number.
    pub items: bool,
}

impl ObjectType {
    /// The bits of a reference to this type under `TAG_MASK | TYPE_MASK << TYPE_SHIFT`.
    pub const fn reference_bits(self) -> u64 {
        (self.number as u64) << TYPE_SHIFT | OBJECT_TAG
    }
}

include!(concat!(env!("OUT_DIR"), "/layout.rs"));
