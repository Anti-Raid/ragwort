//! The layout facts of the runtime, generated at build time from `assets/ragwort_wasm_gc.layout.json` (see `build.rs`). See
//! `docs/wasm-abi/layout-barrier-and-inline-reads.md`, section 4.6.
//!
//! The runtime returns the stamp of the facts it was built with from `gc_layout_stamp()`, and the host refuses a runtime
//! whose stamp is not [`STAMP`], so every fact here is the runtime's.

/// Where an object type keeps its fields and items: `<name>.number`, `<name>.fields` and `<name>.items` of the JSON.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ObjectLayout {
    /// The type number in references to the type.
    pub number: u16,
    /// Number of fields, each one word.
    pub fields: u32,
    /// Whether items follow the fields.
    pub items: bool,
}

impl ObjectLayout {
    /// Byte offset of field `field` from the header.
    pub const fn field_offset(self, field: u32) -> u32 {
        8 * (1 + field)
    }

    /// Byte offset of the first item from the header.
    pub const fn items_offset(self) -> u32 {
        8 * (1 + self.fields)
    }

    /// The bits of a reference to this type under `TAG_MASK | TYPE_MASK << TYPE_SHIFT`.
    pub const fn reference_bits(self) -> u64 {
        (self.number as u64) << TYPE_SHIFT | OBJECT_TAG
    }
}

include!(concat!(env!("OUT_DIR"), "/layout.rs"));
