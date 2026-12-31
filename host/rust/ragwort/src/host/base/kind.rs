//! Value kinds corresponding to Scheme's `type-of`.
//! See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.14.

use ragwort_wasm_engine::layout::{
    CHAR_BIT, CONSTANT_SHIFT, CURSOR_TAG, FIXNUM_MASK, FLONUM_MASK, INLINE_STRING_TAG, OBJECT_TAG, TAG_MASK, TYPE_MASK, TYPE_SHIFT,
};

include!(concat!(env!("OUT_DIR"), "/kinds.rs"));

impl Kind {
    /// Classifies raw value `bits` purely from its tag/type bits without reading linear memory.
    pub fn of(bits: u64) -> Kind {
        if bits & FIXNUM_MASK == 0 {
            return OF_FIXNUM;
        }
        if bits & FLONUM_MASK == FLONUM_MASK {
            return OF_FLONUM;
        }
        let tag = bits & TAG_MASK;
        if tag == OBJECT_TAG {
            return entry(&OF_TYPE, bits >> TYPE_SHIFT & TYPE_MASK);
        }
        if tag == INLINE_STRING_TAG {
            return OF_INLINE_STRING;
        }
        if tag == CURSOR_TAG {
            return OF_CURSOR;
        }
        if bits & CHAR_BIT != 0 {
            return OF_CHAR;
        }
        entry(&OF_CONSTANT, bits >> CONSTANT_SHIFT)
    }
}

/// Looks up `number` in `kinds`, clamping out-of-range indices to the fallback final entry.
fn entry(kinds: &[Kind], number: u64) -> Kind {
    kinds[(number as usize).min(kinds.len() - 1)]
}
