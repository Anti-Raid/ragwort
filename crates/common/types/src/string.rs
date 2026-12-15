//! GC-managed UTF-8 strings implementing `ragwort-common-string`'s [`Host`].
//!
//! A string uses one of four representations:
//! - Up to [`INLINE_BYTES`] bytes: stored inline in the immediate value word.
//! - Up to [`BUILD`] words: a [`Flat`] object with UTF-8 bytes packed 8 per `u64` item.
//! - Longer flat strings: an [`Extern`] view into an out-of-arena [`Store`] (host-owned or
//!   arena-allocated); multiple views can share one store.
//! - Concatenations: a [`Rope`] object.
//!
//! # Lengths
//!
//! Each string tracks both byte length and character count; they are equal iff the string is
//! ASCII. Public indices are character offsets, which map directly to byte offsets for ASCII
//! strings and count UTF-8 characters otherwise.
//!
//! # Hashes
//!
//! [`Strings::hash`] hashes a string's bytes using the arena's hash seed. [`Flat`], [`Rope`], and
//! [`Extern`] objects cache the 32-bit hash in an existing metadata word once computed.
//!
//! [`Flat`] `chars` word layout:
//!
//! ```text
//! bits 0..28      character count
//! bits 28..31     unused trailing bytes in the last item
//! bit 31          interned flag
//! bits 32..64     cached hash (0 if uncomputed)
//! ```
//!
//! [`Rope`]'s `reads` word uses bits 31..64 the same way (bits 0..31 hold the indexed read count).
//! [`Extern`]'s `hash` word also uses bits 31..64 the same way, with bits 0..31 storing `chars + 1`
//! (or `0` until counted). Flat strings are capped at [`FLAT_MAX`] bytes; ropes can be longer.
//!
//! # Interned strings
//!
//! Each distinct text has at most one canonical interned string in the arena, so two interned
//! strings compare equal by value word without reading bytes:
//!
//! - Inline strings are implicitly interned (equal texts have identical value words).
//! - [`Flat`] objects are interned on creation; matching texts return the existing object.
//! - [`Rope`] and [`Extern`] strings are interned lazily on same-length equality checks or table
//!   key insertion, avoiding copies on construction.
//!
//! ## Interned views
//!
//! If no interned string has the same text, an [`Extern`] view becomes the interned entry in
//! place. If another [`Extern`] is already interned, the duplicate view repoints to the canonical
//! view's store range and drops its previous store reference.
//!
//! ## Interned ropes
//!
//! If no interned string matches, a [`Rope`] becomes the interned entry while keeping its child
//! references. If another string is already interned, the rope forwards to it (replacing `left`
//! and setting `right` to `#f`). Flattening an interned rope keeps the rope itself as the
//! interned entry; its flat backing copy is not interned.
//!
//! ## Intern table
//!
//! The arena stores interned strings weakly in a single open-addressed linear-probing table of
//! `u64` slots (upper 32 bits: hash; lower 32 bits: weak object reference), rehashed at 75% load:
//!
//! - `0`: unused slot, terminates probing.
//! - Non-zero hash with cleared reference: tombstone from a collected string; probes continue and
//!   insertions reuse it.
//!
//! ## Allocation
//!
//! New flat strings up to [`BUILD`] words are assembled on the stack and looked up in the intern
//! table before allocating. Longer flat strings allocate an out-of-arena [`Store`] wrapped in an
//! [`Extern`] view. Hash seeds are fixed per arena (and preserved across images), so cached hashes
//! remain valid.

pub use ragwort_common_string::*;

pub use crate::gc::Error;
use std::cell::Cell;
use std::marker::PhantomData;

use crate::gc::{Gc, INLINE_STRING, Meter, Metered, Mutation, Slots, TAG, Unmetered, Value, slot};
use crate::bytevector::{AnyBytevector, Bytevectors};
use crate::gc::{FrozenRef, ScratchVec};
use crate::objects::{InternSlots, InternSlotsFields};
pub use crate::store::Store;
use crate::store::{STORE_MAX, range_of, range_word, shares};
use crate::symbol::Symbols;

#[cfg(test)]
#[path = "tests/strings.rs"]
mod tests;

crate::gc::objects! {
    /// GC-allocated string object types.
    pub kind Text after crate::gc::table::Containers;

    /// Flat UTF-8 string packed 8 bytes per `u64` item; `chars` packs char count, trailing unused bytes, interned flag, and hash. See [module docs](self).
    pub struct Flat { chars: u64 } items u64
    /// Concatenation of two non-empty strings (`left`, `right`). `info` packs byte length (low 48 bits) and depth (high 8 bits).
    /// When `right == #f`, the rope forwards to `left` (either a flattened copy or an existing interned string).
    /// `reads` packs indexed read count, interned flag, and hash. See [module docs](self).
    pub struct Rope { left: Value, right: Value, info: u64, chars: u64, reads: u64 }
    /// Flat UTF-8 view into an out-of-arena `owner` [`Store`]. `hash` packs char count, interned flag, and hash;
    /// `range` packs `(start << 32) | len`. See [module docs](self).
    /// `host` is the number that the host gave the store's text, or 0. A host that reads memory finds its own text by it,
    /// since the store itself is out of its reach.
    pub struct Extern { owner: Frozen<Store>, hash: u64, range: u64, host: u64 }
}

/// Maximum byte length of a flat string (bounded by [`Extern`]'s 31-bit start/len/char fields).
pub const FLAT_MAX: usize = STORE_MAX;

/// Mask for the character count in `Flat`'s `chars` word.
pub(crate) const COUNT: u64 = (1 << 28) - 1;
/// Mask for `chars + 1` in `Extern`'s `hash` word (`0` means uncounted).
pub(crate) const COUNTED: u64 = (1 << 31) - 1;
/// Low 32-bit mask (everything except the cached hash).
const LOW: u64 = (1 << 32) - 1;
/// Bit shift for the 3-bit trailing unused-byte count in `Flat`'s `chars` word.
pub(crate) const UNUSED_SHIFT: u32 = 28;
/// Mask for char count and unused-byte count in `Flat`'s `chars` word.
const SHAPE: u64 = (1 << 31) - 1;
/// Mask for the indexed read count in `Rope`'s `reads` word.
const READS: u64 = (1 << 31) - 1;
/// Bit flag marking an interned string in `Flat::chars`, `Rope::reads`, or `Extern::hash`.
const INTERNED: u64 = 1 << 31;
/// Bit shift for the cached 32-bit hash.
const HASH_SHIFT: u32 = 32;
/// Bit shift for rope depth in `Rope`'s `info` word.
const DEPTH_SHIFT: u32 = 56;
/// Stack buffer size (in `u64` words) for building and deduplicating flat strings before allocation.
pub const BUILD: usize = 64;
/// Smaller stack buffer size (in `u64` words) to avoid zeroing [`BUILD`] words for short strings.
const BUILD_SHORT: usize = 8;
/// Minimum slot count for the intern table array.
const MIN_SLOTS: usize = 8;

/// External strings shorter than this byte threshold are copied into the arena instead of wrapped in a [`Store`].
pub const COPY_EXTERNAL: usize = 64;

/// Maximum UTF-8 byte length stored inline in the immediate value word (no allocation, inherently interned).
pub const INLINE_BYTES: usize = 7;

#[inline]
fn is_inline(value: Value<'_>) -> bool {
    value.to_bits() & TAG == INLINE_STRING
}

/// Bit shift of an inline string's byte count, 4 bits above its tag.
pub(crate) const INLINE_LEN_SHIFT: u32 = 4;
/// Bit shift of an inline string's bytes, little-endian above its byte count.
pub(crate) const INLINE_BYTES_SHIFT: u32 = 8;

#[inline]
fn inline_value<'gc>(units: Inline) -> Value<'gc> {
    Value::from_bits(units.word() << INLINE_BYTES_SHIFT | (units.len() as u64) << INLINE_LEN_SHIFT | INLINE_STRING)
}

#[inline]
fn inline_units(value: Value<'_>) -> Inline {
    let word = value.to_bits();
    Inline::new(word >> INLINE_BYTES_SHIFT, (word >> INLINE_LEN_SHIFT & 0xF) as usize)
}

/// A flat string, a [`Rope`] or an [`Extern`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Str<'gc>(Value<'gc>);

impl<'gc> Str<'gc> {
    pub fn value(self) -> Value<'gc> {
        self.0
    }
}

/// The arena as a [`Host`] for `ragwort-common-string`.
#[derive(Clone, Copy)]
pub struct Strings<'a, 'gc, M = Metered> {
    pub(crate) mc: &'a Mutation<'gc>,
    meter: PhantomData<M>,
}

impl<'a, 'gc> Strings<'a, 'gc> {
    /// Returns about the bytes that a new string of `bytes` bytes of UTF-8 takes from the budget, whether its text is
    /// stored in the arena or outside it.
    pub const fn room(bytes: usize) -> usize {
        // Text outside the arena costs its bytes and a little more, so the words of the text and of a few headers bound both.
        crate::gc::room_for_words(bytes.div_ceil(8).saturating_add(8))
    }

    pub fn new(mc: &'a Mutation<'gc>) -> Self {
        Self { mc, meter: PhantomData }
    }
}

impl<'a, 'gc> Strings<'a, 'gc, Unmetered> {
    /// Returns the arena as a host whose work is not counted against the allowance. See [`Unmetered`].
    pub fn unmetered(mc: &'a Mutation<'gc>) -> Self {
        Self { mc, meter: PhantomData }
    }
}

impl<'a, 'gc, M: Meter> Strings<'a, 'gc, M> {
    pub fn mutation(&self) -> &'a Mutation<'gc> {
        self.mc
    }

    /// Wraps immutable external UTF-8 `text` (such as [`ExternalText`]) without copying if >= 64 bytes; shorter strings are copied into the arena.
    pub fn external(&self, text: impl External) -> Result<Str<'gc>, Error> {
        let bytes = text.text().len();
        check_external(text.text())?;
        if bytes < COPY_EXTERNAL {
            return from_str(self, text.text());
        }
        if bytes > FLAT_MAX {
            return Err(StrError::TooLong.into());
        }
        let store = self.mc.frozen_owning(Store::Text(Box::new(text)), bytes)?;
        self.view_of(store, 0, bytes, None, 0)
    }

    /// Wraps `text`, whose length and character count the host gives, without reading it, so text that is read on first use
    /// stays unread until an operation needs it. Unlike [`Strings::external`], short text is wrapped too. `host` is the number
    /// that the host gave the text, which [`Strings::host_of`] returns; 0 gives it none.
    pub fn external_counted(&self, text: impl External, chars: usize, host: u64) -> Result<Str<'gc>, Error> {
        let bytes = text.len();
        if bytes > FLAT_MAX {
            return Err(StrError::TooLong.into());
        }
        // UTF-8 takes one to four bytes for each character.
        if chars > bytes || bytes > chars.saturating_mul(4) {
            return Err(StrError::NotUtf8.into());
        }
        let store = self.mc.frozen_owning(Store::Text(Box::new(text)), bytes)?;
        self.view_of(store, 0, bytes, Some(chars), host)
    }

    /// Returns the number that the host gave the text that `string` is a view of, with the start and length of the view in
    /// bytes, as a host that reads memory finds them. Returns `None` for a string without one.
    pub fn host_of(&self, string: Str<'gc>) -> Option<(u64, usize, usize)> {
        let mc = self.mc;
        match Text::of(string.0) {
            Some(Text::Extern(external)) if external.host(mc) != 0 => {
                let (start, len) = range_of(external.range(mc));
                Some((external.host(mc), start, len))
            }
            Some(Text::Rope(rope)) if rope.right(mc) == Value::FALSE => self.host_of(Str(rope.left(mc))),
            _ => None,
        }
    }

    /// Returns the host's text that `string` is a view of, with the start and length of the view in bytes. Returns `None` for a
    /// string that the arena keeps.
    pub fn external_of(&self, string: Str<'gc>) -> Option<(&'gc dyn External, usize, usize)> {
        let mc = self.mc;
        match Text::of(string.0) {
            Some(Text::Extern(external)) => {
                let (start, len) = range_of(external.range(mc));
                Some((external.owner(mc)?.external()?, start, len))
            }
            Some(Text::Rope(rope)) if rope.right(mc) == Value::FALSE => self.external_of(Str(rope.left(mc))),
            _ => None,
        }
    }

    /// Returns the [`Info`] of an [`Extern`] view whose characters are counted, without reading its text.
    fn counted_info(&self, external: Gc<'gc, Extern>) -> Option<Info> {
        let word = external.hash(self.mc);
        if word & COUNTED == 0 {
            return None;
        }
        let (_, bytes) = range_of(external.range(self.mc));
        Some(Info { bytes, chars: (word & COUNTED) as usize - 1, depth: 0 })
    }

    /// Creates an [`Extern`] view of `store[start..start + len]`, optionally recording a known `chars` count. `host` is the
    /// number that the host gave the store's text, or 0.
    fn view_of(&self, store: FrozenRef<'gc, Store>, start: usize, len: usize, chars: Option<usize>, host: u64) -> Result<Str<'gc>, Error> {
        let counted = chars.map_or(0, |chars| chars as u64 + 1);
        Ok(Str(Value::object(self.mc, Extern::new(self.mc, store, counted, range_word(start, len), host)?)))
    }

    /// Converts `bytevector[start..end]` to a string, failing with [`StrError::NotUtf8`] if invalid UTF-8.
    /// Shares the underlying store without copying when `bytevector` is external and the slice is large enough.
    pub fn from_utf8_of(&self, bytevector: AnyBytevector<'gc>, start: usize, end: usize) -> Result<Str<'gc>, Error> {
        if let AnyBytevector::External(external) = bytevector
            && let Some((store, from, whole)) = external.store(self.mc)
            && shares(end - start, whole)
        {
            let part = bytevector.bytes(self.mc, start, end);
            let text = std::str::from_utf8(&part).map_err(|_| StrError::NotUtf8)?;
            return self.view_of(store, from + start, end - start, Some(text.chars().count()), 0);
        }
        from_utf8(self, &bytevector.bytes(self.mc, start, end))
    }

    /// Borrows `string` as `&'gc str` without copying if it is an [`Extern`] view; returns `None` for arena-packed strings (use [`to_string`] or [`append_utf8`]).
    pub fn as_str(&self, string: Str<'gc>) -> Option<&'gc str> {
        match Text::of(string.0) {
            Some(Text::Extern(external)) => {
                let (start, len) = range_of(external.range(self.mc));
                external.owner(self.mc)?.text(start..start + len)
            }
            _ => None,
        }
    }

    pub fn is_external(&self, string: Str<'gc>) -> bool {
        matches!(Text::of(string.0), Some(Text::Extern(_)))
    }

    /// Downcasts `value` to a [`Str`] by inspecting only its value-word tag and type number.
    #[inline]
    pub fn string(&self, value: Value<'gc>) -> Option<Str<'gc>> {
        if is_inline(value) || Text::of(value).is_some() {
            Some(Str(value))
        } else {
            None
        }
    }

    /// Returns a non-zero 32-bit hash of `string` seeded with the arena's hash seed.
    /// Heap-allocated strings cache the result; inline strings are hashed on the fly, and ropes are hashed without flattening.
    #[inline]
    pub fn hash(&self, string: Str<'gc>) -> Result<u32, Error> {
        let mc = self.mc;
        let kept = match Text::of(string.0) {
            Some(Text::Flat(flat)) => flat.chars(mc) >> HASH_SHIFT,
            Some(Text::Rope(rope)) => rope.reads(mc) >> HASH_SHIFT,
            Some(Text::Extern(external)) => external.hash(mc) >> HASH_SHIFT,
            None => 0,
        };
        if kept != 0 {
            return Ok(kept as u32);
        }
        self.hash_anew(string)
    }

    /// Computes and caches the hash of `string`.
    #[inline(never)]
    fn hash_anew(&self, string: Str<'gc>) -> Result<u32, Error> {
        let mc = self.mc;
        let seed = Symbols::of_arena(mc)?.seed(mc);
        let hash = u64::from(narrowed(ragwort_common_string::hash(self, string, seed)?));
        match Text::of(string.0) {
            Some(Text::Flat(flat)) => flat.set_chars(mc, flat.chars(mc) & (SHAPE | INTERNED) | hash << HASH_SHIFT),
            Some(Text::Rope(rope)) => rope.set_reads(mc, rope.reads(mc) & (READS | INTERNED) | hash << HASH_SHIFT),
            Some(Text::Extern(external)) => external.set_hash(mc, external.hash(mc) & LOW | hash << HASH_SHIFT),
            None => {}
        }
        Ok(hash as u32)
    }

    /// Returns the canonical interned string for `string`, registering it without copying if needed. See [module docs](self).
    pub fn intern(&self, string: Str<'gc>) -> Result<Str<'gc>, Error> {
        match Text::of(string.0) {
            // Flat objects are interned on creation.
            Some(Text::Flat(_)) => Ok(string),
            Some(Text::Rope(rope)) => self.intern_rope(rope, string),
            Some(Text::Extern(external)) => self.intern_extern(external, string),
            // Inline strings are inherently interned.
            None => Ok(string),
        }
    }

    /// Looks up the canonical interned string for `string` without registering or mutating it.
    pub fn interned(&self, string: Str<'gc>) -> Result<Option<Str<'gc>>, Error> {
        if let Some(known) = self.known(string) {
            return Ok(Some(known));
        }
        let hash = self.hash(string)?;
        for candidate in Probe::new(self.mc, Symbols::of_arena(self.mc)?, hash) {
            if same_chars(self, candidate, string)? {
                return Ok(Some(candidate));
            }
        }
        Ok(None)
    }

    /// Returns whether `string` is the canonical interned instance for its text (always `true` for inline strings).
    #[inline]
    pub fn is_interned(&self, string: Str<'gc>) -> bool {
        let mc = self.mc;
        match Text::of(string.0) {
            Some(Text::Flat(flat)) => flat.chars(mc) & INTERNED != 0,
            Some(Text::Rope(rope)) => rope.reads(mc) & INTERNED != 0,
            Some(Text::Extern(external)) => external.hash(mc) & INTERNED != 0,
            None => true,
        }
    }

    /// Interns `rope` in place, or forwards it to an existing interned match.
    fn intern_rope(&self, rope: Gc<'gc, Rope>, string: Str<'gc>) -> Result<Str<'gc>, Error> {
        let mc = self.mc;
        if let Some(known) = self.known(string) {
            return Ok(known);
        }
        let hash = self.hash(string)?;
        let symbols = Symbols::of_arena(mc)?;
        let mut probe = Probe::new(mc, symbols, hash);
        for candidate in probe.by_ref() {
            if same_chars(self, candidate, string)? {
                // Only forward if doing so does not increase depth, preserving balance of enclosing ropes.
                if self.depth(candidate) <= (rope.info(mc) >> DEPTH_SHIFT) as u8 {
                    self.flattened(string, candidate);
                }
                return Ok(candidate);
            }
        }
        self.insert(symbols, &probe, string)?;
        rope.set_reads(mc, rope.reads(mc) | INTERNED);
        Ok(string)
    }

    /// Interns `external` in place, or deduplicates its store backing against an existing interned view.
    fn intern_extern(&self, external: Gc<'gc, Extern>, string: Str<'gc>) -> Result<Str<'gc>, Error> {
        let mc = self.mc;
        if external.hash(mc) & INTERNED != 0 {
            return Ok(string);
        }
        let hash = self.hash(string)?;
        let symbols = Symbols::of_arena(mc)?;
        let mut probe = Probe::new(mc, symbols, hash);
        for candidate in probe.by_ref() {
            let held = match Text::of(candidate.0) {
                Some(Text::Extern(held)) => Some(held),
                _ => None,
            };
            // Fast path: identical store and byte range guarantees equal text.
            if let Some(held) = held
                && same_part(mc, held, external)
            {
                return Ok(candidate);
            }
            if same_chars(self, candidate, string)? {
                if let Some(held) = held
                    && let Some(store) = held.frozen_ref(mc, Extern::OWNER)
                {
                    external.set_owner(mc, store);
                    external.set_range(mc, held.range(mc));
                    external.set_host(mc, held.host(mc));
                }
                return Ok(candidate);
            }
        }
        self.insert(symbols, &probe, string)?;
        external.set_hash(mc, external.hash(mc) | INTERNED);
        Ok(string)
    }

    /// Returns the rope depth of `string` (`0` for flat strings and forwarded flat ropes).
    fn depth(&self, string: Str<'gc>) -> u8 {
        match self.view(string) {
            StrView::Flat { .. } => 0,
            StrView::Rope { info, .. } => info.depth,
        }
    }

    /// Returns a zero-copy view of `string[start..end]` if `string` is backed by a [`Store`] and the slice is large enough to share.
    fn shared(&self, string: Str<'gc>, start: usize, end: usize, chars: Option<usize>) -> Result<Option<Str<'gc>>, Error> {
        let Some((store, from, whole, host)) = self.store_of(string) else { return Ok(None) };
        if !shares(end - start, whole) {
            return Ok(None);
        }
        self.view_of(store, from + start, end - start, chars, host).map(Some)
    }

    /// Returns `(store, start_offset, store_byte_len, host)` if `string` is backed by a [`Store`]. `host` is the number that
    /// the host gave the store's text, or 0.
    fn store_of(&self, string: Str<'gc>) -> Option<(FrozenRef<'gc, Store>, usize, usize, u64)> {
        let mc = self.mc;
        match Text::of(string.0) {
            Some(Text::Extern(external)) => {
                Some((external.frozen_ref(mc, Extern::OWNER)?, range_of(external.range(mc)).0, external.owner(mc)?.len(), external.host(mc)))
            }
            // Follow forwarded ropes to their backing string.
            Some(Text::Rope(rope)) if rope.right(mc) == Value::FALSE => self.store_of(Str(rope.left(mc))),
            _ => None,
        }
    }

    /// Returns the UTF-8 bytes of `string[start..end]` as a read-only bytevector, sharing the backing store when possible.
    pub fn utf8_of(&self, string: Str<'gc>, start: usize, end: usize) -> Result<AnyBytevector<'gc>, Error> {
        let mc = self.mc;
        if let Some((store, from, whole, _)) = self.store_of(string)
            && shares(end - start, whole)
        {
            return Ok(Bytevectors::new(mc).view(store, from + start, end - start)?);
        }
        let mut bytes = ScratchVec::new(mc);
        bytes.extend_with(end - start, 0)?;
        copy_bytes(self, string, start, end, &mut bytes);
        Ok(Bytevectors::new(mc).immutable_from_slice(&bytes)?)
    }

    /// Looks up the stack-built flat string in `built` and returns the existing interned match, or allocates and interns a new [`Flat`] object.
    fn settle(&self, built: &[Cell<u64>], bytes: usize, shape: u64) -> Result<Str<'gc>, Error> {
        let mc = self.mc;
        let symbols = Symbols::of_arena(mc)?;
        let units = Units::Packed(Packed::new(built, bytes));
        let hash = narrowed(hash_units(units, symbols.seed(mc)));
        let mut probe = Probe::new(mc, symbols, hash);
        for candidate in probe.by_ref() {
            // Strings within `BUILD` words are never ropes, only `Flat` or `Extern`.
            match Text::of(candidate.0) {
                Some(Text::Extern(_)) => {
                    let StrView::Flat { units: held, .. } = self.view(candidate) else { continue };
                    if held.len() == bytes && held.equal(units) {
                        return Ok(candidate);
                    }
                }
                // Trailing unused bytes in the last word are zeroed in both, so word-wise equality suffices.
                Some(Text::Flat(held)) => {
                    let words = held.items(mc).words();
                    if held.chars(mc) & SHAPE == shape && words.len() == built.len() && words.iter().zip(built).all(|(word, new)| word.get() == new.get()) {
                        return Ok(candidate);
                    }
                }
                _ => {}
            }
        }
        let object = mc.alloc_zeroed::<Flat, 1>([shape | INTERNED | u64::from(hash) << HASH_SHIFT], built.len())?;
        for (word, new) in object.items(mc).words().iter().zip(built) {
            word.set(new.get());
        }
        let string = Str(Value::object(mc, object));
        self.insert(symbols, &probe, string)?;
        Ok(string)
    }

    /// Inserts `string` into the intern table at `probe`'s free slot, growing and rehashing if load would exceed 75%.
    fn insert(&self, symbols: Symbols<'gc>, probe: &Probe<'gc>, string: Str<'gc>) -> Result<(), Error> {
        let mc = self.mc;
        let used = symbols.strings_used(mc);
        // Tombstones can always be reused; fresh slots are only used while load stays <= 75%.
        if let (Some(slots), Some(index)) = (probe.slots, probe.free)
            && (!probe.fresh || (used + 1) * 4 <= slots.len() * 3)
        {
            slots.set(mc, index, (Some(string.0), probe.hash));
            if probe.fresh {
                symbols.count_string(mc);
            }
            return Ok(());
        }
        // Rehash live entries into a new array at <= 50% load.
        let mut living = 0;
        if let Some(old) = probe.slots {
            for index in 0..old.len() {
                living += usize::from(old.get(index).0.is_some());
            }
        }
        let len = (2 * (living + 1)).next_power_of_two().max(MIN_SLOTS);
        let array = InternSlots::new(mc, len, (None, 0))?;
        let slots = array.items(mc);
        if let Some(old) = probe.slots {
            for index in 0..old.len() {
                if let (Some(held), hash) = old.get(index) {
                    place(mc, slots, hash, held);
                }
            }
        }
        place(mc, slots, probe.hash, string.0);
        symbols.set_strings(mc, array, living + 1);
        Ok(())
    }

    /// Returns whether `string` is a heap-allocated [`Flat`] object.
    pub(crate) fn is_object(&self, string: Str<'gc>) -> bool {
        matches!(Text::of(string.0), Some(Text::Flat(_)))
    }

    /// Returns the number of live interned string objects (for tests).
    #[cfg(test)]
    fn interned_count(&self) -> usize {
        let Some(slots) = Probe::new(self.mc, Symbols::of_arena(self.mc).expect("an intern table"), 1).slots else { return 0 };
        (0..slots.len()).filter(|&index| slots.get(index).0.is_some()).count()
    }
}

/// Linear probe iterator over intern-table entries matching `hash`.
/// After exhaustion, `free` holds the first reusable tombstone or empty slot encountered.
struct Probe<'gc> {
    slots: Option<Slots<'gc, slot::Tagged>>,
    hash: u32,
    at: usize,
    left: usize,
    free: Option<usize>,
    /// True if `free` is a never-used slot (consumes load factor) rather than a tombstone.
    fresh: bool,
}

impl<'gc> Probe<'gc> {
    #[inline]
    fn new(mc: &Mutation<'gc>, symbols: Symbols<'gc>, hash: u32) -> Self {
        let slots = symbols.strings(mc).map(|array| array.items(mc));
        let len = slots.map_or(0, |slots| slots.len());
        Self { slots, hash, at: hash as usize & len.wrapping_sub(1), left: len, free: None, fresh: false }
    }
}

impl<'gc> Iterator for Probe<'gc> {
    type Item = Str<'gc>;

    #[inline]
    fn next(&mut self) -> Option<Str<'gc>> {
        let slots = self.slots?;
        let mask = slots.len().wrapping_sub(1);
        while self.left > 0 {
            let index = self.at;
            self.at = (index + 1) & mask;
            self.left -= 1;
            match slots.get(index) {
                (Some(held), hash) if hash == self.hash => return Some(Str(held)),
                (Some(_), _) => {}
                // A slot that was never used ends the search.
                (None, 0) => {
                    if self.free.is_none() {
                        (self.free, self.fresh) = (Some(index), true);
                    }
                    self.left = 0;
                }
                // The string of this slot has died. The slot can be taken, and the search goes on.
                (None, _) => self.free = self.free.or(Some(index)),
            }
        }
        None
    }
}

/// Inserts `object` into the first empty slot of a fresh intern-table array `slots`.
fn place<'gc>(mc: &Mutation<'gc>, slots: Slots<'gc, slot::Tagged>, hash: u32, object: Value<'gc>) {
    let mask = slots.len().wrapping_sub(1);
    let mut at = hash as usize & mask;
    for _ in 0..slots.len() {
        if slots.get(at) == (None, 0) {
            slots.set(mc, at, (Some(object), hash));
            return;
        }
        at = (at + 1) & mask;
    }
}

/// Narrows `hash` to a non-zero `u32` (`0` is reserved for uncomputed hashes).
#[inline]
fn narrowed(hash: u64) -> u32 {
    (hash as u32).max(1)
}

impl<'gc, M: Meter> Strings<'_, 'gc, M> {
    /// Out-of-line [`Host::view`] slow path for ropes and external strings so flat views stay inline.
    #[inline(never)]
    fn view_rest(&self, string: Str<'gc>) -> StrView<'_, Str<'gc>> {
        let mc = self.mc;
        match Text::of(string.0) {
            Some(Text::Rope(rope)) => {
                // Forwarded rope (`right == #f`).
                let right = rope.right(mc);
                if right == Value::FALSE {
                    return self.view(Str(rope.left(mc)));
                }
                StrView::Rope { left: Str(rope.left(mc)), right: Str(right), info: rope_info(mc, rope), flat: None }
            }
            Some(Text::Extern(external)) => {
                let (start, len) = range_of(external.range(mc));
                let bytes = external.owner(mc).and_then(|store| store.bytes().get(start..start + len)).unwrap_or(&[]);
                let units = Units::Slice(bytes);
                // Count characters lazily on first view rather than on external creation.
                let word = external.hash(mc);
                let chars = if word & COUNTED == 0 {
                    let chars = units.count_chars();
                    external.set_hash(mc, word | (chars as u64 + 1).min(COUNTED));
                    chars
                } else {
                    (word & COUNTED) as usize - 1
                };
                StrView::Flat { units, chars }
            }
            _ => panic!("strings are flat, ropes or external"),
        }
    }
}

/// Returns whether `first` and `second` reference the exact same byte range of the same [`Store`].
fn same_part<'gc>(mc: &Mutation<'gc>, first: Gc<'gc, Extern>, second: Gc<'gc, Extern>) -> bool {
    let stores = (first.frozen_ref(mc, Extern::OWNER).map(FrozenRef::to_word), second.frozen_ref(mc, Extern::OWNER).map(FrozenRef::to_word));
    stores.0.is_some() && stores.0 == stores.1 && first.range(mc) == second.range(mc)
}

/// Reads the [`Info`] of a non-forwarded [`Rope`].
#[inline]
fn rope_info<'gc>(mc: &Mutation<'gc>, rope: Gc<'gc, Rope>) -> Info {
    let word = rope.info(mc);
    Info { bytes: (word & MAX_LEN as u64) as usize, chars: rope.chars(mc) as usize, depth: (word >> DEPTH_SHIFT) as u8 }
}

impl<'gc, M: Meter> Host for Strings<'_, 'gc, M> {
    type Str = Str<'gc>;
    type Error = Error;

    #[inline(always)]
    fn view(&self, string: Str<'gc>) -> StrView<'_, Str<'gc>> {
        let mc = self.mc;
        match Text::of(string.0) {
            Some(Text::Flat(flat)) => {
                let (word, words) = (flat.chars(mc), flat.items(mc).words());
                let bytes = (words.len() * 8).saturating_sub((word >> UNUSED_SHIFT & 7) as usize);
                StrView::Flat { units: Units::Packed(Packed::new(words, bytes)), chars: (word & COUNT) as usize }
            }
            None => {
                debug_assert!(is_inline(string.0), "a string that's no object is inline");
                let inline = inline_units(string.0);
                StrView::Flat { units: Units::Inline(inline), chars: inline.chars() }
            }
            _ => self.view_rest(string),
        }
    }

    #[inline(always)]
    fn info(&self, string: Str<'gc>) -> Info {
        match Text::of(string.0) {
            // Read non-forwarded rope metadata directly without constructing a full view.
            Some(Text::Rope(rope)) if rope.right(self.mc) != Value::FALSE => return rope_info(self.mc, rope),
            // A counted external view answers without its text, which may not be read yet.
            Some(Text::Extern(external)) => {
                if let Some(info) = self.counted_info(external) {
                    return info;
                }
            }
            _ => {}
        }
        match self.view(string) {
            StrView::Flat { units, chars } => Info { bytes: units.len(), chars, depth: 0 },
            StrView::Rope { info, .. } => info,
        }
    }

    #[inline]
    fn known_info(&self, string: Str<'gc>) -> Option<Info> {
        let Some(Text::Extern(external)) = Text::of(string.0) else { return None };
        self.counted_info(external)
    }

    fn flat(&self, bytes: usize, chars: usize, init: impl FnOnce(UnitsMut<'_>)) -> Result<Str<'gc>, Error> {
        if bytes <= INLINE_BYTES {
            return Ok(Str(inline_value(Inline::filled(bytes, init))));
        }
        if bytes > FLAT_MAX {
            return Err(StrError::TooLong.into());
        }
        let mc = self.mc;
        let words = bytes.div_ceil(8);
        let shape = chars as u64 | ((words * 8 - bytes) as u64) << UNUSED_SHIFT;
        // Assemble short strings on the stack and deduplicate before allocating.
        if words <= BUILD {
            let (short, long);
            let built = if words <= BUILD_SHORT {
                short = [const { Cell::new(0) }; BUILD_SHORT];
                &short[..words]
            } else {
                long = [const { Cell::new(0) }; BUILD];
                &long[..words]
            };
            init(UnitsMut::Packed(PackedMut::new(built, bytes)));
            return self.settle(built, bytes, shape);
        }
        // Long strings allocate an out-of-arena `Store` and are interned lazily.
        mc.ensure(bytes)?;
        let mut buffer = vec![0; bytes];
        init(UnitsMut::Slice(&mut buffer));
        let store = mc.frozen_owning(Store::Owned(buffer.into_boxed_slice()), bytes)?;
        self.view_of(store, 0, bytes, Some(chars), 0)
    }

    fn slice(&self, string: Str<'gc>, start: usize, end: usize, chars: Option<usize>) -> Result<Option<Str<'gc>>, Error> {
        self.shared(string, start, end, chars)
    }

    #[inline]
    fn known(&self, string: Str<'gc>) -> Option<Str<'gc>> {
        let mc = self.mc;
        match Text::of(string.0) {
            Some(Text::Flat(flat)) => if flat.chars(mc) & INTERNED != 0 {
                Some(string)
            } else {
                None
            },
            // A rope may be interned itself, or forward to an interned string (its flattened copy is not interned).
            Some(Text::Rope(rope)) => {
                if rope.reads(mc) & INTERNED != 0 {
                    return Some(string);
                }
                if rope.right(mc) != Value::FALSE {
                    return None;
                }
                self.known(Str(rope.left(mc)))
            }
            Some(Text::Extern(external)) => if external.hash(mc) & INTERNED != 0 {
                Some(string)
            } else {
                None
            },
            None => Some(string),
        }
    }

    fn canonical(&self, string: Str<'gc>) -> Result<Option<Str<'gc>>, Error> {
        self.intern(string).map(Some)
    }

    fn rope(&self, left: Str<'gc>, right: Str<'gc>, info: Info) -> Result<Str<'gc>, Error> {
        let rope = Rope::new(self.mc, left.0, right.0, info.bytes as u64 | u64::from(info.depth) << DEPTH_SHIFT, info.chars as u64, 0)?;
        Ok(Str(Value::object(self.mc, rope)))
    }

    fn flattened(&self, rope: Str<'gc>, flat: Str<'gc>) {
        // Skip self-forwarding if `rope` was already interned and returned as `flat`.
        if rope == flat {
            return;
        }
        if let Some(Text::Rope(object)) = Text::of(rope.0) {
            // Forward `rope` to `flat` and drop its child references.
            object.set_left(self.mc, flat.0);
            object.set_right(self.mc, Value::FALSE);
        }
    }

    fn count_read(&self, rope: Str<'gc>) -> u64 {
        let Some(Text::Rope(object)) = Text::of(rope.0) else { return 0 };
        let word = object.reads(self.mc);
        let reads = ((word & READS) + 1).min(READS);
        object.set_reads(self.mc, word & !READS | reads);
        reads
    }

    #[inline]
    fn charge(&self, work: u64) -> Result<(), Error> {
        Ok(M::spend(self.mc, work)?)
    }
}
