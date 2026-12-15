//! Crate-private GC object definitions backing public views. Keeping them private prevents
//! external mutation of immutable types like pairs and literal vectors.

use std::cell::RefCell;

use crate::bytevector::ExternalBufferMut;
use crate::store::Store;
use crate::external::Held;
use crate::table::Hosted;
use crate::vector::HostedVector;
use crate::gc::table::TableHead;

crate::gc::objects! {
    /// Object types in this module (strings and numbers live in their own groups).
    pub(crate) kind Data after crate::num::Numbers;

    /// Symbol: `name` is a flat string; `hash` is its name hash, or a tag + unique ID for uninterned symbols (see [`crate::symbol::Symbols::unique`]).
    pub(crate) struct Sym { name: Value, hash: u64 }
    /// Per-arena interning and metadata root:
    /// - `seed`: hash seed; `table`/`keywords`: weak symbol and keyword tables; `shapes`: lazily created root table shape.
    /// - `strings`: weak string-interning slots (created lazily); `used`: occupied + dead slot count.
    /// - `uniques`: counter for uninterned symbol IDs; `kept`: VM-reserved slot (initially void).
    pub(crate) struct Interned { seed: u64, table: Member<TableHead>, keywords: Member<TableHead>, shapes: Member<TableShape>, strings: Member<InternSlots>, used: u64, uniques: u64, kept: Value }
    /// Weak string-interning slots: lower 32 bits hold a weak string index, upper 32 bits hold its hash.
    pub(crate) struct InternSlots {} items Tagged
    /// Keyword (`#:name`) wrapping its [`Sym`].
    pub(crate) struct Keyword { symbol: Member<Sym> }
    /// Cons pair (`length` is the proper-list length starting here, or `0` if improper).
    pub(crate) struct Pair { head: Value, tail: Value, length: u64 }
    pub(crate) struct Vector {} items Value
    pub(crate) struct ImmutableVector {} items Value
    /// Bytevector of `bytes` bytes, packed 8 bytes per little-endian `u64` word.
    pub(crate) struct Bytevector { bytes: u64 } items u64
    pub(crate) struct ImmutableBytevector { bytes: u64 } items u64
    /// Read-only external bytevector viewing a slice of `owner` (`bytes` packs `(start << 32) | len`).
    pub(crate) struct ExternBytevector { bytes: u64, owner: Frozen<Store> }
    /// Mutable external bytevector backed by a host `buffer` of fixed length `bytes`.
    pub(crate) struct ExternMutBytevector { bytes: u64, buffer: Frozen<RefCell<Box<dyn ExternalBufferMut>>> }
    /// Raw source bytes (encoding-agnostic).
    pub(crate) struct SyntaxText { bytes: Frozen<Box<[u8]>> }
    /// Source metadata: `name`, weak `text` (alive while held by a [`Session`]), byte `size`, and 0-based `lines` start offsets.
    pub(crate) struct SyntaxSource { name: Member<SyntaxText>, text: Weak<SyntaxText>, size: u64, lines: Frozen<Box<[u32]>> }
    /// Keeps a [`SyntaxSource`] and its [`SyntaxText`] alive together.
    pub(crate) struct Session { source: Member<SyntaxSource>, text: Member<SyntaxText> }
    /// Unique hygiene scope token.
    pub(crate) struct SyntaxScope {}
    /// Identifier scope set.
    pub(crate) struct SyntaxContext {} items Value
    /// `span` packs `(end << 32) | start` byte offsets.
    pub(crate) struct SyntaxOrigin { source: Member<SyntaxSource>, span: u64, parent: Member<SyntaxOrigin> }
    pub(crate) struct SyntaxMeta { kind: u32, context: Member<SyntaxContext>, origin: Member<SyntaxOrigin> }
    /// `binding` is `#f` if unbound.
    pub(crate) struct Syntax { datum: Value, source: Member<SyntaxSource>, span: u64, meta: Member<SyntaxMeta>, binding: Value }
    /// Reference to a host-typed value (`payload` dropped when unreachable; `kept` stays alive with this object).
    pub(crate) struct External { kept: Value, payload: Frozen<Held> }
    /// Hash table. In map mode (`shape == None`): `pairs` holds insertion-ordered entries, `index` maps hashes to entries,
    /// `live` counts live entries, `used` counts occupied + tombstone slots, `seed` seeds hashes, and `epoch` tracks GC moves (`u64::MAX` if no identity-hashed keys).
    ///
    /// In shape mode (`shape != None`): `index` is unused and `pairs` stores one value per shape slot (`Value::BROKEN` if absent).
    ///
    /// `meta` is the table's meta table, or `#f`.
    pub(crate) struct Table { index: Member<TableIndex>, pairs: Member<TableEntries>, live: u64, used: u64, seed: u64, epoch: u64, shape: Member<TableShape>, meta: Value }
    /// Host-backed vector of `count` elements. `memo` lazily caches read elements (flat vector if short, chunked if long; see `ExternVector::remembered`).
    /// `limit` caps the plain elements cached, whose indices `ring` lists from `next` (see [`crate::cache`]).
    pub(crate) struct ExternVector { count: u64, writable: bool, memo: Member<Vector>, limit: u64, ring: Member<Vector>, next: u64, host: Frozen<RefCell<Box<dyn HostedVector>>> }
    /// Host-backed table. Lazily caches reads in `memo` (unshaped) or `fields` (shaped via `shape`), and caches iteration order in `walk` until the next write.
    /// `limit` caps the plain values cached, `plain` counts them, and `cursor` is the cache entry where the search for the oldest one starts (see [`crate::cache`]).
    pub(crate) struct ExternTable { memo: Member<Table>, fields: Member<TableRecord>, walk: Member<TableEntries>, shape: Member<TableShape>, writable: bool, meta: Value, limit: u64, cursor: u64, plain: u64, host: Frozen<RefCell<Box<dyn Hosted>>> }
    /// Compact shaped table storing values inline in `shape` key order (`Value::BROKEN` for absent keys; `live` counts present keys).
    /// Adding a key outside `shape` migrates entries to `own` and clears `shape`. The meta table is in `shape` (a meta twin), or in `own`.
    pub(crate) struct TableRecord { shape: Member<TableShape>, own: Member<Table>, live: u64 } items Value
    /// Shared key layout for shaped tables: first `count` keys in `pairs` (with unused value slots) and hash `index` with `seed`.
    ///
    /// Forms a tree via `parent`/`key` and weak `children` (`listed` entries, optionally indexed by `links`).
    /// Shapes share `pairs`/`index` with their first child, so reads stop at `count`.
    ///
    /// `frozen` points to an internal frozen twin sharing the same arrays; the twin points back via `thawed` and has no children.
    ///
    /// A meta twin is a shape of records with the meta table `meta`. It shares the arrays of `plain`, which lists it weakly in `metas`.
    pub(crate) struct TableShape { index: Member<TableIndex>, pairs: Member<TableEntries>, seed: u64, count: u64, parent: Member<TableShape>, key: Value, children: Member<ShapeChildren>, links: Member<TableIndex>, listed: u64, frozen: Member<TableShape>, thawed: Member<TableShape>, meta: Value, plain: Member<TableShape>, metas: Member<ShapeChildren> }
    /// Weak child-shape list; dead slots remain empty until compacted on resize.
    pub(crate) struct ShapeChildren {} items Weak<TableShape>
    /// Linear-probing hash index: `0` is empty, otherwise `(hash_hi32 << 32) | (entry_index + 1)`.
    pub(crate) struct TableIndex {} items u64
    /// Alternating `(key, value)` entry slots; removed and unused slots hold `Value::BROKEN`.
    pub(crate) struct TableEntries {} items Value
}
