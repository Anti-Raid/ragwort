//! Crate-private GC object definitions backing public views. Keeping them private prevents
//! external mutation of immutable types like pairs and literal vectors.

use crate::store::Store;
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
    pub(crate) struct Pair { head: Value, tail: Value } header { length: Count }
    pub(crate) struct Vector {} items Value
    pub(crate) struct ImmutableVector {} items Value
    /// Bytes packed 8 per little-endian `u64` word. The last `unused` bytes of the last word are not part of the bytevector.
    pub(crate) struct Bytevector {} header { unused: Bits } items u64
    pub(crate) struct ImmutableBytevector {} header { unused: Bits } items u64
    /// Read-only bytevector viewing a slice of `owner` (`bytes` packs `(start << 32) | len`).
    pub(crate) struct ExternBytevector { bytes: u64, owner: Frozen<Store> }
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
    /// A number of the host, of the host's kind `kind`. The number is an index if `kind` has the bit [`crate::gc::host_marks::INDEXED`].
    pub(crate) struct External {} header { kind: Bits, number: Index }
    /// Hash table. In map mode (`shape == None`): `pairs` holds insertion-ordered entries, `index` maps hashes to entries,
    /// `live` counts live entries, `used` counts occupied + tombstone slots, and `epoch` tracks GC moves (`u64::MAX` if no identity-hashed keys).
    ///
    /// In shape mode (`shape != None`): `index` is unused and `pairs` stores one value per shape slot (`Value::BROKEN` if absent).
    ///
    /// `meta` is the table's meta table, or `#f`. `frozen` is 1 for a frozen table without a shape. A frozen table with one has the shape's frozen twin.
    pub(crate) struct Table { index: Member<TableIndex>, pairs: Member<TableEntries>, used: u64, epoch: u64, shape: Member<TableShape>, meta: Value } header { mut live: Count, mut frozen: Bits }
    /// Compact shaped table storing values inline in `shape` key order (`Value::BROKEN` for absent keys; `live` counts present keys).
    /// Adding a key outside `shape` migrates entries to `own` and clears `shape`. The meta table is in `shape` (a meta twin), or in `own`.
    pub(crate) struct TableRecord { shape: Member<TableShape>, own: Member<Table> } header { mut live: Bits } items Value
    /// Shared key layout for shaped tables: first `count` keys in `pairs` (with unused value slots) and hash `index`.
    ///
    /// Forms a tree via `parent`/`key` and weak `children` (`listed` entries, optionally indexed by `links`).
    /// Shapes share `pairs`/`index` with their first child, so reads stop at `count`.
    ///
    /// `frozen` points to an internal frozen twin sharing the same arrays; the twin points back via `thawed` and has no children.
    ///
    /// A meta twin is a shape of records with the meta table `meta`. It shares the arrays of `plain`, which lists it weakly in `metas`.
    pub(crate) struct TableShape { index: Member<TableIndex>, pairs: Member<TableEntries>, count: u64, parent: Member<TableShape>, key: Value, children: Member<ShapeChildren>, links: Member<TableIndex>, listed: u64, frozen: Member<TableShape>, thawed: Member<TableShape>, meta: Value, plain: Member<TableShape>, metas: Member<ShapeChildren> }
    /// Weak child-shape list; dead slots remain empty until compacted on resize.
    pub(crate) struct ShapeChildren {} items Weak<TableShape>
    /// Linear-probing hash index: `0` is empty, otherwise `(hash_hi32 << 32) | (entry_index + 1)`.
    pub(crate) struct TableIndex {} items u64
    /// Alternating `(key, value)` entry slots; removed and unused slots hold `Value::BROKEN`.
    pub(crate) struct TableEntries {} items Value
}
