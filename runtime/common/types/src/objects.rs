//! Crate-private GC object definitions backing public views. Keeping them private prevents
//! external mutation of immutable types like pairs and literal vectors.

use crate::store::Store;
use crate::gc::table::TableHead;
use crate::gc::slot::{Frozen, Member, Tagged, Value, Weak};
use crate::gc::{Gc, Object, ObjectGroup};

/// Object types in this module (strings and numbers live in their own groups).
#[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
#[group(base = crate::num::Numbers::END)]
pub(crate) enum Data<'gc> {
    Sym(Gc<'gc, Sym>),
    Interned(Gc<'gc, Interned>),
    InternSlots(Gc<'gc, InternSlots>),
    Keyword(Gc<'gc, Keyword>),
    Pair(Gc<'gc, Pair>),
    Vector(Gc<'gc, Vector>),
    ImmutableVector(Gc<'gc, ImmutableVector>),
    Bytevector(Gc<'gc, Bytevector>),
    ImmutableBytevector(Gc<'gc, ImmutableBytevector>),
    ExternBytevector(Gc<'gc, ExternBytevector>),
    SyntaxText(Gc<'gc, SyntaxText>),
    SyntaxSource(Gc<'gc, SyntaxSource>),
    Session(Gc<'gc, Session>),
    SyntaxScope(Gc<'gc, SyntaxScope>),
    SyntaxContext(Gc<'gc, SyntaxContext>),
    SyntaxOrigin(Gc<'gc, SyntaxOrigin>),
    SyntaxMeta(Gc<'gc, SyntaxMeta>),
    Syntax(Gc<'gc, Syntax>),
    External(Gc<'gc, External>),
    Table(Gc<'gc, Table>),
    TableRecord(Gc<'gc, TableRecord>),
    TableShape(Gc<'gc, TableShape>),
    ShapeChildren(Gc<'gc, ShapeChildren>),
    TableIndex(Gc<'gc, TableIndex>),
    TableEntries(Gc<'gc, TableEntries>),
}

/// Symbol: `name` is a flat string; `hash` is its name hash, or a tag + unique ID for uninterned symbols (see [`crate::symbol::Symbols::unique`]).
#[derive(Object)]
pub(crate) struct Sym {
    name: Value,
    hash: u64,
}

/// Per-arena interning and metadata root:
/// - `seed`: hash seed; `table`/`keywords`: weak symbol and keyword tables; `shapes`: lazily created root table shape.
/// - `strings`: weak string-interning slots (created lazily); `used`: occupied + dead slot count.
/// - `uniques`: counter for uninterned symbol IDs; `kept`: VM-reserved slot (initially void).
#[derive(Object)]
pub(crate) struct Interned {
    seed: u64,
    table: Member<TableHead>,
    keywords: Member<TableHead>,
    shapes: Member<TableShape>,
    strings: Member<InternSlots>,
    used: u64,
    uniques: u64,
    kept: Value,
}

/// Weak string-interning slots: lower 32 bits hold a weak string index, upper 32 bits hold its hash.
#[derive(Object)]
#[items(Tagged)]
pub(crate) struct InternSlots;

/// Keyword (`#:name`) wrapping its [`Sym`].
#[derive(Object)]
pub(crate) struct Keyword {
    symbol: Member<Sym>,
}

/// Cons pair (`length` is the proper-list length starting here, or `0` if improper).
#[derive(Object)]
pub(crate) struct Pair {
    head: Value,
    tail: Value,
    #[header(count)]
    length: u32,
}

#[derive(Object)]
#[items(Value)]
pub(crate) struct Vector;

#[derive(Object)]
#[items(Value)]
pub(crate) struct ImmutableVector;

/// Bytes packed 8 per little-endian `u64` word. The last `unused` bytes of the last word are not part of the bytevector.
#[derive(Object)]
#[items(u64)]
pub(crate) struct Bytevector {
    #[header(bits)]
    unused: u32,
}

#[derive(Object)]
#[items(u64)]
pub(crate) struct ImmutableBytevector {
    #[header(bits)]
    unused: u32,
}

/// Read-only bytevector viewing a slice of `owner` (`bytes` packs `(start << 32) | len`).
#[derive(Object)]
pub(crate) struct ExternBytevector {
    bytes: u64,
    owner: Frozen<Store>,
}

/// Raw source bytes (encoding-agnostic).
#[derive(Object)]
pub(crate) struct SyntaxText {
    bytes: Frozen<Box<[u8]>>,
}

/// Source metadata: `name`, weak `text` (alive while held by a [`Session`]), byte `size`, and 0-based `lines` start offsets.
#[derive(Object)]
pub(crate) struct SyntaxSource {
    name: Member<SyntaxText>,
    text: Weak<SyntaxText>,
    size: u64,
    lines: Frozen<Box<[u32]>>,
}

/// Keeps a [`SyntaxSource`] and its [`SyntaxText`] alive together.
#[derive(Object)]
pub(crate) struct Session {
    source: Member<SyntaxSource>,
    text: Member<SyntaxText>,
}

/// Unique hygiene scope token.
#[derive(Object)]
pub(crate) struct SyntaxScope;

/// Identifier scope set.
#[derive(Object)]
#[items(Value)]
pub(crate) struct SyntaxContext;

/// `span` packs `(end << 32) | start` byte offsets.
#[derive(Object)]
pub(crate) struct SyntaxOrigin {
    source: Member<SyntaxSource>,
    span: u64,
    parent: Member<SyntaxOrigin>,
}

#[derive(Object)]
pub(crate) struct SyntaxMeta {
    kind: u32,
    context: Member<SyntaxContext>,
    origin: Member<SyntaxOrigin>,
    /// The properties on an identifier, see [`crate::syntax::Syntax::properties`].
    properties: Value,
}

/// `binding` is `#f` if unbound.
#[derive(Object)]
pub(crate) struct Syntax {
    datum: Value,
    source: Member<SyntaxSource>,
    span: u64,
    meta: Member<SyntaxMeta>,
    binding: Value,
}

/// A number of the host, of the host's kind `kind`. The number is an index if `kind` has the bit [`crate::gc::host_marks::INDEXED`].
#[derive(Object)]
pub(crate) struct External {
    #[header(bits)]
    kind: u32,
    #[header(index)]
    number: u32,
}

/// Hash table. In map mode (`shape == None`): `pairs` holds insertion-ordered entries, `index` maps hashes to entries,
/// `live` counts live entries, `used` counts occupied + tombstone slots, and `epoch` tracks GC moves (`u64::MAX` if no identity-hashed keys).
///
/// In shape mode (`shape != None`): `index` is unused and `pairs` stores one value per shape slot (`Value::BROKEN` if absent).
///
/// `meta` is the table's meta table, or `#f`. A table without a shape has its properties in `props`, and in `locks` one bit for each entry whose key
/// is read-only. A table with a shape has both in the shape: see [`TableShape`].
#[derive(Object)]
pub(crate) struct Table {
    index: Member<TableIndex>,
    pairs: Member<TableEntries>,
    used: u64,
    epoch: u64,
    shape: Member<TableShape>,
    meta: Value,
    locks: Member<TableIndex>,
    #[header(count, mutable)]
    live: u32,
    #[header(bits, mutable)]
    props: u32,
}

/// Compact shaped table storing values inline in `shape` key order (`Value::BROKEN` for absent keys; `live` counts present keys).
/// Adding a key outside `shape` migrates entries to `own` and clears `shape`. The meta table is in `shape` (a meta twin), or in `own`.
#[derive(Object)]
#[items(Value)]
pub(crate) struct TableRecord {
    shape: Member<TableShape>,
    own: Member<Table>,
    #[header(bits, mutable)]
    live: u32,
}

/// Shared key layout for shaped tables: first `count` keys in `pairs` (with unused value slots) and hash `index`.
///
/// Forms a tree via `parent`/`key` and weak `children` (`listed` entries, optionally indexed by `links`).
/// Shapes share `pairs`/`index` with their first child, so reads stop at `count`.
///
/// `frozen` points to an internal frozen twin sharing the same arrays; the twin points back via `thawed` and has no children.
///
/// A twin is a shape of tables with read-only keys, of sealed or strict tables, or of records with the meta table `meta`. It shares the arrays of `plain`, which lists it weakly in
/// `twins`. Bit `n` of `locked` says that the key at position `n` is read-only, and `props` says whether tables of the shape are sealed or strict.
///
/// `variant` is the position of the type of an enum's variant, or of a twin of it, among the variants. For an enum it is the number of variants made so far, and for
/// any other shape it is 0.
#[derive(Object)]
pub(crate) struct TableShape {
    index: Member<TableIndex>,
    pairs: Member<TableEntries>,
    count: u64,
    parent: Member<TableShape>,
    key: Value,
    children: Member<ShapeChildren>,
    links: Member<TableIndex>,
    listed: u64,
    frozen: Member<TableShape>,
    thawed: Member<TableShape>,
    meta: Value,
    plain: Member<TableShape>,
    twins: Member<ShapeChildren>,
    locked: u64,
    #[header(bits)]
    props: u32,
    #[header(count, mutable)]
    variant: u32,
}

/// Weak child-shape list; dead slots remain empty until compacted on resize.
#[derive(Object)]
#[items(Weak<TableShape>)]
pub(crate) struct ShapeChildren;

/// Linear-probing hash index: `0` is empty, otherwise `(hash_hi32 << 32) | (entry_index + 1)`.
#[derive(Object)]
#[items(u64)]
pub(crate) struct TableIndex;

/// Alternating `(key, value)` entry slots; removed and unused slots hold `Value::BROKEN`.
#[derive(Object)]
#[items(Value)]
pub(crate) struct TableEntries;
