//! Ragwort's garbage collector. The region is an array of words in `Cell`s, and a reference is a word index.
//! Each type is described by data that the collector reads, not by code that the collector runs. A wrong descriptor
//! or a forged reference gives wrong results or a panic, but never undefined behavior.
//!
//! The collector has 4 KiB pages (16 KiB with the `pages-16k` feature) of 128-byte lines, 512-byte cards, sticky mark bits for minor
//! collections, major cycles marked in incremental slices, weak references and ephemerons,
//! evacuation of fragmented pages through forwarding headers in the atomic phase, and lazy
//! sweeping. Free pages beyond one nursery's worth are returned to the system through
//! `ragwort-common-gc-region`, which holds the only unsafe code in Ragwort (at least in interpreter mode).
//! Memory is counted against a budget with a reserve. VM stacks have segments, continuation capture and parking.
//!
//! The arena has a fixed number of value roots, set when the arena is created. A [`Root`] keeps an object
//! alive across steps from outside the arena, such as from a task.
//!
//! # Typed objects
//!
//! `#[derive(Object)]` declares a type, and `#[derive(ObjectGroup)]` numbers the types of a group. The type of each field is the
//! kind of data it holds, from [`slot`]. The macro derives the collector's descriptor from the declarations, so the two cannot disagree:
//!
//! ```
//! use ragwort_common_types::gc::*;
//!
//! /// Every type the program allocates.
//! #[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
//! pub enum Kind<'gc> {
//!     Pair(Gc<'gc, Pair>),
//!     Node(Gc<'gc, Node>),
//!     Labelled(Gc<'gc, Labelled>),
//!     Vector(Gc<'gc, Vector>),
//! }
//!
//! #[derive(Object)]
//! pub struct Pair {
//!     car: slot::Value,
//!     cdr: slot::Value,
//! }
//!
//! #[derive(Object)]
//! pub struct Node {
//!     n: i64,
//!     next: slot::Member<Node>,
//!     cache: slot::Weak<Node>,
//! }
//!
//! #[derive(Object)]
//! pub struct Labelled {
//!     label: slot::Host<String>,
//!     #[header(bits, mutable)]
//!     flags: u32,
//! }
//!
//! #[derive(Object)]
//! #[items(slot::Value)]
//! pub struct Vector;
//!
//! let mut arena = Arena::new(1 << 20, 1);
//! arena.mutate(|mc| {
//!     let p = Pair::new(mc, Value::NULL, Value::TRUE).unwrap();
//!     assert_eq!(p.cdr(mc), Value::TRUE);
//!     p.set_car(mc, Value::fixnum(1).unwrap());
//!     assert_eq!(p.get(mc, Pair::CAR), Value::fixnum(1).unwrap());
//!
//!     let tail = Node::new(mc, 2, None, None).unwrap();
//!     let head = Node::new(mc, 1, Some(tail), None).unwrap();
//!     assert_eq!(head.next(mc).map(|n| n.n(mc)), Some(2));
//!
//!     let v = Vector::new(mc, 3, Value::NULL).unwrap();
//!     v.items(mc).set(mc, 0, Value::object(mc, p));
//!
//!     match Kind::of(v.items(mc).get(0)) {
//!         Some(Kind::Pair(p)) => assert_eq!(p.cdr(mc), Value::TRUE),
//!         _ => unreachable!(),
//!     }
//! });
//! ```
//!
//! The struct is only the declaration: no program makes one, and a [`Gc`] refers to the object. For each struct, the macro generates:
//! - its implementation of [`Object`];
//! - a [`Field`] constant per field, named in capitals (`Pair::CAR`), for [`Gc::get`] and
//!   [`Gc::set`];
//! - `new(mc, fields…)`, which also takes a length and fill value when the type has items, or
//!   an entry count for `#[items(slot::Ephemeron)]`;
//! - a trait `PairFields` for `Gc<Pair>`, with a getter and a `set_` setter per field, and
//!   an `items` method for every kind of items except ephemerons. `Gc::entry` reads ephemeron items.
//!
//! A field holds a `Value`, a word (`u64`, `i64`, `u32`, `f64` or `bool`), a `Member<T>`, a
//! `Weak<T>`, a `Host<T>`, an `AnyHost`, a `Frozen<T>` or an `Ephemeron`. Items can be any of
//! these except hosts and frozen values. A `Host<T>` holds a [`HostRef`]. An `AnyHost` holds
//! an [`AnyHostRef`], which refers to a host value of any type and checks the type on each read. Each write applies the write barrier that its kind needs. A member or weak read
//! checks that the target has the type declared by the field or the items.
//!
//! A `u32` field with the attribute `header` lives in the object's header and takes no word of its own. `#[header(bits)]` puts it in the
//! 15 bits above the collector's bit, and `#[header(count)]` in the upper 32 bits, which hold the item count if the type has items.
//! `#[header(index)]` is a `count` that is an index in the host's list if the field in `bits` says so. With `mutable`, the field has a setter.
//! Header fields come last.
//!
//! The group's enum, `Kind` here, has a variant per type. `Kind::of(value)` reads the type
//! number stored in the value, so it needs no memory read. Types get fixed numbers from
//! `Kind::BASE`, in the order of the variants. A type that no group lists does not compile. Groups used in one arena must not overlap:
//! declare the second group with `#[group(base = Kind::END)]`. If two groups overlap, the first allocation of a clashing type
//! panics.
//!
//! A field cannot have the name of a `Gc` method or of a constructor parameter. The underlying raw API,
//! which addresses fields by number, is in the hidden `raw` module.
//!
//! # Frozen values
//!
//! A `Frozen<T>` field holds a value stored outside the region. [`Mutation::frozen`] creates the value once, and
//! a read returns `&'gc T`. Use it for data that is too big to copy into items as cells, such as the text of a source file.
//! No frozen value is freed while a step runs, and a collection needs the arena mutably. So the borrow checker
//! stops a reference from outliving its value.
//!
//! ```
//! use ragwort_common_types::gc::*;
//!
//! #[derive(ObjectGroup)]
//! enum Kind<'gc> {
//!     Text(Gc<'gc, Text>),
//! }
//!
//! #[derive(Object)]
//! struct Text {
//!     chars: slot::Frozen<Box<[u8]>>,
//! }
//!
//! let mut arena = Arena::new(1 << 20, 1);
//! arena.mutate(|mc| {
//!     let text = Text::new(mc, mc.frozen(Box::from(*b"hello")).unwrap()).unwrap();
//!     assert_eq!(text.chars(mc).map(|c| &c[..]), Some(&b"hello"[..]));
//! });
//! ```
//!
//! ```compile_fail
//! # use ragwort_common_types::gc::*;
//! # #[derive(ObjectGroup)] enum Kind<'gc> { Text(Gc<'gc, Text>) }
//! # #[derive(Object)] struct Text { chars: slot::Frozen<Box<[u8]>> }
//! let mut arena = Arena::new(1 << 20, 1);
//! let chars: &[u8] = arena.mutate(|mc| {
//!     let text = Text::new(mc, mc.frozen(Box::from(*b"hello")).unwrap()).unwrap();
//!     text.chars(mc).unwrap()
//! });
//! arena.collect();
//! ```
//!
//! # Containers, strings and numbers
//!
//! [`GcVec`] is a growable array. [`Table`] is a hash table of strong, ephemeron or weak entries.
//! [`ScratchVec`] is scratch space for one step, stored outside the arena and counted against the arena's budget.
//! [`crate::string`] and [`crate::num`] hold `ragwort-common-string`'s strings and `ragwort-common-num`'s numbers. A flat
//! string's characters are packed into its own items, and a bignum's digits are its items.
//!
//! The following mistakes do not compile. Storing an object of the wrong type:
//!
//! ```compile_fail
//! # use ragwort_common_types::gc::*;
//! # #[derive(ObjectGroup)] enum Kind<'gc> { Pair(Gc<'gc, Pair>), Node(Gc<'gc, Node>) }
//! # #[derive(Object)] struct Pair { car: slot::Value, cdr: slot::Value }
//! # #[derive(Object)] struct Node { next: slot::Member<Node> }
//! # let mut arena = Arena::new(1 << 20, 1);
//! arena.mutate(|mc| {
//!     let pair = Pair::new(mc, Value::NULL, Value::NULL).unwrap();
//!     let node = Node::new(mc, None).unwrap();
//!     node.set_next(mc, Some(pair));
//! });
//! ```
//!
//! Using one type's field on another type:
//!
//! ```compile_fail
//! # use ragwort_common_types::gc::*;
//! # #[derive(ObjectGroup)] enum Kind<'gc> { Pair(Gc<'gc, Pair>), Node(Gc<'gc, Node>) }
//! # #[derive(Object)] struct Pair { car: slot::Value, cdr: slot::Value }
//! # #[derive(Object)] struct Node { next: slot::Member<Node> }
//! # let mut arena = Arena::new(1 << 20, 1);
//! arena.mutate(|mc| {
//!     let node = Node::new(mc, None).unwrap();
//!     node.get(mc, Pair::CAR);
//! });
//! ```
//!
//! Making a field handle whose kind does not match the descriptor:
//!
//! ```compile_fail
//! # use ragwort_common_types::gc::*;
//! # #[derive(ObjectGroup)] enum Kind<'gc> { Pair(Gc<'gc, Pair>) }
//! # #[derive(Object)] struct Pair { car: slot::Value, cdr: slot::Value }
//! const CAR_AS_WORD: Field<Pair, slot::u64> = Field::new(0);
//! # let mut arena = Arena::new(1 << 20, 1);
//! arena.mutate(|mc| {
//!     let pair = Pair::new(mc, Value::NULL, Value::NULL).unwrap();
//!     pair.get(mc, CAR_AS_WORD);
//! });
//! ```
//!
//! Giving a field the name of a `Gc` method:
//!
//! ```compile_fail
//! # use ragwort_common_types::gc::*;
//! # #[derive(ObjectGroup)] enum Kind<'gc> { Buffer(Gc<'gc, Buffer>) }
//! #[derive(Object)]
//! #[items(u64)]
//! struct Buffer {
//!     len: u64,
//! }
//! ```

use std::any::{Any, TypeId};
use std::cell::{Cell, OnceCell, Ref, RefCell};
use std::fmt;
use std::marker::PhantomData;
use std::ops::Range;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use ragwort_common_gc_region::Region;


mod frozen;
mod budget;
#[doc(hidden)]
pub mod raw;
mod root;
pub mod slot;
mod scratch;
pub mod host_marks;
mod stack;
pub mod table;
mod vec;

use frozen::FrozenTable;
use host_marks::{HostMarks, INDEXED, MarkWindow};
pub use frozen::FrozenRef;
use budget::Budget;
pub use budget::Charge;
use raw::Raw;
pub use ragwort_common_derive::{Object, ObjectGroup};
use root::{ROOT_COST, RootRecord};
use root::RootTable;
pub use root::{ForeignRoot, Handle, Kept, Root, ValueRoot, WeakHandle};
use slot::{Item, Refs, Role, Slot};
use stack::{STACK_COST, StackRecord};
pub use scratch::ScratchVec;
pub use stack::{Frame, Running, Segment, Stack};
pub use table::{Table, eq_hash};
pub use vec::{GcVec, VecHead};

#[cfg(test)]
#[path = "tests/heap.rs"]
mod tests;
#[cfg(test)]
#[path = "tests/stack.rs"]
mod stack_tests;
#[cfg(test)]
#[path = "tests/budget.rs"]
mod budget_tests;
#[cfg(test)]
#[path = "tests/nested.rs"]
mod nested_tests;
#[cfg(test)]
#[path = "tests/objects.rs"]
mod objects_tests;
#[cfg(test)]
#[path = "tests/items.rs"]
mod items_tests;
#[cfg(test)]
#[path = "tests/frozen.rs"]
mod frozen_tests;
#[cfg(test)]
#[path = "tests/root.rs"]
mod root_tests;
#[cfg(test)]
#[path = "tests/fuzz.rs"]
mod fuzz_tests;
#[cfg(test)]
#[path = "tests/collecting.rs"]
mod collecting_tests;

/// Compile-time object region capacity in bytes (default 64 MiB).
///
/// Being a constant lets object accesses mask indices without bounds checks. Override via
/// `RAGWORT_REGION_MB` (a power of two in `16..=8192`):
///
/// ```text
/// RAGWORT_REGION_MB=128 cargo build --release
/// ```
///
/// Each arena reserves `2 * REGION` bytes of virtual address space (committing only used pages)
/// and still enforces the per-arena limit passed to [`Arena::new`].
pub const REGION: usize = region();

const REGION_SETTING: &str = "RAGWORT_REGION_MB must be a power of two from 16 to 8192";

const fn region() -> usize {
    let digits = match option_env!("RAGWORT_REGION_MB") {
        Some(setting) => setting.as_bytes(),
        None => return 64 << 20,
    };
    assert!(!digits.is_empty() && digits.len() <= 4, "{}", REGION_SETTING);
    let mut mebibytes = 0;
    let mut at = 0;
    while at < digits.len() {
        assert!(digits[at].is_ascii_digit(), "{}", REGION_SETTING);
        mebibytes = mebibytes * 10 + (digits[at] - b'0') as usize;
        at += 1;
    }
    assert!(mebibytes.is_power_of_two() && mebibytes >= 16 && mebibytes <= 8192, "{}", REGION_SETTING);
    mebibytes << 20
}

/// Region size in `u64` words (`2 * REGION` bytes so evacuation always has spare pages).
pub(crate) const WORDS: usize = 2 * REGION / 8;
/// Object storage array plus `SLACK` trailing words so constant field offsets skip bounds checks.
type RegionWords = [Cell<u64>; WORDS + SLACK];
/// Page metadata array, kept in its own region separate from object words.
type RecordWords = [Cell<u64>; RECORDS];
/// Page size in words: 4 KiB by default (matching typical OS pages to minimize RSS for small arenas),
/// or 16 KiB with the `pages-16k` feature.
#[cfg(not(feature = "pages-16k"))]
pub(crate) const PAGE: usize = 512;
#[cfg(feature = "pages-16k")]
pub(crate) const PAGE: usize = 2048;
const LINE: usize = 16;
pub(crate) const CARD: usize = 64;
const PAGES: usize = WORDS / PAGE;
/// Guard words past `WORDS` so `mask(index) + 1 + field` needs no bounds check for constant `field`.
const SLACK: usize = 128;
const LINES: usize = PAGE / LINE;
/// Bitmask with all `LINES` line bits set (`LINES <= 128`).
const FULL: u128 = u128::MAX >> (128 - LINES);
const _: () = assert!(LINES <= 128 && PAGE.is_multiple_of(64) && PAGE.is_multiple_of(CARD));
/// Words per [`Page`] metadata record.
pub(crate) const PAGE_WORDS: usize = 2 * (PAGE / 64) + 7;
/// Total words for all page records, stored in the region so unused pages stay uncommitted.
const RECORDS: usize = PAGES * PAGE_WORDS;

/// Word offset of the object-start bitmap in a page record.
pub(crate) const STARTS_OFFSET: usize = Bits::Starts as usize;
/// Word offset of the mark bitmap in a page record.
pub(crate) const MARKS_OFFSET: usize = Bits::Marks as usize;
/// Word offset of the dirty-card bits in a page record: one bit per card of `CARD` words.
pub(crate) const CARDS_OFFSET: usize = 2 * (PAGE / 64);

/// Page bitmap selector; discriminant is the word offset within a [`Page`] record.
#[derive(Clone, Copy)]
#[repr(usize)]
enum Bits {
    /// Marks words where an object header begins.
    Starts = 0,
    /// Marks live objects.
    Marks = PAGE / 64,
}
/// Registers visible in a [`Frame`] or [`Window`]; byte indices wrap modulo `WINDOW` to elide bounds checks.
pub const WINDOW: usize = 64;
const _: () = assert!(WINDOW.is_power_of_two() && WINDOW >= 32 && WINDOW <= 256);

pub(crate) const TAG: u64 = 0b1111;
pub(crate) const OBJECT: u64 = 0b0001;
pub(crate) const CONSTANT: u64 = 0b1101;
/// Constant-ID bitmask where the false constants differ (see [`Value::is_false`]).
pub(crate) const FALSE_IDS: u64 = (8 | 16) << 32;
/// Constant-ID bit marking a `char` immediate.
pub(crate) const CHAR: u64 = 1 << 31;
/// Tag for inline UTF-8 strings (up to [`crate::string::INLINE_BYTES`] bytes; next 4 bits hold byte length, followed by bytes little-endian).
pub(crate) const INLINE_STRING: u64 = 0b0101;
/// Tag for string cursors: byte offset in bits 4..32, string text hash in bits 32..64.
pub(crate) const CURSOR: u64 = 0b1001;
/// Low 2-bit tag for inline flonums (IEEE-754 `f64` with two redundant exponent bits elided).
pub(crate) const FLONUM: u64 = 0b11;
/// Special `f64` bit patterns (`±0`, `±inf`, default ARM/x86 NaNs) mapped onto the six smallest inline flonum encodings (those six doubles are boxed instead).
pub(crate) const SPECIALS: [u64; 6] = [0, 1 << 63, 0x7FF0 << 48, 0xFFF0 << 48, 0x7FF8 << 48, 0xFFF8 << 48];
/// Encoded word of `SPECIALS[0]`; subsequent entries step by `+4`.
pub(crate) const ZERO: u64 = 0x8000_0000_0000_0003;
/// Step between the encoded words of `SPECIALS`.
pub(crate) const SPECIAL_STEP: u64 = 4;
const LAST_SPECIAL: u64 = SPECIAL_STEP * (SPECIALS.len() as u64 - 1);
/// Bits by which an inline flonum's word is the `f64`'s bits rotated left.
pub(crate) const FLONUM_ROTATE: u32 = 3;

#[inline]
fn encode(double: f64) -> Option<u64> {
    let bits = double.to_bits();
    // Doubles whose exponent starts with `011` or `100` encode inline: the 3rd exponent bit determines the top two, which are rotated out and replaced by `FLONUM`.
    let top = bits >> 60 & 0b111;
    if top == 0b011 || top == 0b100 {
        let word = bits.rotate_left(FLONUM_ROTATE) | FLONUM;
        return if word.wrapping_sub(ZERO) > LAST_SPECIAL {
            Some(word)
        } else {
            None
        };
    }
    let index = SPECIALS.iter().position(|&special| special == bits)?;
    Some(ZERO + SPECIAL_STEP * index as u64)
}

#[inline]
fn decode(word: u64) -> f64 {
    let special = word.wrapping_sub(ZERO);
    if special <= LAST_SPECIAL {
        return f64::from_bits(SPECIALS[(special / SPECIAL_STEP) as usize]);
    }
    // `first` is the retained 3rd exponent bit (now MSB); the two elided bits are `2 - first` (`10` if 0, `01` if 1).
    let first = word >> 63;
    f64::from_bits((word & !FLONUM | (2 - first)).rotate_right(FLONUM_ROTATE))
}

/// Boxed `f64` for doubles outside the inline range (`~1e-77..1e77`) or non-canonical NaNs. Always registered as type 0.
pub(crate) struct Boxed;

impl Object for Boxed {
    const DESC: Desc = Desc::of::<Boxed>(1).numbered(0);
}

impl slot::Described for Boxed {
    const FIELDS: &'static [slot::FieldLayout] = &[slot::FieldLayout { name: "value", index: 0, ty: slot::FieldType::Word("f64") }];
    const HEADER: &'static [slot::HeaderLayout] = &[];
    const ITEMS: Option<slot::FieldType> = None;
}

/// First type ID available to downstream object groups (lower IDs are reserved for `ragwort-common-types`).
#[doc(hidden)]
pub const FIRST_TYPE: u16 = crate::objects::Data::END;
/// Header layout: low 16 bits = type ID, bit 16 = `FORWARDED`, bits 17 to 31 = a field of the object, upper 32 bits = item count, or
/// another field of a type without items (forwarding index when `FORWARDED`). See [`slot::HeaderPart`].
pub(crate) const TYPE_BITS: u64 = 0xFFFF;
const FORWARDED: u64 = 1 << 16;
/// Type numbers whose deaths [`Arena::hint_changes`] counts.
const SHAPE_TYPE: u64 = type_number(crate::objects::TableShape::DESC.number);
const SYMBOL_TYPE: u64 = type_number(crate::objects::Sym::DESC.number);

/// Returns a fixed type number, or a number no header has.
const fn type_number(number: Option<u16>) -> u64 {
    match number {
        Some(number) => number as u64,
        None => u64::MAX,
    }
}
const TYPES: usize = 1 << 16;
static NEXT_ARENA: AtomicU64 = AtomicU64::new(0);

type Brand<'gc> = PhantomData<Cell<&'gc ()>>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OutOfMemory;

/// The work allowance is spent. See [`Mutation::spend_work`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OutOfWork;

/// What an adapter of the arena does with the work that a library reports. See [`Mutation::spend_work`].
pub trait Meter: Copy {
    fn spend(mc: &Mutation<'_>, work: u64) -> Result<(), OutOfWork>;
}

/// Counts the work against the allowance. Everything that a program can run uses it.
#[derive(Clone, Copy)]
pub struct Metered;

/// Counts no work. For host code that the run does not pay for, such as a conversion of the embedding API. The memory budget
/// still applies.
#[derive(Clone, Copy)]
pub struct Unmetered;

impl Meter for Metered {
    #[inline]
    fn spend(mc: &Mutation<'_>, work: u64) -> Result<(), OutOfWork> {
        mc.spend_work(work)
    }
}

impl Meter for Unmetered {
    #[inline]
    fn spend(_: &Mutation<'_>, _: u64) -> Result<(), OutOfWork> {
        Ok(())
    }
}

/// The work allowance that [`Mutation::begin_work`] replaced. [`Mutation::end_work`] takes it back.
#[must_use]
pub struct Allowance {
    left: u64,
    limit: u64,
}

/// Failure reason returned by [`Arena::step`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StepError {
    /// An allocation failed; a full GC ran afterward, so the caller can retry the failed step/instruction.
    OutOfMemory,
    /// A full GC failed to reclaim enough space (or two consecutive steps hit OOM). Treat as fatal
    /// unless the host drops external roots/values first.
    OutOfMemoryCollectionFailed,
}

/// The error type of string and number operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    OutOfMemory,
    /// The work allowance is spent. The VM reports it as running out of fuel.
    OutOfWork,
    Num(ragwort_common_num::NumError),
    Str(ragwort_common_string::StrError),
}

impl From<OutOfWork> for Error {
    fn from(_: OutOfWork) -> Self {
        Self::OutOfWork
    }
}

impl From<OutOfMemory> for Error {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<ragwort_common_num::NumError> for Error {
    fn from(error: ragwort_common_num::NumError) -> Self {
        Self::Num(error)
    }
}

impl From<ragwort_common_string::StrError> for Error {
    fn from(error: ragwort_common_string::StrError) -> Self {
        Self::Str(error)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Items {
    None,
    Values,
    Words,
    /// `(key, value)` ephemeron pairs (item count is in words, 2 per pair; see `Desc::ephemerons`).
    Ephemerons,
    /// Strong object indices (`0` = null).
    Members,
    /// Weak object indices (`0` = null; cleared to `0` when the target is collected).
    Weaks,
}

/// GC type descriptor: fixed field count, reference-field bitmasks, and variable item kind.
pub struct Desc {
    pub type_id: TypeId,
    pub fields: u32,
    /// Bitmask of `Value` fields.
    pub values: u64,
    /// Bitmask of strong object-index fields (`0` = null).
    pub members: u64,
    /// Bitmask of host-reference fields ([`HostRef::to_word`]; `0` = null).
    pub hosts: u64,
    /// Bitmask of weak object-index fields (`0` = null).
    pub weaks: u64,
    /// Bitmask of frozen-value fields (`id + 1`; `0` = null).
    pub frozen: u64,
    /// Bitmask of ephemeron key fields (the value is in the immediately following field).
    /// Values stay alive only while their key is otherwise reachable; dead pairs become `Value::BROKEN`.
    pub ephemerons: u64,
    /// Whether the header's upper 32 bits are an index in the host's list if its lower field has the bit [`INDEXED`].
    pub indexed: bool,
    pub items: Items,
    /// Optional fixed type ID (assigned by an [`ObjectGroup`](derive@ObjectGroup) for constant-time type checks; otherwise assigned dynamically per arena).
    pub number: Option<u16>,
    /// Cached flag indicating whether instances require GC tracing (kept in sync by builders; avoids ~4% marking overhead).
    traces: bool,
}

impl Desc {
    pub const fn of<T: 'static>(fields: u32) -> Self {
        Self {
            type_id: TypeId::of::<T>(),
            fields,
            values: 0,
            members: 0,
            hosts: 0,
            weaks: 0,
            frozen: 0,
            ephemerons: 0,
            indexed: false,
            items: Items::None,
            number: None,
            traces: false,
        }
    }

    /// Builds a descriptor from ordered field `roles` (ephemerons consume two fields) and `items`.
    #[doc(hidden)]
    pub const fn layout<T: 'static>(roles: &[Role], items: Items) -> Self {
        let mut desc = Self::of::<T>(0).items(items);
        let mut i = 0;
        while i < roles.len() {
            let bit = if desc.fields < 64 {
                1 << desc.fields
            } else {
                0
            };
            assert!(bit != 0 || matches!(roles[i], Role::Word), "only the first 64 fields can hold references");
            match roles[i] {
                Role::Word => {}
                Role::Value => desc.values |= bit,
                Role::Member => desc.members |= bit,
                Role::Weak => desc.weaks |= bit,
                Role::Host => desc.hosts |= bit,
                Role::Frozen => desc.frozen |= bit,
                Role::Ephemeron => {
                    desc.ephemerons |= bit;
                    desc.fields += 1;
                }
            }
            desc.fields += 1;
            i += 1;
        }
        desc.settled()
    }

    /// Returns the [`Role`] of `field`, or `None` if out of range, an ephemeron value slot, or a trailing ephemeron key without a value slot.
    pub const fn role(&self, field: usize) -> Option<Role> {
        if field >= self.fields as usize {
            return None;
        }
        let bit = if field < 64 {
            1 << field
        } else {
            0
        };
        let prev = if field >= 1 && field <= 64 {
            1 << (field - 1)
        } else {
            0
        };
        let role = if self.values & bit != 0 {
            Role::Value
        } else if self.members & bit != 0 {
            Role::Member
        } else if self.weaks & bit != 0 {
            Role::Weak
        } else if self.hosts & bit != 0 {
            Role::Host
        } else if self.frozen & bit != 0 {
            Role::Frozen
        } else if self.ephemerons & bit != 0 && field + 1 < self.fields as usize {
            Role::Ephemeron
        } else if self.ephemerons & (bit | prev) != 0 {
            return None;
        } else {
            Role::Word
        };
        Some(role)
    }

    /// Says whether the header holds an index: see the field `indexed`.
    pub const fn with_index(self, indexed: bool) -> Self {
        Self { indexed, ..self }.settled()
    }

    pub const fn numbered(self, number: u16) -> Self {
        Self { number: Some(number), ..self }
    }

    pub const fn values(self, values: u64) -> Self {
        Self { values, ..self }.settled()
    }

    pub const fn members(self, members: u64) -> Self {
        Self { members, ..self }.settled()
    }

    pub const fn hosts(self, hosts: u64) -> Self {
        Self { hosts, ..self }.settled()
    }

    pub const fn weaks(self, weaks: u64) -> Self {
        Self { weaks, ..self }.settled()
    }

    pub const fn frozen(self, frozen: u64) -> Self {
        Self { frozen, ..self }.settled()
    }

    pub const fn ephemerons(self, ephemerons: u64) -> Self {
        Self { ephemerons, ..self }.settled()
    }

    pub const fn items(self, items: Items) -> Self {
        Self { items, ..self }.settled()
    }

    const fn settled(self) -> Self {
        Self { traces: self.find_traces(), ..self }
    }

    const fn find_traces(&self) -> bool {
        self.values | self.members | self.hosts | self.weaks | self.frozen != 0
            || self.indexed
            || self.has_ephemerons()
            || matches!(self.items, Items::Values | Items::Members | Items::Weaks)
    }

    const fn has_ephemerons(&self) -> bool {
        self.ephemerons != 0 || matches!(self.items, Items::Ephemerons)
    }

    fn size(&self, header: u64) -> usize {
        1 + self.fields as usize + if self.items == Items::None {
            0
        } else {
            (header >> 32) as usize
        }
    }
}

/// Arena-allocated GC object type. Safe to implement: a wrong `DESC` can only produce wrong results, never UB.
pub trait Object: 'static {
    const DESC: Desc;
}

/// A type with a number from its group. `#[derive(ObjectGroup)]` implements it for each type that the group's enum lists.
#[doc(hidden)]
#[diagnostic::on_unimplemented(message = "no object group lists `{Self}`", note = "add it to the enum with `#[derive(ObjectGroup)]`")]
pub trait InGroup {
    const NUMBER: u16;
}

/// Tagged 64-bit value: fixnum (`n << 1`), inline flonum, object `(index, type)`, inline string, cursor, or constant.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Value<'gc> {
    word: u64,
    _brand: Brand<'gc>,
}

impl<'gc> Value<'gc> {
    pub const FALSE: Self = Self::constant(0);
    pub const TRUE: Self = Self::constant(1);
    /// Empty list `()`.
    pub const NULL: Self = Self::constant(2);
    /// Void value; dead stack slots above `top` are cleared to this.
    pub const VOID: Self = Self::constant(3);
    /// Sentinel for uninitialized module variables.
    pub const UNDEFINED: Self = Self::constant(4);
    /// Sentinel for omitted optional arguments.
    pub const UNSUPPLIED: Self = Self::constant(5);
    /// Accumulator marker for multi-value (0 or 2+) returns; never stored in variables.
    pub const VALUES: Self = Self::constant(6);
    /// Sentinel replacing dead ephemeron pairs and tombstoned table slots.
    pub const BROKEN: Self = Self::constant(7);
    /// `#nil`: absent value (e.g., missing table key); falsy in conditionals (see [`Value::is_false`]).
    pub const NIL: Self = Self::constant(8);
    /// `#none`: explicit "none" value (e.g., host `null`); falsy in conditionals (see [`Value::is_false`]).
    pub const NONE: Self = Self::constant(16);

    /// Returns whether a conditional treats `self` as false (`#f`, `#nil`, or `#none`).
    ///
    /// Their constant IDs (0, 8, 16) differ only in `FALSE_IDS`, so one mask tests all three.
    #[inline(always)]
    pub const fn is_false(self) -> bool {
        self.word & !FALSE_IDS == Self::FALSE.word
    }

    /// Returns whether a conditional treats `self` as true (anything other than [`Value::is_false`]).
    #[inline(always)]
    pub const fn is_true(self) -> bool {
        !self.is_false()
    }

    const fn constant(id: u64) -> Self {
        Self::from_bits(id << 32 | CONSTANT)
    }

    /// Encodes `character` as an immediate constant with `CHAR` set in its ID.
    #[inline]
    pub const fn char(character: char) -> Self {
        Self::constant(CHAR | character as u64)
    }

    #[inline]
    pub fn as_char(self) -> Option<char> {
        let id = self.word >> 32;
        if self.word & 0xFFFF_FFFF != CONSTANT || id & CHAR == 0 {
            return None;
        }
        char::from_u32((id & !CHAR) as u32)
    }

    /// Maximum byte offset representable by a string cursor.
    pub const MAX_CURSOR: usize = (1 << 28) - 1;

    /// Encodes an immediate string cursor `(offset, text_hash)`, or `None` if `offset > MAX_CURSOR`.
    ///
    /// Cursors avoid holding a GC reference by storing the target string's text hash; string
    /// operations verify the hash matches before indexing.
    #[inline]
    pub const fn cursor(offset: usize, text: u32) -> Option<Self> {
        if offset > Self::MAX_CURSOR {
            return None;
        }
        Some(Self::from_bits((text as u64) << 32 | (offset as u64) << 4 | CURSOR))
    }

    /// Decodes `(byte_offset, text_hash)` from a string cursor, or `None` if not a cursor.
    #[inline]
    pub const fn as_cursor(self) -> Option<(usize, u32)> {
        if self.word & TAG == CURSOR {
            Some(((self.word as u32 >> 4) as usize, (self.word >> 32) as u32))
        } else {
            None
        }
    }

    /// Constructs a `Value` from raw bits (every bit pattern is memory-safe).
    pub const fn from_bits(word: u64) -> Self {
        Self { word, _brand: PhantomData }
    }

    pub const fn to_bits(self) -> u64 {
        self.word
    }

    /// Returns `#t` or `#f`.
    #[inline]
    pub const fn boolean(flag: bool) -> Self {
        if flag {
            Self::TRUE
        } else {
            Self::FALSE
        }
    }

    #[inline]
    pub fn fixnum(number: i64) -> Option<Self> {
        let word = (number as u64) << 1;
        if (word as i64) >> 1 == number {
            Some(Self::from_bits(word))
        } else {
            None
        }
    }

    #[inline]
    pub fn as_fixnum(self) -> Option<i64> {
        if self.word & 1 == 0 {
            Some(self.word as i64 >> 1)
        } else {
            None
        }
    }

    pub const MAX_FIXNUM: i64 = i64::MAX >> 1;
    pub const MIN_FIXNUM: i64 = i64::MIN >> 1;

    #[inline]
    pub fn is_fixnum(self) -> bool {
        self.word & 1 == 0
    }

    #[inline]
    pub fn fixnum_add(self, other: Self) -> Option<Self> {
        if (self.word | other.word) & 1 != 0 {
            return None;
        }
        (self.word as i64).checked_add(other.word as i64).map(|word| Self::from_bits(word as u64))
    }

    #[inline]
    pub fn fixnum_sub(self, other: Self) -> Option<Self> {
        if (self.word | other.word) & 1 != 0 {
            return None;
        }
        (self.word as i64).checked_sub(other.word as i64).map(|word| Self::from_bits(word as u64))
    }

    /// Multiplies two fixnums (`(2a) * b == 2ab`, so only one operand is unshifted). Returns `None` on overflow or non-fixnum operands.
    #[inline]
    pub fn fixnum_mul(self, other: Self) -> Option<Self> {
        if (self.word | other.word) & 1 != 0 {
            return None;
        }
        (self.word as i64).checked_mul(other.word as i64 >> 1).map(|word| Self::from_bits(word as u64))
    }

    /// Encodes `double` inline if representable, or boxes it in the arena otherwise.
    #[inline]
    pub fn flonum(mc: &Mutation<'gc>, double: f64) -> Result<Self, OutOfMemory> {
        match encode(double) {
            Some(word) => Ok(Self::from_bits(word)),
            None => Ok(Self::object(mc, mc.alloc::<Boxed, 1>([double.to_bits()])?)),
        }
    }

    /// Encodes `double` inline without allocating, or returns `None` if it requires boxing.
    #[inline]
    pub fn inline_flonum(double: f64) -> Option<Self> {
        encode(double).map(Self::from_bits)
    }

    /// Returns `true` for inline or boxed flonums (`Boxed` is always type 0).
    #[inline]
    pub fn is_flonum(self) -> bool {
        self.word & FLONUM == FLONUM || self.word & (TYPE_BITS << 16 | TAG) == OBJECT
    }

    #[inline]
    pub fn as_flonum(self, mc: &Mutation<'gc>) -> Option<f64> {
        if self.word & FLONUM == FLONUM {
            Some(decode(self.word))
        } else if self.word & (TYPE_BITS << 16 | TAG) == OBJECT {
            let boxed: Gc<'gc, Boxed> = Gc::new((self.word >> 32) as u32);
            Some(f64::from_bits(boxed.word(mc, 0)))
        } else {
            None
        }
    }

    #[inline]
    pub fn object<T: Object>(mc: &Mutation<'gc>, gc: Gc<'gc, T>) -> Self {
        let ty = match T::DESC.number {
            Some(ty) => u64::from(ty),
            None => mc.heap.words()[mask(gc.index as usize)].get() & TYPE_BITS,
        };
        Self::from_bits(u64::from(gc.index) << 32 | ty << 16 | OBJECT)
    }

    #[inline]
    pub fn downcast<T: Object>(self, mc: &Mutation<'gc>) -> Option<Gc<'gc, T>> {
        self.downcast_tag(mc.type_tag::<T>()?)
    }

    /// Downcasts `self` to `Gc<T>` by comparing the inline type tag against `tag` without reading memory.
    #[inline]
    pub fn downcast_tag<T: Object>(self, tag: TypeTag<'gc, T>) -> Option<Gc<'gc, T>> {
        if self.word & (TYPE_BITS << 16 | TAG) == u64::from(tag.ty) << 16 | OBJECT {
            Some(Gc::new((self.word >> 32) as u32))
        } else {
            None
        }
    }

    /// Extracts `(type_id, object_index)` if `self` is an object reference (used by the enums of object groups).
    #[doc(hidden)]
    #[inline]
    pub fn object_parts(self) -> Option<(u16, u32)> {
        if self.word & TAG == OBJECT {
            Some(((self.word >> 16 & TYPE_BITS) as u16, (self.word >> 32) as u32))
        } else {
            None
        }
    }

    /// Extracts the numeric ID of a constant value (such as [`Value::TRUE`]).
    pub const fn constant_id(self) -> u32 {
        (self.word >> 32) as u32
    }

    /// Decodes the value's tag from its word without dereferencing memory.
    #[inline]
    pub fn tagged(self) -> Tagged {
        if self.word & 1 == 0 {
            return Tagged::Fixnum;
        }
        if self.word & FLONUM == FLONUM {
            return Tagged::Flonum;
        }
        match self.word & TAG {
            OBJECT => Tagged::Object((self.word >> 16 & TYPE_BITS) as u16),
            INLINE_STRING => Tagged::InlineString,
            CURSOR => Tagged::Cursor,
            // Remaining tag is `CONSTANT`; characters set the `CHAR` bit in the ID.
            _ => {
                if self.word >> 32 & CHAR != 0 {
                    Tagged::Char
                } else {
                    Tagged::Constant((self.word >> 32) as u32)
                }
            }
        }
    }

    /// Converts `self` to an unbranded [`Immediate`], or `None` if it is an object reference.
    #[inline]
    pub fn immediate(self) -> Option<Immediate> {
        if self.word & TAG != OBJECT {
            Some(Immediate::of(self.word))
        } else {
            None
        }
    }
}

/// Decoded tag of a [`Value`] word (see [`Value::tagged`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tagged {
    Fixnum,
    /// Inline flonum (boxed flonums are `Object(0)`).
    Flonum,
    Char,
    /// Constant with its [`Value::constant_id`].
    Constant(u32),
    InlineString,
    Cursor,
    /// Heap object with its type number.
    Object(u16),
}

/// Unbranded non-object value (fixnum, inline flonum, constant, etc.) safe to store outside the arena.
///
/// The word is kept as two halves, so a structure that holds one needs no 8-byte alignment. Compiler templates hold many.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Immediate {
    low: u32,
    high: u32,
}

impl Immediate {
    fn of(word: u64) -> Immediate {
        Immediate { low: word as u32, high: (word >> 32) as u32 }
    }

    #[inline]
    pub fn value<'gc>(self) -> Value<'gc> {
        Value::from_bits(self.to_bits())
    }

    pub fn to_bits(self) -> u64 {
        u64::from(self.high) << 32 | u64::from(self.low)
    }
}

pub struct TypeTag<'gc, T> {
    ty: u16,
    _marker: PhantomData<(Brand<'gc>, fn() -> T)>,
}

impl<T> Clone for TypeTag<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for TypeTag<'_, T> {}

impl<T> TypeTag<'_, T> {
    /// Returns the numeric type tag stored in object value words.
    #[inline]
    pub fn number(self) -> u16 {
        self.ty
    }
}

/// A reference to an object: the index of the object's header in the region.
pub struct Gc<'gc, T> {
    index: u32,
    _marker: PhantomData<(Brand<'gc>, fn() -> T)>,
}

impl<T> Clone for Gc<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Gc<'_, T> {}

impl<T> PartialEq for Gc<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.index == other.index
    }
}

impl<T> Eq for Gc<'_, T> {}

impl<T> fmt::Debug for Gc<'_, T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_tuple("Gc").field(&self.index).finish()
    }
}

impl<'gc, T: Object> Gc<'gc, T> {
    const fn new(index: u32) -> Self {
        Self { index, _marker: PhantomData }
    }

    /// Unchecked constructor from a region index (used by the enums of object groups after tag dispatch).
    #[doc(hidden)]
    pub const fn forge(index: u32) -> Self {
        Self::new(index)
    }

    /// Returns the object's region index. Two handles are equal exactly when their indices are.
    #[inline]
    pub const fn region_index(self) -> u32 {
        self.index
    }

    /// Extracts the [`FrozenRef`] stored in `field`, if set, allowing another object to share the same frozen value.
    pub fn frozen_ref<U: Any>(self, mc: &Mutation<'gc>, field: Field<T, slot::Frozen<U>>) -> Option<FrozenRef<'gc, U>> {
        let id = (self.word(mc, field.index) as u32).checked_sub(1)?;
        Some(FrozenRef::new(id))
    }

    #[inline]
    pub fn get<S: Slot>(self, mc: &Mutation<'gc>, field: Field<T, S>) -> S::Out<'gc> {
        S::get(self, mc, field.index)
    }

    /// Stores `value` in `field` and applies the write barrier that the field's kind needs.
    #[inline]
    pub fn set<S: Slot>(self, mc: &Mutation<'gc>, field: Field<T, S>, value: S::In<'gc>) {
        S::set(self, mc, field.index, value);
    }

    pub fn len(self, mc: &Mutation<'gc>) -> usize {
        if T::DESC.items == Items::None {
            0
        } else {
            (mc.heap.words()[mask(self.index as usize)].get() >> 32) as usize
        }
    }

    pub fn is_empty(self, mc: &Mutation<'gc>) -> bool {
        self.len(mc) == 0
    }

    /// Returns the field that the header holds in `part`.
    #[doc(hidden)]
    #[inline(always)]
    pub fn header_part(self, mc: &Mutation<'gc>, part: slot::HeaderPart) -> u32 {
        part.load(mc.heap.words()[mask(self.index as usize)].get())
    }

    /// Sets the field that the header holds in `part`. See [`slot::HeaderPart::replace`].
    #[doc(hidden)]
    #[inline(always)]
    pub fn set_header_part(self, mc: &Mutation<'gc>, part: slot::HeaderPart, value: u32) {
        let word = &mc.heap.words()[mask(self.index as usize)];
        word.set(part.replace(word.get(), value));
    }

    /// Writes the fields that the header of this new object holds. See [`slot::HeaderPart::store`].
    #[doc(hidden)]
    #[inline(always)]
    pub fn add_header(self, mc: &Mutation<'gc>, header: u64) {
        let word = &mc.heap.words()[mask(self.index as usize)];
        word.set(word.get() | header);
    }

    /// Returns entry `index` of `Items::Ephemerons` items, or `None` once the entry's key has died. Panics if
    /// `index` is out of range.
    #[inline]
    pub fn entry(self, mc: &Mutation<'gc>, index: usize) -> Option<(Value<'gc>, Value<'gc>)> {
        assert!(2 * index + 1 < self.len(mc), "entry {index} out of bounds");
        mc.heap.ephemeron_at(mask(items_start(self) + 2 * index))
    }

    #[inline]
    pub fn set_entry(self, mc: &Mutation<'gc>, index: usize, key: Value<'gc>, value: Value<'gc>) {
        assert!(2 * index + 1 < self.len(mc), "entry {index} out of bounds");
        mc.heap.set_ephemeron_at(mask(items_start(self) + 2 * index), key, value);
    }
}

/// Returns the region word index of `field`, panicking if out of bounds (folds away for constant `field`).
#[inline]
fn field_slot<T: Object>(gc: Gc<'_, T>, field: usize) -> usize {
    assert!(field < T::DESC.fields as usize, "field {field} of {}", T::DESC.fields);
    mask(gc.index as usize) + 1 + field
}

#[inline]
fn items_start<T: Object>(gc: Gc<'_, T>) -> usize {
    mask(gc.index as usize) + 1 + T::DESC.fields as usize
}

/// Resolves a member or weak index (`0` = `None`), verifying the target's fixed type ID if `U` has one.
#[inline(always)]
fn target<'gc, U: Object>(region: &RegionWords, index: u32) -> Option<Gc<'gc, U>> {
    if index == 0 {
        return None;
    }
    if let Some(ty) = U::DESC.number
        && region[mask(index as usize)].get() & TYPE_BITS != u64::from(ty)
    {
        wrong_target(index, ty);
    }
    Some(Gc::new(index))
}

/// Builds a `Value` for the object at `index` (`0` = `None`), reading its type ID from the header.
#[inline]
fn object_at<'gc>(region: &RegionWords, index: u32) -> Option<Value<'gc>> {
    if index == 0 {
        return None;
    }
    let ty = region[mask(index as usize)].get() & TYPE_BITS;
    Some(Value::from_bits(u64::from(index) << 32 | ty << 16 | OBJECT))
}

#[cold]
#[inline(never)]
fn wrong_target(index: u32, ty: u16) -> ! {
    panic!("object {index} isn't of type {ty}, which the field it was read from declares")
}

/// Typed field handle generated by `#[derive(Object)]`; mismatched slot kinds fail at compile time.
pub struct Field<T, S> {
    index: usize,
    _marker: PhantomData<fn() -> (T, S)>,
}

impl<T, S> Clone for Field<T, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T, S> Copy for Field<T, S> {}

impl<T: Object, S: Slot> Field<T, S> {
    #[doc(hidden)]
    pub const fn new(index: usize) -> Self {
        match T::DESC.role(index) {
            Some(role) if role as u8 == S::ROLE as u8 => Self { index, _marker: PhantomData },
            _ => panic!("the field's kind doesn't match the type's description"),
        }
    }

    pub const fn index(self) -> usize {
        self.index
    }
}

/// An object's fields as a fixed-size array, so constant field numbers need no bounds check. It is the
/// safe counterpart of a `&'gc T`.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Fields<'gc, const N: usize> {
    words: &'gc [Cell<u64>; N],
    at: usize,
    owner: u32,
    _brand: Brand<'gc>,
}

impl<'gc, const N: usize> Fields<'gc, N> {
    #[inline]
    pub fn value(self, field: usize) -> Value<'gc> {
        Value::from_bits(self.words[field].get())
    }

    #[inline]
    pub fn word(self, field: usize) -> u64 {
        self.words[field].get()
    }

    #[inline]
    pub fn set_value(self, mc: &Mutation<'gc>, field: usize, value: Value<'gc>) {
        self.words[field].set(value.word);
        mc.heap.barrier(self.at + field, self.owner, value.word);
    }
}

/// An object's items, each of slot kind `S`. The default kind is `slot::Value`.
pub struct Slots<'gc, S = slot::Value> {
    words: &'gc [Cell<u64>],
    /// The whole region. A read uses it to check the type of the object that an index refers to.
    region: &'gc RegionWords,
    at: usize,
    owner: u32,
    _marker: PhantomData<(Brand<'gc>, fn() -> S)>,
}

impl<S> Clone for Slots<'_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S> Copy for Slots<'_, S> {}

impl<'gc> Slots<'gc, slot::u64> {
    /// Returns the item cells. A plain word refers to no object, so writing one needs no barrier.
    #[inline]
    pub fn words(self) -> &'gc [Cell<u64>] {
        self.words
    }
}

impl<'gc, S: Item> Slots<'gc, S> {
    pub fn len(self) -> usize {
        self.words.len()
    }

    pub fn is_empty(self) -> bool {
        self.words.is_empty()
    }

    #[inline]
    pub fn get(self, index: usize) -> S::Out<'gc> {
        S::load(self.region, self.words[index].get())
    }

    // A wasm call costs more than the store and its barrier, so the wasm build always inlines it.
    #[cfg_attr(target_arch = "wasm32", inline(always))]
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    pub fn set(self, mc: &Mutation<'gc>, index: usize, value: S::In<'gc>) {
        let word = S::store(value);
        self.words[index].set(word);
        let slot = self.at + index;
        match S::REFS {
            Refs::None => {}
            Refs::Values => mc.heap.barrier(slot, self.owner, word),
            Refs::Members if word != 0 => mc.heap.barrier_ref(slot, self.owner, word as u32),
            Refs::Members => {}
            Refs::Weaks => mc.heap.dirty(slot),
        }
    }

    /// Returns the items in `range`, or `None` if `range` is out of bounds.
    pub fn slice(self, range: Range<usize>) -> Option<Self> {
        let words = self.words.get(range.clone())?;
        Some(Slots { words, at: self.at + range.start, ..self })
    }

    /// Copies the items of `src` into these items. The two ranges may overlap. One barrier covers the whole range. Panics if the
    /// lengths differ.
    pub fn copy_from(self, mc: &Mutation<'gc>, src: Self) {
        assert_eq!(self.len(), src.len(), "copy between slices of different lengths");
        let refs = S::REFS != Refs::None && src.words.iter().any(|source| S::REFS.refers(source.get()));
        if self.at > src.at {
            for (target, source) in self.words.iter().zip(src.words).rev() {
                target.set(source.get());
            }
        } else {
            for (target, source) in self.words.iter().zip(src.words) {
                target.set(source.get());
            }
        }
        if refs {
            mc.heap.barrier_range(self.at, self.words, self.owner, S::REFS);
        }
    }

    pub fn fill(self, mc: &Mutation<'gc>, value: S::In<'gc>) {
        let word = S::store(value);
        for slot in self.words {
            slot.set(word);
        }
        if S::REFS.refers(word) {
            mc.heap.barrier_range(self.at, self.words, self.owner, S::REFS);
        }
    }
}

impl<'gc> Slots<'gc> {
    /// Returns the first `WINDOW` items, or `None` if there are fewer. A [`Window`] is indexed by a byte modulo `WINDOW`, so no access needs a bounds
    /// check.
    pub fn window(self) -> Option<Window<'gc>> {
        Some(Window { slots: self.words.first_chunk()?, at: self.at, owner: self.owner, _brand: PhantomData })
    }
}

#[derive(Clone, Copy)]
pub struct Window<'gc> {
    slots: &'gc [Cell<u64>; WINDOW],
    at: usize,
    owner: u32,
    _brand: Brand<'gc>,
}

impl<'gc> Window<'gc> {
    #[inline]
    pub fn get(self, register: u8) -> Value<'gc> {
        Value::from_bits(self.slots[usize::from(register) % WINDOW].get())
    }

    #[inline]
    pub fn set(self, mc: &Mutation<'gc>, register: u8, value: Value<'gc>) {
        let register = usize::from(register) % WINDOW;
        self.slots[register].set(value.word);
        mc.heap.barrier(self.at + register, self.owner, value.word);
    }
}

/// A reference to a host value of type `T`. Host values are stored outside the region.
pub struct HostRef<'gc, T> {
    id: u32,
    generation: u32,
    _marker: PhantomData<(Brand<'gc>, fn() -> T)>,
}

impl<T> Clone for HostRef<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for HostRef<'_, T> {}

impl<'gc, T: Any> HostRef<'gc, T> {
    /// Borrows the host value, or returns `None` if freed. While held, [`Mutation::host`] returns [`HostError::InUse`].
    #[inline]
    pub fn get(self, mc: &Mutation<'gc>) -> Option<Ref<'gc, T>> {
        self.erase().downcast_ref(mc)
    }

    /// Erases the type parameter; subsequent reads check the type dynamically.
    pub fn erase(self) -> AnyHostRef<'gc> {
        AnyHostRef { id: self.id, generation: self.generation, _brand: PhantomData }
    }

    /// See [`AnyHostRef::set_owned_bytes`].
    pub fn set_owned_bytes(self, mc: &Mutation<'gc>, bytes: usize) -> Result<(), HostError> {
        self.erase().set_owned_bytes(mc, bytes)
    }

    /// Encodes as `(generation << 32) | (id + 1)` for `Desc::hosts` fields (`0` = null).
    pub fn to_word(self) -> u64 {
        self.erase().to_word()
    }
}

impl<T> fmt::Debug for HostRef<'_, T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("HostRef").field("id", &self.id).field("generation", &self.generation).finish()
    }
}

impl<'gc, T: Any> From<HostRef<'gc, T>> for AnyHostRef<'gc> {
    fn from(host: HostRef<'gc, T>) -> Self {
        host.erase()
    }
}

/// Type-erased host-value reference; reads verify both generation and dynamic type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AnyHostRef<'gc> {
    id: u32,
    generation: u32,
    _brand: Brand<'gc>,
}

impl<'gc> AnyHostRef<'gc> {
    /// Returns the value, or `None` once the value has been freed.
    #[inline]
    fn value(self, mc: &Mutation<'gc>) -> Option<Ref<'gc, dyn Any>> {
        let hosts = mc.heap.m.hosts.try_borrow().ok()?;
        Ref::filter_map(hosts, |hosts| {
            let slot = hosts.get(self.id as usize).filter(|slot| slot.generation == self.generation)?;
            slot.value.as_deref()
        })
        .ok()
    }

    /// Returns whether the value is alive and is a `T`.
    pub fn is<T: Any>(self, mc: &Mutation<'gc>) -> bool {
        self.value(mc).is_some_and(|value| (*value).is::<T>())
    }

    /// Returns the value if it is alive and is a `T`. While the `Ref` is held, `Mutation::host` fails with
    /// `HostError::InUse`.
    #[inline]
    pub fn downcast_ref<T: Any>(self, mc: &Mutation<'gc>) -> Option<Ref<'gc, T>> {
        Ref::filter_map(self.value(mc)?, |value| value.downcast_ref::<T>()).ok()
    }

    /// Updates the out-of-arena byte count charged for this host value (refunding on shrink, failing
    /// on OOM when growing). No-op if already freed; returns `HostError::InUse` while borrowed.
    pub fn set_owned_bytes(self, mc: &Mutation<'gc>, bytes: usize) -> Result<(), HostError> {
        let meta = mc.heap.m;
        let mut hosts = meta.hosts.try_borrow_mut().map_err(|_| HostError::InUse)?;
        let Some(slot) = hosts.get_mut(self.id as usize).filter(|slot| slot.generation == self.generation && slot.value.is_some()) else {
            return Ok(());
        };
        if bytes > slot.owned {
            meta.budget.charge(bytes - slot.owned)?;
        } else {
            meta.budget.refund(slot.owned - bytes);
        }
        meta.host_bytes.set(meta.host_bytes.get() - slot.owned + bytes);
        slot.cost = slot.cost - slot.owned + bytes;
        slot.owned = bytes;
        Ok(())
    }

    /// Returns a typed reference if the value is alive and is a `T`.
    pub fn downcast<T: Any>(self, mc: &Mutation<'gc>) -> Option<HostRef<'gc, T>> {
        if self.is::<T>(mc) {
            Some(self.assume())
        } else {
            None
        }
    }

    /// Returns a typed reference without checking the type. `HostRef::get` checks the type on every read.
    fn assume<T>(self) -> HostRef<'gc, T> {
        HostRef { id: self.id, generation: self.generation, _marker: PhantomData }
    }

    /// Returns the word that a host field holds. See [`HostRef::to_word`].
    pub fn to_word(self) -> u64 {
        u64::from(self.generation) << 32 | (u64::from(self.id) + 1)
    }
}

fn host_parts(word: u64) -> Option<(u32, u32)> {
    Some(((word as u32).checked_sub(1)?, (word >> 32) as u32))
}

struct HostSlot {
    generation: u32,
    marked: bool,
    /// Total bytes charged for this slot (`size_of::<T>() + HOST_COST + owned`), refunded on collection.
    cost: usize,
    /// Out-of-arena bytes reported via [`AnyHostRef::set_owned_bytes`].
    owned: usize,
    value: Option<Box<dyn Any>>,
}

/// Fixed overhead charged per host slot (slot + `Box` header).
const HOST_COST: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HostError {
    /// A `Ref` from `HostRef::get` is still held.
    InUse,
    OutOfMemory,
}

impl From<OutOfMemory> for HostError {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

/// Lazily chunked table of `C * N` entries (first `C` allocated up front; remaining chunks on demand).
/// `u16` indexing elides bounds checks when `C * N == 65536`.
struct Chunked<T, const C: usize, const N: usize> {
    first: Box<[T; C]>,
    /// Subsequent chunks (`chunks[0]` is unused because `first` holds chunk 0).
    chunks: Box<[OnceCell<Box<[T; C]>>; N]>,
}

impl<T: Default, const C: usize, const N: usize> Chunked<T, C, N> {
    fn new() -> Self {
        let chunks: Box<[_]> = (0..N).map(|_| OnceCell::new()).collect();
        Self { first: Self::chunk(), chunks: chunks.try_into().ok().expect("N chunks") }
    }

    fn chunk() -> Box<[T; C]> {
        Box::new(std::array::from_fn(|_| T::default()))
    }

    #[inline]
    fn get(&self, index: usize) -> Option<&T> {
        if index < C {
            return Some(&self.first[index]);
        }
        Some(&self.chunks.get(index / C)?.get()?[index % C])
    }

    fn get_or_grow(&self, index: usize) -> Option<&T> {
        if index < C {
            return Some(&self.first[index]);
        }
        Some(&self.chunks.get(index / C)?.get_or_init(Self::chunk)[index % C])
    }
}

/// Page line-mask selector; discriminant is the word offset within a [`Page`] record.
#[derive(Clone, Copy)]
#[repr(usize)]
enum Lines {
    /// Lines containing marked objects (built during marking).
    Marked = 2 * (PAGE / 64) + 1,
    /// Lines unavailable for allocation (initialized from `Marked` on sweep; updated as holes are claimed).
    Used = 2 * (PAGE / 64) + 3,
}

/// Per-page metadata (`PAGE_WORDS` words at the end of the region):
/// - `0..PAGE/64`: object-start bitmap (`Bits::Starts`)
/// - `PAGE/64..2*(PAGE/64)`: mark bitmap (`Bits::Marks`)
/// - `2*(PAGE/64)`: dirty-card bitmask
/// - next 4 words: `Marked` and `Used` 128-bit line masks ([`Lines`])
/// - next word: the words of the marked objects ([`Page::live`])
/// - last word: flags (`EVACUATING`/`SWEPT`/`COUNTED`/`LARGE`) and large-object start page in upper 32 bits
///
/// An all-zero record represents an empty page. Release status is tracked separately in `Meta::released`.
#[derive(Clone, Copy)]
struct Page<'a>(&'a [Cell<u64>; PAGE_WORDS]);

/// The flags in the last word of a page's record.
const EVACUATING: u64 = 1;
/// Whether the page has been swept since the last major cycle finished marking.
const SWEPT: u64 = 2;
/// Whether the page held any object when it was last swept. `Meta::occupied` counts these pages.
const COUNTED: u64 = 4;
/// Whether the page holds part of a large object. The upper half of the word is then the object's first page.
const LARGE: u64 = 8;
/// Whether the page holds stack segments. Segments get pages of their own, so freeing the segment of a coroutine frees its
/// page instead of leaving a hole between objects that stay live. The flag is cleared when a sweep finds the page empty.
const SEGMENTS: u64 = 16;

impl<'a> Page<'a> {
    #[inline]
    fn bitmap(self, bits: Bits) -> &'a [Cell<u64>; PAGE / 64] {
        self.0[bits as usize..].first_chunk().expect("a bitmap is PAGE / 64 words")
    }

    #[inline]
    fn cards(self) -> &'a Cell<u64> {
        &self.0[CARDS_OFFSET]
    }

    #[inline]
    fn line_mask(self, lines: Lines) -> LineMask<'a> {
        LineMask(self.0[lines as usize..].first_chunk().expect("a line mask is two words"))
    }

    #[inline]
    fn lines(self) -> LineMask<'a> {
        self.line_mask(Lines::Marked)
    }

    #[inline]
    fn used(self) -> LineMask<'a> {
        self.line_mask(Lines::Used)
    }

    /// Returns the words of the objects marked on the page since the last major cycle started. Evacuation candidates are
    /// chosen by this count, because a few live objects keep many lines in use.
    #[inline]
    fn live(self) -> &'a Cell<u64> {
        &self.0[2 * (PAGE / 64) + 5]
    }

    #[inline]
    fn flag(self, bit: u64) -> Flag<'a> {
        Flag { word: &self.0[PAGE_WORDS - 1], bit }
    }

    fn evacuating(self) -> Flag<'a> {
        self.flag(EVACUATING)
    }

    fn swept(self) -> Flag<'a> {
        self.flag(SWEPT)
    }

    fn counted(self) -> Flag<'a> {
        self.flag(COUNTED)
    }

    fn segments(self) -> Flag<'a> {
        self.flag(SEGMENTS)
    }

    /// Returns the first page of a large object, if this page holds part of one. A large object has its own run of pages. Such a page is not
    /// evacuated, and a dirty card finds the object's header without scanning back to it.
    #[inline]
    fn large(self) -> Option<u32> {
        let word = self.0[PAGE_WORDS - 1].get();
        if word & LARGE != 0 {
            Some((word >> 32) as u32)
        } else {
            None
        }
    }

    fn set_large(self, first: Option<u32>) {
        let state = &self.0[PAGE_WORDS - 1];
        let flags = state.get() & 0xFFFF_FFFF & !LARGE;
        match first {
            Some(first) => state.set(u64::from(first) << 32 | flags | LARGE),
            None => state.set(flags),
        }
    }
}

/// A mask with a bit for each line of a page, in two words of the page's record.
#[derive(Clone, Copy)]
struct LineMask<'a>(&'a [Cell<u64>; 2]);

impl LineMask<'_> {
    #[inline]
    fn get(self) -> u128 {
        u128::from(self.0[0].get()) | u128::from(self.0[1].get()) << 64
    }

    #[inline]
    fn set(self, lines: u128) {
        self.0[0].set(lines as u64);
        self.0[1].set((lines >> 64) as u64);
    }
}

/// One flag of a page's record.
#[derive(Clone, Copy)]
struct Flag<'a> {
    word: &'a Cell<u64>,
    bit: u64,
}

impl Flag<'_> {
    #[inline]
    fn get(self) -> bool {
        self.word.get() & self.bit != 0
    }

    #[inline]
    fn set(self, on: bool) {
        let word = self.word.get();
        let updated = if on {
            word | self.bit
        } else {
            word & !self.bit
        };
        self.word.set(updated);
    }

    /// Sets the flag and returns what it was.
    fn replace(self, on: bool) -> bool {
        let before = self.get();
        self.set(on);
        before
    }
}

/// A set of pages, stored as a bit set.
struct PageSet(Box<[Cell<u64>]>);

impl PageSet {
    fn new(pages: usize) -> Self {
        Self((0..pages.div_ceil(64)).map(|_| Cell::new(0)).collect())
    }

    #[inline]
    fn insert(&self, page: usize) {
        if let Some(word) = self.0.get(page / 64) {
            word.set(word.get() | 1 << (page % 64));
        }
    }

    fn remove(&self, page: usize) {
        if let Some(word) = self.0.get(page / 64) {
            word.set(word.get() & !(1 << (page % 64)));
        }
    }

    #[inline]
    fn contains(&self, page: usize) -> bool {
        self.0.get(page / 64).is_some_and(|word| word.get() & 1 << (page % 64) != 0)
    }

    fn insert_all(&self, pages: Range<usize>) {
        pages.for_each(|page| self.insert(page));
    }

    /// Returns the pages in the set, in ascending order. If `take` is true, the iterator also removes them from the set.
    fn iter(&self, take: bool) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(move |(i, word)| {
            let mut bits = if take {
                word.replace(0)
            } else {
                word.get()
            };
            std::iter::from_fn(move || {
                if bits == 0 {
                    return None;
                }
                let bit = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                Some(i * 64 + bit)
            })
        })
    }

    fn clear(&self) {
        self.0.iter().for_each(|word| word.set(0));
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Phase {
    Idle,
    Marking,
    /// Marking is done. Each page is swept in a later slice, or just before the allocator uses it.
    Sweeping,
}

/// Collection work lists.
#[derive(Default)]
struct Work {
    gray: Vec<u32>,
    /// Slots pointing into evacuating pages: `(owner_index, word_offset_from_header)`.
    fixups: Vec<(u32, u32)>,
    /// Traced objects containing weak fields or weak items.
    holders: Vec<u32>,
    /// Word ranges `(from, to)` of weak items on dirty cards for minor-GC clearing.
    weak_runs: Vec<(u32, u32)>,
    /// Traced objects containing ephemerons.
    ephemerons: Vec<u32>,
}

/// Bump-allocation window boxed inside [`Meta`] so compiled code can read and advance it at a fixed address.
#[repr(C)]
struct Bump {
    /// Current bump-allocation cursor word index (`cursor..hole_end`).
    cursor: Cell<usize>,
    /// Fast-path upper bound: equals `hole_end` normally, or `cursor` during failure injection so every allocation takes `reserve_slow`.
    end: Cell<usize>,
    /// Bytes allocated since the last collection.
    young: Cell<usize>,
}

const _: () = {
    assert!(std::mem::offset_of!(Bump, cursor) == 0);
    assert!(std::mem::offset_of!(Bump, end) == size_of::<usize>());
    assert!(std::mem::offset_of!(Bump, young) == 2 * size_of::<usize>());
    assert!(size_of::<Bump>() == 3 * size_of::<usize>());
};

/// Byte offset of `cursor` in the window at [`Arena::alloc_window`].
pub const ALLOC_WINDOW_CURSOR: usize = std::mem::offset_of!(Bump, cursor);
/// Byte offset of `end` in the window.
pub const ALLOC_WINDOW_END: usize = std::mem::offset_of!(Bump, end);
/// Byte offset of `young` in the window.
pub const ALLOC_WINDOW_YOUNG: usize = std::mem::offset_of!(Bump, young);
/// Bytes of the window.
pub const ALLOC_WINDOW_BYTES: usize = size_of::<Bump>();

/// Arena metadata outside the region.
struct Meta {
    /// Maximum pages this arena can hand out (covers `2x` the budget limit for evacuation).
    page_count: usize,
    /// Free pages whose physical memory has been released to the OS.
    released: PageSet,
    /// High-water page count handed out from the start of the region.
    used: Cell<usize>,
    budget: Budget,
    /// Current bump-allocation window (`cursor`, `end`, `young`), boxed so compiled code reads it at a fixed address.
    bump: Box<Bump>,
    /// Upper bound of the active bump-allocation hole (`cursor..hole_end`).
    hole_end: Cell<usize>,
    /// Line index (`page * LINES + line`) where the next hole search resumes.
    scan: Cell<usize>,
    /// The bump hole for stack segments (`segment_cursor..segment_end`), on pages flagged `SEGMENTS`.
    segment_cursor: Cell<usize>,
    segment_end: Cell<usize>,
    /// The line where the search for the next segment hole starts.
    segment_scan: Cell<usize>,
    /// Evacuation copy-target bump range (`to_cursor..to_end`).
    to_cursor: Cell<usize>,
    to_end: Cell<usize>,
    /// The bytes of pages that evacuation may still take in this cycle. It starts at half the room left when evacuation
    /// begins, so the copies leave the mutator room after the cycle as well.
    to_room: Cell<usize>,
    /// The bytes of fresh pages that evacuation may still take in this cycle.
    to_fresh: Cell<usize>,
    /// Whether evacuation found no page in this cycle. Evacuated objects fit in one page and evacuation frees no page, so
    /// later objects would find none either. Without this, each of them would search every page again.
    to_failed: Cell<bool>,
    /// The bytes of objects that the last minor collection found young.
    last_young: Cell<usize>,
    /// Count of pages that held live objects at their last sweep.
    occupied: Cell<usize>,
    /// Pages allocated into since the last allocator reset (the only pages that can hold young objects).
    young_pages: PageSet,
    /// Pages with dirty cards.
    dirty_pages: PageSet,
    /// Pages emptied by minor GC, pending OS release in `Arena::settle`.
    emptied: RefCell<Vec<u32>>,
    /// Count of handed-out, unreleased pages currently charged to the budget.
    committed: Cell<usize>,
    /// Lazy-sweep cursor: all pages below this index have been swept.
    sweep_cursor: Cell<usize>,
    /// Set when a major cycle finishes sweeping and free pages need OS release.
    settle: Cell<bool>,
    /// Nursery size in bytes (see [`Meta::size_nursery`]).
    nursery: Cell<usize>,
    /// Upper bound for automatic nursery sizing.
    nursery_cap: usize,
    /// True if [`Arena::set_nursery`] pinned a fixed nursery size.
    nursery_fixed: Cell<bool>,
    /// Major-cycle start threshold on `paced_bytes`.
    threshold: Cell<usize>,
    phase: Cell<Phase>,
    /// True if the active cycle is evacuating candidate pages.
    evacuating: Cell<bool>,
    evacuate_all: Cell<bool>,
    /// Registered type descriptors by type ID (fixed IDs grow up from 0; dynamic IDs grow down from `TYPES - 1`).
    descs: Chunked<Cell<Option<&'static Desc>>, 256, { TYPES / 256 }>,
    /// One past the highest fixed type ID registered.
    low: Cell<usize>,
    /// Next dynamic type ID to assign.
    next: Cell<usize>,
    /// Direct-mapped cache for dynamic `TypeId -> u16` lookups (indexed via [`cache_slot`]).
    cache: [Cell<Option<(TypeId, u16)>>; 64],
    roots: Box<[Cell<u64>]>,
    /// Root slots that a host outside the arena reads and writes in place, such as the wasm host through the runtime's
    /// memory. Each collection scans them all and fixes them when objects move, as for `roots`, so a write needs no barrier.
    /// [`Mutation::grow_host_roots`] replaces the table, which moves it.
    host_roots: RefCell<Box<[Cell<u64>]>>,
    stacks: RefCell<Vec<Rc<StackRecord>>>,
    /// The segments that stacks have left since the collector ran last, for [`Heap::settle_stacks`].
    lingering: RefCell<Vec<u32>>,
    handles: RefCell<Vec<Rc<RootRecord>>>,
    /// Root table shared with all [`Handle`] / [`WeakHandle`] instances.
    rooted: Rc<RootTable>,
    /// Unique arena ID checked by external handles.
    id: u64,
    hosts: RefCell<Vec<HostSlot>>,
    free_hosts: RefCell<Vec<u32>>,
    /// Dead host values queued for deferred dropping outside the collector.
    dead_hosts: RefCell<Vec<Box<dyn Any>>>,
    frozen: FrozenTable,
    host_marks: HostMarks,
    work: RefCell<Work>,
    /// Last charged byte total for out-of-region collector tables and work lists.
    tables: Cell<usize>,
    /// Test-only stress mode: runs a minor GC and a major slice of this many bytes every step.
    stress: Cell<Option<usize>>,
    /// Major-cycle work bytes performed per byte allocated.
    pace: Cell<usize>,
    /// Accumulated major-cycle work debt (flushed once `>= MIN_SLICE`).
    debt: Cell<usize>,
    /// `made()` threshold at which the current step owes GC work.
    step_end: Cell<usize>,
    /// True while a step that [`Arena::open_step`] opened is held. It counts as one level of `depth`.
    held: Cell<bool>,
    /// Work bytes completed in the current (`cycle_work`) and previous (`last_work`) major cycles.
    cycle_work: Cell<usize>,
    last_work: Cell<usize>,
    /// True if the last reserve-triggered full GC left less than `1 / STARVED_FREE` free (see [`STARVED_FREE`]).
    starved: Cell<bool>,
    /// One past the highest page ever handed out. No page at or past it was written.
    high_water: Cell<usize>,
    /// Whether the last full collection inside the running step left less than `1 / STARVED_FREE` free.
    short: Cell<bool>,
    /// The number of major cycles in a row that left the arena short of room, so that the next cycle had to start at once.
    cramped: Cell<usize>,
    /// True if the previous [`Arena::step`] failed an allocation.
    failed_last: Cell<bool>,
    /// The number of [`Arena::mutate`] calls running, counting nested ones.
    depth: Cell<usize>,
    /// The number of [`Collecting`] scopes open. See [`Mutation::collecting`].
    collecting: Cell<usize>,
    /// Whether a collection runs inside a step. Nothing may move then.
    in_step: Cell<bool>,
    /// How many instruction loops are running. See [`Mutation::enter_loop`].
    loops: Cell<u32>,
    /// `budget.used()` after the last collection inside the current step, or 0 if none ran.
    step_collected: Cell<usize>,
    /// The number of collections that ran inside a step.
    step_collections: Cell<u64>,
    /// Whether a collection inside a step refunded dead values whose memory is not freed yet. The next
    /// [`Arena::finish`] then frees all of them.
    refunded_dead: Cell<bool>,
    /// `made()` when [`Arena::begin_step`] last ran.
    step_start: Cell<usize>,
    /// Unaccounted collector work bytes for VM fuel (see [`Mutation::take_collector_work`]).
    unpaid: Cell<usize>,
    /// The work left of the current allowance, and the allowance. See [`Mutation::spend_work`]. The work left is boxed so
    /// that compiled code can count down at a fixed address while the arena moves. See [`Arena::work_addr`].
    work_left: Box<Cell<u64>>,
    /// 1 while [`Phase::Marking`], else 0. Boxed, like `work_left`, so compiled code can read it at a fixed address.
    marking: Box<Cell<u64>>,
    work_limit: Cell<u64>,
    collections: Cell<u64>,
    minors: Cell<u64>,
    /// Count of evacuating collections (invalidates identity-hashed tables).
    evacuations: Cell<u64>,
    /// Count of weak references cleared because their target, a table shape or a symbol, died. See [`Arena::hint_changes`].
    hint_deaths: Cell<u64>,
    /// Bytes charged for live host values.
    host_bytes: Cell<usize>,
    /// Bytes that the host reported with [`Mutation::charge_outer`], against the budget and only for pacing.
    outer_charged: Cell<usize>,
    outer_paced: Cell<usize>,
    /// The outer bytes reported since the last collection. A minor collection may free the objects that they are for.
    outer_young: Cell<usize>,
    /// The outer bytes reported since the last major cycle ended, less those given back after a minor collection. `settled` does not
    /// count them.
    outer_new: Cell<usize>,
    /// Whether the last collection was a minor one.
    minor_last: Cell<bool>,
    /// `paced_bytes()` when the last major cycle ended, less the outer bytes given back since. It sets the threshold.
    settled: Cell<usize>,
    /// Minimum starting generation for newly appended host slots (exceeds all truncated slots so stale refs never alias).
    host_floor: Cell<u32>,
}

#[derive(Clone, Copy)]
struct Heap<'a> {
    words: &'a RegionWords,
    records: &'a RecordWords,
    m: &'a Meta,
}

/// Masks `index` to `0..WORDS` to elide bounds checks (small constant field offsets land in `SLACK` at worst).
#[inline]
fn mask(index: usize) -> usize {
    index & (WORDS - 1)
}

const MIN_THRESHOLD: usize = 64 << 10;
/// The smallest size that the nursery takes by itself, in an arena whose limit allows this much.
const MIN_NURSERY: usize = 256 << 10;

impl Meta {
    fn set_phase(&self, phase: Phase) {
        self.phase.set(phase);
        self.marking.set(u64::from(phase == Phase::Marking));
    }

    /// Returns the heap size tracked for GC pacing: occupied pages plus live host, old frozen and old outer bytes
    /// (since only major collections reclaim them).
    fn paced_bytes(&self) -> usize {
        self.inner_bytes() + self.outer_bytes() - self.outer_young.get()
    }

    /// Returns the part of [`Meta::paced_bytes`] that the arena itself holds.
    fn inner_bytes(&self) -> usize {
        self.occupied.get() * PAGE * 8 + self.host_bytes.get() + self.frozen.live()
    }

    /// Returns the bytes that the host reported for what its externals keep alive.
    fn outer_bytes(&self) -> usize {
        self.outer_charged.get() + self.outer_paced.get()
    }

    /// Counts `bytes` that the host reported just now.
    fn add_outer(&self, bytes: usize) {
        let most = self.outer_bytes();
        self.outer_young.set(self.outer_young.get().saturating_add(bytes).min(most));
        self.outer_new.set(self.outer_new.get().saturating_add(bytes).min(most));
    }

    /// Accounts for `bytes` that the host gave back just now. It learned from the bits of the last collection that they are free.
    fn drop_outer(&self, bytes: usize) {
        // A minor collection frees objects made since the last cycle, whose bytes that cycle did not count.
        let mut new = 0;
        if self.minor_last.get() {
            new = bytes.min(self.outer_new.get());
        }
        let most = self.outer_bytes();
        self.outer_new.set((self.outer_new.get() - new).min(most));
        self.outer_young.set(self.outer_young.get().min(most));
        self.settled.set(self.settled.get().saturating_sub(bytes - new));
    }

    /// Sets the size at which the next major cycle starts from [`Meta::settled`]: twice that size, but no more than half of what
    /// the budget still has. Bytes that are only paced take nothing from the budget.
    fn set_threshold(&self) {
        let size = self.settled.get();
        let left = self.budget.limit().saturating_sub(size.saturating_sub(self.outer_paced.get()));
        self.threshold.set(size.saturating_mul(2).max(MIN_THRESHOLD).min(size.saturating_add(left / 2)));
    }

    /// Resizes the nursery to match post-GC live size (clamped to `[MIN_NURSERY, nursery_cap]`,
    /// at most 4 MiB) unless fixed via [`Arena::set_nursery`]. Scales minor-GC frequency with heap size.
    fn size_nursery(&self) {
        if !self.nursery_fixed.get() {
            let floor = MIN_NURSERY.min(self.nursery_cap);
            self.nursery.set(self.inner_bytes().next_multiple_of(PAGE * 8).clamp(floor, self.nursery_cap));
        }
    }

    /// Estimates work (in bytes) for a new major cycle: `1.25x` the previous cycle, or full trace + sweep initially.
    fn cycle_work(&self) -> usize {
        match self.last_work.get() {
            0 => self.occupied.get() * PAGE * 8 + self.used.get() * SWEEP_COST,
            last => last + last / 4,
        }
    }

    /// Returns bytes allocatable before touching the reserve (excluding free committed pages, including `young`).
    fn room(&self) -> usize {
        self.budget.room_past(self.charged())
    }

    /// Returns effective memory usage against the limit (committed occupied pages + `young` + non-page charges).
    fn charged(&self) -> usize {
        let pages = (self.committed.get() - self.occupied.get().min(self.committed.get())) * PAGE_COST;
        self.budget.used().saturating_sub(pages) + self.bump.young.get()
    }

    /// Trims `used` back to the last committed page so trailing released pages can be handed out fresh.
    fn drop_released_end(&self) {
        let used = self.used.get();
        self.used.set((1..used).rev().find(|&page| !self.released.contains(page)).map_or(1, |page| page + 1));
    }

    /// Records `work` bytes of collector work to be charged to future fuel accounting.
    fn pay_later(&self, work: usize) {
        self.unpaid.set(self.unpaid.get().saturating_add(work));
    }

    /// Returns whether no table that a collection changes is borrowed.
    fn tables_free(&self) -> bool {
        self.work.try_borrow_mut().is_ok()
            && self.hosts.try_borrow_mut().is_ok()
            && self.free_hosts.try_borrow_mut().is_ok()
            && self.dead_hosts.try_borrow_mut().is_ok()
            && self.handles.try_borrow_mut().is_ok()
            && self.stacks.try_borrow_mut().is_ok()
            && self.lingering.try_borrow_mut().is_ok()
            && self.emptied.try_borrow_mut().is_ok()
    }

    /// Returns whether free space is below `limit / STARVED_FREE` (indicating live data nearly fills the heap).
    fn short_of_free(&self) -> bool {
        self.budget.limit().saturating_sub(self.charged()) < self.budget.limit() / STARVED_FREE
    }

    /// Returns whether a major cycle must start now (at up to `MAX_PACE`) to finish before hitting the reserve.
    fn short_of_room(&self) -> bool {
        self.room() <= self.cycle_work() / MAX_PACE + MIN_SLICE
    }

    /// Returns total bytes allocated in young objects/frozen values plus live host values and outer bytes.
    fn made(&self) -> usize {
        self.young_bytes() + self.host_bytes.get() + self.outer_bytes()
    }

    /// Sets up a step that is not nested: its allowance and its counts.
    fn start_step(&self) {
        self.step_end.set(self.made().saturating_add(self.step_allowance()));
        self.step_collected.set(0);
        self.short.set(false);
        // A scope cannot outlive its step. One that was leaked must not let later steps collect.
        self.collecting.set(0);
        self.loops.set(0);
    }

    /// Returns young bytes (objects + young frozen values) reclaimable by a minor collection.
    fn young_bytes(&self) -> usize {
        self.bump.young.get() + self.frozen.young_bytes()
    }

    /// Returns the bytes that fill the nursery: the young ones, and what the host reported since the last collection.
    fn nursery_bytes(&self) -> usize {
        self.young_bytes() + self.outer_young.get()
    }

    /// Returns bytes the current step can allocate before [`Arena::step`] owes a minor GC or major slice.
    fn step_allowance(&self) -> usize {
        if self.phase.get() != Phase::Idle {
            return (MIN_SLICE - self.debt.get().min(MIN_SLICE)).div_ceil(self.pace.get().max(1));
        }
        let nursery = self.nursery.get().saturating_sub(self.nursery_bytes());
        let threshold = self.threshold.get().saturating_sub(self.paced_bytes());
        let room = self.room().saturating_sub(self.cycle_work() / MAX_PACE + MIN_SLICE);
        nursery.min(threshold).min(room)
    }

    /// Gives the running step a new allowance after collector work inside it. Near a full heap [`Meta::step_allowance`] is
    /// zero between cycles, and every allocation would start another cycle, so the allowance then has a lower bound.
    fn renew_step(&self) {
        let mut allowance = self.step_allowance();
        if self.phase.get() == Phase::Idle {
            allowance = allowance.max(self.cycle_work() / RETRY_SHARE + MIN_SLICE);
        }
        // A minor collection lowers `made`, so the next count starts after the work.
        self.step_start.set(self.made());
        self.step_end.set(self.made().saturating_add(allowance));
    }
}

/// Shrinks the capacity of `table` if most of it is unused. Some spare capacity is kept, so the table does not regrow at once.
fn shrink<T>(table: &mut Vec<T>) {
    if table.capacity() > 4 * table.len() + 64 {
        table.shrink_to(2 * table.len() + 16);
    }
}
/// The most outer bytes that are only paced. The limit keeps sums of sizes in range on wasm32.
const MAX_PACED: usize = usize::MAX / 4;
/// The bytes charged for a committed page: its words and its `Page` record.
const PAGE_COST: usize = (PAGE + PAGE_WORDS) * 8;

/// Returns the bytes that objects of `words` words in all, headers included, take from the budget. The metadata of their
/// pages is charged with them. Objects that do not fill their last line take a little more.
#[inline]
pub const fn room_for_words(words: usize) -> usize {
    // The clamp keeps the product in range. An operation calls this for each run, so it avoids a saturating multiply.
    let most = usize::MAX / PAGE_COST;
    let words = if words < most {
        words
    } else {
        most
    };
    words * PAGE_COST / PAGE
}
/// Sweeping one page counts as this many bytes of slice work.
const SWEEP_COST: usize = PAGE;
const MIN_SLICE: usize = 64 << 10;
const STEP_MUL: usize = 2;
const MAX_PACE: usize = 16;
/// Collector work inside a step waits until the step made at least `1 / RETRY_SHARE` of the bytes that a major cycle handles.
/// So filling an arena with live data takes a bounded number of cycles.
const RETRY_SHARE: usize = 64;
/// Minimum free fraction (`1 / STARVED_FREE`, i.e. 12.5%) required after a reserve-triggered full
/// GC; falling below this marks the arena starved so [`Arena::step`] fails fast with
/// [`StepError::OutOfMemoryCollectionFailed`] instead of thrashing.
const STARVED_FREE: usize = 8;
/// Major cycles in a row that may leave the arena short of room before it counts as having reached the reserve.
const CRAMPED_CYCLES: usize = 8;

/// The most items an object can have. The header holds 32 bits of length. On 32-bit targets the cap is lower, so an object's
/// size in words and its end index cannot overflow.
const MAX_ITEMS: usize = if usize::BITS > 32 {
    u32::MAX as usize
} else {
    usize::MAX / 16
};
/// The most dead host values, and the most dead frozen values, that are freed after one step.
const FREE_BATCH: usize = 1024;

/// Counts a running [`Arena::mutate`] until it returns or unwinds.
struct Nested<'a>(&'a Cell<usize>);

impl Drop for Nested<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() - 1);
    }
}

/// Returns the collector's view of an arena's parts.
#[inline]
fn view<'a>(memory: &'a Region, records: &'a Region, meta: &'a Meta) -> Heap<'a> {
    let words = memory.words().first_chunk().expect("the word region is at least WORDS + SLACK long");
    let records = records.words().first_chunk().expect("the record region is RECORDS long");
    Heap { words, records, m: meta }
}

pub struct Arena {
    memory: Region,
    records: Region,
    meta: Meta,
}

impl Drop for Arena {
    fn drop(&mut self) {
        // The arena writes only the words and records of pages it handed out. Memory that a later region reuses is zeroed
        // only below them.
        let pages = self.meta.high_water.get();
        self.memory.written_below(pages * PAGE);
        self.records.written_below(pages * PAGE_WORDS);
    }
}

impl Arena {
    /// Creates an arena with a `limit`-byte budget and `roots` value roots.
    /// Region objects are capped at [`REGION`] bytes; host and frozen values may use the remainder.
    ///
    /// # Panics
    ///
    /// Panics if the OS cannot reserve virtual address space (use [`Arena::try_new`] to handle errors).
    pub fn new(limit: usize, roots: usize) -> Self {
        Self::try_new(limit, roots).expect("reserve the arena's memory")
    }

    /// Like [`Arena::new`], but returns `OutOfMemory` if the system cannot reserve the region's address space.
    pub fn try_new(limit: usize, roots: usize) -> Result<Self, OutOfMemory> {
        let memory = Region::new(WORDS + SLACK).ok_or(OutOfMemory)?;
        let records = Region::new(RECORDS).ok_or(OutOfMemory)?;
        // Page 0 holds no object, so index 0 can mean no object. The page table covers twice the limit, so evacuation has room
        // to copy every object.
        let pages = (limit / (PAGE * 8)).clamp(1, PAGES / 2 - 1);
        let count = 2 * pages + 2;
        let id = NEXT_ARENA.fetch_add(1, Ordering::Relaxed);
        let meta = Meta {
            page_count: count,
            released: PageSet::new(count),
            used: Cell::new(1),
            budget: Budget::new(limit),
            bump: Box::new(Bump { cursor: Cell::new(0), end: Cell::new(0), young: Cell::new(0) }),
            hole_end: Cell::new(0),
            scan: Cell::new(LINES),
            segment_cursor: Cell::new(0),
            segment_end: Cell::new(0),
            segment_scan: Cell::new(LINES),
            to_cursor: Cell::new(0),
            to_end: Cell::new(0),
            to_room: Cell::new(0),
            to_fresh: Cell::new(0),
            to_failed: Cell::new(false),
            last_young: Cell::new(0),
            occupied: Cell::new(0),
            young_pages: PageSet::new(count),
            dirty_pages: PageSet::new(count),
            emptied: RefCell::new(Vec::new()),
            committed: Cell::new(0),
            sweep_cursor: Cell::new(0),
            settle: Cell::new(false),
            nursery: Cell::new(MIN_NURSERY.min((limit / 8).clamp(64 << 10, 4 << 20))),
            nursery_cap: (limit / 8).clamp(64 << 10, 4 << 20),
            nursery_fixed: Cell::new(false),
            threshold: Cell::new(MIN_THRESHOLD.min(pages * PAGE * 8 / 2)),
            phase: Cell::new(Phase::Idle),
            evacuating: Cell::new(false),
            evacuate_all: Cell::new(false),
            descs: Chunked::new(),
            low: Cell::new(1),
            next: Cell::new(TYPES - 1),
            cache: [const { Cell::new(None) }; 64],
            // Three more roots, after the program's roots, hold the arena's printer, its builtin struct types and its intern table.
            roots: vec![Cell::new(Value::NULL.word); roots + RESERVED_ROOTS].into_boxed_slice(),
            host_roots: RefCell::new(Box::new([])),
            stacks: RefCell::new(Vec::new()),
            lingering: RefCell::new(Vec::new()),
            handles: RefCell::new(Vec::new()),
            rooted: Rc::new(RootTable::new(id)),
            id,
            hosts: RefCell::new(Vec::new()),
            free_hosts: RefCell::new(Vec::new()),
            dead_hosts: RefCell::new(Vec::new()),
            host_bytes: Cell::new(0),
            outer_charged: Cell::new(0),
            outer_paced: Cell::new(0),
            outer_young: Cell::new(0),
            outer_new: Cell::new(0),
            minor_last: Cell::new(false),
            settled: Cell::new(0),
            host_floor: Cell::new(0),
            frozen: FrozenTable::new(limit),
            host_marks: HostMarks::new(),
            work: RefCell::new(Work::default()),
            tables: Cell::new(0),
            stress: Cell::new(None),
            pace: Cell::new(STEP_MUL),
            step_end: Cell::new(0),
            held: Cell::new(false),
            debt: Cell::new(0),
            cycle_work: Cell::new(0),
            last_work: Cell::new(0),
            starved: Cell::new(false),
            high_water: Cell::new(1),
            short: Cell::new(false),
            cramped: Cell::new(0),
            failed_last: Cell::new(false),
            depth: Cell::new(0),
            collecting: Cell::new(0),
            in_step: Cell::new(false),
            loops: Cell::new(0),
            step_collected: Cell::new(0),
            step_collections: Cell::new(0),
            refunded_dead: Cell::new(false),
            step_start: Cell::new(0),
            unpaid: Cell::new(0),
            work_left: Box::new(Cell::new(u64::MAX)),
            marking: Box::new(Cell::new(0)),
            work_limit: Cell::new(u64::MAX),
            collections: Cell::new(0),
            minors: Cell::new(0),
            evacuations: Cell::new(0),
            hint_deaths: Cell::new(0),
        };
        if let Some(boxed) = meta.descs.get_or_grow(0) {
            boxed.set(Some(&Boxed::DESC));
        }
        meta.budget.force((roots + RESERVED_ROOTS) * 8);
        Ok(Self { memory, records, meta })
    }

    // Every `mutate` builds the view, so it is inlined into hosts that call `mutate` once per operation.
    #[inline]
    fn heap(&self) -> Heap<'_> {
        view(&self.memory, &self.records, &self.meta)
    }

    /// Finalizes a collection: releases excess free pages, drops up to `free` dead host and frozen
    /// values (bounding drop pauses), and reconciles collector-table budget charges.
    fn finish(&mut self, free: usize) {
        // Dead values that a collection inside a step refunded are freed at once, so memory stays over the limit for one step at most.
        let free = if self.meta.refunded_dead.replace(false) {
            usize::MAX
        } else {
            free
        };
        self.settle();
        let dead = {
            let mut dead = self.meta.dead_hosts.borrow_mut();
            let keep = dead.len().saturating_sub(free);
            dead.split_off(keep)
        };
        drop(dead);
        let meta = &mut self.meta;
        meta.frozen.free_dead(&meta.budget, free);
        self.charge_tables();
    }

    /// Reconciles budget charges for out-of-region collector tables and work lists (which grow infallibly during GC).
    fn charge_tables(&self) {
        let meta = &self.meta;
        let work = meta.work.borrow();
        let bytes = (work.gray.capacity() + work.holders.capacity() + work.ephemerons.capacity()) * size_of::<u32>()
            + (work.fixups.capacity() + work.weak_runs.capacity()) * size_of::<(u32, u32)>()
            + meta.hosts.borrow().capacity() * size_of::<HostSlot>()
            + meta.free_hosts.borrow().capacity() * size_of::<u32>()
            + meta.dead_hosts.borrow().capacity() * size_of::<Box<dyn Any>>()
            + meta.stacks.borrow().capacity() * size_of::<Rc<StackRecord>>()
            + meta.lingering.borrow().capacity() * size_of::<u32>()
            + meta.handles.borrow().capacity() * size_of::<Rc<RootRecord>>()
            + meta.rooted.bytes()
            + meta.frozen.table_bytes();
        let before = meta.tables.replace(bytes);
        if bytes > before {
            meta.budget.force(bytes - before);
        } else {
            meta.budget.refund(before - bytes);
        }
    }

    /// Refunds freed pages after sweeping (keeping one nursery's worth warm) and trims `used`.
    fn settle(&mut self) {
        let heap = self.heap();
        let meta = heap.m;
        if meta.phase.get() != Phase::Idle {
            return;
        }
        let emptied = std::mem::take(&mut *meta.emptied.borrow_mut());
        // Free pages are kept for the objects of one nursery. Pacing counts them as room, but frozen values and other charges
        // outside the pages cannot use them, so only as many are kept as the objects of the last nursery filled.
        let warm = meta.nursery.get().min(meta.last_young.get()) / (PAGE * 8);
        if meta.settle.replace(false) {
            heap.give_back(1..meta.used.get(), warm);
        } else if !emptied.is_empty() {
            heap.give_back(emptied.into_iter().map(|page| page as usize), warm);
        } else {
            return;
        }
        meta.drop_released_end();
    }

    /// Refunds all reclaimable pages after a minor GC (for idle periods).
    /// No-op during an active major cycle; call [`Arena::collect`] first to release everything.
    pub fn trim(&mut self) {
        if self.meta.phase.get() != Phase::Idle {
            return;
        }
        self.heap().minor();
        self.finish(usize::MAX);
        let heap = self.heap();
        heap.give_back(1..heap.m.used.get(), 0);
        heap.m.drop_released_end();
    }

    /// Runs `body` in a step that never collects. It takes `&self`, so `body` can run further
    /// steps on the same arena. A nested step allocates from the window of the step it runs in.
    ///
    /// The collector works only through methods that take `&mut self`, such as [`Arena::step`] and
    /// [`Arena::end_step`]. So no object or stack segment moves while any step is alive.
    pub fn mutate<R>(&self, body: impl for<'gc> FnOnce(&Mutation<'gc>) -> R) -> R {
        let meta = &self.meta;
        let depth = meta.depth.get();
        if depth == 0 {
            meta.start_step();
        }
        meta.depth.set(depth + 1);
        let _nested = Nested(&meta.depth);
        body(&Mutation { heap: self.heap(), _brand: PhantomData })
    }

    /// Holds a step open until [`Arena::close_step`], for a host that enters the arena through many short calls, such as
    /// the exports of a Wasm runtime. Each [`Arena::mutate`] then runs nested in it: it skips the setup of a step, and no
    /// collection runs inside it except [`Mutation::collect_in_held_step`]. Opening a held step does nothing.
    ///
    /// Close the step before [`Arena::end_step`] or a collection, so that they see the step's end.
    pub fn open_step(&self) {
        let meta = &self.meta;
        if meta.held.get() {
            return;
        }
        if meta.depth.get() == 0 {
            meta.start_step();
        }
        meta.depth.set(meta.depth.get() + 1);
        meta.held.set(true);
    }

    /// Ends the step that [`Arena::open_step`] holds. Closing when none is held does nothing.
    pub fn close_step(&self) {
        let meta = &self.meta;
        if meta.held.replace(false) {
            meta.depth.set(meta.depth.get() - 1);
        }
    }

    /// Frees the Rust-owned memory of the dead values that collections inside the step refunded. Nothing borrows them
    /// while the arena is borrowed mutably, so a host that collects inside a held step frees them here, not when the step
    /// ends. Otherwise a long step holds memory past the limit.
    pub fn free_refunded(&mut self) {
        if !self.meta.refunded_dead.replace(false) {
            return;
        }
        let dead = std::mem::take(&mut *self.meta.dead_hosts.borrow_mut());
        drop(dead);
        let meta = &mut self.meta;
        meta.frozen.free_dead(&meta.budget, usize::MAX);
    }

    /// Runs `body` like `mutate`, then performs paced GC work (minor GC when the nursery fills,
    /// major cycle start/slices when thresholds or reserve proximity require it, plus one batch of
    /// dead host/frozen drops).
    ///
    /// - If `body` draws on the reserve, runs a full GC; if < 1/8 of the limit remains free, marks
    ///   the arena starved so subsequent steps fail with [`StepError::OutOfMemoryCollectionFailed`]
    ///   until memory is freed.
    /// - If any allocation fails, drops `body`'s return value, runs a full GC, and returns
    ///   [`StepError::OutOfMemory`] (or [`StepError::OutOfMemoryCollectionFailed`] if starved or
    ///   if the previous step also failed). Mutations made before the failure persist so the caller
    ///   can resume/retry.
    ///
    /// This is [`Arena::begin_step`], [`Arena::mutate`] and [`Arena::end_step`] in one call.
    pub fn step<R>(&mut self, body: impl for<'gc> FnOnce(&Mutation<'gc>) -> R) -> Result<R, StepError> {
        self.begin_step()?;
        let result = self.mutate(body);
        if self.meta.budget.failed() {
            drop(result);
            return Err(self.failed_step());
        }
        self.end_step()?;
        Ok(result)
    }

    /// Starts a step whose body runs through [`Arena::mutate`], for a host that keeps the arena where
    /// only `&Arena` reaches it during the body. [`Arena::end_step`] finishes the step.
    ///
    /// Fails with [`StepError::OutOfMemoryCollectionFailed`] if the arena is starved and a full
    /// collection frees too little.
    pub fn begin_step(&mut self) -> Result<(), StepError> {
        if self.meta.starved.get() {
            self.collect();
            self.meta.starved.set(self.meta.short_of_free());
            if self.meta.starved.get() {
                return Err(StepError::OutOfMemoryCollectionFailed);
            }
            // The host dropped some of its values. A failed allocation can be tried again.
            self.meta.failed_last.set(false);
        }
        self.meta.budget.clear_failed();
        self.meta.step_start.set(self.meta.made());
        Ok(())
    }

    /// Finishes a step that [`Arena::begin_step`] started: does the collector's work that
    /// [`Arena::step`] does after its body, and fails in the same way.
    ///
    /// Without a matching `begin_step`, it still paces the collector by what was made since the
    /// last step ended.
    pub fn end_step(&mut self) -> Result<(), StepError> {
        let allocated = self.meta.made().saturating_sub(self.meta.step_start.get());
        let ended = self.after_step(allocated);
        // A minor collection lowers `made`, so the next count starts after the work.
        self.meta.step_start.set(self.meta.made());
        ended
    }

    /// Returns whether ending the step and starting another one would do more than count what was made: the collector owes work,
    /// an allocation failed, or dead values outside the pages wait to be freed. A host with many short steps goes on in the same
    /// one until then.
    pub fn step_end_due(&self) -> bool {
        let meta = &self.meta;
        let budget = &meta.budget;
        budget.failed()
            || budget.due()
            || meta.starved.get()
            || meta.stress.get().is_some()
            || meta.made() >= meta.step_end.get()
            || meta.refunded_dead.get()
            || !meta.dead_hosts.borrow().is_empty()
            || meta.frozen.has_dead()
    }

    /// Does the collector's work after a step in which `allocated` bytes were made.
    fn after_step(&mut self, allocated: usize) -> Result<(), StepError> {
        if self.meta.budget.failed() {
            return Err(self.failed_step());
        }
        self.meta.failed_last.set(false);
        if self.meta.budget.due() {
            self.collect();
            self.meta.starved.set(self.meta.short_of_free());
            return Ok(());
        }
        if let Some(work) = self.meta.stress.get() {
            self.heap().minor();
            self.heap().start();
            self.heap().work(work);
            self.finish(FREE_BATCH);
            return Ok(());
        }
        let meta = &self.meta;
        // The host gives back what this minor collection frees only later. So the bytes that it reported last do not count yet.
        let mut unsettled = 0;
        if meta.phase.get() == Phase::Idle && meta.nursery_bytes() >= meta.nursery.get() {
            unsettled = meta.outer_young.get();
            self.heap().minor();
        }
        let meta = &self.meta;
        if meta.phase.get() == Phase::Idle && (meta.paced_bytes() - unsettled >= meta.threshold.get() || meta.short_of_room()) {
            // Cycles that each leave the arena short of room follow each other at once, and each frees little. Many in a row
            // could run for a long time without reaching the reserve, so the arena is then treated as if it had reached it.
            if meta.cramped.get() > CRAMPED_CYCLES {
                meta.cramped.set(0);
                self.collect();
                self.meta.starved.set(self.meta.short_of_free());
                return Ok(());
            }
            if meta.young_bytes() > 0 {
                self.heap().minor();
            }
            self.heap().start();
            // Set a pace that finishes the cycle before the room runs out.
            let meta = &self.meta;
            meta.pace.set(meta.cycle_work().div_ceil(meta.room().max(1)).max(STEP_MUL));
            meta.debt.set(0);
        }
        let meta = &self.meta;
        if meta.phase.get() != Phase::Idle {
            let debt = meta.debt.get().saturating_add(allocated.saturating_mul(meta.pace.get()));
            meta.debt.set(debt);
            if debt >= MIN_SLICE {
                meta.debt.set(0);
                self.heap().work(debt);
            }
        }
        self.finish(FREE_BATCH);
        Ok(())
    }

    /// Handles a step in which an allocation failed: runs a full collection and returns the error.
    fn failed_step(&mut self) -> StepError {
        self.collect();
        self.meta.starved.set(self.meta.short_of_free());
        // A step after a failed one starts after a full collection. If it fails again, the allocation cannot be made.
        if self.meta.failed_last.replace(true) || self.meta.starved.get() {
            return StepError::OutOfMemoryCollectionFailed;
        }
        StepError::OutOfMemory
    }

    /// Finishes any cycle in progress, then runs a full cycle.
    pub fn collect(&mut self) {
        self.heap().work(usize::MAX);
        self.heap().start();
        self.heap().work(usize::MAX);
        self.finish(usize::MAX);
        self.meta.budget.clear_due();
    }

    /// Collects young objects only, if no major cycle is running.
    pub fn collect_minor(&mut self) {
        self.heap().minor();
        self.finish(usize::MAX);
    }

    /// Starts a major cycle if idle, performs ~`work` bytes of GC work, and drops one batch of dead host/frozen values.
    pub fn collect_slice(&mut self, work: usize) {
        self.heap().start();
        self.heap().work(work);
        self.finish(FREE_BATCH);
    }

    pub fn phase(&self) -> Phase {
        self.meta.phase.get()
    }

    pub fn collections(&self) -> (u64, u64) {
        (self.meta.collections.get(), self.meta.minors.get())
    }

    /// Returns a count that changes when a collection moves objects, or frees a table shape or a symbol that a weak reference
    /// held. A cache that names a shape or a symbol by its word index stays valid while the count is unchanged.
    ///
    /// Every shape that a table can have is held weakly by its parent shape or its plain shape, up to the arena's root shape,
    /// and every interned symbol by the intern table. So a collection that frees such an object clears at least one of those
    /// weak references, which this counts.
    pub fn hint_changes(&self) -> u64 {
        self.meta.evacuations.get().wrapping_add(self.meta.hint_deaths.get())
    }

    /// Charges `bytes` kept outside the arena for as long as the arena lives, such as the cells of compiled code. Fails as an
    /// allocation does if the budget cannot cover them.
    pub fn charge_kept(&self, bytes: usize) -> Result<(), OutOfMemory> {
        self.meta.budget.charge_outside(bytes)
    }

    /// Sets the most bytes that may be charged for memory outside the pages: [`Charge`]s, [`Arena::charge_kept`], and what
    /// [`Mutation::fits`] admits. A host whose heap for that memory is smaller than the budget sets it, so a large compile or
    /// buffer fails with [`OutOfMemory`] before the heap runs out. There is no limit until it is set.
    pub fn set_outside_limit(&self, bytes: usize) {
        self.meta.budget.set_outside_limit(bytes);
    }

    /// Bytes covered by handed-out pages (`0..used`), dropping when trailing pages are released.
    pub fn pages_bytes(&self) -> usize {
        (self.meta.used.get() - 1) * PAGE * 8
    }

    /// Bytes of committed (handed-out, unreleased) pages.
    pub fn committed_bytes(&self) -> usize {
        let meta = &self.meta;
        let used = meta.used.get();
        (used - 1 - (1..used).filter(|&page| meta.released.contains(page)).count()) * PAGE * 8
    }

    /// Bytes of pages that held live objects at their last sweep.
    pub fn occupied_bytes(&self) -> usize {
        self.meta.occupied.get() * PAGE * 8
    }

    /// Returns the number of marked objects. After [`Arena::collect`], these are the live objects.
    pub fn objects(&mut self) -> usize {
        let heap = self.heap();
        let mut count = 0;
        for page in 0..heap.m.used.get() {
            for (start, mark) in heap.bitmap(page, Bits::Starts).iter().zip(heap.bitmap(page, Bits::Marks)) {
                count += (start.get() & mark.get()).count_ones() as usize;
            }
        }
        count
    }

    /// Returns the bytes of the marked objects. After [`Arena::collect`], these are the bytes of the live objects.
    ///
    /// Unlike [`Arena::used`], the count does not depend on how the objects are spread over pages.
    pub fn live_bytes(&mut self) -> usize {
        let heap = self.heap();
        let mut words = 0;
        for page in 0..heap.m.used.get() {
            for (word, (start, mark)) in heap.bitmap(page, Bits::Starts).iter().zip(heap.bitmap(page, Bits::Marks)).enumerate() {
                let mut live = start.get() & mark.get();
                while live != 0 {
                    let header = heap.words()[page * PAGE + word * 64 + live.trailing_zeros() as usize].get();
                    if let Some(desc) = heap.desc(header) {
                        words += desc.size(header);
                    }
                    live &= live - 1;
                }
            }
        }
        words * 8
    }

    pub fn hosts(&self) -> usize {
        self.meta.hosts.borrow().len()
    }

    /// Returns the number of values that [`Handle`]s keep alive in the arena's root table. A value with several handles counts once for each.
    pub fn handles(&self) -> usize {
        self.meta.rooted.held()
    }

    /// Returns the number of strong and of weak root-table slots in use, for tests that check which handles share one.
    #[cfg(test)]
    pub(crate) fn root_slots(&self) -> (usize, usize) {
        self.meta.rooted.used()
    }

    /// Returns the bytes that the root table takes, for tests that check that it does not grow.
    #[cfg(test)]
    pub(crate) fn root_table_bytes(&self) -> usize {
        self.meta.rooted.bytes()
    }

    /// Returns the base address of the arena's object-word array (useful for Wasm linear-memory
    /// direct indexing at `words_addr + (word_index << 3)`).
    pub fn words_addr(&self) -> usize {
        self.memory.words().as_ptr() as usize
    }

    /// Returns the base address of the page records (see [`crate::layout::RECORD_WORDS`]). Compiled code reads the mark
    /// bits there to skip the write barrier for young objects.
    pub fn records_addr(&self) -> usize {
        self.records.words().as_ptr() as usize
    }

    /// Returns the address of a `u64` that is 1 while a major collection marks and 0 otherwise. Compiled code reads it to
    /// skip the write barrier when the card is already dirty. The address stays the same for the arena's life.
    pub fn marking_addr(&self) -> usize {
        self.meta.marking.as_ptr() as usize
    }

    /// Returns the address of the bump-allocation window (`cursor`, `end`, `young`, each a `usize` in `#[repr(C)]` order).
    /// Compiled code bumps `cursor` up to `end` and adds `size * 8` to `young` to allocate without calling into the runtime.
    /// The address stays the same for the arena's life.
    pub fn alloc_window(&self) -> usize {
        self.meta.bump.cursor.as_ptr() as usize
    }

    /// Registers fixed-number object type `T` in the descriptor table so the collector can trace objects of `T` that
    /// compiled code allocates inline before Rust ever allocates one.
    pub fn register<T: Object>(&mut self) -> Result<(), OutOfMemory> {
        view(&self.memory, &self.records, &self.meta).type_index(&T::DESC).ok_or(OutOfMemory)?;
        Ok(())
    }

    /// Returns the address and the number of the host root slots (see [`Mutation::grow_host_roots`]). Slot `index` is the
    /// `u64` at `address + index * 8`. They stay where they are until the table grows.
    pub fn host_roots(&self) -> (usize, usize) {
        let table = self.meta.host_roots.borrow();
        (table.as_ptr() as usize, table.len())
    }

    /// Returns the window of the bits of the host's indexes (see [`host_marks`]). Its address stays the same for the arena's life.
    pub fn mark_window(&self) -> &MarkWindow {
        self.meta.host_marks.window()
    }

    /// Returns whether the bit of `index` is set.
    pub fn is_index_marked(&self, index: u64) -> bool {
        self.meta.host_marks.is_marked(index)
    }

    /// Returns the address of the `u64` that holds the work left of the allowance. Compiled code counts its own work down
    /// there, so it and [`Mutation::spend_work`] share one allowance. The address stays the same for the arena's life.
    pub fn work_addr(&self) -> usize {
        self.meta.work_left.as_ptr() as usize
    }

    /// Returns the number of frozen values not yet freed. The count includes values that a collection found dead and
    /// that are still waiting to be freed.
    pub fn frozen_values(&self) -> usize {
        self.meta.frozen.count()
    }

    /// Returns the bytes charged against the limit: committed pages, roots, stacks, host values, frozen values, the
    /// collector's tables, and `Charge`s.
    pub fn used(&self) -> usize {
        self.meta.budget.used()
    }

    pub fn peak(&self) -> usize {
        self.meta.budget.peak()
    }

    pub fn limit(&self) -> usize {
        self.meta.budget.limit()
    }

    /// Returns the size of the nursery in bytes. See [`Arena::set_nursery`].
    pub fn nursery(&self) -> usize {
        self.meta.nursery.get()
    }

    /// Fixes the nursery size to `bytes` (rounded up to pages), or `None` to restore automatic
    /// sizing (matching live heap size, clamped to 256 KiB .. min(limit / 8, 4 MiB)).
    pub fn set_nursery(&mut self, bytes: Option<usize>) {
        let meta = &self.meta;
        meta.nursery_fixed.set(bytes.is_some());
        match bytes {
            Some(bytes) => meta.nursery.set(bytes.next_multiple_of(PAGE * 8).max(PAGE * 8)),
            None => meta.size_nursery(),
        }
    }

    /// Sets the reserve size (default 1/16 of the limit) used to let a step finish once the main budget fills; optional allocations never draw on it.
    pub fn set_reserve(&mut self, bytes: usize) {
        self.meta.budget.set_reserve(bytes);
    }

    /// Test helper: lets `allocations` more allocations succeed, then injects a single OOM (`None` disables).
    pub fn fail_after(&mut self, allocations: Option<u64>) {
        let meta = &self.meta;
        meta.budget.fail_after(allocations);
        let limit = if meta.budget.injecting() {
            meta.bump.cursor.get()
        } else {
            meta.hole_end.get()
        };
        meta.bump.end.set(limit);
    }

    /// For testing. Makes every step end with a minor collection and a cycle slice of `work` bytes. `None` turns this off.
    pub fn set_stress(&mut self, work: Option<usize>) {
        self.meta.stress.set(work);
    }

    pub fn set_evacuate_all(&mut self, on: bool) {
        self.meta.evacuate_all.set(on);
    }
}

/// An open scope of [`Mutation::collecting`]. Dropping it closes the scope.
pub struct Collecting<'gc> {
    meta: &'gc Meta,
}

impl Drop for Collecting<'_> {
    fn drop(&mut self) {
        self.meta.collecting.set(self.meta.collecting.get().saturating_sub(1));
    }
}

/// A running instruction loop, from [`Mutation::enter_loop`]. Dropping it reopens the scopes that it closed.
pub struct InLoop<'gc> {
    meta: &'gc Meta,
    collecting: usize,
}

impl Drop for InLoop<'_> {
    fn drop(&mut self) {
        self.meta.loops.set(self.meta.loops.get().saturating_sub(1));
        self.meta.collecting.set(self.collecting);
    }
}

pub struct Mutation<'gc> {
    heap: Heap<'gc>,
    _brand: Brand<'gc>,
}

impl<'gc> Mutation<'gc> {
    /// Allocates a `T` whose fields hold the words in `fields`. The constructors of `#[derive(Object)]` call it.
    #[doc(hidden)]
    #[inline]
    pub fn alloc<T: Object, const N: usize>(&self, fields: [u64; N]) -> Result<Gc<'gc, T>, OutOfMemory> {
        self.alloc_headed(fields, 0)
    }

    /// Like [`Mutation::alloc`], with the fields that the header holds. See [`slot::HeaderPart::store`].
    #[doc(hidden)]
    #[inline(always)]
    pub fn alloc_headed<T: Object, const N: usize>(&self, fields: [u64; N], header: u64) -> Result<Gc<'gc, T>, OutOfMemory> {
        self.heap.alloc_fixed(&T::DESC, &fields, header).map(Gc::new)
    }

    /// Like `alloc_items` with zero-initialized items; kept small enough to inline for frequent small allocations.
    #[doc(hidden)]
    #[inline]
    pub fn alloc_zeroed<T: Object, const N: usize>(&self, fields: [u64; N], len: usize) -> Result<Gc<'gc, T>, OutOfMemory> {
        self.heap.alloc_zeroed(&T::DESC, &fields, len).map(Gc::new)
    }

    #[doc(hidden)]
    pub fn alloc_items<T: Object, const N: usize>(
        &self,
        fields: [u64; N],
        len: usize,
        item: Value<'gc>,
    ) -> Result<Gc<'gc, T>, OutOfMemory> {
        self.heap.alloc(&T::DESC, &fields, len, item.word).map(Gc::new)
    }

    #[inline]
    pub fn type_tag<T: Object>(&self) -> Option<TypeTag<'gc, T>> {
        let ty = match T::DESC.number {
            Some(ty) => ty,
            None => self.heap.type_index(&T::DESC)?,
        };
        Some(TypeTag { ty, _marker: PhantomData })
    }

    /// Applies the write barrier after an external writer (such as Wasm linear memory) stores
    /// `value` at word `owner_index + slot_offset` inside `owner`. No-op if `owner` is not an
    /// object.
    #[inline]
    pub fn write_barrier(&self, owner: Value<'gc>, slot_offset: usize, value: Value<'gc>) {
        if let Some((_, owner_idx)) = owner.object_parts() {
            self.heap.barrier((owner_idx as usize).saturating_add(slot_offset), owner_idx, value.word);
        }
    }

    /// Returns word `index` of the region, for tests of the layout facts.
    #[cfg(test)]
    pub(crate) fn region_word(&self, index: usize) -> u64 {
        self.heap.words()[mask(index)].get()
    }

    pub fn root(&self, index: usize) -> Value<'gc> {
        let roots = &self.heap.m.roots;
        Value::from_bits(roots[..roots.len() - RESERVED_ROOTS][index].get())
    }

    pub fn set_root(&self, index: usize, value: Value<'gc>) {
        let roots = &self.heap.m.roots;
        roots[..roots.len() - RESERVED_ROOTS][index].set(value.word);
    }

    /// Opens a scope in which an allocation that would draw on the reserve first runs a full collection, inside the step.
    ///
    /// The collection moves nothing, but it frees every object that no root reaches. So while the scope is open, a value that
    /// is used after an allocation must be reachable from a root: a [`Kept`], or an object that one reaches. Values in Rust
    /// locals are not roots. Code that opens a scope vouches for all the code that runs inside it.
    ///
    /// Only a step that is not nested collects: an outer step runs code that holds values the collector does not know.
    ///
    /// Objects, frozen values, host values and [`Mutation::ensure`] collect. A [`Charge`] does not. The collection refunds dead
    /// frozen values at once but frees their memory when the step ends, so memory can pass the limit until then.
    pub fn collecting(&self) -> Collecting<'gc> {
        let meta = self.heap.m;
        meta.collecting.set(meta.collecting.get() + 1);
        Collecting { meta }
    }

    /// Marks an instruction loop as running until the returned guard drops.
    ///
    /// The loop holds values in Rust locals, so nothing may collect while it runs: the guard closes any open [`Collecting`]
    /// scope for that time. The loop can still run an operation again inside a scope of its own, after it stores its values
    /// where the collector traces them (see [`Mutation::needs_collection`]). Only the outermost loop does that. A loop that
    /// runs inside an operation of another loop leaves the other loop's values in Rust locals.
    pub fn enter_loop(&self) -> InLoop<'gc> {
        let meta = self.heap.m;
        meta.loops.set(meta.loops.get().saturating_add(1));
        InLoop { meta, collecting: meta.collecting.replace(0) }
    }

    /// Returns whether an operation that is about to allocate `bytes` should stop, so that its instruction loop can collect
    /// with [`Mutation::collect_now`] and run it again. The operation must not have changed anything yet.
    ///
    /// That is the case when the bytes would draw on the reserve, the operation runs in the outermost instruction loop (see
    /// [`Mutation::enter_loop`]) outside any scope, the step is not nested, and a collection may run now. Right after a
    /// collection it is false, so the operation does not stop again when it runs again. It is also false for less than a
    /// page: the reserve is there for small allocations, and the collection at the step's end follows them.
    #[inline]
    pub fn needs_collection(&self, bytes: usize) -> bool {
        // Most allocations are small or fit, so these are checked first.
        if bytes < PAGE_COST || self.heap.m.budget.fits_before_reserve(bytes) {
            return false;
        }
        self.heap.needs_collection()
    }

    /// Fails with [`Fault::NeedsCollection`] when allocating `bytes` should wait for a collection inside the step. An operation
    /// calls it before it changes anything or charges fuel, so that its instruction loop can collect and run it again. See
    /// [`Mutation::needs_collection`].
    ///
    /// [`Fault::NeedsCollection`]: crate::fault::Fault::NeedsCollection
    #[inline]
    pub fn check_room(&self, bytes: usize) -> Result<(), crate::fault::Fault> {
        if self.needs_collection(bytes) {
            return Err(crate::fault::Fault::NeedsCollection);
        }
        Ok(())
    }

    /// Runs a collection inside the step, for an operation that [`Mutation::needs_collection`] stopped. Returns whether it ran.
    ///
    /// The caller vouches that every value it holds is reachable from the roots, as for [`Mutation::collecting`]. It runs
    /// only in the outermost instruction loop, or outside any loop, and in a step that is not nested.
    pub fn collect_now(&self) -> bool {
        if self.heap.m.loops.get() > 1 || !self.heap.may_collect() {
            return false;
        }
        self.heap.collect_in_step();
        true
    }

    /// Runs a collection that moves nothing, inside a step that [`Arena::open_step`] holds. Returns whether it ran.
    ///
    /// It is for a host that enters the arena through many short calls and, between them, stores every value it holds
    /// where the collector traces them. The caller vouches for that, and keeps the values of its own call with
    /// [`Mutation::keep`]. It runs only in a mutation directly inside the held step, outside any instruction loop or
    /// [`Collecting`] scope.
    pub fn collect_in_held_step(&self) -> bool {
        if !self.may_collect_in_held_step() {
            return false;
        }
        self.heap.collect_in_step();
        true
    }

    /// Does inside a step that [`Arena::open_step`] holds the collector's work that the end of a step would do, moving nothing:
    /// a minor collection once the nursery is full, the start and slices of a major cycle as the pacing asks, and a full
    /// collection only once the budget is due. Returns whether it ran. The same promise as [`Mutation::collect_in_held_step`].
    ///
    /// A host that cannot end the step at a pause of compiled code calls this there. A full collection at every pause would
    /// trace the whole heap each time.
    pub fn pace_in_held_step(&self) -> bool {
        if !self.may_collect_in_held_step() {
            return false;
        }
        self.heap.pace_in_step();
        true
    }

    /// Returns whether [`Mutation::collect_in_held_step`] would run a collection now. A test mode that collects as often
    /// as it can asks first, so it never stops an operation that has no way to collect.
    pub fn may_collect_in_held_step(&self) -> bool {
        let meta = self.heap.m;
        if !meta.held.get() || meta.depth.get() != 2 || meta.loops.get() != 0 || meta.collecting.get() != 0 {
            return false;
        }
        !meta.budget.injecting() && meta.tables_free()
    }

    /// Keeps `value` alive through the collections inside this step. See [`Mutation::collecting`].
    pub fn keep(&self, value: Value<'gc>) -> Result<Kept<'gc>, OutOfMemory> {
        Kept::new(self, value)
    }

    /// Returns the bytes of the objects made since the last collection, including those made in pages that a collection
    /// freed, which [`Mutation::used`] does not count again. A host that paces its own collections inside a step counts by it.
    pub fn made(&self) -> usize {
        self.heap.m.made()
    }

    /// Returns the number of collections that ran inside a step. A cache of objects that a step keeps outside the roots is
    /// stale once it changes.
    pub fn step_collections(&self) -> u64 {
        self.heap.m.step_collections.get()
    }

    /// Returns host root slot `index`, or `None` past the last slot.
    pub fn host_root(&self, index: usize) -> Option<Value<'gc>> {
        Some(Value::from_bits(self.heap.m.host_roots.borrow().get(index)?.get()))
    }

    /// Writes host root slot `index`. Returns `false` past the last slot.
    pub fn set_host_root(&self, index: usize, value: Value<'gc>) -> bool {
        let table = self.heap.m.host_roots.borrow();
        let Some(slot) = table.get(index) else { return false };
        slot.set(value.word);
        true
    }

    /// Grows the host root slots to at least `len`, each new one `()`. The table moves to a new place, and the budget pays
    /// for the new table. See [`Arena::host_roots`].
    pub fn grow_host_roots(&self, len: usize) -> Result<(), OutOfMemory> {
        let meta = self.heap.m;
        let old = meta.host_roots.borrow().len();
        if len <= old {
            return Ok(());
        }
        let bytes = len.checked_mul(8).ok_or(OutOfMemory)?;
        meta.budget.charge(bytes)?;
        let mut grown = Vec::new();
        if grown.try_reserve_exact(len).is_err() {
            meta.budget.refund(bytes);
            return Err(OutOfMemory);
        }
        let mut table = meta.host_roots.borrow_mut();
        for slot in table.iter() {
            grown.push(Cell::new(slot.get()));
        }
        grown.resize_with(len, null_root);
        *table = grown.into_boxed_slice();
        meta.budget.refund(old * 8);
        Ok(())
    }

    /// Reports `bytes` that the host holds outside the arena until a collection frees something, such as what an external names. They
    /// make the next minor collection start sooner, and the next major cycle if the host has not given them back by then. With
    /// `against_budget` they also take room from the budget, and the call fails if there is not enough. Such a failure does not fail
    /// the step.
    pub fn charge_outer(&self, bytes: usize, against_budget: bool) -> Result<(), OutOfMemory> {
        let meta = self.heap.m;
        if against_budget {
            if bytes > meta.budget.limit().saturating_sub(meta.budget.used()) {
                return Err(OutOfMemory);
            }
            meta.budget.charge(bytes)?;
            meta.outer_charged.set(meta.outer_charged.get() + bytes);
        } else {
            meta.outer_paced.set(meta.outer_paced.get().saturating_add(bytes).min(MAX_PACED));
        }
        meta.add_outer(bytes);
        Ok(())
    }

    /// Gives back `bytes` that [`Mutation::charge_outer`] took with the same `against_budget`, or all of them if they are fewer.
    pub fn refund_outer(&self, bytes: usize, against_budget: bool) {
        let meta = self.heap.m;
        let held = if against_budget {
            &meta.outer_charged
        } else {
            &meta.outer_paced
        };
        let bytes = bytes.min(held.get());
        held.set(held.get() - bytes);
        if against_budget {
            meta.budget.refund(bytes);
        }
        // `made` fell, so what the step has left stays the same only if its limits fall too.
        meta.step_start.set(meta.step_start.get().saturating_sub(bytes));
        meta.step_end.set(meta.step_end.get().saturating_sub(bytes));
        meta.drop_outer(bytes);
        if meta.phase.get() == Phase::Idle {
            meta.set_threshold();
        }
    }

    /// Makes room for the bits of at least `count` indexes. See [`host_marks`].
    pub fn grow_marks(&self, count: usize) -> Result<(), OutOfMemory> {
        let meta = self.heap.m;
        meta.host_marks.grow(&meta.budget, count)
    }

    /// Sets the bit of `index`, for a new object that names it. Returns `false` if the index has no bit.
    pub fn mark_index(&self, index: u64) -> bool {
        self.heap.m.host_marks.mark(index)
    }

    /// Returns the arena's default printer value set by [`Mutation::set_printer`], or `()` if unset.
    pub fn printer(&self) -> Value<'gc> {
        let roots = &self.heap.m.roots;
        Value::from_bits(roots[roots.len() - RESERVED_ROOTS].get())
    }

    /// Stores the arena's printer. See [`Mutation::printer`].
    pub fn set_printer(&self, value: Value<'gc>) {
        let roots = &self.heap.m.roots;
        roots[roots.len() - RESERVED_ROOTS].set(value.word);
    }

    /// Returns the value that holds the arena's builtin struct types, or `()` before the first one is made. The VM keeps one
    /// type object for each builtin struct there.
    ///
    /// It is a vector that holds an id as a fixnum and then the object with that id, for each object.
    pub fn builtin_structs(&self) -> Value<'gc> {
        let roots = &self.heap.m.roots;
        Value::from_bits(roots[roots.len() - RESERVED_ROOTS + 1].get())
    }

    /// Stores the value that holds the arena's builtin struct types. See [`Mutation::builtin_structs`].
    pub fn set_builtin_structs(&self, value: Value<'gc>) {
        let roots = &self.heap.m.roots;
        roots[roots.len() - RESERVED_ROOTS + 1].set(value.word);
    }

    /// Returns what the last operation that broke its promise of the struct it builds returned, as a list of one value, or
    /// `()`. The machine reads it to name the struct in the error. See `Fault::NotBuilt` in `ragwort-common-core`.
    pub fn not_built(&self) -> Value<'gc> {
        let roots = &self.heap.m.roots;
        Value::from_bits(roots[roots.len() - RESERVED_ROOTS + 2].get())
    }

    /// Stores the value of [`Mutation::not_built`].
    pub fn set_not_built(&self, value: Value<'gc>) {
        let roots = &self.heap.m.roots;
        roots[roots.len() - RESERVED_ROOTS + 2].set(value.word);
    }

    /// Returns the arena's list of idle coroutines, or `()` before the VM makes one. The VM keeps one list for each arena, so a
    /// coroutine that one machine suspended is compacted by whichever machine runs later.
    pub fn idle_coroutines(&self) -> Value<'gc> {
        let roots = &self.heap.m.roots;
        Value::from_bits(roots[roots.len() - RESERVED_ROOTS + 3].get())
    }

    /// Stores the arena's list of idle coroutines. See [`Mutation::idle_coroutines`].
    pub fn set_idle_coroutines(&self, value: Value<'gc>) {
        let roots = &self.heap.m.roots;
        roots[roots.len() - RESERVED_ROOTS + 3].set(value.word);
    }

    /// Returns the number of major collections that have finished.
    #[inline]
    pub fn majors(&self) -> u64 {
        self.heap.m.collections.get()
    }

    /// Returns the root that holds the arena's intern table, once the table exists.
    pub(crate) fn interned(&self) -> &Cell<u64> {
        self.heap.m.roots.last().expect("the arena has a root for its intern table")
    }

    /// Returns the number of collections so far that moved objects. A hash of an object's index stays valid only
    /// while this number is unchanged.
    pub(crate) fn moves(&self) -> u64 {
        self.heap.m.evacuations.get()
    }

    /// Stores `value` in the host table, charging `size_of::<T>() + HOST_COST`. Use [`HostRef::set_owned_bytes`] for out-of-line allocations.
    pub fn host<T: Any>(&self, value: T) -> Result<HostRef<'gc, T>, HostError> {
        self.heap.collect_for(size_of::<T>() + HOST_COST);
        let meta = self.heap.m;
        let mut hosts = meta.hosts.try_borrow_mut().map_err(|_| HostError::InUse)?;
        meta.budget.count_allocation()?;
        let cost = size_of::<T>() + HOST_COST;
        meta.budget.ensure(cost)?;
        // Allocate black during marking so the new host value survives the active cycle.
        let marked = meta.phase.get() == Phase::Marking;
        let value: Box<dyn Any> = Box::new(value);
        let id = match meta.free_hosts.borrow_mut().pop() {
            Some(id) => id,
            None => {
                let Some(id) = u32::try_from(hosts.len()).ok().filter(|&id| id < u32::MAX) else {
                    return Err(meta.budget.fail().into());
                };
                if hosts.len() == hosts.capacity() {
                    // Charge table growth up front so it respects the arena budget.
                    let more = hosts.capacity().max(16);
                    meta.budget.ensure(cost + more * size_of::<HostSlot>())?;
                    let before = hosts.capacity();
                    hosts.reserve_exact(more);
                    let grown = (hosts.capacity() - before) * size_of::<HostSlot>();
                    meta.budget.force(grown);
                    meta.tables.set(meta.tables.get() + grown);
                }
                hosts.push(HostSlot { generation: meta.host_floor.get(), marked: false, cost: 0, owned: 0, value: None });
                id
            }
        };
        meta.budget.force(cost);
        let slot = &mut hosts[id as usize];
        slot.value = Some(value);
        slot.marked = marked;
        slot.cost = cost;
        slot.owned = 0;
        meta.host_bytes.set(meta.host_bytes.get() + cost);
        Ok(HostRef { id, generation: slot.generation, _marker: PhantomData })
    }

    /// Stores an immutable `value` outside the region as a `Frozen<T>` (read as `&'gc T`).
    /// Must be stored into a reachable object during this step or it will be collected.
    pub fn frozen<T: Any>(&self, value: T) -> Result<FrozenRef<'gc, T>, OutOfMemory> {
        self.frozen_owning(value, 0)
    }

    /// Like [`Mutation::frozen`], charging `bytes` for heap memory owned by `value` until freed.
    pub fn frozen_owning<T: Any>(&self, value: T, bytes: usize) -> Result<FrozenRef<'gc, T>, OutOfMemory> {
        self.heap.collect_for(size_of::<T>().saturating_add(bytes));
        let meta = self.heap.m;
        meta.frozen.alloc(&meta.budget, false, value, bytes).map(FrozenRef::new)
    }

    /// Runs `allocate` without touching the reserve or failing the enclosing step on OOM.
    pub fn optional<R>(&self, allocate: impl FnOnce() -> Result<R, OutOfMemory>) -> Result<R, OutOfMemory> {
        self.heap.m.budget.optional(allocate)
    }

    /// Marks the current step as failed due to OOM and returns `OutOfMemory` (e.g. on size overflow).
    pub fn out_of_memory(&self) -> OutOfMemory {
        self.heap.m.budget.fail()
    }

    /// Forgets that an allocation of this step failed, for an operation that runs again after a collection.
    pub fn forget_failure(&self) {
        self.heap.m.budget.clear_failed();
    }

    /// Returns whether an allocation touched the reserve, signaling that a full GC is due at the next safepoint.
    pub fn collection_due(&self) -> bool {
        self.heap.m.budget.due()
    }

    /// Returns whether this step has exceeded its allocation allowance or touched the reserve,
    /// signaling the interpreter to yield to [`Arena::step`] at the next safepoint.
    pub fn step_due(&self) -> bool {
        let meta = self.heap.m;
        meta.made() >= meta.step_end.get() || meta.budget.due()
    }

    /// Consumes and returns whole `unit`-byte increments of unpaid collector work for VM fuel accounting.
    pub fn take_collector_work(&self, unit: usize) -> usize {
        let meta = self.heap.m;
        let units = meta.unpaid.get() / unit.max(1);
        meta.unpaid.set(meta.unpaid.get() - units * unit.max(1));
        units
    }

    /// Counts `work` units of work against the allowance: about one unit for each byte of text or digit of a number that an
    /// operation handles. Fails once the allowance is spent, so that no single operation runs long on untrusted data.
    ///
    /// There is no allowance until [`Mutation::begin_work`] sets one.
    #[inline]
    pub fn spend_work(&self, work: u64) -> Result<(), OutOfWork> {
        let left = &self.heap.m.work_left;
        if work > left.get() {
            left.set(0);
            return Err(OutOfWork);
        }
        left.set(left.get() - work);
        Ok(())
    }

    /// Returns the units of work that are left of the allowance.
    pub fn work_left(&self) -> u64 {
        self.heap.m.work_left.get()
    }

    /// Starts an allowance of `limit` units of work. Returns the allowance it replaces, for [`Mutation::end_work`].
    pub fn begin_work(&self, limit: u64) -> Allowance {
        let meta = self.heap.m;
        Allowance { left: meta.work_left.replace(limit), limit: meta.work_limit.replace(limit) }
    }

    /// Ends the allowance that [`Mutation::begin_work`] started and puts `outer` back. Returns the work done under it.
    pub fn end_work(&self, outer: Allowance) -> u64 {
        let meta = self.heap.m;
        let done = meta.work_limit.replace(outer.limit).saturating_sub(meta.work_left.get());
        meta.work_left.set(outer.left);
        done
    }

    /// Returns an empty [`Charge`] against the budget, for memory kept outside the arena.
    pub fn charge(&self) -> Charge<'gc> {
        Charge::new(self)
    }

    /// Charges `bytes` of memory outside the arena that outlives one call, such as code that a compile holds until it writes it
    /// into the arena. Fails as an allocation does if the budget or the outside limit cannot cover them. The caller refunds the
    /// same bytes with [`Mutation::refund_outside`].
    pub fn charge_outside(&self, bytes: usize) -> Result<(), OutOfMemory> {
        self.heap.m.budget.charge_outside(bytes)
    }

    /// Refunds `bytes` that [`Mutation::charge_outside`] charged.
    pub fn refund_outside(&self, bytes: usize) {
        self.heap.m.budget.refund_outside(bytes);
    }

    /// Returns whether `bytes` more bytes fit in the budget. Unlike [`Mutation::ensure`], a `false` does not fail the step. It
    /// is for memory outside the arena that is freed again within the step, such as a compiler's tables. It also checks the
    /// limit of [`Arena::set_outside_limit`].
    pub fn fits(&self, bytes: usize) -> bool {
        self.heap.m.budget.fits(bytes)
    }

    /// Returns the most bytes that [`Mutation::fits`] accepts.
    pub fn outside_room(&self) -> usize {
        self.heap.m.budget.outside_room()
    }

    /// Checks whether `bytes` fit in the budget without charging them.
    pub fn ensure(&self, bytes: usize) -> Result<(), OutOfMemory> {
        self.heap.collect_for(bytes);
        self.heap.m.budget.ensure(bytes)
    }

    pub fn used(&self) -> usize {
        self.heap.m.budget.used()
    }

    pub fn limit(&self) -> usize {
        self.heap.m.budget.limit()
    }

    /// Returns whether `bytes` more fit in the budget without drawing on the reserve.
    pub fn fits_before_reserve(&self, bytes: usize) -> bool {
        self.heap.m.budget.fits_before_reserve(bytes)
    }
}

/// Returns a root slot that holds `()`.
fn null_root() -> Cell<u64> {
    Cell::new(Value::NULL.word)
}

/// The roots after the program's roots: the arena's printer, its builtin struct types, the value of
/// [`Mutation::not_built`], its idle coroutines, then its intern table.
const RESERVED_ROOTS: usize = 5;

/// Maps `type_id` to a `Meta::cache` slot (reads `TypeId`'s pre-hashed bits directly without extra mixing).
#[inline]
fn cache_slot(type_id: TypeId) -> usize {
    struct Bits(u64);
    impl std::hash::Hasher for Bits {
        fn finish(&self) -> u64 {
            self.0
        }
        fn write(&mut self, bytes: &[u8]) {
            for &byte in bytes {
                self.0 = self.0.rotate_left(8) ^ u64::from(byte);
            }
        }
        fn write_u64(&mut self, number: u64) {
            self.0 ^= number;
        }
    }
    let mut bits = Bits(0);
    std::hash::Hash::hash(&type_id, &mut bits);
    (bits.0 as usize) % 64
}

impl<'a> Heap<'a> {
    /// Returns the words that hold objects.
    #[inline(always)]
    fn words(self) -> &'a RegionWords {
        self.words
    }

    /// Returns the words that hold the records of the pages. See [`Page`].
    #[inline(always)]
    fn records(self) -> &'a RecordWords {
        self.records
    }

    #[inline]
    fn type_index(self, desc: &'static Desc) -> Option<u16> {
        // A type with a fixed number is registered at that number in `descs`. A type without one is looked up in the cache.
        let found = if let Some(ty) = desc.number {
            self.m.descs.get(usize::from(ty)).and_then(Cell::get).filter(|registered| registered.type_id == desc.type_id).map(|_| ty)
        } else {
            self.m.cache[cache_slot(desc.type_id)].get().filter(|&(type_id, _)| type_id == desc.type_id).map(|(_, ty)| ty)
        };
        found.or_else(|| self.type_index_slow(desc))
    }

    #[inline(never)]
    fn type_index_slow(self, desc: &'static Desc) -> Option<u16> {
        let (meta, next) = (self.m, self.m.next.get());
        let ty = if let Some(ty) = desc.number {
            let ty = usize::from(ty);
            if ty > next {
                return None;
            }
            let slot = meta.descs.get_or_grow(ty)?;
            match slot.get() {
                None => slot.set(Some(desc)),
                Some(registered) if registered.type_id == desc.type_id => {}
                Some(_) => panic!("two types have type number {ty}: start one object group at the `END` of the other"),
            }
            meta.low.set(meta.low.get().max(ty + 1));
            ty
        } else {
            match (next + 1..TYPES).find(|&i| meta.descs.get(i).and_then(Cell::get).is_some_and(|other| other.type_id == desc.type_id)) {
                Some(ty) => ty,
                None if next < meta.low.get() => return None,
                None => {
                    meta.descs.get_or_grow(next)?.set(Some(desc));
                    meta.next.set(next - 1);
                    next
                }
            }
        };
        if desc.number.is_none() {
            self.m.cache[cache_slot(desc.type_id)].set(Some((desc.type_id, ty as u16)));
        }
        Some(ty as u16)
    }

    fn desc(self, header: u64) -> Option<&'static Desc> {
        self.m.descs.get((header & TYPE_BITS) as usize)?.get()
    }

    #[inline]
    fn alloc(self, desc: &'static Desc, fields: &[u64], len: usize, item: u64) -> Result<u32, OutOfMemory> {
        let ty = self.type_index(desc).ok_or_else(|| self.m.budget.fail())?;
        let len = if desc.items == Items::None {
            0
        } else {
            len
        };
        if len > MAX_ITEMS {
            return Err(self.m.budget.fail());
        }
        let size = 1 + desc.fields as usize + len;
        let at = self.reserve(size)?;
        let object = &self.words()[at..at + size];
        object[0].set(u64::from(ty) | (len as u64) << 32);
        let (head, items) = object[1..].split_at(desc.fields as usize);
        for (slot, &word) in head.iter().zip(fields.iter().chain(std::iter::repeat(&0))) {
            slot.set(word);
        }
        for slot in items {
            slot.set(item);
        }
        self.m.bump.young.set(self.m.bump.young.get() + size * 8);
        if self.m.phase.get() == Phase::Marking {
            self.color_marked(at);
        }
        Ok(at as u32)
    }

    /// Allocates an object as [`Heap::alloc`] does, but on segment pages. Only stack segments go there: a short frame copy that
    /// outlives them would pin their pages.
    pub(crate) fn alloc_segment(self, desc: &'static Desc, fields: &[u64], len: usize, item: u64) -> Result<u32, OutOfMemory> {
        let ty = self.type_index(desc).ok_or_else(|| self.m.budget.fail())?;
        if desc.items == Items::None || len > MAX_ITEMS {
            return Err(self.m.budget.fail());
        }
        let size = 1 + desc.fields as usize + len;
        let at = self.reserve_segment(size)?;
        let object = &self.words()[at..at + size];
        object[0].set(u64::from(ty) | (len as u64) << 32);
        let (head, items) = object[1..].split_at(desc.fields as usize);
        for (slot, &word) in head.iter().zip(fields.iter().chain(std::iter::repeat(&0))) {
            slot.set(word);
        }
        for slot in items {
            slot.set(item);
        }
        self.m.bump.young.set(self.m.bump.young.get() + size * 8);
        if self.m.phase.get() == Phase::Marking {
            self.color_marked(at);
        }
        Ok(at as u32)
    }

    #[inline(always)]
    fn alloc_zeroed(self, desc: &'static Desc, fields: &[u64], len: usize) -> Result<u32, OutOfMemory> {
        if desc.items == Items::None || len > MAX_ITEMS {
            return self.alloc(desc, fields, len, 0);
        }
        let ty = self.type_index(desc).ok_or_else(|| self.m.budget.fail())?;
        let size = 1 + desc.fields as usize + len;
        let at = self.reserve(size)?;
        let object = &self.words()[at..at + size];
        object[0].set(u64::from(ty) | (len as u64) << 32);
        let (head, items) = object[1..].split_at(desc.fields as usize);
        for (slot, &word) in head.iter().zip(fields.iter().chain(std::iter::repeat(&0))) {
            slot.set(word);
        }
        for slot in items {
            slot.set(0);
        }
        self.m.bump.young.set(self.m.bump.young.get() + size * 8);
        if self.m.phase.get() == Phase::Marking {
            self.color_marked(at);
        }
        Ok(at as u32)
    }

    /// Fixed-size fast path of `alloc` (kept small so LLVM inlines it at every call site).
    #[inline(always)]
    fn alloc_fixed(self, desc: &'static Desc, fields: &[u64], header: u64) -> Result<u32, OutOfMemory> {
        let ty = self.type_index(desc).ok_or_else(|| self.m.budget.fail())?;
        let size = 1 + desc.fields as usize;
        let at = self.reserve(size)?;
        let object = &self.words()[at..at + size];
        object[0].set(u64::from(ty) | header);
        for (slot, &word) in object[1..].iter().zip(fields.iter().chain(std::iter::repeat(&0))) {
            slot.set(word);
        }
        self.m.bump.young.set(self.m.bump.young.get() + size * 8);
        if self.m.phase.get() == Phase::Marking {
            self.color_marked(at);
        }
        Ok(at as u32)
    }

    /// Marks and grays a newly allocated object during an active marking phase.
    #[cold]
    fn color_marked(self, at: usize) {
        self.mark(at as u32, &mut self.m.work.borrow_mut());
    }

    #[inline]
    fn reserve(self, size: usize) -> Result<usize, OutOfMemory> {
        let at = self.m.bump.cursor.get();
        let at = if at + size <= self.m.bump.end.get() {
            self.m.bump.cursor.set(at + size);
            at
        } else {
            self.reserve_slow(size)?
        };
        self.set_bit(at, Bits::Starts);
        Ok(at)
    }

    #[inline(never)]
    fn reserve_slow(self, size: usize) -> Result<usize, OutOfMemory> {
        let meta = self.m;
        meta.budget.count_allocation()?;
        // During or right after failure injection, `end` was clamped below `hole_end`; check actual hole room.
        let at = meta.bump.cursor.get();
        if at + size <= meta.hole_end.get() {
            meta.bump.cursor.set(at + size);
            let limit = if meta.budget.injecting() {
                at + size
            } else {
                meta.hole_end.get()
            };
            meta.bump.end.set(limit);
            return Ok(at);
        }
        if size > PAGE - LINE {
            // A large object gets its own run of free pages. Its lines are marked used, so nothing else is allocated on them.
            let count = size.div_ceil(PAGE);
            let mut found = self.free_run(count, false)?;
            if found.is_none() && self.collect_for(count * PAGE_COST) {
                found = self.free_run(count, false)?;
            }
            let first = match found {
                Some(first) => first,
                None => self.fresh_pages(count)?,
            };
            self.cover_lines(first * PAGE, size, Lines::Used);
            self.pages(first..first + count).for_each(|page| page.set_large(Some(first as u32)));
            return Ok(first * PAGE);
        }
        loop {
            let (start, end) = match self.next_hole()? {
                Some(hole) => hole,
                None => {
                    // The collection frees lines, so the search for a hole starts again.
                    if self.collect_for(PAGE_COST) {
                        continue;
                    }
                    let page = self.fresh_pages(1)?;
                    self.page(page).used().set(FULL);
                    meta.scan.set((page + 1) * LINES);
                    (page * PAGE, (page + 1) * PAGE)
                }
            };
            if end - start >= size {
                meta.bump.cursor.set(start + size);
                meta.hole_end.set(end);
                let limit = if meta.budget.injecting() {
                    start + size
                } else {
                    end
                };
                meta.bump.end.set(limit);
                return Ok(start);
            }
        }
    }

    /// Reserves `size` words on segment pages. A segment too big for a hole gets its own run of pages, as any large object.
    #[inline(never)]
    fn reserve_segment(self, size: usize) -> Result<usize, OutOfMemory> {
        if size > PAGE - LINE {
            return self.reserve(size);
        }
        let meta = self.m;
        let at = meta.segment_cursor.get();
        // Failure injection counts every allocation, as `reserve` does while injecting.
        if at + size > meta.segment_end.get() || meta.budget.injecting() {
            meta.budget.count_allocation()?;
        }
        let at = if at + size <= meta.segment_end.get() {
            meta.segment_cursor.set(at + size);
            at
        } else {
            loop {
                let (start, end) = match self.next_segment_hole()? {
                    Some(hole) => hole,
                    None => {
                        let page = self.fresh_pages(1)?;
                        self.page(page).used().set(FULL);
                        self.page(page).segments().set(true);
                        (page * PAGE, (page + 1) * PAGE)
                    }
                };
                if end - start >= size {
                    meta.segment_cursor.set(start + size);
                    meta.segment_end.set(end);
                    break start;
                }
            }
        };
        self.set_bit(at, Bits::Starts);
        Ok(at)
    }

    /// Claims the next run of free lines on a segment page or an empty page, starting from `segment_scan`.
    fn next_segment_hole(self) -> Result<Option<(usize, usize)>, OutOfMemory> {
        let mut scan = self.m.segment_scan.get();
        while scan < self.m.used.get() * LINES {
            let (page, line) = (scan / LINES, scan % LINES);
            self.sweep_before_use(page);
            let entry = self.page(page);
            let used = entry.used().get();
            let free = !used & FULL & (u128::MAX << line);
            let ours = entry.segments().get() || used == 0;
            if free == 0 || !ours || entry.evacuating().get() {
                scan = (page + 1) * LINES;
                continue;
            }
            self.recommit(page..page + 1)?;
            self.m.young_pages.insert(page);
            entry.segments().set(true);
            let start = free.trailing_zeros() as usize;
            let end = ((used | !FULL) & (u128::MAX << start)).trailing_zeros() as usize;
            entry.used().set(used | (u128::MAX >> (128 - end)) & (u128::MAX << start));
            self.m.segment_scan.set(page * LINES + end);
            return Ok(Some((page * PAGE + start * LINE, page * PAGE + end * LINE)));
        }
        self.m.segment_scan.set(scan);
        Ok(None)
    }

    /// Claims the next contiguous run of free lines starting from `scan`, returning its word range or `None`.
    fn next_hole(self) -> Result<Option<(usize, usize)>, OutOfMemory> {
        let mut scan = self.m.scan.get();
        while scan < self.m.used.get() * LINES {
            let (page, line) = (scan / LINES, scan % LINES);
            self.sweep_before_use(page);
            let entry = self.page(page);
            let used = entry.used().get();
            let free = !used & FULL & (u128::MAX << line);
            // Filling pages chosen for evacuation would undo the compaction. Segment pages are left to segments.
            if free == 0 || entry.evacuating().get() || entry.segments().get() {
                scan = (page + 1) * LINES;
                continue;
            }
            self.recommit(page..page + 1)?;
            self.m.young_pages.insert(page);
            // Claim free lines `start..end` (`end > start`, so `128 - end <= 127`).
            let start = free.trailing_zeros() as usize;
            let end = ((used | !FULL) & (u128::MAX << start)).trailing_zeros() as usize;
            entry.used().set(used | (u128::MAX >> (128 - end)) & (u128::MAX << start));
            self.m.scan.set(page * LINES + end);
            return Ok(Some((page * PAGE + start * LINE, page * PAGE + end * LINE)));
        }
        self.m.scan.set(scan);
        Ok(None)
    }

    /// Refunds the free pages among `pages`, except for the first `warm` of them, which stay committed.
    ///
    /// The whole region is reserved up front, and wasm memory never shrinks, so a free page costs nothing more than its
    /// reservation. Refunding it lets charges outside the pages, such as a compile's tables, use the room that a collection
    /// freed; otherwise the budget stays at its peak for good.
    fn give_back(self, pages: impl Iterator<Item = usize>, mut warm: usize) {
        let meta = self.m;
        for index in pages {
            let handed_out = index < meta.used.get() && !meta.released.contains(index);
            if !handed_out || self.page(index).used().get() != 0 {
                continue;
            }
            if warm > 0 {
                warm -= 1;
                continue;
            }
            meta.released.insert(index);
            meta.budget.refund(PAGE_COST);
            meta.committed.set(meta.committed.get() - 1);
        }
    }

    /// Charges the budget again for the pages in `pages` that were released to the system, before they are reused.
    fn recommit(self, pages: Range<usize>) -> Result<(), OutOfMemory> {
        let released = pages.clone().filter(|&page| self.m.released.contains(page)).count();
        if released > 0 {
            self.m.budget.charge(released * PAGE_COST)?;
            self.m.committed.set(self.m.committed.get() + released);
            pages.for_each(|page| self.m.released.remove(page));
        }
        Ok(())
    }

    /// Finds `count` adjacent free pages among handed-out pages (skipping evacuating pages when `evacuation` is true).
    fn free_run(self, count: usize, evacuation: bool) -> Result<Option<usize>, OutOfMemory> {
        let mut run = 0;
        for index in 1..self.m.used.get() {
            self.sweep_before_use(index);
            let page = self.page(index);
            let free = page.used().get() == 0 && !(evacuation && page.evacuating().get());
            run = if free {
                run + 1
            } else {
                0
            };
            if run == count {
                let first = index + 1 - count;
                self.recommit(first..index + 1)?;
                self.m.young_pages.insert_all(first..index + 1);
                return Ok(Some(first));
            }
        }
        Ok(None)
    }

    /// Runs a collection inside the step if `bytes` more would draw on the reserve and a [`Collecting`] scope allows it. Returns
    /// whether it collected.
    fn collect_for(self, bytes: usize) -> bool {
        let meta = self.m;
        // A nested step runs inside code that holds values the collector does not know. A borrow of a table that the
        // collector changes, such as a host value's `Ref`, would make the collection panic.
        if meta.collecting.get() == 0 || !self.may_collect() {
            return false;
        }
        if bytes <= meta.budget.room_past(meta.budget.used()) {
            return false;
        }
        // Another collection waits until the step has charged an eighth of the limit more. So an operation on a heap that live
        // data fills does not collect for every page.
        let last = meta.step_collected.get();
        if last != 0 && meta.budget.used() < last.saturating_add(meta.budget.limit() / 8) {
            return false;
        }
        self.collect_in_step();
        true
    }

    /// The rest of [`Mutation::needs_collection`], for an allocation that would draw on the reserve.
    #[cold]
    #[inline(never)]
    fn needs_collection(self) -> bool {
        let meta = self.m;
        if meta.loops.get() != 1 || meta.collecting.get() != 0 || !self.may_collect() {
            return false;
        }
        let last = meta.step_collected.get();
        last == 0 || meta.budget.used() >= last.saturating_add(meta.budget.limit() / 8)
    }

    /// Returns whether a collection may run inside the step now.
    fn may_collect(self) -> bool {
        let meta = self.m;
        meta.depth.get() == 1 && !meta.budget.injecting() && meta.tables_free()
    }

    /// Paces the collector inside the step by what was made since the step began or was last paced, as `Arena::after_step`
    /// does at the end of a step, and moves nothing. A due budget gets a full collection ([`Heap::collect_in_step`]).
    fn pace_in_step(self) {
        let meta = self.m;
        if meta.budget.due() {
            // Every page taken from the reserve makes a collection due. After one that freed too little, the next waits for the
            // allowance, or for the limit to fail the allocation.
            if meta.short.get() && meta.made() < meta.step_end.get() {
                meta.budget.clear_due();
                return;
            }
            self.collect_in_step();
            meta.short.set(meta.short_of_free());
            meta.renew_step();
            return;
        }
        let allocated = meta.made().saturating_sub(meta.step_start.get());
        meta.in_step.set(true);
        // A cycle that started outside the step with candidates finishes without evacuating them.
        meta.evacuating.set(false);
        let mut ran = false;
        // As in `Arena::after_step`.
        let mut unsettled = 0;
        if meta.phase.get() == Phase::Idle && meta.nursery_bytes() >= meta.nursery.get() {
            unsettled = meta.outer_young.get();
            self.minor();
            ran = true;
        }
        if meta.phase.get() == Phase::Idle && (meta.paced_bytes() - unsettled >= meta.threshold.get() || meta.short_of_room()) {
            if meta.young_bytes() > 0 {
                self.minor();
            }
            // `in_step` is set, so the cycle takes no candidates.
            self.start();
            meta.pace.set(meta.cycle_work().div_ceil(meta.room().max(1)).max(STEP_MUL));
            meta.debt.set(0);
            ran = true;
        }
        if meta.phase.get() != Phase::Idle {
            let debt = meta.debt.get().saturating_add(allocated.saturating_mul(meta.pace.get()));
            meta.debt.set(debt);
            if debt >= MIN_SLICE {
                meta.debt.set(0);
                self.work(debt);
                ran = true;
            }
        }
        meta.in_step.set(false);
        // The step goes on after the pause. Without a new allowance, it would stay due and pause at every charge.
        meta.renew_step();
        if ran {
            meta.step_collected.set(meta.budget.used().max(1));
            meta.step_collections.set(meta.step_collections.get() + 1);
            meta.refunded_dead.set(true);
        }
    }

    /// Runs a full collection that moves nothing: a cycle in progress finishes without evacuating, and the new cycle takes no
    /// candidates. Rust-owned memory of dead values is freed only after the step, so `&'gc` references stay valid.
    fn collect_in_step(self) {
        let meta = self.m;
        meta.in_step.set(true);
        meta.evacuating.set(false);
        self.work(usize::MAX);
        self.start();
        self.work(usize::MAX);
        meta.in_step.set(false);
        // Strings and other memory outside the pages may need the room of the pages that are free now.
        self.give_back(1..meta.used.get(), 0);
        meta.drop_released_end();
        meta.budget.clear_due();
        meta.step_collected.set(meta.budget.used().max(1));
        meta.step_collections.set(meta.step_collections.get() + 1);
        meta.refunded_dead.set(true);
    }

    fn fresh_pages(self, count: usize) -> Result<usize, OutOfMemory> {
        let first = self.m.used.get();
        if first + count > self.m.page_count {
            return Err(self.m.budget.fail());
        }
        self.m.budget.charge(count * PAGE_COST)?;
        self.m.committed.set(self.m.committed.get() + count);
        self.m.used.set(first + count);
        self.m.high_water.set(self.m.high_water.get().max(first + count));
        self.m.young_pages.insert_all(first..first + count);
        // A fresh page holds no object from before the cycle, so the lazy sweep has nothing to do on it.
        for page in first..first + count {
            self.page(page).swept().set(true);
            self.m.released.remove(page);
        }
        Ok(first)
    }

    /// Sweeps `page` lazily before the allocator inspects its line masks.
    #[inline]
    fn sweep_before_use(self, page: usize) {
        if self.m.phase.get() == Phase::Sweeping && !self.page(page).swept().get() {
            self.sweep_page(page);
        }
    }

    /// Abandons the current holes. The search for the next hole starts from line `scan`.
    fn reset_allocator(self, scan: usize) {
        self.m.bump.cursor.set(0);
        self.m.bump.end.set(0);
        self.m.hole_end.set(0);
        self.m.scan.set(scan);
        self.m.segment_cursor.set(0);
        self.m.segment_end.set(0);
        self.m.segment_scan.set(self.m.segment_scan.get().min(scan));
        self.m.bump.young.set(0);
    }

    /// Returns the record of page `index`, or `None` if the region has no such page.
    #[inline]
    fn page_at(self, index: usize) -> Option<Page<'a>> {
        if index >= PAGES {
            return None;
        }
        Some(Page(self.records()[index * PAGE_WORDS..].first_chunk().expect("a record is PAGE_WORDS words")))
    }

    #[inline]
    fn page(self, index: usize) -> Page<'a> {
        self.page_at(index).expect("a page of the region")
    }

    /// Returns the records of the pages in `range`.
    fn pages(self, range: Range<usize>) -> impl Iterator<Item = Page<'a>> + Clone {
        range.map(move |index| self.page(index))
    }

    /// Returns one of the bitmaps of page `page`.
    #[inline]
    fn bitmap(self, page: usize, bits: Bits) -> &'a [Cell<u64>; PAGE / 64] {
        self.page(page).bitmap(bits)
    }

    /// Returns the bitmap word that holds the bit of the word at `index`, or `None` if `index` is past the words that hold objects.
    #[inline]
    fn bit_word(self, index: usize, bits: Bits) -> Option<&'a Cell<u64>> {
        if index >= WORDS {
            return None;
        }
        Some(&self.records()[index / PAGE * PAGE_WORDS + bits as usize + index % PAGE / 64])
    }

    /// Returns the word that holds the dirty cards of page `page`, one bit for each card, or `None` if the region has no such page.
    #[inline]
    fn cards(self, page: usize) -> Option<&'a Cell<u64>> {
        self.page_at(page).map(Page::cards)
    }

    #[inline]
    fn set_bit(self, index: usize, bits: Bits) {
        let word = self.bit_word(index, bits).expect("an index in the region");
        word.set(word.get() | 1 << (index % 64));
    }

    #[inline]
    fn clear_bit(self, index: usize, bits: Bits) {
        let word = self.bit_word(index, bits).expect("an index in the region");
        word.set(word.get() & !(1 << (index % 64)));
    }

    #[inline]
    fn has_bit(self, index: usize, bits: Bits) -> bool {
        self.bit_word(index, bits).is_some_and(|word| word.get() & 1 << (index % 64) != 0)
    }

    /// Sets the bits of the lines that the `size` words at `start` cover. `lines` selects one of a page's line maps, `Page::lines` or `Page::used`.
    fn cover_lines(self, start: usize, size: usize, lines: Lines) {
        let (mut at, end) = (start, start + size);
        while at < end {
            let Some(page) = self.page_at(at / PAGE) else { return };
            let to = end.min((at / PAGE + 1) * PAGE);
            let (first, last) = (at % PAGE / LINE, (to - 1) % PAGE / LINE);
            let mask = page.line_mask(lines);
            mask.set(mask.get() | (u128::MAX >> (127 - last)) & (u128::MAX << first));
            at = to;
        }
    }

    fn clear_cards(self, page: usize) {
        if let Some(cards) = self.cards(page) {
            cards.set(0);
        }
    }

    #[inline]
    fn dirty(self, slot: usize) {
        if let Some(word) = self.cards(slot / PAGE) {
            let cards = word.get();
            if cards == 0 {
                self.m.dirty_pages.insert(slot / PAGE);
            }
            word.set(cards | 1 << (slot % PAGE / CARD));
        }
    }

    /// Marks the host value that `word` refers to, if the generation of its slot still matches.
    fn mark_host(self, word: u64) {
        let Some((id, generation)) = host_parts(word) else { return };
        if let Some(host) = self.m.hosts.borrow_mut().get_mut(id as usize).filter(|host| host.generation == generation) {
            host.marked = true;
        }
    }

    #[inline]
    fn ephemeron_at(self, slot: usize) -> Option<(Value<'a>, Value<'a>)> {
        let key = Value::from_bits(self.words()[slot].get());
        if key != Value::BROKEN {
            Some((key, Value::from_bits(self.words()[slot + 1].get())))
        } else {
            None
        }
    }

    /// Stores an ephemeron's `key` and `value` at `slot`. Neither is shaded while marking, because the value is traced once the key is found live.
    /// Both cards are marked dirty, so a minor collection sees both words.
    #[inline]
    fn set_ephemeron_at(self, slot: usize, key: Value<'_>, value: Value<'_>) {
        self.words()[slot].set(key.word);
        self.words()[slot + 1].set(value.word);
        self.dirty(slot);
        self.dirty(slot + 1);
    }

    #[inline]
    fn barrier(self, slot: usize, owner: u32, word: u64) {
        if word & TAG == OBJECT {
            self.barrier_ref(slot, owner, (word >> 32) as u32);
        }
    }

    #[inline]
    fn barrier_ref(self, slot: usize, owner: u32, target: u32) {
        // A minor collection traces only marked objects from their dirty cards. An unmarked owner is young,
        // and is traced anyway if it is reachable.
        if self.has_bit(owner as usize, Bits::Marks) {
            self.dirty(slot);
            if self.m.phase.get() == Phase::Marking {
                shade(self.words, self.records, self.m, slot, owner, target);
            }
        }
    }

    /// Handles a store of `target` into `slot` of `owner` while marking. If `owner` is marked, marks `target`. If `target` is on a page being
    /// evacuated, also records the slot as a fixup.
    fn shade(self, slot: usize, owner: u32, target: u32) {
        if self.has_bit(owner as usize, Bits::Marks) {
            self.shade_marked(slot, owner, target);
        }
    }

    fn shade_marked(self, slot: usize, owner: u32, target: u32) {
        let mut work = self.m.work.borrow_mut();
        self.mark(target, &mut work);
        if self.m.evacuating.get() && self.in_evacuation(target) {
            // The fixup position is the slot's word offset from the header: the field or item number plus one.
            work.fixups.push((owner, (slot - owner as usize) as u32));
        }
    }

    /// Marks dirty cards for `slots` starting at `at` and shades targets during marking according to `refs`.
    fn barrier_range(self, at: usize, slots: &[Cell<u64>], owner: u32, refs: Refs) {
        if slots.is_empty() {
            return;
        }
        let (mut i, end) = (at, at + slots.len());
        while i < end {
            let Some(cards) = self.cards(i / PAGE) else { return };
            let to = end.min((i / PAGE + 1) * PAGE);
            let (first, last) = (i % PAGE / CARD, (to - 1) % PAGE / CARD);
            cards.set(cards.get() | (u64::MAX >> (63 - last)) & (u64::MAX << first));
            self.m.dirty_pages.insert(i / PAGE);
            i = to;
        }
        if self.m.phase.get() == Phase::Marking && matches!(refs, Refs::Values | Refs::Members) {
            for (offset, slot) in slots.iter().enumerate() {
                if let Some(target) = refs.target(slot.get()) {
                    self.shade(at + offset, owner, target);
                }
            }
        }
    }

    fn in_evacuation(self, index: u32) -> bool {
        self.page_at(index as usize / PAGE).is_some_and(|page| page.evacuating().get())
    }

    // Collection.

    /// Collects young objects only. Survivors stay marked, which makes them old.
    fn minor(self) {
        self.settle_stacks();
        if self.m.phase.get() != Phase::Idle {
            return;
        }
        let mut work = std::mem::take(&mut *self.m.work.borrow_mut());
        self.m.host_marks.clear_young();
        self.mark_roots(&mut work);
        self.scan_cards(&mut work);
        // A minor collection traces the young objects that survive and sweeps the young ones.
        let traced = usize::MAX - self.drain(&mut work, usize::MAX).unwrap_or(0);
        self.m.pay_later(traced.saturating_add(self.m.young_bytes()));
        self.trace_ephemerons(&mut work);
        self.clear_weaks(&mut work);
        self.m.frozen.sweep_young();
        self.m.host_marks.finish();
        self.m.outer_young.set(0);
        self.m.minor_last.set(true);
        self.m.last_young.set(self.m.bump.young.get());
        work.holders.clear();
        work.weak_runs.clear();
        work.ephemerons.clear();
        self.sweep_young();
        self.m.size_nursery();
        self.m.minors.set(self.m.minors.get() + 1);
        *self.m.work.borrow_mut() = work;
    }

    /// Starts a major cycle: clears the marks and marks the roots.
    fn start(self) {
        self.settle_stacks();
        let meta = self.m;
        if meta.phase.get() != Phase::Idle {
            return;
        }
        // A page is a candidate for evacuation if its objects fill at most half of it. Candidates are taken while half of the free room can hold their objects.
        // Pages of large objects are never evacuated. Segment pages are evacuated only when every page is, so segments do not
        // move back among small objects. Lines claimed since the last sweep hold young objects that were never marked, so they
        // count as full.
        let pages = self.pages(0..meta.used.get());
        let all = meta.evacuate_all.get();
        // The room counts every charge against the limit, frozen values included, and leaves the reserve alone.
        let mut room = meta.room() / 8 / 2;
        let mut count = 0;
        for (index, page) in pages.clone().enumerate() {
            let used = page.used().get();
            let live = page.live().get() as usize + (used & !page.lines().get()).count_ones() as usize * LINE;
            self.bitmap(index, Bits::Marks).iter().for_each(|word| word.set(0));
            page.lines().set(0);
            page.live().set(0);
            self.clear_cards(index);
            let candidate = page.large().is_none() && used != 0 && (all || (!page.segments().get() && live <= PAGE / 2 && live <= room));
            if candidate {
                room = room.saturating_sub(live);
                count += 1;
            }
            page.evacuating().set(candidate);
        }
        meta.dirty_pages.clear();
        // A collection inside a step moves nothing, because the step holds values in Rust locals.
        let evacuating = (count > 1 || all && count > 0) && !meta.in_step.get();
        if !evacuating {
            pages.for_each(|page| page.evacuating().set(false));
        }
        meta.hosts.borrow_mut().iter_mut().for_each(|host| host.marked = false);
        meta.frozen.clear_marks();
        meta.host_marks.clear();
        meta.evacuating.set(evacuating);
        meta.to_cursor.set(0);
        meta.to_end.set(0);
        meta.to_failed.set(false);
        meta.set_phase(Phase::Marking);
        meta.cycle_work.set(0);
        let mut work = std::mem::take(&mut *meta.work.borrow_mut());
        work.fixups.clear();
        work.holders.clear();
        work.weak_runs.clear();
        work.ephemerons.clear();
        self.mark_roots(&mut work);
        *meta.work.borrow_mut() = work;
    }

    /// Does about `budget` bytes of work on the cycle: marking, then the atomic phase once nothing is left
    /// to mark, then sweeping.
    fn work(self, budget: usize) {
        self.settle_stacks();
        let mut left = budget;
        if self.m.phase.get() == Phase::Marking {
            let mut work = std::mem::take(&mut *self.m.work.borrow_mut());
            match self.drain(&mut work, left) {
                Some(rest) => {
                    self.atomic(&mut work);
                    left = rest;
                }
                None => left = 0,
            }
            *self.m.work.borrow_mut() = work;
        }
        if self.m.phase.get() == Phase::Sweeping {
            let mut cursor = self.m.sweep_cursor.get();
            while left > 0 && cursor < self.m.used.get() {
                if !self.page(cursor).swept().get() {
                    self.sweep_page(cursor);
                    left = left.saturating_sub(SWEEP_COST);
                }
                cursor += 1;
            }
            self.m.sweep_cursor.set(cursor);
            if cursor >= self.m.used.get() {
                self.count_work(budget - left);
                self.finish_cycle();
                return;
            }
        }
        if self.m.phase.get() != Phase::Idle {
            self.count_work(budget - left);
        }
    }

    fn count_work(self, done: usize) {
        self.m.cycle_work.set(self.m.cycle_work.get().saturating_add(done));
        self.m.pay_later(done);
    }

    /// Traces gray objects until `budget` bytes of work are done. Returns the budget that is left if no gray object
    /// remains, and `None` otherwise.
    fn drain(self, work: &mut Work, budget: usize) -> Option<usize> {
        debug_assert!(self.m.lingering.borrow().is_empty(), "a lingering segment was not settled before collector work");
        let mut left = budget;
        while left > 0 {
            let Some(index) = work.gray.pop() else { return Some(left) };
            left = left.saturating_sub(self.trace(index as usize, work) * 8);
        }
        if work.gray.is_empty() {
            Some(0)
        } else {
            None
        }
    }

    /// Finishes marking atomically: rescans roots (no root write barriers), processes ephemerons and
    /// weak refs, evacuates candidate pages, sweeps hosts/frozen tables, and enters `Phase::Sweeping`.
    fn atomic(self, work: &mut Work) {
        let meta = self.m;
        self.mark_roots(work);
        self.drain(work, usize::MAX);
        self.trace_ephemerons(work);
        self.clear_weaks(work);
        if meta.evacuating.get() {
            self.evacuate(work);
            meta.evacuations.set(meta.evacuations.get() + 1);
        }
        meta.frozen.sweep_all(&meta.budget, meta.in_step.get());
        meta.host_marks.finish();
        self.sweep_hosts();
        for (index, page) in self.pages(0..meta.used.get()).enumerate() {
            self.clear_cards(index);
            page.evacuating().set(false);
            page.swept().set(false);
        }
        meta.dirty_pages.clear();
        meta.young_pages.clear();
        self.reset_allocator(LINES);
        meta.evacuating.set(false);
        meta.sweep_cursor.set(0);
        meta.set_phase(Phase::Sweeping);
        work.fixups.clear();
        work.holders.clear();
        work.weak_runs.clear();
        work.ephemerons.clear();
    }

    /// Frees unmarked host values, trims trailing free slots, and rebuilds `free_hosts` lowest-ID-first
    /// so live slots compact toward the front.
    fn sweep_hosts(self) {
        #[inline(always)]
        fn free(host: &HostSlot) -> bool {
            host.value.is_none() && host.generation < u32::MAX
        }
        let meta = self.m;
        let mut hosts = meta.hosts.borrow_mut();
        let mut dead = meta.dead_hosts.borrow_mut();
        for host in hosts.iter_mut() {
            if !host.marked && let Some(value) = host.value.take() {
                dead.push(value);
                meta.budget.refund(host.cost);
                meta.host_bytes.set(meta.host_bytes.get() - std::mem::take(&mut host.cost));
                // A slot whose generation reaches `u32::MAX` is retired and is never reused.
                host.generation = host.generation.saturating_add(1);
            }
        }
        let len = hosts.iter().rposition(|host| !free(host)).map_or(0, |index| index + 1);
        let floor = hosts[len..].iter().map(|host| host.generation).max().unwrap_or(0);
        meta.host_floor.set(meta.host_floor.get().max(floor));
        hosts.truncate(len);
        shrink(&mut hosts);
        let mut ids = meta.free_hosts.borrow_mut();
        ids.clear();
        ids.extend((0..len as u32).rev().filter(|&id| free(&hosts[id as usize])));
        shrink(&mut ids);
    }

    fn finish_cycle(self) {
        let meta = self.m;
        // A fresh page handed out during sweeping was never swept, so every page is counted again here.
        let mut occupied = 0;
        for page in self.pages(0..meta.used.get()) {
            page.counted().set(page.used().get() != 0);
            occupied += usize::from(page.counted().get());
        }
        meta.occupied.set(occupied);
        meta.outer_young.set(0);
        meta.outer_new.set(0);
        meta.minor_last.set(false);
        meta.settled.set(meta.paced_bytes());
        meta.set_threshold();
        meta.size_nursery();
        meta.last_work.set(meta.cycle_work.get());
        let cramped = if meta.short_of_room() {
            meta.cramped.get() + 1
        } else {
            0
        };
        meta.cramped.set(cramped);
        meta.set_phase(Phase::Idle);
        meta.settle.set(true);
        meta.collections.set(meta.collections.get() + 1);
    }

    fn mark_roots(self, work: &mut Work) {
        debug_assert!(self.m.lingering.borrow().is_empty(), "a lingering segment was not settled before collector work");
        for root in &self.m.roots {
            self.visit(root, work);
        }
        for root in self.m.host_roots.borrow().iter() {
            self.visit(root, work);
        }
        let mut stacks = self.m.stacks.borrow_mut();
        for stack in stacks.iter() {
            stack.trace(self, work, Rc::strong_count(stack) == 1);
        }
        // A dropped stack has now been traced one last time, which covers its last writes. Remove its record and refund its cost.
        let before = stacks.len();
        stacks.retain(|stack| Rc::strong_count(stack) > 1);
        self.m.budget.refund((before - stacks.len()) * STACK_COST);
        let mut handles = self.m.handles.borrow_mut();
        let before = handles.len();
        handles.retain(|handle| Rc::strong_count(handle) > 1);
        self.m.budget.refund((before - handles.len()) * ROOT_COST);
        for handle in handles.iter() {
            self.visit(&handle.word, work);
        }
        // A free slot holds 0, which refers to no object.
        for slot in self.m.rooted.slots().iter() {
            self.visit(slot, work);
        }
        for slot in self.m.rooted.kept_slots().iter() {
            self.visit(slot, work);
        }
    }

    /// Sweeps young pages and clears dirty cards for a minor GC, rewinding `scan` to the earliest young page with free lines.
    fn sweep_young(self) {
        debug_assert!(self.m.lingering.borrow().is_empty(), "a lingering segment was not settled before collector work");
        let meta = self.m;
        for page in meta.dirty_pages.iter(true) {
            self.clear_cards(page);
        }
        let (mut first, mut emptied) = (None, meta.emptied.borrow_mut());
        for page in meta.young_pages.iter(true) {
            self.sweep_page(page);
            let used = self.page(page).used().get();
            if used != FULL {
                first = first.or(Some(page));
            }
            if used == 0 {
                emptied.push(page as u32);
            }
        }
        self.reset_allocator(first.map_or(meta.scan.get(), |page| meta.scan.get().min(page * LINES)));
    }

    /// Sweeps page `index`. Frees the objects that were not marked, and makes every line without a marked object available to the allocator.
    fn sweep_page(self, index: usize) {
        let page = self.page(index);
        for (start, mark) in self.bitmap(index, Bits::Starts).iter().zip(self.bitmap(index, Bits::Marks)) {
            start.set(start.get() & mark.get());
        }
        let lines = page.lines().get();
        self.settle_lines(index, page, lines);
        if page.counted().replace(lines != 0) != (lines != 0) {
            let occupied = self.m.occupied.get();
            let count = if lines != 0 {
                occupied + 1
            } else {
                occupied - 1
            };
            self.m.occupied.set(count);
        }
        // The last page of a large object can also hold small objects, which can outlive the large object. So `large` is cleared once the large object is dead.
        if lines == 0 || page.large().is_some_and(|first| !self.has_bit(first as usize * PAGE, Bits::Marks)) {
            page.set_large(None);
        }
        if lines == 0 {
            page.segments().set(false);
        }
        page.swept().set(true);
    }

    /// Clears the weak fields and weak items whose targets were not marked, and breaks the ephemerons whose keys are dead.
    fn clear_weaks(self, work: &mut Work) {
        for &holder in &work.holders {
            let index = holder as usize;
            let Some(desc) = self.words().get(index).and_then(|header| self.desc(header.get())) else { continue };
            let mut bits = desc.weaks;
            while bits != 0 {
                if let Some(slot) = self.words().get(index + 1 + bits.trailing_zeros() as usize) {
                    self.clear_dead(slot);
                }
                bits &= bits - 1;
            }
            if desc.items == Items::Weaks {
                for slot in self.items_of(index) {
                    self.clear_dead(slot);
                }
            }
        }
        for &(from, to) in &work.weak_runs {
            for slot in self.words().get(from as usize..to as usize).unwrap_or(&[]) {
                self.clear_dead(slot);
            }
        }
        // A weak handle holds a value word. Its slot is emptied if the object was not marked.
        for slot in self.m.rooted.weak_slots().iter() {
            let word = slot.get();
            if word & TAG == OBJECT && !self.has_bit((word >> 32) as usize, Bits::Marks) {
                slot.set(0);
            }
        }
        for &holder in &work.ephemerons {
            self.each_ephemeron(holder as usize, |key, value| {
                if !self.key_live(key.get()) {
                    key.set(Value::BROKEN.word);
                    value.set(Value::BROKEN.word);
                }
            });
        }
    }

    /// Clears the lower-32-bit object index in weak `slot` if its target is unmarked, preserving
    /// the upper 32 bits (used as a tombstone tag by [`slot::Tagged`]).
    #[inline]
    fn clear_dead(self, slot: &Cell<u64>) {
        let word = slot.get();
        let target = word as u32;
        if target != 0 && !self.has_bit(target as usize, Bits::Marks) {
            self.note_death(target as usize);
            slot.set(word & !0xFFFF_FFFF);
        }
    }

    /// Counts the death of the object at `index` in [`Arena::hint_changes`] if it is a table shape or a symbol. The object is
    /// dead but not yet swept, so its header is still there.
    #[cold]
    fn note_death(self, index: usize) {
        let Some(header) = self.words().get(index).map(Cell::get) else { return };
        let number = header & TYPE_BITS;
        if number == SHAPE_TYPE || number == SYMBOL_TYPE {
            self.m.hint_deaths.set(self.m.hint_deaths.get() + 1);
        }
    }

    /// Returns the items of the object at `index`.
    fn items_of(self, index: usize) -> &'a [Cell<u64>] {
        let Some(header) = self.words().get(index).map(Cell::get) else { return &[] };
        let Some(desc) = self.desc(header) else { return &[] };
        let start = index + 1 + desc.fields as usize;
        self.words().get(start..start + (header >> 32) as usize).unwrap_or(&[])
    }

    /// Calls `visit` with the key and value slots of each ephemeron in the object at `index`.
    fn each_ephemeron(self, index: usize, mut visit: impl FnMut(&'a Cell<u64>, &'a Cell<u64>)) {
        let Some(header) = self.words().get(index).map(Cell::get) else { return };
        let Some(desc) = self.desc(header).filter(|desc| desc.has_ephemerons()) else { return };
        let fields = desc.fields as usize;
        let mut bits = desc.ephemerons;
        while bits != 0 {
            let field = bits.trailing_zeros() as usize;
            if field + 1 < fields
                && let Some([key, value]) = self.words().get(index + 1 + field..index + 3 + field).and_then(|pair| pair.as_array())
            {
                visit(key, value);
            }
            bits &= bits - 1;
        }
        if desc.items == Items::Ephemerons {
            let len = (header >> 32) as usize;
            for [key, value] in self.words().get(index + 1 + fields..index + 1 + fields + len).unwrap_or(&[]).as_chunks().0 {
                visit(key, value);
            }
        }
    }

    /// Returns whether the ephemeron key `word` is live. A key is live if it is a marked object or is not an object.
    fn key_live(self, word: u64) -> bool {
        word & TAG != OBJECT || self.has_bit((word >> 32) as usize, Bits::Marks)
    }

    /// Marks the value of each ephemeron whose key is live, and everything reachable from the value. Repeats until a pass
    /// marks nothing new.
    fn trace_ephemerons(self, work: &mut Work) {
        loop {
            let mut marked = false;
            let mut index = 0;
            while let Some(&holder) = work.ephemerons.get(index) {
                self.each_ephemeron(holder as usize, |key, value| {
                    let word = value.get();
                    if word & TAG == OBJECT && self.key_live(key.get()) {
                        marked |= self.mark((word >> 32) as u32, work);
                    }
                });
                index += 1;
            }
            if !marked {
                return;
            }
            self.drain(work, usize::MAX);
        }
    }

    #[inline]
    fn visit(self, slot: &Cell<u64>, work: &mut Work) {
        let word = slot.get();
        if word & TAG == OBJECT {
            self.mark((word >> 32) as u32, work);
        }
    }

    /// Marks the object at `index` and queues it for tracing. Does nothing if `index` is not
    /// the start of an object.
    /// Returns whether this call marked the object.
    fn mark(self, index: u32, work: &mut Work) -> bool {
        let at = index as usize;
        let Some(page) = self.page_at(at / PAGE) else { return false };
        let (marks, bit) = (&page.bitmap(Bits::Marks)[at % PAGE / 64], 1 << (at % 64));
        if marks.get() & bit != 0 || page.bitmap(Bits::Starts)[at % PAGE / 64].get() & bit == 0 {
            return false;
        }
        let Some(desc) = self.desc(self.words()[at].get()) else { return false };
        marks.set(marks.get() | bit);
        let size = desc.size(self.words()[at].get());
        page.live().set(page.live().get() + size as u64);
        self.cover_lines(at, size, Lines::Marked);
        if desc.traces {
            work.gray.push(index);
        }
        true
    }

    /// Marks every object that the object at `index` refers to. Returns the size of the object at `index` in words.
    fn trace(self, index: usize, work: &mut Work) -> usize {
        self.trace_parts(index, work, true)
    }

    /// Traces the fields of the object at `index`, and also its items if `items` is true. Returns the object's size in words.
    #[inline(always)]
    fn trace_parts(self, index: usize, work: &mut Work, items: bool) -> usize {
        let Some(header) = self.words().get(index).map(Cell::get) else { return 1 };
        let Some(desc) = self.desc(header) else { return 1 };
        let evacuating = self.m.evacuating.get();
        let fields = self.words().get(index + 1..index + 1 + desc.fields as usize).unwrap_or(&[]);
        let mut bits = desc.values;
        while bits != 0 {
            let field = bits.trailing_zeros() as usize;
            if let Some(slot) = fields.get(field) {
                let word = slot.get();
                if word & TAG == OBJECT {
                    self.mark((word >> 32) as u32, work);
                    self.note(work, evacuating, index, field, (word >> 32) as u32);
                }
            }
            bits &= bits - 1;
        }
        let mut bits = desc.members;
        while bits != 0 {
            let field = bits.trailing_zeros() as usize;
            if let Some(slot) = fields.get(field) {
                let target = slot.get() as u32;
                if target != 0 {
                    self.mark(target, work);
                    self.note(work, evacuating, index, field, target);
                }
            }
            bits &= bits - 1;
        }
        if desc.has_ephemerons() {
            work.ephemerons.push(index as u32);
            // Trace the values whose keys are already marked. The other values wait for `trace_ephemerons`.
            self.each_ephemeron(index, |key, value| {
                if self.key_live(key.get()) {
                    self.visit(value, work);
                }
            });
        }
        if desc.weaks != 0 || items && desc.items == Items::Weaks {
            work.holders.push(index as u32);
            let mut bits = desc.weaks;
            while bits != 0 {
                let field = bits.trailing_zeros() as usize;
                if let Some(target) = fields.get(field).map(|slot| slot.get() as u32).filter(|&target| target != 0) {
                    self.note(work, evacuating, index, field, target);
                }
                bits &= bits - 1;
            }
        }
        let mut bits = desc.hosts;
        while bits != 0 {
            if let Some(slot) = fields.get(bits.trailing_zeros() as usize) {
                self.mark_host(slot.get());
            }
            bits &= bits - 1;
        }
        let mut bits = desc.frozen;
        while bits != 0 {
            if let Some(slot) = fields.get(bits.trailing_zeros() as usize) {
                self.m.frozen.mark(slot.get());
            }
            bits &= bits - 1;
        }
        if desc.indexed && slot::HeaderPart::Bits.load(header) & INDEXED != 0 {
            self.m.host_marks.mark(u64::from(slot::HeaderPart::Count.load(header)));
        }
        let mut size = 1 + desc.fields as usize;
        if desc.items != Items::None {
            let len = (header >> 32) as usize;
            size += len;
            let traced = self.traced_items(index, header, desc);
            let start = desc.fields as usize;
            if items && desc.items == Items::Values {
                for (j, slot) in self.words().get(index + 1 + start..index + 1 + start + traced).unwrap_or(&[]).iter().enumerate() {
                    let word = slot.get();
                    if word & TAG == OBJECT {
                        self.mark((word >> 32) as u32, work);
                        self.note(work, evacuating, index, start + j, (word >> 32) as u32);
                    }
                }
            } else if items && desc.items == Items::Members {
                for (j, slot) in self.words().get(index + 1 + start..index + 1 + start + traced).unwrap_or(&[]).iter().enumerate() {
                    let target = slot.get() as u32;
                    if target != 0 {
                        self.mark(target, work);
                        self.note(work, evacuating, index, start + j, target);
                    }
                }
            }
        }
        size
    }

    /// Records an evacuation fixup `(index, at + 1)` if `target` lies on an evacuating page.
    #[inline(always)]
    fn note(self, work: &mut Work, evacuating: bool, index: usize, at: usize, target: u32) {
        if evacuating && self.in_evacuation(target) {
            work.fixups.push((index as u32, at as u32 + 1));
        }
    }

    /// Returns the number of items to trace (all items, except [`Segment`] only traces below its active base/top).
    #[inline]
    fn traced_items(self, index: usize, header: u64, desc: &'static Desc) -> usize {
        let len = (header >> 32) as usize;
        if desc.number == Segment::DESC.number {
            self.words().get(index + 1).map_or(0, |word| (word.get() as u32 as usize).min(len))
        } else {
            len
        }
    }

    /// Evacuates marked objects off candidate pages, then rewrites all references (roots, stacks,
    /// handles, recorded fixups, weaks, and ephemerons).
    fn evacuate(self, work: &mut Work) {
        debug_assert!(self.m.lingering.borrow().is_empty(), "a lingering segment was not settled before collector work");
        let used = self.m.used.get();
        let room = if self.m.evacuate_all.get() {
            usize::MAX
        } else {
            self.m.room() / 2
        };
        self.m.to_room.set(room);
        // A fresh page that cannot be given back stays charged after the sweep frees the pages copied from, and frozen values
        // cannot use it. So without a way to give pages back, fresh pages take at most half the budget's own room.
        let fresh = self.m.budget.room_past(self.m.budget.used()) / 2;
        self.m.to_fresh.set(fresh);
        for index in 0..used {
            let page = self.page(index);
            if !page.evacuating().get() {
                continue;
            }
            for (word, (starts, marks)) in self.bitmap(index, Bits::Starts).iter().zip(self.bitmap(index, Bits::Marks)).enumerate() {
                let mut live = starts.get() & marks.get();
                while live != 0 {
                    self.move_object(index * PAGE + word * 64 + live.trailing_zeros() as usize);
                    live &= live - 1;
                }
            }
        }
        for root in &self.m.roots {
            self.fix_value(root);
        }
        for root in self.m.host_roots.borrow().iter() {
            self.fix_value(root);
        }
        for stack in self.m.stacks.borrow().iter() {
            stack.fix(self);
        }
        for handle in self.m.handles.borrow().iter() {
            self.fix_value(&handle.word);
        }
        for slot in self.m.rooted.slots().iter() {
            self.fix_value(slot);
        }
        for slot in self.m.rooted.kept_slots().iter() {
            self.fix_value(slot);
        }
        for slot in self.m.rooted.weak_slots().iter() {
            self.fix_value(slot);
        }
        // `at` is the slot's word offset from the header, so the slot is field or item `at - 1`. A number at or past `desc.fields` is an item.
        // A member or weak slot holds a bare index. Every other recorded slot holds a value.
        for &(owner, at) in &work.fixups {
            let object = self.resolve(owner) as usize;
            let Some(desc) = self.words().get(object).and_then(|header| self.desc(header.get())) else { continue };
            let Some(slot) = self.words().get(object + at as usize) else { continue };
            let field = at as usize - 1;
            let bit = if field < 64 {
                1 << field
            } else {
                0
            };
            let index = if field >= desc.fields as usize {
                matches!(desc.items, Items::Members | Items::Weaks)
            } else {
                (desc.members | desc.weaks) & bit != 0
            };
            if index {
                self.fix_index(slot);
            } else if field >= desc.fields as usize || desc.values & bit != 0 {
                self.fix_value(slot);
            }
        }
        for &holder in &work.holders {
            let object = self.resolve(holder) as usize;
            let Some(desc) = self.words().get(object).and_then(|header| self.desc(header.get())) else { continue };
            let mut bits = desc.weaks;
            while bits != 0 {
                if let Some(slot) = self.words().get(object + 1 + bits.trailing_zeros() as usize) {
                    self.fix_index(slot);
                }
                bits &= bits - 1;
            }
            if desc.items == Items::Weaks {
                for slot in self.items_of(object) {
                    self.fix_index(slot);
                }
            }
        }
        for &holder in &work.ephemerons {
            self.each_ephemeron(self.resolve(holder) as usize, |key, value| {
                self.fix_value(key);
                self.fix_value(value);
            });
        }
        // An object that found no room in the fresh pages stays where it is. So rebuild the line maps of the evacuated pages from the objects that stayed.
        for page in self.pages(0..used) {
            if page.evacuating().get() {
                page.lines().set(0);
            }
        }
        for index in 0..used {
            let page = self.page(index);
            if !page.evacuating().get() {
                continue;
            }
            for (word, (starts, marks)) in self.bitmap(index, Bits::Starts).iter().zip(self.bitmap(index, Bits::Marks)).enumerate() {
                let mut live = starts.get() & marks.get();
                while live != 0 {
                    let object = index * PAGE + word * 64 + live.trailing_zeros() as usize;
                    if let Some(desc) = self.desc(self.words()[object].get()) {
                        self.cover_lines(object, desc.size(self.words()[object].get()), Lines::Marked);
                    }
                    live &= live - 1;
                }
            }
        }
    }

    /// Copies the marked object at `index` to a fresh page and leaves a forwarding header in its place. The copy is
    /// marked and the original is unmarked, so the sweep frees the original.
    fn move_object(self, index: usize) {
        let header = self.words()[index].get();
        let Some(desc) = self.desc(header) else { return };
        let size = desc.size(header);
        let Some(new) = self.to_reserve(size) else { return };
        let (Some(from), Some(to)) = (self.words().get(index..index + size), self.words().get(new..new + size)) else { return };
        for (target, source) in to.iter().zip(from) {
            target.set(source.get());
        }
        self.set_bit(new, Bits::Starts);
        self.set_bit(new, Bits::Marks);
        self.cover_lines(new, size, Lines::Marked);
        self.words()[index].set((new as u64) << 32 | FORWARDED | header & TYPE_BITS);
        self.clear_bit(index, Bits::Marks);
        if let Some(page) = self.page_at(index / PAGE) {
            page.live().set(page.live().get().saturating_sub(size as u64));
        }
        if let Some(page) = self.page_at(new / PAGE) {
            page.live().set(page.live().get() + size as u64);
        }
    }

    fn to_reserve(self, size: usize) -> Option<usize> {
        let at = self.m.to_cursor.get();
        if at + size <= self.m.to_end.get() {
            self.m.to_cursor.set(at + size);
            return Some(at);
        }
        // An object that finds no room stays where it is.
        let count = size.div_ceil(PAGE);
        let Some(room) = self.m.to_room.get().checked_sub(count * PAGE_COST).filter(|_| !self.m.to_failed.get()) else {
            self.m.to_failed.set(true);
            return None;
        };
        let found = self.m.budget.optional(|| match self.free_run(count, true)? {
            Some(first) => Ok(Some(first)),
            None => match self.m.to_fresh.get().checked_sub(count * PAGE_COST) {
                Some(fresh) => {
                    self.m.to_fresh.set(fresh);
                    self.fresh_pages(count).map(Some)
                }
                None => Ok(None),
            },
        });
        let Ok(Some(first)) = found else {
            self.m.to_failed.set(true);
            return None;
        };
        self.m.to_room.set(room);
        // Mark every line as used, so the allocator leaves the pages alone. The sweep later sets the lines from the marked objects.
        self.pages(first..first + count).for_each(|page| page.used().set(FULL));
        let start = first * PAGE;
        self.m.to_cursor.set(start + size);
        self.m.to_end.set(start + count * PAGE);
        Some(start)
    }

    /// Returns the current index of the object that was at `index`: the forwarding target if the object moved, and `index` otherwise.
    fn resolve(self, index: u32) -> u32 {
        let at = index as usize;
        match self.words().get(at).map(Cell::get) {
            Some(header) if header & FORWARDED != 0 && self.has_bit(at, Bits::Starts) => (header >> 32) as u32,
            _ => index,
        }
    }

    fn fix_index(self, slot: &Cell<u64>) {
        slot.set(slot.get() & !0xFFFF_FFFF | u64::from(self.resolve(slot.get() as u32)));
    }

    fn fix_value(self, slot: &Cell<u64>) {
        let word = slot.get();
        if word & TAG == OBJECT {
            let new = self.resolve((word >> 32) as u32);
            slot.set(word & 0xFFFF_FFFF | u64::from(new) << 32);
        }
    }

    /// Traces the old objects that overlap dirty cards, for a minor collection.
    fn scan_cards(self, work: &mut Work) {
        debug_assert!(self.m.lingering.borrow().is_empty(), "a lingering segment was not settled before collector work");
        let mut last = usize::MAX;
        for page in self.m.dirty_pages.iter(false) {
            let mut cards = self.cards(page).map_or(0, Cell::get);
            while cards != 0 {
                let card = cards.trailing_zeros() as usize;
                cards &= cards - 1;
                let (from, to) = (page * PAGE + card * CARD, page * PAGE + (card + 1) * CARD);
                let mut next = self.start_at_or_before(from).or_else(|| self.next_start(from, to));
                while let Some(object) = next.filter(|&object| object < to) {
                    if self.has_bit(object, Bits::Marks) {
                        self.trace_card(object, from..to, object != last, work);
                        last = object;
                    }
                    // No object starts between an object found before the card and the start of the card.
                    next = self.next_start((object + 1).max(from), to);
                }
            }
        }
    }

    /// Traces an old object overlapping a dirty card. For reference-holding items, scans only the
    /// items on `card` to avoid rescanning large vectors; fixed fields are traced once on `first`.
    fn trace_card(self, index: usize, card: Range<usize>, first: bool, work: &mut Work) {
        let header = self.words()[mask(index)].get();
        let Some(desc) = self.desc(header) else { return };
        let Some(refs @ (Refs::Values | Refs::Members | Refs::Weaks)) = Refs::of(desc.items) else {
            if first {
                self.trace(index, work);
            }
            return;
        };
        if first {
            self.trace_parts(index, work, false);
        }
        let items = index + 1 + desc.fields as usize;
        let traced = self.traced_items(index, header, desc);
        let (from, to) = (card.start.max(items), card.end.min(items + traced));
        let slots = self.words().get(from..to).unwrap_or(&[]);
        match refs {
            Refs::Values => slots.iter().for_each(|slot| self.visit(slot, work)),
            Refs::Members => slots.iter().filter(|slot| slot.get() as u32 != 0).for_each(|slot| _ = self.mark(slot.get() as u32, work)),
            _ if from < to => work.weak_runs.push((from as u32, to as u32)),
            _ => {}
        }
    }

    fn start_at_or_before(self, index: usize) -> Option<usize> {
        let (mut page, mut word) = (index / PAGE, index % PAGE / 64);
        let mut mask = u64::MAX >> (63 - index % 64);
        let mut record = self.page_at(page)?;
        loop {
            let starts = record.bitmap(Bits::Starts)[word].get() & mask;
            if starts != 0 {
                return Some(page * PAGE + word * 64 + 63 - starts.leading_zeros() as usize);
            }
            mask = u64::MAX;
            if word > 0 {
                word -= 1;
                continue;
            }
            if let Some(first) = record.large().map(|first| first as usize).filter(|&first| first < page) {
                // No object starts between a large object's header and this page, so continue from the object's first page.
                (page, word) = (first, 0);
            } else if page > 0 {
                (page, word) = (page - 1, PAGE / 64 - 1);
            } else {
                return None;
            }
            record = self.page(page);
        }
    }

    fn next_start(self, from: usize, to: usize) -> Option<usize> {
        let mut i = from;
        while i < to {
            let (page, word) = (i / PAGE, i % PAGE / 64);
            let starts = self.bit_word(i, Bits::Starts)?.get() & (u64::MAX << (i % 64));
            if starts != 0 {
                return Some(page * PAGE + word * 64 + starts.trailing_zeros() as usize).filter(|&start| start < to);
            }
            i = (i / 64 + 1) * 64;
        }
        None
    }
}

/// Write-barrier slow path. Takes `words`, `records`, and `meta` separately rather than `Heap` so
/// callers avoid spilling `Heap` to the stack on the fast path.
#[cold]
#[inline(never)]
fn shade(words: &RegionWords, records: &RecordWords, meta: &Meta, slot: usize, owner: u32, target: u32) {
    Heap { words, records, m: meta }.shade_marked(slot, owner, target);
}

// What a sweep does with the lines it frees. Declared last, so the lines above keep their numbers in panic locations.
mod freed;
