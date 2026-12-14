//! The intrinsics of compiled Wasm, a copy of `ragwort-intrinsics` in which the core intrinsics of the VM are ordinary
//! operations of the groups. The ones that belong to no area are in the group `base`.
//!
//! The VM keeps its own copy until it is dropped, so a fix to an intrinsic is made in both.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

mod base;
mod control;
mod facts;
mod lists;
mod numeric;
mod structs;
mod syntax;
mod tables;
mod text;
mod vectors;
mod builder;
mod fixnum;
mod weak;

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::num::{Number, Nums, Real};
use ragwort_types::pair::Pair;
use ragwort_types::string::{Str, Strings};

use ragwort_vm_core::{IntrinsicTable, Fault, Group, Groups, equal, op, printer};
use ragwort_vm_core::intrinsic_index::IntrinsicIndex;
use ragwort_vm_core::layout::{Descriptor, Key};
use ragwort_vm_state::{coroutine, prompts, report};
use ragwort_vm_core::objects;
use ragwort_vm_core::core_intrinsic::Operands;
pub use ragwort_vm_core::Procedures;

pub use base::BaseGroup;
pub use builder::BuilderGroup;
pub use control::ControlGroup;
pub use fixnum::FixnumGroup;
pub use lists::ListsGroup;
pub use numeric::NumericGroup;
pub use structs::StructsGroup;
pub use syntax::SyntaxGroup;
pub use tables::TablesGroup;
pub use text::TextGroup;
pub use vectors::VectorsGroup;
pub use weak::WeakGroup;

/// Returns the index of [`TABLES`], which the runtime publishes.
pub fn index() -> IntrinsicIndex {
    IntrinsicIndex::of(TABLES)
}

/// Returns the layout descriptor of the runtime: the facts of this build and the hash of [`index`].
pub fn descriptor() -> Descriptor {
    let mut descriptor = Descriptor::current();
    descriptor.push(Key::Intrinsics as u32, index().hash());
    descriptor
}

/// The standard groups, in the order of the VM's, with `base` last. So a group of both has the same position in each.
pub type Standard<Rest = ()> = (
    ListsGroup,
    (NumericGroup, (FixnumGroup, (TextGroup, (BuilderGroup, (VectorsGroup, (TablesGroup, (StructsGroup, (ControlGroup, (SyntaxGroup, (WeakGroup, (BaseGroup, Rest))))))))))),
);

/// The standard groups alone.
pub const STANDARD: Groups = Groups::of::<Standard>();

/// The tables of the standard groups, in order.
pub const TABLES: &[&IntrinsicTable] = &[
    ListsGroup::TABLE,
    NumericGroup::TABLE,
    FixnumGroup::TABLE,
    TextGroup::TABLE,
    BuilderGroup::TABLE,
    VectorsGroup::TABLE,
    TablesGroup::TABLE,
    StructsGroup::TABLE,
    ControlGroup::TABLE,
    SyntaxGroup::TABLE,
    WeakGroup::TABLE,
    BaseGroup::TABLE,
];

/// Argument checks and small results shared by the groups.
pub(crate) trait Argument<'gc>: Copy {
    /// Returns the fixnum `integer`, which the caller knows is small (a length, a count, a character code).
    fn small_fixnum(integer: i64) -> Self;

    /// Validates that the value is a non-negative fixnum, returning `usize` on success, or
    /// [`Fault::WrongType`] if not a fixnum or [`Fault::OutOfRange`] if negative.
    fn as_index(self) -> Result<usize, Fault>;

    /// Returns the fault for an argument that must be a small integer but is not a fixnum:
    /// [`Fault::OutOfRange`] if the value is an exact integer too large to be a fixnum,
    /// and [`Fault::WrongType`] otherwise.
    fn not_fixnum(self, mc: &Mutation<'gc>) -> Fault;

    /// Returns the value as a number, or [`Fault::WrongType`].
    fn as_number(self, nums: &Nums<'_, 'gc>) -> Result<Number<'gc>, Fault>;

    /// Returns the value as a real number, or [`Fault::WrongType`].
    fn as_real(self, nums: &Nums<'_, 'gc>) -> Result<Real<'gc>, Fault>;

    /// Returns the value as a string, or [`Fault::WrongType`].
    fn as_string(self, strings: &Strings<'_, 'gc>) -> Result<Str<'gc>, Fault>;

    /// Returns the value as a character, or [`Fault::WrongType`].
    fn as_character(self) -> Result<char, Fault>;

    /// Returns the head of the pair, or [`Fault::WrongType`].
    fn car(self, mc: &Mutation<'gc>) -> Result<Value<'gc>, Fault>;

    /// Returns the tail of the pair, or [`Fault::WrongType`].
    fn cdr(self, mc: &Mutation<'gc>) -> Result<Value<'gc>, Fault>;
}

impl<'gc> Argument<'gc> for Value<'gc> {
    #[inline]
    fn small_fixnum(integer: i64) -> Self {
        Value::fixnum(integer).expect("a small fixnum")
    }

    #[inline]
    fn as_index(self) -> Result<usize, Fault> {
        let number = self.as_fixnum().ok_or(Fault::WrongType)?;
        usize::try_from(number).map_err(|_| Fault::OutOfRange)
    }

    fn not_fixnum(self, mc: &Mutation<'gc>) -> Fault {
        if Nums::new(mc).integer(self).is_some() {
            Fault::OutOfRange
        } else {
            Fault::WrongType
        }
    }

    #[inline(always)]
    fn as_number(self, nums: &Nums<'_, 'gc>) -> Result<Number<'gc>, Fault> {
        nums.number(self).ok_or(Fault::WrongType)
    }

    #[inline(always)]
    fn as_real(self, nums: &Nums<'_, 'gc>) -> Result<Real<'gc>, Fault> {
        nums.real(self).ok_or(Fault::WrongType)
    }

    #[inline(always)]
    fn as_string(self, strings: &Strings<'_, 'gc>) -> Result<Str<'gc>, Fault> {
        strings.string(self).ok_or(Fault::WrongType)
    }

    #[inline(always)]
    fn as_character(self) -> Result<char, Fault> {
        self.as_char().ok_or(Fault::WrongType)
    }

    #[inline(always)]
    fn car(self, mc: &Mutation<'gc>) -> Result<Value<'gc>, Fault> {
        Ok(Pair::of(self).ok_or(Fault::WrongType)?.head(mc))
    }

    #[inline(always)]
    fn cdr(self, mc: &Mutation<'gc>) -> Result<Value<'gc>, Fault> {
        Ok(Pair::of(self).ok_or(Fault::WrongType)?.tail(mc))
    }
}

/// The optional start and end operands of a sequence operation.
pub(crate) trait Bounds<'gc>: Operands<'gc> {
    /// Resolves an index range `[start, end)` from the optional start (operand 1) and end (operand 2)
    /// arguments for a sequence of length `len`, defaulting to `0` and `len` respectively and
    /// ensuring `0 <= start <= end <= len`.
    fn range(self, len: usize) -> Result<(usize, usize), Fault> {
        let start = if self.count() > 1 {
            self.get(1).as_index()?
        } else {
            0
        };
        let end = if self.count() > 2 {
            self.get(2).as_index()?
        } else {
            len
        };
        if start > end || end > len {
            return Err(Fault::OutOfRange);
        }
        Ok((start, end))
    }
}

impl<'gc, O: Operands<'gc>> Bounds<'gc> for O {}

