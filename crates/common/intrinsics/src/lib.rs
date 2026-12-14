//! The intrinsics of Ragwort: the standard operations that run within one step and call no procedure. See [`Intrinsic`]. The
//! VM and compiled Wasm both run them. The code of each area is in its own module, and [`Intrinsic`] declares them all.
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

mod base;
mod builder;
mod control;
mod def;
mod facts;
mod fixnum;
mod intrinsic;
pub mod intrinsic_index;
mod lists;
mod numeric;
mod ops;
mod predicates;
mod properties;
pub mod simplify;
mod structs;
mod syntax;
mod tables;
mod text;
mod vectors;
mod weak;

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::num::{Number, Nums, Real};
use ragwort_common_types::pair::Pair;
use ragwort_common_types::string::{Str, Strings};

use ragwort_common_core::{Fault, Fuel, Operands, equal, objects, printer};
use ragwort_common_core::kind::Kind;
use ragwort_common_core::layout::{Descriptor, Key};
pub use ragwort_bytecode_core::Procedures;

use base::BaseArea;
use builder::BuilderArea;
use control::ControlArea;
use fixnum::FixnumArea;
use lists::ListsArea;
use numeric::NumericArea;
use structs::StructsArea;
use syntax::SyntaxArea;
use tables::TablesArea;
use text::TextArea;
use vectors::VectorsArea;
use weak::WeakArea;

pub use def::{Def, Needs, OneFn, SliceFn, Test, ThreeFn, TwoFn, ValueFns};
pub use intrinsic::Intrinsic;
pub use intrinsic_index::IntrinsicIndex;
pub use simplify::Rule;

/// Returns the index of the intrinsics, which the runtime publishes.
pub fn index() -> IntrinsicIndex {
    IntrinsicIndex::current()
}

/// Returns the layout descriptor of the runtime: the facts of this build and the hash of [`index`].
/// `objects` are the kinds of the runtime's object types. See [`Descriptor::with_kinds`].
pub fn descriptor(objects: &[Kind]) -> Descriptor {
    let mut descriptor = Descriptor::with_kinds(objects);
    descriptor.push(Key::Intrinsics as u32, index().hash());
    descriptor
}

/// Returns a hash of the names of the intrinsics in the order of their numbers. An instruction holds an intrinsic by its
/// number, so an image of compiled code is only good for a build with the same hash.
pub fn stamp() -> u64 {
    let mut bytes = Vec::new();
    for intrinsic in Intrinsic::ALL {
        bytes.extend(intrinsic.name().as_bytes());
        bytes.push(0);
    }
    Descriptor::hash(&bytes)
}

/// Argument checks and small results shared by the areas.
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

