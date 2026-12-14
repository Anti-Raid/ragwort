//! Fixnum intrinsics: arithmetic, comparison and bitwise operations on fixnums only.
//!
//! Each takes fixnums and returns a fixnum or a boolean. An operand that is not a fixnum is [`Fault::WrongType`]. A result that is
//! not a fixnum, such as the sum of two large fixnums, is [`Fault::OutOfRange`]. It never becomes a bignum. So code that uses them
//! skips the checks for other kinds of numbers.
//!
//! - `fx+`, `fx-`, `fx*`, `fxquotient`, `fxremainder`, `fxmodulo`, `fxabs`, `fxmin`, `fxmax`
//! - `fx=`, `fx<`, `fx>`, `fx<=`, `fx>=`
//! - `fxand`, `fxior`, `fxxor`, `fxnot`, `fxlshift`, `fxrshift`
//! - `fixnum?`, which holds for any fixnum

use ragwort_types::gc::Value;
use ragwort_types::num::NumError;
use ragwort_vm_core::HostContext;

use crate::Fault;

use ragwort_vm_core::CoreIntrinsic;
use ragwort_vm_core::kind::{Kind, Kinds};

use super::{Operands, facts};

impl FixnumGroup {
    /// Returns the number of a fixnum operand.
    fn number(value: Value<'_>) -> Result<i64, Fault> {
        value.as_fixnum().ok_or(Fault::WrongType)
    }

    /// Returns `number` as a fixnum. A number out of the fixnum range, or none at all because the operation overflowed, is out of range.
    fn result<'gc>(number: Option<i64>) -> Result<Value<'gc>, Fault> {
        number.and_then(Value::fixnum).ok_or(Fault::OutOfRange)
    }

    /// Returns `number` if it can divide.
    fn divisor(number: i64) -> Result<i64, Fault> {
        if number == 0 {
            return Err(Fault::Num(NumError::DivideByZero));
        }
        Ok(number)
    }

    /// Returns a shift count, which is from 0 to 63.
    fn shift(count: i64) -> Result<u32, Fault> {
        u32::try_from(count).ok().filter(|&count| count < 64).ok_or(Fault::OutOfRange)
    }
}

/// The operations of the group `fixnum`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "fixnum", number = 2, calls = FixnumGroup::dispatch)]
pub enum FixnumGroup {
    /// `(fxquotient a b)`: divides fixnum `a` by fixnum `b`, rounding toward zero.
    #[op("fxquotient", 2, FOLD | TRUTHY)] FxQuotient,
    /// `(fxremainder a b)`: the remainder of `fxquotient`. It has the sign of `a`.
    #[op("fxremainder", 2, FOLD | TRUTHY)] FxRemainder,
    /// `(fxmodulo a b)`: the remainder of dividing `a` by `b` rounding down. It has the sign of `b`.
    #[op("fxmodulo", 2, FOLD | TRUTHY)] FxModulo,
    /// `(fxabs a)`: the absolute value of fixnum `a`.
    #[op("fxabs", 1, FOLD | TRUTHY)] FxAbs,
    /// `(fxmin a b)`: the smaller of two fixnums.
    #[op("fxmin", 2, FOLD | TRUTHY | COMMUTE)] FxMin,
    /// `(fxmax a b)`: the larger of two fixnums.
    #[op("fxmax", 2, FOLD | TRUTHY | COMMUTE)] FxMax,
    /// `(fxnot a)`: the bitwise complement of fixnum `a`.
    #[op("fxnot", 1, FOLD | TRUTHY)] FxNot,
    /// `(fxlshift a count)`: shifts fixnum `a` left by `count` bits, from 0 to 63. The result must be a fixnum.
    #[op("fxlshift", 2, FOLD | TRUTHY)] FxLshift,
    /// `(fxrshift a count)`: shifts fixnum `a` right by `count` bits, from 0 to 63, copying its sign bit.
    #[op("fxrshift", 2, FOLD | TRUTHY)] FxRshift,
    /// `(fixnum? x)`: returns `#t` if `x` is a fixnum. The `fx` intrinsics take only fixnums.
    #[op("fixnum?", 1, FOLD | DISCARD | PREDICATE | DIRECT, returns = facts::BOOLEAN, test = facts::inside(Kind::Number, CoreIntrinsic::IsExactInteger))] IsFixnum,
    /// `(fx+ a b)`: adds two fixnums. The sum must be a fixnum.
    #[op("fx+", 2, FOLD | REORDER | TRUTHY | COMMUTE | DIRECT, returns = Kinds::of(Kind::Number), needs_all = Kinds::of(Kind::Number))] FxAdd,
    /// `(fx- a b)`: subtracts fixnum `b` from fixnum `a`. The difference must be a fixnum.
    #[op("fx-", 2, FOLD | REORDER | TRUTHY | DIRECT, returns = Kinds::of(Kind::Number), needs_all = Kinds::of(Kind::Number))] FxSub,
    /// `(fx* a b)`: multiplies two fixnums. The product must be a fixnum.
    #[op("fx*", 2, FOLD | REORDER | TRUTHY | COMMUTE | DIRECT, returns = Kinds::of(Kind::Number), needs_all = Kinds::of(Kind::Number))] FxMul,
    /// `(fx= a b)`: returns `#t` if two fixnums are equal.
    #[op("fx=", 2, FOLD | COMMUTE | DIRECT, returns = facts::BOOLEAN, needs_all = Kinds::of(Kind::Number))] FxEq,
    /// `(fx< a b)`: returns `#t` if fixnum `a` is less than fixnum `b`.
    #[op("fx<", 2, FOLD | DIRECT, returns = facts::BOOLEAN, needs_all = Kinds::of(Kind::Number))] FxLt,
    /// `(fx> a b)`: returns `#t` if fixnum `a` is greater than fixnum `b`.
    #[op("fx>", 2, FOLD | DIRECT, returns = facts::BOOLEAN, needs_all = Kinds::of(Kind::Number))] FxGt,
    /// `(fx<= a b)`: returns `#t` if fixnum `a` is at most fixnum `b`.
    #[op("fx<=", 2, FOLD | DIRECT, returns = facts::BOOLEAN, needs_all = Kinds::of(Kind::Number))] FxLe,
    /// `(fx>= a b)`: returns `#t` if fixnum `a` is at least fixnum `b`.
    #[op("fx>=", 2, FOLD | DIRECT, returns = facts::BOOLEAN, needs_all = Kinds::of(Kind::Number))] FxGe,
    /// `(fxand a b)`: the bitwise and of two fixnums.
    #[op("fxand", 2, FOLD | TRUTHY | COMMUTE | DIRECT, returns = Kinds::of(Kind::Number), needs_all = Kinds::of(Kind::Number))] FxAnd,
    /// `(fxior a b)`: the bitwise inclusive or of two fixnums.
    #[op("fxior", 2, FOLD | TRUTHY | COMMUTE | DIRECT, returns = Kinds::of(Kind::Number), needs_all = Kinds::of(Kind::Number))] FxIor,
    /// `(fxxor a b)`: the bitwise exclusive or of two fixnums.
    #[op("fxxor", 2, FOLD | TRUTHY | COMMUTE | DIRECT, returns = Kinds::of(Kind::Number), needs_all = Kinds::of(Kind::Number))] FxXor,
}

impl FixnumGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, _: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        self.run_fixnums(operands)
    }

    /// Evaluates a fixnum intrinsic on `operands`.
    #[inline(always)]
    fn run_fixnums<'gc>(self, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        if self == FixnumGroup::IsFixnum {
            return Ok(Value::boolean(operands.get(0).is_fixnum()));
        }
        let left = FixnumGroup::number(operands.get(0))?;
        match self {
            FixnumGroup::FxAbs => return FixnumGroup::result(left.checked_abs()),
            FixnumGroup::FxNot => return FixnumGroup::result(Some(!left)),
            _ => {}
        }
        let right = FixnumGroup::number(operands.get(1))?;
        Ok(match self {
            FixnumGroup::FxAdd => FixnumGroup::result(left.checked_add(right))?,
            FixnumGroup::FxSub => FixnumGroup::result(left.checked_sub(right))?,
            FixnumGroup::FxMul => FixnumGroup::result(left.checked_mul(right))?,
            FixnumGroup::FxEq => Value::boolean(left == right),
            FixnumGroup::FxLt => Value::boolean(left < right),
            FixnumGroup::FxGt => Value::boolean(left > right),
            FixnumGroup::FxLe => Value::boolean(left <= right),
            FixnumGroup::FxGe => Value::boolean(left >= right),
            FixnumGroup::FxAnd => FixnumGroup::result(Some(left & right))?,
            FixnumGroup::FxIor => FixnumGroup::result(Some(left | right))?,
            FixnumGroup::FxXor => FixnumGroup::result(Some(left ^ right))?,
            FixnumGroup::FxQuotient => FixnumGroup::result(left.checked_div(FixnumGroup::divisor(right)?))?,
            FixnumGroup::FxRemainder => FixnumGroup::result(left.checked_rem(FixnumGroup::divisor(right)?))?,
            FixnumGroup::FxModulo => {
                // The result has the sign of the divisor, as for `modulo`.
                let remainder = left % FixnumGroup::divisor(right)?;
                if remainder != 0 && (remainder < 0) != (right < 0) {
                    FixnumGroup::result(Some(remainder + right))?
                } else {
                    FixnumGroup::result(Some(remainder))?
                }
            }
            FixnumGroup::FxMin => FixnumGroup::result(Some(left.min(right)))?,
            FixnumGroup::FxMax => FixnumGroup::result(Some(left.max(right)))?,
            FixnumGroup::FxLshift => {
                let count = FixnumGroup::shift(right)?;
                let shifted = left << count;
                if shifted >> count != left {
                    return Err(Fault::OutOfRange);
                }
                FixnumGroup::result(Some(shifted))?
            }
            FixnumGroup::FxRshift => FixnumGroup::result(Some(left >> FixnumGroup::shift(right)?))?,
            _ => return Err(Fault::Malformed),
        })
    }
}
