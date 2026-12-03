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

use crate::Fault;

use super::{Intrinsic, Operands, boolean};

impl Intrinsic {
    /// Evaluates a fixnum intrinsic on `operands`.
    #[inline(never)]
    pub(super) fn fixnums<'gc>(self, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        if self == Intrinsic::IsFixnum {
            return Ok(boolean(operands.get(0).is_fixnum()));
        }
        let left = number(operands.get(0))?;
        match self {
            Intrinsic::FxAbs => return result(left.checked_abs()),
            Intrinsic::FxNot => return result(Some(!left)),
            _ => {}
        }
        let right = number(operands.get(1))?;
        Ok(match self {
            Intrinsic::FxAdd => result(left.checked_add(right))?,
            Intrinsic::FxSub => result(left.checked_sub(right))?,
            Intrinsic::FxMul => result(left.checked_mul(right))?,
            Intrinsic::FxQuotient => result(left.checked_div(divisor(right)?))?,
            Intrinsic::FxRemainder => result(left.checked_rem(divisor(right)?))?,
            Intrinsic::FxModulo => {
                // The result has the sign of the divisor, as for `modulo`.
                let remainder = left % divisor(right)?;
                if remainder != 0 && (remainder < 0) != (right < 0) {
                    result(Some(remainder + right))?
                } else {
                    result(Some(remainder))?
                }
            }
            Intrinsic::FxMin => result(Some(left.min(right)))?,
            Intrinsic::FxMax => result(Some(left.max(right)))?,
            Intrinsic::FxEq => boolean(left == right),
            Intrinsic::FxLt => boolean(left < right),
            Intrinsic::FxGt => boolean(left > right),
            Intrinsic::FxLe => boolean(left <= right),
            Intrinsic::FxGe => boolean(left >= right),
            Intrinsic::FxAnd => result(Some(left & right))?,
            Intrinsic::FxIor => result(Some(left | right))?,
            Intrinsic::FxXor => result(Some(left ^ right))?,
            Intrinsic::FxLshift => {
                let count = shift(right)?;
                let shifted = left << count;
                if shifted >> count != left {
                    return Err(Fault::OutOfRange);
                }
                result(Some(shifted))?
            }
            Intrinsic::FxRshift => result(Some(left >> shift(right)?))?,
            _ => return Err(Fault::Malformed),
        })
    }
}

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
