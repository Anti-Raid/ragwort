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

use ragwort_common_types::gc::Value;
use ragwort_common_types::num::NumError;
use ragwort_common_core::HostContext;

use crate::Fault;


use super::Operands;
use crate::Intrinsic;

impl FixnumArea {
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

/// Runs the operations of the area `fixnum`.
pub(crate) struct FixnumArea;

impl FixnumArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, _: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        Self::run_fixnums(op, operands)
    }

    /// Evaluates a fixnum intrinsic on `operands`.
    #[inline(always)]
    fn run_fixnums<'gc>(op: Intrinsic, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        if op == Intrinsic::IsFixnum {
            return Ok(Value::boolean(operands.get(0).is_fixnum()));
        }
        let left = FixnumArea::number(operands.get(0))?;
        match op {
            Intrinsic::FxAbs => return FixnumArea::result(left.checked_abs()),
            Intrinsic::FxNot => return FixnumArea::result(Some(!left)),
            _ => {}
        }
        let right = FixnumArea::number(operands.get(1))?;
        Ok(match op {
            Intrinsic::FxAdd => FixnumArea::result(left.checked_add(right))?,
            Intrinsic::FxSub => FixnumArea::result(left.checked_sub(right))?,
            Intrinsic::FxMul => FixnumArea::result(left.checked_mul(right))?,
            Intrinsic::FxEq => Value::boolean(left == right),
            Intrinsic::FxLt => Value::boolean(left < right),
            Intrinsic::FxGt => Value::boolean(left > right),
            Intrinsic::FxLe => Value::boolean(left <= right),
            Intrinsic::FxGe => Value::boolean(left >= right),
            Intrinsic::FxAnd => FixnumArea::result(Some(left & right))?,
            Intrinsic::FxIor => FixnumArea::result(Some(left | right))?,
            Intrinsic::FxXor => FixnumArea::result(Some(left ^ right))?,
            Intrinsic::FxQuotient => FixnumArea::result(left.checked_div(FixnumArea::divisor(right)?))?,
            Intrinsic::FxRemainder => FixnumArea::result(left.checked_rem(FixnumArea::divisor(right)?))?,
            Intrinsic::FxModulo => {
                // The result has the sign of the divisor, as for `modulo`.
                let remainder = left % FixnumArea::divisor(right)?;
                if remainder != 0 && (remainder < 0) != (right < 0) {
                    FixnumArea::result(Some(remainder + right))?
                } else {
                    FixnumArea::result(Some(remainder))?
                }
            }
            Intrinsic::FxMin => FixnumArea::result(Some(left.min(right)))?,
            Intrinsic::FxMax => FixnumArea::result(Some(left.max(right)))?,
            Intrinsic::FxLshift => {
                let count = FixnumArea::shift(right)?;
                let shifted = left << count;
                if shifted >> count != left {
                    return Err(Fault::OutOfRange);
                }
                FixnumArea::result(Some(shifted))?
            }
            Intrinsic::FxRshift => FixnumArea::result(Some(left >> FixnumArea::shift(right)?))?,
            _ => return Err(Fault::Malformed),
        })
    }
}
