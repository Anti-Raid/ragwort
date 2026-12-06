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

use super::{CoreIntrinsic, Operands, boolean};

/// The intrinsics of this area.
pub(super) trait FixnumOps {
    fn fixnums<'gc>(self, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault>;
}

impl FixnumOps for CoreIntrinsic {
    /// Evaluates a fixnum intrinsic on `operands`.
    #[inline(never)]
    fn fixnums<'gc>(self, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        if self == CoreIntrinsic::IsFixnum {
            return Ok(boolean(operands.get(0).is_fixnum()));
        }
        let left = number(operands.get(0))?;
        let right = number(operands.get(1))?;
        Ok(match self {
            CoreIntrinsic::FxAdd => result(left.checked_add(right))?,
            CoreIntrinsic::FxSub => result(left.checked_sub(right))?,
            CoreIntrinsic::FxMul => result(left.checked_mul(right))?,
            CoreIntrinsic::FxEq => boolean(left == right),
            CoreIntrinsic::FxLt => boolean(left < right),
            CoreIntrinsic::FxGt => boolean(left > right),
            CoreIntrinsic::FxLe => boolean(left <= right),
            CoreIntrinsic::FxGe => boolean(left >= right),
            CoreIntrinsic::FxAnd => result(Some(left & right))?,
            CoreIntrinsic::FxIor => result(Some(left | right))?,
            CoreIntrinsic::FxXor => result(Some(left ^ right))?,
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

ragwort_vm_core::group! {
    /// The operations of the group `fixnum`.
    pub enum FixnumGroup in "fixnum" calls run {
        /// `(fxquotient a b)`: divides fixnum `a` by fixnum `b`, rounding toward zero.
        FxQuotient = value("fxquotient", 2, FOLD | TRUTHY),
        /// `(fxremainder a b)`: the remainder of `fxquotient`. It has the sign of `a`.
        FxRemainder = value("fxremainder", 2, FOLD | TRUTHY),
        /// `(fxmodulo a b)`: the remainder of dividing `a` by `b` rounding down. It has the sign of `b`.
        FxModulo = value("fxmodulo", 2, FOLD | TRUTHY),
        /// `(fxabs a)`: the absolute value of fixnum `a`.
        FxAbs = value("fxabs", 1, FOLD | TRUTHY),
        /// `(fxmin a b)`: the smaller of two fixnums.
        FxMin = value("fxmin", 2, FOLD | TRUTHY | COMMUTE),
        /// `(fxmax a b)`: the larger of two fixnums.
        FxMax = value("fxmax", 2, FOLD | TRUTHY | COMMUTE),
        /// `(fxnot a)`: the bitwise complement of fixnum `a`.
        FxNot = value("fxnot", 1, FOLD | TRUTHY),
        /// `(fxlshift a count)`: shifts fixnum `a` left by `count` bits, from 0 to 63. The result must be a fixnum.
        FxLshift = value("fxlshift", 2, FOLD | TRUTHY),
        /// `(fxrshift a count)`: shifts fixnum `a` right by `count` bits, from 0 to 63, copying its sign bit.
        FxRshift = value("fxrshift", 2, FOLD | TRUTHY),
    }
}

/// Runs operation `op` of the group.
#[inline(always)]
fn run<'gc>(op: FixnumGroup, _: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    run_fixnums(op, operands)
}

/// Evaluates a fixnum intrinsic on `operands`.
#[inline(always)]
fn run_fixnums<'gc>(op: FixnumGroup, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    let left = number(operands.get(0))?;
    match op {
        FixnumGroup::FxAbs => return result(left.checked_abs()),
        FixnumGroup::FxNot => return result(Some(!left)),
        _ => {}
    }
    let right = number(operands.get(1))?;
    Ok(match op {
        FixnumGroup::FxQuotient => result(left.checked_div(divisor(right)?))?,
        FixnumGroup::FxRemainder => result(left.checked_rem(divisor(right)?))?,
        FixnumGroup::FxModulo => {
            // The result has the sign of the divisor, as for `modulo`.
            let remainder = left % divisor(right)?;
            if remainder != 0 && (remainder < 0) != (right < 0) {
                result(Some(remainder + right))?
            } else {
                result(Some(remainder))?
            }
        }
        FixnumGroup::FxMin => result(Some(left.min(right)))?,
        FixnumGroup::FxMax => result(Some(left.max(right)))?,
        FixnumGroup::FxLshift => {
            let count = shift(right)?;
            let shifted = left << count;
            if shifted >> count != left {
                return Err(Fault::OutOfRange);
            }
            result(Some(shifted))?
        }
        FixnumGroup::FxRshift => result(Some(left >> shift(right)?))?,
        _ => return Err(Fault::Malformed),
    })
}
