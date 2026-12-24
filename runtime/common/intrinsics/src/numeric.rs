//! Numeric intrinsics: arithmetic, comparison, bitwise operations and conversions.

use std::cmp::Ordering;

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::num::rational::Round;
use ragwort_common_types::num::{ComplexHost, ComplexView, Complexes, Integer, Ints, NumError, Number, Nums, RationalHost, RationalView, Real, RealHost, RealView, Reals};
use ragwort_common_types::string::{self, Strings};
use ragwort_common_core::HostContext;

use crate::Fuel;
use crate::{Fault, equal};


use super::{Operands, Argument};
use crate::Intrinsic;

impl NumericArea {
    /// Evaluates the numeric type predicates on `operands`.
    #[inline(never)]
    pub(super) fn numeric<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let nums = Nums::new(mc);
        Ok(Value::boolean(match op {
            Intrinsic::IsNumber => nums.number(operands.get(0)).is_some(),
            Intrinsic::IsReal => nums.real(operands.get(0)).is_some(),
            Intrinsic::IsRational => nums.real(operands.get(0)).is_some_and(|operand| !matches!(nums.real_view(operand), RealView::Flonum(float) if !float.is_finite())),
            Intrinsic::IsInteger => nums.real(operands.get(0)).is_some_and(|operand| Reals(&nums).is_integer(operand)),
            Intrinsic::IsExactInteger => nums.integer(operands.get(0)).is_some(),
            _ => return Err(Fault::Malformed),
        }))
    }
}

impl NumericArea {
    /// Returns `Some(dividend / divisor)` if both `dividend` and `divisor` are fixnums, division by zero does not occur, and
    /// the quotient is exactly representable as a fixnum; otherwise returns `None`.
    fn fixnum_div<'gc>(dividend: Value<'gc>, divisor: Value<'gc>) -> Option<Value<'gc>> {
        let (dividend, divisor) = (dividend.as_fixnum()?, divisor.as_fixnum()?);
        if divisor != 0 && dividend % divisor == 0 {
            Value::fixnum(dividend / divisor)
        } else {
            None
        }
    }

    /// Folds the arithmetic operation `op` (`+`, `-`, `*` or `/`) over `first` and the elements of
    /// `rest`. Fixnum arithmetic is used while the operands and the result stay fixnums. Otherwise the
    /// step falls back to the full numeric tower.
    #[inline(always)]
    pub(super) fn arith<'gc>(mc: &Mutation<'gc>, fuel: &mut Fuel, op: Arith, first: Value<'gc>, rest: impl Iterator<Item = Value<'gc>>) -> Result<Value<'gc>, Fault> {
        let mut acc = first;
        for operand in rest {
            let fast = match op {
                Arith::Add => Value::fixnum_add(acc, operand),
                Arith::Mul => Value::fixnum_mul(acc, operand),
                Arith::Sub => Value::fixnum_sub(acc, operand),
                Arith::Div => NumericArea::fixnum_div(acc, operand),
            };
            acc = match fast {
                Some(acc) => acc,
                None => {
                    let nums = Nums::new(mc);
                    let (left, right) = (nums.number(acc).ok_or(Fault::WrongType)?, nums.number(operand).ok_or(Fault::WrongType)?);
                    let result = match op {
                        Arith::Add => Complexes(&nums).add(left, right),
                        Arith::Mul => Complexes(&nums).mul(left, right),
                        Arith::Sub => Complexes(&nums).sub(left, right),
                        Arith::Div => Complexes(&nums).div(left, right),
                    };
                    fuel.made(mc, result?.value())
                }
            };
        }
        Ok(acc)
    }
}

/// The operation of [`arith`].
#[derive(Clone, Copy)]
pub(super) enum Arith {
    Add,
    Sub,
    Mul,
    Div,
}

impl NumericArea {
    /// Applies bitwise operation `op` across `first` and all elements of `rest` (requiring exact
    /// integers), executing unboxed fixnum operations while values remain fixnums and falling back to
    /// arbitrary-precision integers as necessary.
    // `op` is not `self`: as the first argument, it costs the intrinsic wrappers two register moves per call.
    pub(super) fn bitwise<'gc>(mc: &Mutation<'gc>, fuel: &mut Fuel, op: Intrinsic, first: i64, rest: impl Iterator<Item = Value<'gc>>) -> Result<Value<'gc>, Fault> {
        let nums = Nums::new(mc);
        let mut acc = Value::small_fixnum(first);
        for operand in rest {
            acc = match (acc.as_fixnum(), operand.as_fixnum()) {
                // Bitwise operations on two fixnum values are guaranteed to produce a result that
                // fits within a fixnum.
                (Some(left), Some(right)) => Value::small_fixnum(match op {
                    Intrinsic::BitwiseAnd => left & right,
                    Intrinsic::BitwiseIor => left | right,
                    _ => left ^ right,
                }),
                _ => {
                    let (left, right) = (nums.integer(acc).ok_or(Fault::WrongType)?, nums.integer(operand).ok_or(Fault::WrongType)?);
                    let result = match op {
                        Intrinsic::BitwiseAnd => Ints(&nums).bitwise_and(left, right),
                        Intrinsic::BitwiseIor => Ints(&nums).bitwise_or(left, right),
                        _ => Ints(&nums).bitwise_xor(left, right),
                    };
                    fuel.made(mc, result?.value())
                }
            };
        }
        Ok(acc)
    }

    /// Deducts fuel and reserves memory proportional to creating an integer of approximately `bits`
    /// bits, preventing unbounded allocation during operations like arithmetic shifts that expand
    /// numbers significantly.
    fn charge_bits(mc: &Mutation<'_>, fuel: &mut Fuel, bits: u64) -> Result<(), Fault> {
        let words = bits / 64;
        if words < equal::PER_FUEL {
            return fuel.spend_work(mc, words);
        }
        mc.ensure(usize::try_from(words.saturating_mul(8)).unwrap_or(usize::MAX))?;
        fuel.spend_work(mc, words)
    }

    /// Extracts and validates bit indices `(start, end)`, ensuring `start <= end` and returning
    /// them as `(u64, u64)` or faulting on invalid bounds.
    fn bit_range(start: Value<'_>, end: Value<'_>) -> Result<(u64, u64), Fault> {
        let (start, end) = (start.as_index()? as u64, end.as_index()? as u64);
        if end < start {
            return Err(Fault::OutOfRange);
        }
        Ok((start, end))
    }

    /// Computes `quotient`, `remainder`, `modulo`, or `floor-quotient` for `dividend` and `divisor`, using fast
    /// in-place fixnum arithmetic when both operands are fixnums and non-zero, and falling back to
    /// arbitrary-precision arithmetic otherwise.
    // `op` is not `self`: as the first argument, it costs the intrinsic wrappers two register moves per call.
    pub(super) fn divide<'gc>(mc: &Mutation<'gc>, fuel: &mut Fuel, op: Intrinsic, dividend: Value<'gc>, divisor: Value<'gc>) -> Result<Value<'gc>, Fault> {
        if let (Some(left), Some(right)) = (dividend.as_fixnum(), divisor.as_fixnum())
            && right != 0
        {
            // Because fixnums use strictly fewer bits than an i64, operations cannot trigger 64-bit
            // signed integer overflow (such as `i64::MIN / -1`).
            let fast = match op {
                Intrinsic::Quotient => left / right,
                Intrinsic::Remainder => left % right,
                Intrinsic::FloorQuotient => {
                    let quotient = left / right;
                    if left % right != 0 && (left < 0) != (right < 0) {
                        quotient - 1
                    } else {
                        quotient
                    }
                }
                _ => {
                    let remainder = left % right;
                    if remainder != 0 && (remainder < 0) != (right < 0) {
                        remainder + right
                    } else {
                        remainder
                    }
                }
            };
            if let Some(value) = Value::fixnum(fast) {
                return Ok(value);
            }
        }
        let nums = Nums::new(mc);
        let (left, right) = (nums.real(dividend).ok_or(Fault::WrongType)?, nums.real(divisor).ok_or(Fault::WrongType)?);
        let generic = match op {
            Intrinsic::Quotient => Reals(&nums).quotient(left, right),
            Intrinsic::Remainder => Reals(&nums).remainder(left, right),
            Intrinsic::FloorQuotient => Reals(&nums).floor_quotient(left, right),
            _ => Reals(&nums).modulo(left, right),
        };
        Ok(fuel.made(mc, generic?.value()))
    }

    /// Formats fixnum `integer` in the given `radix` (2, 8, 10, or 16) by writing characters into a
    /// stack-allocated buffer and constructing a Scheme string.
    pub(super) fn fixnum_to_string<'gc>(mc: &Mutation<'gc>, integer: i64, radix: u32) -> Result<Value<'gc>, Fault> {
        // Buffer size of 65 bytes accommodates the worst-case representation: 64 base-2 digits
        // plus an optional minus sign.
        let mut digits = [0u8; 65];
        let (mut at, mut left) = (digits.len(), integer.unsigned_abs());
        loop {
            at -= 1;
            digits[at] = b"0123456789abcdef"[(left % radix as u64) as usize];
            left /= radix as u64;
            if left == 0 {
                break;
            }
        }
        if integer < 0 {
            at -= 1;
            digits[at] = b'-';
        }
        let text = std::str::from_utf8(&digits[at..]).expect("digits are ASCII");
        Ok(string::from_str(&Strings::new(mc), text)?.value())
    }

    #[inline(always)]
    fn integer_bits<'gc>(nums: &Nums<'_, 'gc>, integer: Integer<'gc>) -> u64 {
        Ints(nums).integer_length(integer).saturating_sub(1)
    }

    #[inline(always)]
    fn real_bits<'gc>(nums: &Nums<'_, 'gc>, part: Real<'gc>) -> u64 {
        match nums.real_view(part) {
            RealView::Flonum(_) => 0,
            RealView::Exact(rational) => match nums.rational_view(rational) {
                RationalView::Integer(integer) => NumericArea::integer_bits(nums, integer),
                RationalView::Ratio { num, den } => NumericArea::integer_bits(nums, num) + NumericArea::integer_bits(nums, den),
            },
        }
    }

    /// Returns the total significant bit count of exact parts in number `number` beyond the initial
    /// bit, such that 0, 1, and -1 yield zero bits.
    pub(super) fn exact_bits<'gc>(nums: &Nums<'_, 'gc>, number: Number<'gc>) -> u64 {
        match nums.complex_view(number) {
            ComplexView::Real(part) => NumericArea::real_bits(nums, part),
            ComplexView::Complex { re, im } => NumericArea::real_bits(nums, re) + NumericArea::real_bits(nums, im),
        }
    }

    /// Deducts VM fuel proportional to the square of the bit-length of the exact components of `number`,
    /// modeling the quadratic complexity of multi-precision division and multiplication.
    fn charge_squared<'gc>(nums: &Nums<'_, 'gc>, fuel: &mut Fuel, number: Number<'gc>) -> Result<(), Fault> {
        let words = NumericArea::exact_bits(nums, number) / 64;
        fuel.spend_work(nums.mutation(), words.saturating_mul(words))
    }

    /// Extracts `value` as an exact integer and returns a tuple containing the integer and a boolean
    /// flag that is `true` if `value` was already an exact integer, or `false` if it was an inexact
    /// floating-point number with an integral value.
    fn integral<'gc>(mc: &Mutation<'gc>, nums: &Nums<'_, 'gc>, value: Value<'gc>) -> Result<(Integer<'gc>, bool), Fault> {
        if let Some(integer) = nums.integer(value) {
            return Ok((integer, true));
        }
        match value.as_flonum(mc) {
            Some(float) if float.is_finite() && float.fract() == 0.0 => Ok((Ints(nums).from_integral_f64(float)?, false)),
            _ if nums.number(value).is_some() => Err(Fault::Num(NumError::NotInteger)),
            _ => Err(Fault::WrongType),
        }
    }

    /// Deducts VM fuel and reserves heap memory before calculating exact exponentiation `base^exponent`,
    /// accounting for both the memory footprint of the digits and the quadratic work required by
    /// exponentiation-by-squaring.
    pub(super) fn charge_power<'gc>(mc: &Mutation<'gc>, nums: &Nums<'_, 'gc>, fuel: &mut Fuel, base: Number<'gc>, exponent: Number<'gc>) -> Result<(), Fault> {
        let ComplexView::Real(power) = nums.complex_view(exponent) else { return Ok(()) };
        let RealView::Exact(power) = nums.real_view(power) else { return Ok(()) };
        let RationalView::Integer(power) = nums.rational_view(power) else { return Ok(()) };
        // An exact integer exponent that exceeds 64 bits would exhaust available memory for any
        // base other than 0, 1, or -1 (which are handled as special cases by `expt`).
        let Some(power) = Ints(nums).to_i64(power) else { return Ok(()) };
        let words = NumericArea::exact_bits(nums, base).saturating_mul(power.unsigned_abs()) / 64;
        mc.ensure(usize::try_from(words.saturating_mul(8)).unwrap_or(usize::MAX))?;
        fuel.spend_work(mc, words.saturating_mul(words))
    }

    #[inline(always)]
    fn holds(op: Intrinsic, order: Ordering) -> bool {
        match op {
            Intrinsic::Lt => order.is_lt(),
            Intrinsic::Gt => order.is_gt(),
            Intrinsic::Le => order.is_le(),
            Intrinsic::Ge => order.is_ge(),
            _ => order.is_eq(),
        }
    }

    #[inline(always)]
    fn check_operand<'gc>(nums: &Nums<'_, 'gc>, op: Intrinsic, value: Value<'gc>) -> Result<(), Fault> {
        if op == Intrinsic::NumEq {
            value.as_number(nums).map(drop)
        } else {
            value.as_real(nums).map(drop)
        }
    }

    /// Tests whether relational operator `op` holds across pairwise consecutive numeric arguments
    /// in `xs` (`=` accepts general complex numbers, whereas inequality operators require real
    /// numbers). All arguments are validated for correct numeric types even if an earlier
    /// comparison fails.
    pub(super) fn compare<'gc>(mc: &Mutation<'gc>, op: Intrinsic, mut xs: impl Iterator<Item = Value<'gc>>) -> Result<bool, Fault> {
        let nums = Nums::new(mc);
        let mut before = xs.next().ok_or(Fault::Arity)?;
        let mut so_far = true;
        if before.as_fixnum().is_none() {
            NumericArea::check_operand(&nums, op, before)?;
        }
        for next in xs {
            let fixnums = before.as_fixnum().zip(next.as_fixnum());
            if fixnums.is_none() {
                NumericArea::check_operand(&nums, op, next)?;
            }
            if so_far {
                so_far = match fixnums {
                    Some((left, right)) => NumericArea::holds(op, left.cmp(&right)),
                    None => {
                        let (left, right) = (before.as_number(&nums)?, next.as_number(&nums)?);
                        nums.charge_compare(left, right)?;
                        if op == Intrinsic::NumEq {
                            Complexes(&nums).equal(left, right)?
                        } else {
                            Reals(&nums).compare(before.as_real(&nums)?, next.as_real(&nums)?)?.is_some_and(|order| NumericArea::holds(op, order))
                        }
                    }
                };
            }
            before = next;
        }
        Ok(so_far)
    }
}

/// Runs the operations of the area `numeric`.
pub(crate) struct NumericArea;

impl NumericArea {
    /// Runs this operation.
    #[inline(always)]
    pub(crate) fn dispatch<'gc>(op: Intrinsic, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match op {
            Intrinsic::Abs | Intrinsic::Acos | Intrinsic::Angle | Intrinsic::Asin | Intrinsic::Atan | Intrinsic::Ceiling | Intrinsic::Cos | Intrinsic::Denominator | Intrinsic::Exact | Intrinsic::Exp | Intrinsic::Floor | Intrinsic::Gcd | Intrinsic::ImagPart | Intrinsic::Inexact | Intrinsic::IntegerSqrt | Intrinsic::IsEven | Intrinsic::IsExact | Intrinsic::IsFinite | Intrinsic::IsInexact | Intrinsic::IsInfinite | Intrinsic::IsNan | Intrinsic::IsNegative | Intrinsic::IsOdd | Intrinsic::IsPositive | Intrinsic::IsZero | Intrinsic::Lcm | Intrinsic::Log | Intrinsic::Magnitude | Intrinsic::MakePolar | Intrinsic::MakeRectangular | Intrinsic::Max | Intrinsic::Min | Intrinsic::Numerator | Intrinsic::RealPart | Intrinsic::Round | Intrinsic::Sin | Intrinsic::Sqrt | Intrinsic::StringToNumber | Intrinsic::Tan | Intrinsic::Truncate => Self::run_numeric(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::ArithmeticShift | Intrinsic::BitCount | Intrinsic::BitField | Intrinsic::BitFieldReplace | Intrinsic::BitwiseAnd | Intrinsic::BitwiseIor | Intrinsic::BitwiseNot | Intrinsic::BitwiseXor | Intrinsic::IntegerLength | Intrinsic::IsBitSet => Self::run_bits(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::Div | Intrinsic::NumberToString | Intrinsic::Quotient | Intrinsic::Remainder | Intrinsic::Modulo | Intrinsic::FloorQuotient | Intrinsic::Expt => Self::run_root(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::Add | Intrinsic::Sub | Intrinsic::Mul | Intrinsic::NumEq | Intrinsic::Lt | Intrinsic::Gt | Intrinsic::Le | Intrinsic::Ge => Self::run_root(op, cx.mc, operands, &mut *cx.fuel),
            Intrinsic::IsNumber | Intrinsic::IsReal | Intrinsic::IsRational | Intrinsic::IsInteger | Intrinsic::IsExactInteger => Self::numeric(op, cx.mc, operands),
            _ => Err(Fault::Malformed),
        }
    }

    /// Evaluates advanced numeric intrinsics (beyond basic arithmetic) on `operands`.
    #[inline(always)]
    fn run_numeric<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let nums = Nums::new(mc);
        let made_of = match op {
            Intrinsic::IsExact | Intrinsic::IsInexact => return Ok(Value::boolean(Complexes(&nums).is_exact(operands.get(0).as_number(&nums)?) == (op == Intrinsic::IsExact))),
            Intrinsic::IsNan | Intrinsic::IsInfinite | Intrinsic::IsFinite => {
                let parts = match nums.complex_view(operands.get(0).as_number(&nums)?) {
                    ComplexView::Real(part) => [part, part],
                    ComplexView::Complex { re, im } => [re, im],
                };
                let floats = parts.map(|part| match nums.real_view(part) {
                    RealView::Flonum(float) => float,
                    RealView::Exact(_) => 0.0,
                });
                return Ok(Value::boolean(match op {
                    Intrinsic::IsNan => floats.iter().any(|float| float.is_nan()),
                    Intrinsic::IsInfinite => floats.iter().any(|float| float.is_infinite()),
                    _ => floats.iter().all(|float| float.is_finite()),
                }));
            }
            Intrinsic::IsZero => {
                return Ok(Value::boolean(match nums.complex_view(operands.get(0).as_number(&nums)?) {
                    ComplexView::Real(operand) => Reals(&nums).sign(operand) == Some(Ordering::Equal),
                    ComplexView::Complex { .. } => false,
                }));
            }
            Intrinsic::IsPositive | Intrinsic::IsNegative => {
                let want = if op == Intrinsic::IsPositive {
                    Ordering::Greater
                } else {
                    Ordering::Less
                };
                return Ok(Value::boolean(Reals(&nums).sign(operands.get(0).as_real(&nums)?) == Some(want)));
            }
            Intrinsic::IsOdd | Intrinsic::IsEven => {
                let even = match operands.get(0).as_fixnum() {
                    Some(integer) => integer % 2 == 0,
                    None => Ints(&nums).is_even(NumericArea::integral(mc, &nums, operands.get(0))?.0),
                };
                return Ok(Value::boolean(even == (op == Intrinsic::IsEven)));
            }
            Intrinsic::Max | Intrinsic::Min if operands.count() == 0 => return Err(Fault::Arity),
            Intrinsic::Max | Intrinsic::Min => {
                let max = op == Intrinsic::Max;
                let mut acc = operands.get(0).as_real(&nums)?;
                for i in 1..operands.count() {
                    let next = operands.get(i).as_real(&nums)?;
                    acc = match (acc.value().as_fixnum(), next.value().as_fixnum()) {
                        (Some(left), Some(right)) => if (right > left) == max {
                            next
                        } else {
                            acc
                        },
                        _ if max => Reals(&nums).max(acc, next)?,
                        _ => Reals(&nums).min(acc, next)?,
                    };
                }
                nums.of_real(acc)
            }
            // Because fixnums use strictly fewer bits than an i64, `integer.abs()` cannot overflow
            // 64-bit integer limits, although the absolute value may exceed the fixnum range and
            // require bignum promotion.
            Intrinsic::Abs => match operands.get(0).as_fixnum().and_then(|integer| Value::fixnum(integer.abs())) {
                Some(value) => return Ok(value),
                None => nums.of_real(Reals(&nums).abs(operands.get(0).as_real(&nums)?)?),
            },
            Intrinsic::Gcd | Intrinsic::Lcm => {
                let gcd = op == Intrinsic::Gcd;
                let identity = if gcd {
                    0
                } else {
                    1
                };
                let (mut acc, mut exact) = (Ints(&nums).from_i64(identity)?, true);
                for i in 0..operands.count() {
                    let (integer, is_exact) = NumericArea::integral(mc, &nums, operands.get(i))?;
                    exact &= is_exact;
                    let words = Ints(&nums).integer_length(acc).max(Ints(&nums).integer_length(integer)) / 64;
                    fuel.spend_work(mc, words.saturating_mul(words))?;
                    acc = if gcd {
                        Ints(&nums).gcd(acc, integer)?
                    } else {
                        Ints(&nums).lcm(acc, integer)?
                    };
                }
                let acc = nums.of_rational(nums.of_int(acc));
                let result = if exact {
                    acc
                } else {
                    Reals(&nums).inexact(acc)?
                };
                nums.of_real(result)
            }
            Intrinsic::Numerator => nums.of_real(Reals(&nums).numerator(operands.get(0).as_real(&nums)?)?),
            Intrinsic::Denominator => nums.of_real(Reals(&nums).denominator(operands.get(0).as_real(&nums)?)?),
            Intrinsic::Floor | Intrinsic::Ceiling | Intrinsic::Truncate | Intrinsic::Round => {
                if operands.get(0).is_fixnum() {
                    return Ok(operands.get(0));
                }
                let operand = operands.get(0).as_real(&nums)?;
                NumericArea::charge_squared(&nums, fuel, nums.of_real(operand))?;
                let mode = match op {
                    Intrinsic::Floor => Round::Floor,
                    Intrinsic::Ceiling => Round::Ceiling,
                    Intrinsic::Truncate => Round::Truncate,
                    _ => Round::Nearest,
                };
                nums.of_real(Reals(&nums).round(operand, mode)?)
            }
            Intrinsic::IntegerSqrt => {
                let integer = nums.integer(operands.get(0)).ok_or(Fault::WrongType)?;
                if Ints(&nums).sign(integer) == Ordering::Less {
                    return Err(Fault::OutOfRange);
                }
                NumericArea::charge_squared(&nums, fuel, operands.get(0).as_number(&nums)?)?;
                nums.of_real(nums.of_rational(nums.of_int(Ints(&nums).isqrt(integer)?)))
            }
            Intrinsic::Exact => Complexes(&nums).exact(operands.get(0).as_number(&nums)?)?,
            Intrinsic::Inexact => Complexes(&nums).inexact(operands.get(0).as_number(&nums)?)?,
            Intrinsic::StringToNumber if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            Intrinsic::StringToNumber => {
                let strings = Strings::new(mc);
                let string = strings.string(operands.get(0)).ok_or(Fault::WrongType)?;
                let radix = if operands.count() == 2 {
                    operands.get(1).as_fixnum().ok_or(Fault::WrongType)?
                } else {
                    10
                };
                let radix = [2, 8, 10, 16].into_iter().find(|&allowed| allowed == radix).ok_or(Fault::OutOfRange)? as u32;
                // Parsing a multi-precision integer has approximately quadratic computational
                // complexity relative to its digit count (up to 4 bits per digit).
                let len = string::len(&strings, string);
                let words = (len as u64).saturating_mul(4) / 64;
                fuel.spend_work(mc, words.saturating_mul(words))?;
                mc.ensure(len.saturating_mul(4))?;
                let text = string::to_string(&strings, string);
                match Complexes(&nums).parse_in(&text, radix)? {
                    Some(parsed) => parsed,
                    None => return Ok(Value::FALSE),
                }
            }
            Intrinsic::Exp => Complexes(&nums).exp(operands.get(0).as_number(&nums)?)?,
            Intrinsic::Log if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            Intrinsic::Log if operands.count() == 2 => Complexes(&nums).log_base(operands.get(0).as_number(&nums)?, operands.get(1).as_number(&nums)?)?,
            Intrinsic::Log => Complexes(&nums).log(operands.get(0).as_number(&nums)?)?,
            Intrinsic::Sin => Complexes(&nums).sin(operands.get(0).as_number(&nums)?)?,
            Intrinsic::Cos => Complexes(&nums).cos(operands.get(0).as_number(&nums)?)?,
            Intrinsic::Tan => Complexes(&nums).tan(operands.get(0).as_number(&nums)?)?,
            Intrinsic::Asin => Complexes(&nums).asin(operands.get(0).as_number(&nums)?)?,
            Intrinsic::Acos => Complexes(&nums).acos(operands.get(0).as_number(&nums)?)?,
            Intrinsic::Atan if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            Intrinsic::Atan if operands.count() == 2 => nums.of_real(Reals(&nums).atan2(operands.get(0).as_real(&nums)?, operands.get(1).as_real(&nums)?)?),
            Intrinsic::Atan => Complexes(&nums).atan(operands.get(0).as_number(&nums)?)?,
            Intrinsic::Sqrt => {
                let operand = operands.get(0).as_number(&nums)?;
                NumericArea::charge_squared(&nums, fuel, operand)?;
                Complexes(&nums).sqrt(operand)?
            }
            Intrinsic::MakeRectangular => Complexes(&nums).rectangular(operands.get(0).as_real(&nums)?, operands.get(1).as_real(&nums)?)?,
            Intrinsic::MakePolar => Complexes(&nums).polar(operands.get(0).as_real(&nums)?, operands.get(1).as_real(&nums)?)?,
            Intrinsic::RealPart => nums.of_real(Complexes(&nums).real_part(operands.get(0).as_number(&nums)?)),
            Intrinsic::ImagPart => nums.of_real(Complexes(&nums).imag_part(operands.get(0).as_number(&nums)?)?),
            Intrinsic::Magnitude => nums.of_real(Complexes(&nums).magnitude(operands.get(0).as_number(&nums)?)?),
            Intrinsic::Angle => nums.of_real(Complexes(&nums).angle(operands.get(0).as_number(&nums)?)?),
            _ => return Err(Fault::Malformed),
        };
        Ok(fuel.made(mc, made_of.value()))
    }

    /// Evaluates a bitwise intrinsic on `operands`.
    #[inline(always)]
    fn run_bits<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::BitwiseAnd => NumericArea::bitwise(mc, fuel, op, -1, operands.from(0))?,
            Intrinsic::BitwiseIor | Intrinsic::BitwiseXor => NumericArea::bitwise(mc, fuel, op, 0, operands.from(0))?,
            Intrinsic::BitwiseNot | Intrinsic::ArithmeticShift | Intrinsic::BitField | Intrinsic::BitFieldReplace => {
                let nums = Nums::new(mc);
                let integer = nums.integer(operands.get(0)).ok_or(Fault::WrongType)?;
                let (len, negative) = (Ints(&nums).integer_length(integer), Ints(&nums).sign(integer) == Ordering::Less);
                let made_of = match op {
                    Intrinsic::BitwiseNot => Ints(&nums).bitwise_not(integer)?,
                    Intrinsic::ArithmeticShift => {
                        let count = operands.get(1).as_fixnum().ok_or(Fault::WrongType)?;
                        // Shifting zero produces zero without allocating additional bits, whereas
                        // left-shifting negative one increases its two's complement bit width.
                        if integer.value() != Value::small_fixnum(0) {
                            NumericArea::charge_bits(mc, fuel, len.saturating_add(count.max(0) as u64))?;
                        }
                        Ints(&nums).arithmetic_shift(integer, count)?
                    }
                    Intrinsic::BitField => {
                        let (start, end) = NumericArea::bit_range(operands.get(1), operands.get(2))?;
                        let bits = if negative {
                            end - start
                        } else {
                            len.saturating_sub(start).min(end - start)
                        };
                        NumericArea::charge_bits(mc, fuel, bits)?;
                        Ints(&nums).bit_field(integer, start, end)?
                    }
                    _ => {
                        let (source, (start, end)) = (nums.integer(operands.get(1)).ok_or(Fault::WrongType)?, NumericArea::bit_range(operands.get(2), operands.get(3))?);
                        let field = if Ints(&nums).sign(source) == Ordering::Less {
                            end - start
                        } else {
                            Ints(&nums).integer_length(source).min(end - start)
                        };
                        let bits = if negative {
                            end
                        } else if field == 0 {
                            len
                        } else {
                            len.max(start + field)
                        };
                        NumericArea::charge_bits(mc, fuel, bits)?;
                        Ints(&nums).bit_field_replace(integer, source, start, end)?
                    }
                };
                fuel.made(mc, made_of.value())
            }
            Intrinsic::IntegerLength | Intrinsic::BitCount => {
                let nums = Nums::new(mc);
                let integer = nums.integer(operands.get(0)).ok_or(Fault::WrongType)?;
                let bits = if op == Intrinsic::IntegerLength {
                    Ints(&nums).integer_length(integer)
                } else {
                    fuel.spend_work(mc, Ints(&nums).integer_length(integer) / 64)?;
                    Ints(&nums).bit_count(integer)?
                };
                Value::small_fixnum(i64::try_from(bits).map_err(|_| Fault::OutOfRange)?)
            }
            Intrinsic::IsBitSet => {
                let nums = Nums::new(mc);
                let integer = nums.integer(operands.get(1)).ok_or(Fault::WrongType)?;
                // Testing bit flags on a negative multi-precision integer may require scanning
                // past its least significant set bit, traversing multiple words.
                if Ints(&nums).sign(integer) == Ordering::Less {
                    fuel.spend_work(mc, Ints(&nums).integer_length(integer) / 64)?;
                }
                Value::boolean(Ints(&nums).bit_set(integer, operands.get(0).as_index()? as u64))
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(op: Intrinsic, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match op {
            Intrinsic::Add => {
                // Exact 0 plus -0.0 is 0.0, so a sum of several operands starts from the first one.
                let (first, rest) = if operands.count() > 1 {
                    (operands.get(0), 1)
                } else {
                    (Value::small_fixnum(0), 0)
                };
                NumericArea::arith(mc, fuel, Arith::Add, first, operands.from(rest))?
            }
            Intrinsic::Mul => NumericArea::arith(mc, fuel, Arith::Mul, Value::small_fixnum(1), operands.from(0))?,
            Intrinsic::Sub if operands.count() == 0 => return Err(Fault::Arity),
            Intrinsic::Sub => {
                let (first, rest) = if operands.count() == 1 {
                    (Value::small_fixnum(0), 0)
                } else {
                    (operands.get(0), 1)
                };
                NumericArea::arith(mc, fuel, Arith::Sub, first, operands.from(rest))?
            }
            Intrinsic::NumEq | Intrinsic::Lt | Intrinsic::Gt | Intrinsic::Le | Intrinsic::Ge if operands.count() == 0 => return Err(Fault::Arity),
            Intrinsic::NumEq | Intrinsic::Lt | Intrinsic::Gt | Intrinsic::Le | Intrinsic::Ge => Value::boolean(NumericArea::compare(mc, op, operands.from(0))?),
            Intrinsic::Div if operands.count() == 0 => return Err(Fault::Arity),
            Intrinsic::Div => {
                let (first, rest) = if operands.count() == 1 {
                    (Value::small_fixnum(1), 0)
                } else {
                    (operands.get(0), 1)
                };
                NumericArea::arith(mc, fuel, Arith::Div, first, operands.from(rest))?
            }
            Intrinsic::NumberToString if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            Intrinsic::NumberToString => {
                let nums = Nums::new(mc);
                let number = nums.number(operands.get(0)).ok_or(Fault::WrongType)?;
                let radix = if operands.count() == 2 {
                    operands.get(1).as_fixnum().ok_or(Fault::WrongType)?
                } else {
                    10
                };
                let radix = [2, 8, 10, 16].into_iter().find(|&allowed| allowed == radix).ok_or(Fault::OutOfRange)? as u32;
                if let Some(integer) = operands.get(0).as_fixnum() {
                    return Ok(fuel.made(mc, NumericArea::fixnum_to_string(mc, integer, radix)?));
                }
                // Formatting a multi-precision integer as text has approximately quadratic
                // computational complexity relative to its digit count.
                let words = NumericArea::exact_bits(&nums, number) / 64;
                fuel.spend_work(mc, words.saturating_mul(words))?;
                let text = Complexes(&nums).to_string(number, radix)?;
                fuel.made(mc, string::from_str(&Strings::new(mc), &text)?.value())
            }
            Intrinsic::Quotient | Intrinsic::Remainder | Intrinsic::Modulo | Intrinsic::FloorQuotient => NumericArea::divide(mc, fuel, op, operands.get(0), operands.get(1))?,
            Intrinsic::Expt => {
                let nums = Nums::new(mc);
                let (base, exponent) = (nums.number(operands.get(0)).ok_or(Fault::WrongType)?, nums.number(operands.get(1)).ok_or(Fault::WrongType)?);
                NumericArea::charge_power(mc, &nums, fuel, base, exponent)?;
                fuel.made(mc, Complexes(&nums).expt(base, exponent)?.value())
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
