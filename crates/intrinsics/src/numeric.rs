//! Numeric intrinsics: arithmetic, comparison, bitwise operations and conversions.

use std::cmp::Ordering;

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::num::rational::Round;
use ragwort_types::num::{ComplexHost, ComplexView, Complexes, Integer, Ints, NumError, Number, Nums, RationalHost, RationalView, Real, RealHost, RealView, Reals};
use ragwort_types::string::{self, Strings};
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::{Fault, equal};

use super::{CoreIntrinsic, Operands, Argument};

/// The intrinsics of this area.
pub(super) trait NumericOps {
    fn numeric<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault>;
}

impl NumericOps for CoreIntrinsic {
    /// Evaluates the numeric type predicates on `operands`.
    #[inline(never)]
    fn numeric<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let nums = Nums::new(mc);
        Ok(Value::boolean(match self {
            CoreIntrinsic::IsNumber => nums.number(operands.get(0)).is_some(),
            CoreIntrinsic::IsReal => nums.real(operands.get(0)).is_some(),
            CoreIntrinsic::IsRational => nums.real(operands.get(0)).is_some_and(|operand| !matches!(nums.real_view(operand), RealView::Flonum(float) if !float.is_finite())),
            CoreIntrinsic::IsInteger => nums.real(operands.get(0)).is_some_and(|operand| Reals(&nums).is_integer(operand)),
            CoreIntrinsic::IsExactInteger => nums.integer(operands.get(0)).is_some(),
            _ => unreachable!("{self:?} isn't numeric"),
        }))
    }
}

impl NumericGroup {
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
                Arith::Div => NumericGroup::fixnum_div(acc, operand),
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

impl NumericGroup {
    /// Applies bitwise operation `op` across `first` and all elements of `rest` (requiring exact
    /// integers), executing unboxed fixnum operations while values remain fixnums and falling back to
    /// arbitrary-precision integers as necessary.
    // `op` is not `self`: as the first argument, it costs the intrinsic wrappers two register moves per call.
    pub(super) fn bitwise<'gc>(mc: &Mutation<'gc>, fuel: &mut Fuel, op: NumericGroup, first: i64, rest: impl Iterator<Item = Value<'gc>>) -> Result<Value<'gc>, Fault> {
        let nums = Nums::new(mc);
        let mut acc = Value::small_fixnum(first);
        for operand in rest {
            acc = match (acc.as_fixnum(), operand.as_fixnum()) {
                // Bitwise operations on two fixnum values are guaranteed to produce a result that
                // fits within a fixnum.
                (Some(left), Some(right)) => Value::small_fixnum(match op {
                    NumericGroup::BitwiseAnd => left & right,
                    NumericGroup::BitwiseIor => left | right,
                    _ => left ^ right,
                }),
                _ => {
                    let (left, right) = (nums.integer(acc).ok_or(Fault::WrongType)?, nums.integer(operand).ok_or(Fault::WrongType)?);
                    let result = match op {
                        NumericGroup::BitwiseAnd => Ints(&nums).bitwise_and(left, right),
                        NumericGroup::BitwiseIor => Ints(&nums).bitwise_or(left, right),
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
    pub(super) fn divide<'gc>(mc: &Mutation<'gc>, fuel: &mut Fuel, op: NumericGroup, dividend: Value<'gc>, divisor: Value<'gc>) -> Result<Value<'gc>, Fault> {
        if let (Some(left), Some(right)) = (dividend.as_fixnum(), divisor.as_fixnum())
            && right != 0
        {
            // Because fixnums use strictly fewer bits than an i64, operations cannot trigger 64-bit
            // signed integer overflow (such as `i64::MIN / -1`).
            let fast = match op {
                NumericGroup::Quotient => left / right,
                NumericGroup::Remainder => left % right,
                NumericGroup::FloorQuotient => {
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
            NumericGroup::Quotient => Reals(&nums).quotient(left, right),
            NumericGroup::Remainder => Reals(&nums).remainder(left, right),
            NumericGroup::FloorQuotient => Reals(&nums).floor_quotient(left, right),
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
                RationalView::Integer(integer) => NumericGroup::integer_bits(nums, integer),
                RationalView::Ratio { num, den } => NumericGroup::integer_bits(nums, num) + NumericGroup::integer_bits(nums, den),
            },
        }
    }

    /// Returns the total significant bit count of exact parts in number `number` beyond the initial
    /// bit, such that 0, 1, and -1 yield zero bits.
    pub(super) fn exact_bits<'gc>(nums: &Nums<'_, 'gc>, number: Number<'gc>) -> u64 {
        match nums.complex_view(number) {
            ComplexView::Real(part) => NumericGroup::real_bits(nums, part),
            ComplexView::Complex { re, im } => NumericGroup::real_bits(nums, re) + NumericGroup::real_bits(nums, im),
        }
    }

    /// Deducts VM fuel proportional to the square of the bit-length of the exact components of `number`,
    /// modeling the quadratic complexity of multi-precision division and multiplication.
    fn charge_squared<'gc>(nums: &Nums<'_, 'gc>, fuel: &mut Fuel, number: Number<'gc>) -> Result<(), Fault> {
        let words = NumericGroup::exact_bits(nums, number) / 64;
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
        let words = NumericGroup::exact_bits(nums, base).saturating_mul(power.unsigned_abs()) / 64;
        mc.ensure(usize::try_from(words.saturating_mul(8)).unwrap_or(usize::MAX))?;
        fuel.spend_work(mc, words.saturating_mul(words))
    }

    #[inline(always)]
    fn holds(op: CoreIntrinsic, order: Ordering) -> bool {
        match op {
            CoreIntrinsic::Lt => order.is_lt(),
            CoreIntrinsic::Gt => order.is_gt(),
            CoreIntrinsic::Le => order.is_le(),
            CoreIntrinsic::Ge => order.is_ge(),
            _ => order.is_eq(),
        }
    }

    #[inline(always)]
    fn check_operand<'gc>(nums: &Nums<'_, 'gc>, op: CoreIntrinsic, value: Value<'gc>) -> Result<(), Fault> {
        if op == CoreIntrinsic::NumEq {
            value.as_number(nums).map(drop)
        } else {
            value.as_real(nums).map(drop)
        }
    }

    /// Tests whether relational operator `op` holds across pairwise consecutive numeric arguments
    /// in `xs` (`=` accepts general complex numbers, whereas inequality operators require real
    /// numbers). All arguments are validated for correct numeric types even if an earlier
    /// comparison fails.
    pub(super) fn compare<'gc>(mc: &Mutation<'gc>, op: CoreIntrinsic, mut xs: impl Iterator<Item = Value<'gc>>) -> Result<bool, Fault> {
        let nums = Nums::new(mc);
        let mut before = xs.next().ok_or(Fault::Arity)?;
        let mut so_far = true;
        if before.as_fixnum().is_none() {
            NumericGroup::check_operand(&nums, op, before)?;
        }
        for next in xs {
            let fixnums = before.as_fixnum().zip(next.as_fixnum());
            if fixnums.is_none() {
                NumericGroup::check_operand(&nums, op, next)?;
            }
            if so_far {
                so_far = match fixnums {
                    Some((left, right)) => NumericGroup::holds(op, left.cmp(&right)),
                    None => {
                        let (left, right) = (before.as_number(&nums)?, next.as_number(&nums)?);
                        nums.charge_compare(left, right)?;
                        if op == CoreIntrinsic::NumEq {
                            Complexes(&nums).equal(left, right)?
                        } else {
                            Reals(&nums).compare(before.as_real(&nums)?, next.as_real(&nums)?)?.is_some_and(|order| NumericGroup::holds(op, order))
                        }
                    }
                };
            }
            before = next;
        }
        Ok(so_far)
    }
}

ragwort_vm_core::group! {
    /// The operations of the group `numeric`.
    pub enum NumericGroup in "numeric" number 1 calls NumericGroup::dispatch {
        /// `/`: unary `(/ z)` computes the reciprocal `1 / z`; variadic `(/ z1 z2 ...)` divides `z1` by each
        /// subsequent number. Exact integer divisions that divide evenly remain fixnums; dividing by an
        /// exact zero raises [`NumError::DivideByZero`](ragwort_types::num::NumError::DivideByZero).
        Div = value("/", ragwort_vm_core::frame::Shape::at_least(1), FOLD | TRUTHY),
        /// `(expt z w)`: computes `z` raised to the power `w`, returning an exact result when `z` and `w`
        /// are both exact and `w` is an integer. Pre-charges VM fuel based on the estimated bit size of
        /// exact results prior to computation.
        Expt = value("expt", 2, FOLD | TRUTHY),
        /// `(quotient n m)`: computes the truncated quotient `n / m` for exact or inexact integers.
        Quotient = value("quotient", 2, FOLD | TRUTHY),
        /// `(remainder n m)`: computes the remainder of truncated division `n / m`, matching the sign
        /// of dividend `n`.
        Remainder = value("remainder", 2, FOLD | TRUTHY),
        /// `(modulo n m)`: computes `n` modulo `m` (floor division remainder), matching the sign of
        /// divisor `m`.
        Modulo = value("modulo", 2, FOLD | TRUTHY),
        /// `(floor-quotient n m)`: computes the quotient `n / m` rounded toward negative infinity (floor
        /// division) for exact or inexact integers.
        FloorQuotient = value("floor-quotient", 2, FOLD | TRUTHY),
        /// `(bitwise-and n ...)`: computes the bitwise AND of exact integers in two's complement
        /// representation; returns `-1` if called with no arguments.
        BitwiseAnd = value("bitwise-and", -1, FOLD | TRUTHY | COMMUTE),
        /// `(bitwise-ior n ...)`: computes the bitwise inclusive OR of exact integers in two's complement
        /// representation; returns `0` if called with no arguments.
        BitwiseIor = value("bitwise-ior", -1, FOLD | TRUTHY | COMMUTE),
        /// `(bitwise-xor n ...)`: computes the bitwise exclusive OR of exact integers in two's complement
        /// representation; returns `0` if called with no arguments.
        BitwiseXor = value("bitwise-xor", -1, FOLD | TRUTHY | COMMUTE),
        /// `(bitwise-not n)`: computes the bitwise NOT (one's complement, `-n - 1`) of an exact integer.
        BitwiseNot = value("bitwise-not", 1, FOLD | TRUTHY),
        /// `(arithmetic-shift n count)`: performs an arithmetic shift of `n` by `count` bit positions
        /// (`n * 2^count`), shifting left for positive counts and right with sign extension (rounding down)
        /// for negative counts.
        ArithmeticShift = value("arithmetic-shift", 2, FOLD | TRUTHY),
        /// `(integer-length n)`: returns the number of bits required to represent exact integer `n` in
        /// two's complement form, excluding the sign bit.
        IntegerLength = value("integer-length", 1, FOLD | TRUTHY),
        /// `(bit-count n)`: returns the population count (number of set bits) of non-negative integer `n`,
        /// or the number of cleared bits if `n` is negative.
        BitCount = value("bit-count", 1, FOLD | TRUTHY),
        /// `(bit-set? index n)`: returns `#t` if the bit at zero-based position `index` in exact integer `n`
        /// is set (1), and `#f` otherwise.
        IsBitSet = value("bit-set?", 2, FOLD),
        /// `(bit-field n start end)`: extracts the bits in the half-open index range `[start, end)` from
        /// integer `n` as an unsigned non-negative integer.
        BitField = value("bit-field", 3, FOLD | TRUTHY),
        /// `(bit-field-replace dest source start end)`: returns `dest` with the bits in index range
        /// `[start, end)` replaced by the lowest `end - start` bits of `source`.
        BitFieldReplace = value("bit-field-replace", 4, FOLD | TRUTHY),
        /// `(exact? z)`: returns `#t` if number `z` is exact, and `#f` otherwise.
        IsExact = value("exact?", 1, FOLD),
        /// `(inexact? z)`: returns `#t` if number `z` is inexact, and `#f` otherwise.
        IsInexact = value("inexact?", 1, FOLD),
        /// `(nan? z)`: returns `#t` if either the real or imaginary component of `z` is NaN, and `#f`
        /// otherwise.
        IsNan = value("nan?", 1, FOLD),
        /// `(infinite? z)`: returns `#t` if either the real or imaginary component of `z` is infinite,
        /// and `#f` otherwise.
        IsInfinite = value("infinite?", 1, FOLD),
        /// `(finite? z)`: returns `#t` if all components of `z` are finite (neither infinite nor NaN),
        /// and `#f` otherwise.
        IsFinite = value("finite?", 1, FOLD),
        /// `(zero? z)`: returns `#t` if `z` is numerically zero (exact `0`, `0.0`, or `-0.0`), and `#f`
        /// otherwise.
        IsZero = value("zero?", 1, FOLD),
        /// `(positive? x)`: returns `#t` if real number `x` is strictly positive (`x > 0`); returns `#f`
        /// for zero, negative numbers, or NaN.
        IsPositive = value("positive?", 1, FOLD),
        /// `(negative? x)`: returns `#t` if real number `x` is strictly negative (`x < 0`); returns `#f`
        /// for zero (including `-0.0`), positive numbers, or NaN.
        IsNegative = value("negative?", 1, FOLD),
        /// `(odd? n)`: returns `#t` if integer `n` (exact or inexact) is odd, and `#f` otherwise.
        IsOdd = value("odd?", 1, FOLD),
        /// `(even? n)`: returns `#t` if integer `n` (exact or inexact) is even, and `#f` otherwise.
        IsEven = value("even?", 1, FOLD),
        /// `(max x1 x2 ...)`: returns the maximum of the real arguments, coercing the result to inexact
        /// if any argument is inexact.
        Max = value("max", ragwort_vm_core::frame::Shape::at_least(1), FOLD | TRUTHY),
        /// `(min x1 x2 ...)`: returns the minimum of the real arguments, coercing the result to inexact
        /// if any argument is inexact.
        Min = value("min", ragwort_vm_core::frame::Shape::at_least(1), FOLD | TRUTHY),
        /// `(abs x)`: returns the absolute value of real number `x`.
        Abs = value("abs", 1, FOLD | TRUTHY),
        /// `(gcd n ...)`: returns the non-negative greatest common divisor of integer arguments (or `0`
        /// if called with no arguments); result is inexact if any argument is inexact.
        Gcd = value("gcd", -1, FOLD | TRUTHY),
        /// `(lcm n ...)`: returns the non-negative least common multiple of integer arguments (or `1`
        /// if called with no arguments); result is inexact if any argument is inexact.
        Lcm = value("lcm", -1, FOLD | TRUTHY),
        /// `(numerator x)`: returns the numerator of rational number `x` reduced to lowest terms,
        /// preserving the exactness of `x`.
        Numerator = value("numerator", 1, FOLD | TRUTHY),
        /// `(denominator x)`: returns the positive denominator of rational number `x` reduced to lowest
        /// terms, preserving the exactness of `x`.
        Denominator = value("denominator", 1, FOLD | TRUTHY),
        /// `(floor x)`: rounds real number `x` to the nearest integer toward negative infinity,
        /// preserving inexact representation for flonums.
        Floor = value("floor", 1, FOLD | TRUTHY),
        /// `(ceiling x)`: rounds real number `x` to the nearest integer toward positive infinity,
        /// preserving inexact representation for flonums.
        Ceiling = value("ceiling", 1, FOLD | TRUTHY),
        /// `(truncate x)`: rounds real number `x` to the nearest integer toward zero, preserving inexact
        /// representation for flonums.
        Truncate = value("truncate", 1, FOLD | TRUTHY),
        /// `(round x)`: rounds real number `x` to the nearest integer, breaking ties toward the nearest
        /// even integer (round-to-even) and preserving inexact representation for flonums.
        Round = value("round", 1, FOLD | TRUTHY),
        /// `(integer-sqrt n)`: returns the integer square root `⌊√n⌋` of non-negative exact integer `n`.
        IntegerSqrt = value("integer-sqrt", 1, FOLD | TRUTHY),
        /// `(exact z)`: converts number `z` to an exact representation, raising a fault if `z` is
        /// infinite or NaN.
        Exact = value("exact", 1, FOLD | TRUTHY),
        /// `(inexact z)`: converts number `z` to an inexact representation.
        Inexact = value("inexact", 1, FOLD | TRUTHY),
        /// `(string->number s [radix])`: parses string `s` as a number using the specified `radix`
        /// (2, 8, 10, or 16; default 10 unless overridden by an explicit radix prefix), returning `#f`
        /// if parsing fails.
        StringToNumber = value("string->number", ragwort_vm_core::frame::Shape::between(1, 2), FOLD),
        /// `(exp z)`: computes the exponential `e^z`, returning exact `1` when `z` is exact `0`.
        Exp = value("exp", 1, FOLD | TRUTHY),
        /// `(log z [base])`: computes the natural logarithm of `z`, or the logarithm of `z` with respect
        /// to the given `base`.
        Log = value("log", ragwort_vm_core::frame::Shape::between(1, 2), FOLD | TRUTHY),
        /// `(sin z)`: computes the sine of `z`.
        Sin = value("sin", 1, FOLD | TRUTHY),
        /// `(cos z)`: computes the cosine of `z`.
        Cos = value("cos", 1, FOLD | TRUTHY),
        /// `(tan z)`: computes the tangent of `z`.
        Tan = value("tan", 1, FOLD | TRUTHY),
        /// `(asin z)`: computes the arc sine of `z`.
        Asin = value("asin", 1, FOLD | TRUTHY),
        /// `(acos z)`: computes the arc cosine of `z`.
        Acos = value("acos", 1, FOLD | TRUTHY),
        /// `(atan z)` or `(atan y x)`: computes the arc tangent of `z`, or the angle (argument) of the
        /// Cartesian coordinate `(x, y)`.
        Atan = value("atan", ragwort_vm_core::frame::Shape::between(1, 2), FOLD | TRUTHY),
        /// `(sqrt z)`: computes the principal square root of `z`, returning an exact result when `z` is an
        /// exact number whose square root is rational.
        Sqrt = value("sqrt", 1, FOLD | TRUTHY),
        /// `(make-rectangular x y)`: constructs the complex number `x + yi` from real components `x`
        /// and `y`.
        MakeRectangular = value("make-rectangular", 2, FOLD | TRUTHY),
        /// `(make-polar m a)`: constructs a complex number from polar magnitude `m` and angle `a`.
        MakePolar = value("make-polar", 2, FOLD | TRUTHY),
        /// `(real-part z)`: returns the real component of complex number `z`.
        RealPart = value("real-part", 1, FOLD | TRUTHY),
        /// `(imag-part z)`: returns the imaginary component of complex number `z`, returning exact `0`
        /// if `z` is real.
        ImagPart = value("imag-part", 1, FOLD | TRUTHY),
        /// `(magnitude z)`: returns the magnitude (absolute value) of complex number `z`.
        Magnitude = value("magnitude", 1, FOLD | TRUTHY),
        /// `(angle z)`: returns the angle (argument in radians) of complex number `z`.
        Angle = value("angle", 1, FOLD | TRUTHY),
        /// `(number->string z [radix])`: formats number `z` as a string in radix 2, 8, 10, or 16
        /// (default 10); non-decimal radixes format inexact numbers by converting them to exact
        /// rationals first.
        NumberToString = value("number->string", ragwort_vm_core::frame::Shape::between(1, 2), TRUTHY),
    }
}

impl NumericGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match self {
            NumericGroup::Abs | NumericGroup::Acos | NumericGroup::Angle | NumericGroup::Asin | NumericGroup::Atan | NumericGroup::Ceiling | NumericGroup::Cos | NumericGroup::Denominator | NumericGroup::Exact | NumericGroup::Exp | NumericGroup::Floor | NumericGroup::Gcd | NumericGroup::ImagPart | NumericGroup::Inexact | NumericGroup::IntegerSqrt | NumericGroup::IsEven | NumericGroup::IsExact | NumericGroup::IsFinite | NumericGroup::IsInexact | NumericGroup::IsInfinite | NumericGroup::IsNan | NumericGroup::IsNegative | NumericGroup::IsOdd | NumericGroup::IsPositive | NumericGroup::IsZero | NumericGroup::Lcm | NumericGroup::Log | NumericGroup::Magnitude | NumericGroup::MakePolar | NumericGroup::MakeRectangular | NumericGroup::Max | NumericGroup::Min | NumericGroup::Numerator | NumericGroup::RealPart | NumericGroup::Round | NumericGroup::Sin | NumericGroup::Sqrt | NumericGroup::StringToNumber | NumericGroup::Tan | NumericGroup::Truncate => self.run_numeric(cx.mc, operands, &mut *cx.fuel),
            NumericGroup::ArithmeticShift | NumericGroup::BitCount | NumericGroup::BitField | NumericGroup::BitFieldReplace | NumericGroup::BitwiseAnd | NumericGroup::BitwiseIor | NumericGroup::BitwiseNot | NumericGroup::BitwiseXor | NumericGroup::IntegerLength | NumericGroup::IsBitSet => self.run_bits(cx.mc, operands, &mut *cx.fuel),
            NumericGroup::Div | NumericGroup::NumberToString | NumericGroup::Quotient | NumericGroup::Remainder | NumericGroup::Modulo | NumericGroup::FloorQuotient | NumericGroup::Expt => self.run_root(cx.mc, operands, &mut *cx.fuel),
        }
    }

    /// Evaluates advanced numeric intrinsics (beyond basic arithmetic) on `operands`.
    #[inline(always)]
    fn run_numeric<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        let nums = Nums::new(mc);
        let made_of = match self {
            NumericGroup::IsExact | NumericGroup::IsInexact => return Ok(Value::boolean(Complexes(&nums).is_exact(operands.get(0).as_number(&nums)?) == (self == NumericGroup::IsExact))),
            NumericGroup::IsNan | NumericGroup::IsInfinite | NumericGroup::IsFinite => {
                let parts = match nums.complex_view(operands.get(0).as_number(&nums)?) {
                    ComplexView::Real(part) => [part, part],
                    ComplexView::Complex { re, im } => [re, im],
                };
                let floats = parts.map(|part| match nums.real_view(part) {
                    RealView::Flonum(float) => float,
                    RealView::Exact(_) => 0.0,
                });
                return Ok(Value::boolean(match self {
                    NumericGroup::IsNan => floats.iter().any(|float| float.is_nan()),
                    NumericGroup::IsInfinite => floats.iter().any(|float| float.is_infinite()),
                    _ => floats.iter().all(|float| float.is_finite()),
                }));
            }
            NumericGroup::IsZero => {
                return Ok(Value::boolean(match nums.complex_view(operands.get(0).as_number(&nums)?) {
                    ComplexView::Real(operand) => Reals(&nums).sign(operand) == Some(Ordering::Equal),
                    ComplexView::Complex { .. } => false,
                }));
            }
            NumericGroup::IsPositive | NumericGroup::IsNegative => {
                let want = if self == NumericGroup::IsPositive {
                    Ordering::Greater
                } else {
                    Ordering::Less
                };
                return Ok(Value::boolean(Reals(&nums).sign(operands.get(0).as_real(&nums)?) == Some(want)));
            }
            NumericGroup::IsOdd | NumericGroup::IsEven => {
                let even = match operands.get(0).as_fixnum() {
                    Some(integer) => integer % 2 == 0,
                    None => Ints(&nums).is_even(NumericGroup::integral(mc, &nums, operands.get(0))?.0),
                };
                return Ok(Value::boolean(even == (self == NumericGroup::IsEven)));
            }
            NumericGroup::Max | NumericGroup::Min if operands.count() == 0 => return Err(Fault::Arity),
            NumericGroup::Max | NumericGroup::Min => {
                let max = self == NumericGroup::Max;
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
            NumericGroup::Abs => match operands.get(0).as_fixnum().and_then(|integer| Value::fixnum(integer.abs())) {
                Some(value) => return Ok(value),
                None => nums.of_real(Reals(&nums).abs(operands.get(0).as_real(&nums)?)?),
            },
            NumericGroup::Gcd | NumericGroup::Lcm => {
                let gcd = self == NumericGroup::Gcd;
                let identity = if gcd {
                    0
                } else {
                    1
                };
                let (mut acc, mut exact) = (Ints(&nums).from_i64(identity)?, true);
                for i in 0..operands.count() {
                    let (integer, is_exact) = NumericGroup::integral(mc, &nums, operands.get(i))?;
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
            NumericGroup::Numerator => nums.of_real(Reals(&nums).numerator(operands.get(0).as_real(&nums)?)?),
            NumericGroup::Denominator => nums.of_real(Reals(&nums).denominator(operands.get(0).as_real(&nums)?)?),
            NumericGroup::Floor | NumericGroup::Ceiling | NumericGroup::Truncate | NumericGroup::Round => {
                if operands.get(0).is_fixnum() {
                    return Ok(operands.get(0));
                }
                let operand = operands.get(0).as_real(&nums)?;
                NumericGroup::charge_squared(&nums, fuel, nums.of_real(operand))?;
                let mode = match self {
                    NumericGroup::Floor => Round::Floor,
                    NumericGroup::Ceiling => Round::Ceiling,
                    NumericGroup::Truncate => Round::Truncate,
                    _ => Round::Nearest,
                };
                nums.of_real(Reals(&nums).round(operand, mode)?)
            }
            NumericGroup::IntegerSqrt => {
                let integer = nums.integer(operands.get(0)).ok_or(Fault::WrongType)?;
                if Ints(&nums).sign(integer) == Ordering::Less {
                    return Err(Fault::OutOfRange);
                }
                NumericGroup::charge_squared(&nums, fuel, operands.get(0).as_number(&nums)?)?;
                nums.of_real(nums.of_rational(nums.of_int(Ints(&nums).isqrt(integer)?)))
            }
            NumericGroup::Exact => Complexes(&nums).exact(operands.get(0).as_number(&nums)?)?,
            NumericGroup::Inexact => Complexes(&nums).inexact(operands.get(0).as_number(&nums)?)?,
            NumericGroup::StringToNumber if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            NumericGroup::StringToNumber => {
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
                let text: String = string::chars(&strings, string).collect();
                match Complexes(&nums).parse_in(&text, radix)? {
                    Some(parsed) => parsed,
                    None => return Ok(Value::FALSE),
                }
            }
            NumericGroup::Exp => Complexes(&nums).exp(operands.get(0).as_number(&nums)?)?,
            NumericGroup::Log if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            NumericGroup::Log if operands.count() == 2 => Complexes(&nums).log_base(operands.get(0).as_number(&nums)?, operands.get(1).as_number(&nums)?)?,
            NumericGroup::Log => Complexes(&nums).log(operands.get(0).as_number(&nums)?)?,
            NumericGroup::Sin => Complexes(&nums).sin(operands.get(0).as_number(&nums)?)?,
            NumericGroup::Cos => Complexes(&nums).cos(operands.get(0).as_number(&nums)?)?,
            NumericGroup::Tan => Complexes(&nums).tan(operands.get(0).as_number(&nums)?)?,
            NumericGroup::Asin => Complexes(&nums).asin(operands.get(0).as_number(&nums)?)?,
            NumericGroup::Acos => Complexes(&nums).acos(operands.get(0).as_number(&nums)?)?,
            NumericGroup::Atan if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            NumericGroup::Atan if operands.count() == 2 => nums.of_real(Reals(&nums).atan2(operands.get(0).as_real(&nums)?, operands.get(1).as_real(&nums)?)?),
            NumericGroup::Atan => Complexes(&nums).atan(operands.get(0).as_number(&nums)?)?,
            NumericGroup::Sqrt => {
                let operand = operands.get(0).as_number(&nums)?;
                NumericGroup::charge_squared(&nums, fuel, operand)?;
                Complexes(&nums).sqrt(operand)?
            }
            NumericGroup::MakeRectangular => Complexes(&nums).rectangular(operands.get(0).as_real(&nums)?, operands.get(1).as_real(&nums)?)?,
            NumericGroup::MakePolar => Complexes(&nums).polar(operands.get(0).as_real(&nums)?, operands.get(1).as_real(&nums)?)?,
            NumericGroup::RealPart => nums.of_real(Complexes(&nums).real_part(operands.get(0).as_number(&nums)?)),
            NumericGroup::ImagPart => nums.of_real(Complexes(&nums).imag_part(operands.get(0).as_number(&nums)?)?),
            NumericGroup::Magnitude => nums.of_real(Complexes(&nums).magnitude(operands.get(0).as_number(&nums)?)?),
            NumericGroup::Angle => nums.of_real(Complexes(&nums).angle(operands.get(0).as_number(&nums)?)?),
            _ => return Err(Fault::Malformed),
        };
        Ok(fuel.made(mc, made_of.value()))
    }

    /// Evaluates a bitwise intrinsic on `operands`.
    #[inline(always)]
    fn run_bits<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            NumericGroup::BitwiseAnd => NumericGroup::bitwise(mc, fuel, self, -1, operands.from(0))?,
            NumericGroup::BitwiseIor | NumericGroup::BitwiseXor => NumericGroup::bitwise(mc, fuel, self, 0, operands.from(0))?,
            NumericGroup::BitwiseNot | NumericGroup::ArithmeticShift | NumericGroup::BitField | NumericGroup::BitFieldReplace => {
                let nums = Nums::new(mc);
                let integer = nums.integer(operands.get(0)).ok_or(Fault::WrongType)?;
                let (len, negative) = (Ints(&nums).integer_length(integer), Ints(&nums).sign(integer) == Ordering::Less);
                let made_of = match self {
                    NumericGroup::BitwiseNot => Ints(&nums).bitwise_not(integer)?,
                    NumericGroup::ArithmeticShift => {
                        let count = operands.get(1).as_fixnum().ok_or(Fault::WrongType)?;
                        // Shifting zero produces zero without allocating additional bits, whereas
                        // left-shifting negative one increases its two's complement bit width.
                        if integer.value() != Value::small_fixnum(0) {
                            NumericGroup::charge_bits(mc, fuel, len.saturating_add(count.max(0) as u64))?;
                        }
                        Ints(&nums).arithmetic_shift(integer, count)?
                    }
                    NumericGroup::BitField => {
                        let (start, end) = NumericGroup::bit_range(operands.get(1), operands.get(2))?;
                        let bits = if negative {
                            end - start
                        } else {
                            len.saturating_sub(start).min(end - start)
                        };
                        NumericGroup::charge_bits(mc, fuel, bits)?;
                        Ints(&nums).bit_field(integer, start, end)?
                    }
                    _ => {
                        let (source, (start, end)) = (nums.integer(operands.get(1)).ok_or(Fault::WrongType)?, NumericGroup::bit_range(operands.get(2), operands.get(3))?);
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
                        NumericGroup::charge_bits(mc, fuel, bits)?;
                        Ints(&nums).bit_field_replace(integer, source, start, end)?
                    }
                };
                fuel.made(mc, made_of.value())
            }
            NumericGroup::IntegerLength | NumericGroup::BitCount => {
                let nums = Nums::new(mc);
                let integer = nums.integer(operands.get(0)).ok_or(Fault::WrongType)?;
                let bits = if self == NumericGroup::IntegerLength {
                    Ints(&nums).integer_length(integer)
                } else {
                    fuel.spend_work(mc, Ints(&nums).integer_length(integer) / 64)?;
                    Ints(&nums).bit_count(integer)?
                };
                Value::small_fixnum(i64::try_from(bits).map_err(|_| Fault::OutOfRange)?)
            }
            NumericGroup::IsBitSet => {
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
    fn run_root<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            NumericGroup::Div if operands.count() == 0 => return Err(Fault::Arity),
            NumericGroup::Div => {
                let (first, rest) = if operands.count() == 1 {
                    (Value::small_fixnum(1), 0)
                } else {
                    (operands.get(0), 1)
                };
                NumericGroup::arith(mc, fuel, Arith::Div, first, operands.from(rest))?
            }
            NumericGroup::NumberToString if !(1..=2).contains(&operands.count()) => return Err(Fault::Arity),
            NumericGroup::NumberToString => {
                let nums = Nums::new(mc);
                let number = nums.number(operands.get(0)).ok_or(Fault::WrongType)?;
                let radix = if operands.count() == 2 {
                    operands.get(1).as_fixnum().ok_or(Fault::WrongType)?
                } else {
                    10
                };
                let radix = [2, 8, 10, 16].into_iter().find(|&allowed| allowed == radix).ok_or(Fault::OutOfRange)? as u32;
                if let Some(integer) = operands.get(0).as_fixnum() {
                    return Ok(fuel.made(mc, NumericGroup::fixnum_to_string(mc, integer, radix)?));
                }
                // Formatting a multi-precision integer as text has approximately quadratic
                // computational complexity relative to its digit count.
                let words = NumericGroup::exact_bits(&nums, number) / 64;
                fuel.spend_work(mc, words.saturating_mul(words))?;
                let text = Complexes(&nums).to_string(number, radix)?;
                fuel.made(mc, string::from_str(&Strings::new(mc), &text)?.value())
            }
            NumericGroup::Quotient | NumericGroup::Remainder | NumericGroup::Modulo | NumericGroup::FloorQuotient => NumericGroup::divide(mc, fuel, self, operands.get(0), operands.get(1))?,
            NumericGroup::Expt => {
                let nums = Nums::new(mc);
                let (base, exponent) = (nums.number(operands.get(0)).ok_or(Fault::WrongType)?, nums.number(operands.get(1)).ok_or(Fault::WrongType)?);
                NumericGroup::charge_power(mc, &nums, fuel, base, exponent)?;
                fuel.made(mc, Complexes(&nums).expt(base, exponent)?.value())
            }
            _ => return Err(Fault::Malformed),
        })
    }
}
