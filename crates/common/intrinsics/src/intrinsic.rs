//! The intrinsics: the standard operations, numbered by their position. See [`Intrinsic`].

use ragwort_common_core::kind::{Kind, Kinds};

use crate::facts;
use crate::{BaseArea, BuilderArea, ControlArea, FixnumArea, ListsArea, NumericArea, StructsArea, SyntaxArea, TablesArea, TextArea};
use crate::{VectorsArea, WeakArea};

/// An intrinsic: an operation that runs within one step, without calling procedures. An instruction holds its number. See
/// [`Intrinsic::to_u16`].
///
/// Each operation has one `#[op(..)]` line: its Scheme name, its arity, its [`Traits`](ragwort_common_core::Traits), and its
/// facts for the compiler. `#[area(..)]` names the function that runs the operations from there on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, ragwort_common_derive::Intrinsics, ragwort_common_derive::Wire)]
#[repr(u16)]
pub enum Intrinsic {
    #[area(ListsArea::dispatch)]
    #[op("caar", 1, FOLD | REORDER, rule = ListsArea::cxr)] Caar,
    #[op("cadr", 1, FOLD | REORDER, rule = ListsArea::cxr)] Cadr,
    #[op("cdar", 1, FOLD | REORDER, rule = ListsArea::cxr)] Cdar,
    #[op("cddr", 1, FOLD | REORDER, rule = ListsArea::cxr)] Cddr,
    #[op("caaar", 1, FOLD, rule = ListsArea::cxr)] Caaar,
    #[op("caadr", 1, FOLD, rule = ListsArea::cxr)] Caadr,
    #[op("cadar", 1, FOLD, rule = ListsArea::cxr)] Cadar,
    #[op("caddr", 1, FOLD, rule = ListsArea::cxr)] Caddr,
    #[op("cdaar", 1, FOLD, rule = ListsArea::cxr)] Cdaar,
    #[op("cdadr", 1, FOLD, rule = ListsArea::cxr)] Cdadr,
    #[op("cddar", 1, FOLD, rule = ListsArea::cxr)] Cddar,
    #[op("cdddr", 1, FOLD, rule = ListsArea::cxr)] Cdddr,
    #[op("caaaar", 1, FOLD, rule = ListsArea::cxr)] Caaaar,
    #[op("caaadr", 1, FOLD, rule = ListsArea::cxr)] Caaadr,
    #[op("caadar", 1, FOLD, rule = ListsArea::cxr)] Caadar,
    #[op("caaddr", 1, FOLD, rule = ListsArea::cxr)] Caaddr,
    #[op("cadaar", 1, FOLD, rule = ListsArea::cxr)] Cadaar,
    #[op("cadadr", 1, FOLD, rule = ListsArea::cxr)] Cadadr,
    #[op("caddar", 1, FOLD, rule = ListsArea::cxr)] Caddar,
    #[op("cadddr", 1, FOLD, rule = ListsArea::cxr)] Cadddr,
    #[op("cdaaar", 1, FOLD, rule = ListsArea::cxr)] Cdaaar,
    #[op("cdaadr", 1, FOLD, rule = ListsArea::cxr)] Cdaadr,
    #[op("cdadar", 1, FOLD, rule = ListsArea::cxr)] Cdadar,
    #[op("cdaddr", 1, FOLD, rule = ListsArea::cxr)] Cdaddr,
    #[op("cddaar", 1, FOLD, rule = ListsArea::cxr)] Cddaar,
    #[op("cddadr", 1, FOLD, rule = ListsArea::cxr)] Cddadr,
    #[op("cdddar", 1, FOLD, rule = ListsArea::cxr)] Cdddar,
    #[op("cddddr", 1, FOLD, rule = ListsArea::cxr)] Cddddr,
    /// `(length xs)`: returns the number of elements in proper list `xs`, evaluated in $O(1)$
    /// constant time.
    #[op("length", 1, FOLD | TRUTHY)] Length,
    /// `(list-tail xs k)`: returns the sublist resulting from omitting the first `k` elements of list `xs`.
    #[op("list-tail", 2, FOLD)] ListTail,
    /// `(list-ref xs k)`: returns the `k`th element (zero-indexed) of list `xs`.
    #[op("list-ref", 2, FOLD)] ListRef,
    /// `(reverse xs)`: returns a newly allocated list containing the elements of proper list `xs` in
    /// reverse order.
    #[op("reverse", 1, TRUTHY)] Reverse,
    /// `(append list ... [obj])`: concatenates proper lists onto a final terminal value `obj` without
    /// copying the final argument.
    #[op("append", -1)] Append,
    /// `(assq x xs)`: returns the first pair in association list `xs` whose `car` is `eq?` to `x`,
    /// or `#f` if not found.
    #[op("assq", 2, FOLD)] Assq,
    /// `(assv x xs)`: returns the first pair in association list `xs` whose `car` is `eqv?` to `x`,
    /// or `#f` if not found.
    #[op("assv", 2, FOLD)] Assv,
    /// `(assoc x xs)`: returns the first pair in association list `xs` whose `car` is `equal?` to `x`,
    /// or `#f` if not found.
    #[op("assoc", 2, FOLD | CHANGES)] Assoc,
    /// `(cons a d)`: allocates and returns a new immutable pair with head `a` (`car`) and tail `d`
    /// (`cdr`).
    #[op("cons", 2, DISCARD | TRUTHY, makes = Pair)] Cons,
    /// `(car lst)`: returns the head (first element) of pair `lst`.
    #[op("car", 1, FOLD | REORDER | DIRECT, rule = ListsArea::rule_car, needs_first = Kinds::of(Kind::Pair))] Car,
    /// `(cdr lst)`: returns the tail (second element) of pair `lst`.
    #[op("cdr", 1, FOLD | REORDER | DIRECT, rule = ListsArea::rule_cdr, needs_first = Kinds::of(Kind::Pair))] Cdr,
    /// `(null? x)`: returns `#t` if `x` is the empty list `'()`, and `#f` otherwise.
    #[op("null?", 1, FOLD | DISCARD | PREDICATE | DIRECT, returns = facts::BOOLEAN, test = facts::kind(Kind::Null))] IsNull,
    /// `(pair? x)`: returns `#t` if `x` is a pair, and `#f` otherwise.
    #[op("pair?", 1, FOLD | DISCARD | PREDICATE | DIRECT, returns = facts::BOOLEAN, test = facts::kind(Kind::Pair))] IsPair,
    /// `(list? x)`: returns `#t` if `x` is a proper list (either the empty list `'()` or a chain of
    /// pairs terminating in `'()`), evaluated in $O(1)$ constant time.
    #[op("list?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::list())] IsList,
    /// `(memq x xs)`: returns the first sublist of `xs` whose `car` is `eq?` to `x`, or `#f` if not
    /// found.
    #[op("memq", 2, FOLD)] Memq,
    /// `(memv x xs)`: returns the first sublist of `xs` whose `car` is `eqv?` to `x`, or `#f` if not
    /// found.
    #[op("memv", 2, FOLD)] Memv,
    /// `(member x xs)`: returns the first sublist of `xs` whose `car` is `equal?` to `x`, or `#f` if
    /// not found.
    #[op("member", 2, FOLD | CHANGES)] Member,
    #[area(NumericArea::dispatch)]
    /// `/`: unary `(/ z)` computes the reciprocal `1 / z`; variadic `(/ z1 z2 ...)` divides `z1` by each
    /// subsequent number. Exact integer divisions that divide evenly remain fixnums; dividing by an
    /// exact zero raises [`NumError::DivideByZero`](ragwort_common_types::num::NumError::DivideByZero).
    #[op("/", ragwort_common_core::arity::Shape::at_least(1), FOLD | TRUTHY)] Div,
    /// `(expt z w)`: computes `z` raised to the power `w`, returning an exact result when `z` and `w`
    /// are both exact and `w` is an integer. Pre-charges VM fuel based on the estimated bit size of
    /// exact results prior to computation.
    #[op("expt", 2, FOLD | TRUTHY)] Expt,
    /// `(quotient n m)`: computes the truncated quotient `n / m` for exact or inexact integers.
    #[op("quotient", 2, FOLD | TRUTHY)] Quotient,
    /// `(remainder n m)`: computes the remainder of truncated division `n / m`, matching the sign
    /// of dividend `n`.
    #[op("remainder", 2, FOLD | TRUTHY)] Remainder,
    /// `(modulo n m)`: computes `n` modulo `m` (floor division remainder), matching the sign of
    /// divisor `m`.
    #[op("modulo", 2, FOLD | TRUTHY)] Modulo,
    /// `(floor-quotient n m)`: computes the quotient `n / m` rounded toward negative infinity (floor
    /// division) for exact or inexact integers.
    #[op("floor-quotient", 2, FOLD | TRUTHY)] FloorQuotient,
    /// `(bitwise-and n ...)`: computes the bitwise AND of exact integers in two's complement
    /// representation; returns `-1` if called with no arguments.
    #[op("bitwise-and", -1, FOLD | TRUTHY | COMMUTE)] BitwiseAnd,
    /// `(bitwise-ior n ...)`: computes the bitwise inclusive OR of exact integers in two's complement
    /// representation; returns `0` if called with no arguments.
    #[op("bitwise-ior", -1, FOLD | TRUTHY | COMMUTE)] BitwiseIor,
    /// `(bitwise-xor n ...)`: computes the bitwise exclusive OR of exact integers in two's complement
    /// representation; returns `0` if called with no arguments.
    #[op("bitwise-xor", -1, FOLD | TRUTHY | COMMUTE)] BitwiseXor,
    /// `(bitwise-not n)`: computes the bitwise NOT (one's complement, `-n - 1`) of an exact integer.
    #[op("bitwise-not", 1, FOLD | TRUTHY)] BitwiseNot,
    /// `(arithmetic-shift n count)`: performs an arithmetic shift of `n` by `count` bit positions
    /// (`n * 2^count`), shifting left for positive counts and right with sign extension (rounding down)
    /// for negative counts.
    #[op("arithmetic-shift", 2, FOLD | TRUTHY)] ArithmeticShift,
    /// `(integer-length n)`: returns the number of bits required to represent exact integer `n` in
    /// two's complement form, excluding the sign bit.
    #[op("integer-length", 1, FOLD | TRUTHY)] IntegerLength,
    /// `(bit-count n)`: returns the population count (number of set bits) of non-negative integer `n`,
    /// or the number of cleared bits if `n` is negative.
    #[op("bit-count", 1, FOLD | TRUTHY)] BitCount,
    /// `(bit-set? index n)`: returns `#t` if the bit at zero-based position `index` in exact integer `n`
    /// is set (1), and `#f` otherwise.
    #[op("bit-set?", 2, FOLD)] IsBitSet,
    /// `(bit-field n start end)`: extracts the bits in the half-open index range `[start, end)` from
    /// integer `n` as an unsigned non-negative integer.
    #[op("bit-field", 3, FOLD | TRUTHY)] BitField,
    /// `(bit-field-replace dest source start end)`: returns `dest` with the bits in index range
    /// `[start, end)` replaced by the lowest `end - start` bits of `source`.
    #[op("bit-field-replace", 4, FOLD | TRUTHY)] BitFieldReplace,
    /// `(exact? z)`: returns `#t` if number `z` is exact, and `#f` otherwise.
    #[op("exact?", 1, FOLD)] IsExact,
    /// `(inexact? z)`: returns `#t` if number `z` is inexact, and `#f` otherwise.
    #[op("inexact?", 1, FOLD)] IsInexact,
    /// `(nan? z)`: returns `#t` if either the real or imaginary component of `z` is NaN, and `#f`
    /// otherwise.
    #[op("nan?", 1, FOLD)] IsNan,
    /// `(infinite? z)`: returns `#t` if either the real or imaginary component of `z` is infinite,
    /// and `#f` otherwise.
    #[op("infinite?", 1, FOLD)] IsInfinite,
    /// `(finite? z)`: returns `#t` if all components of `z` are finite (neither infinite nor NaN),
    /// and `#f` otherwise.
    #[op("finite?", 1, FOLD)] IsFinite,
    /// `(zero? z)`: returns `#t` if `z` is numerically zero (exact `0`, `0.0`, or `-0.0`), and `#f`
    /// otherwise.
    #[op("zero?", 1, FOLD)] IsZero,
    /// `(positive? x)`: returns `#t` if real number `x` is strictly positive (`x > 0`); returns `#f`
    /// for zero, negative numbers, or NaN.
    #[op("positive?", 1, FOLD)] IsPositive,
    /// `(negative? x)`: returns `#t` if real number `x` is strictly negative (`x < 0`); returns `#f`
    /// for zero (including `-0.0`), positive numbers, or NaN.
    #[op("negative?", 1, FOLD)] IsNegative,
    /// `(odd? n)`: returns `#t` if integer `n` (exact or inexact) is odd, and `#f` otherwise.
    #[op("odd?", 1, FOLD)] IsOdd,
    /// `(even? n)`: returns `#t` if integer `n` (exact or inexact) is even, and `#f` otherwise.
    #[op("even?", 1, FOLD)] IsEven,
    /// `(max x1 x2 ...)`: returns the maximum of the real arguments, coercing the result to inexact
    /// if any argument is inexact.
    #[op("max", ragwort_common_core::arity::Shape::at_least(1), FOLD | TRUTHY)] Max,
    /// `(min x1 x2 ...)`: returns the minimum of the real arguments, coercing the result to inexact
    /// if any argument is inexact.
    #[op("min", ragwort_common_core::arity::Shape::at_least(1), FOLD | TRUTHY)] Min,
    /// `(abs x)`: returns the absolute value of real number `x`.
    #[op("abs", 1, FOLD | TRUTHY)] Abs,
    /// `(gcd n ...)`: returns the non-negative greatest common divisor of integer arguments (or `0`
    /// if called with no arguments); result is inexact if any argument is inexact.
    #[op("gcd", -1, FOLD | TRUTHY)] Gcd,
    /// `(lcm n ...)`: returns the non-negative least common multiple of integer arguments (or `1`
    /// if called with no arguments); result is inexact if any argument is inexact.
    #[op("lcm", -1, FOLD | TRUTHY)] Lcm,
    /// `(numerator x)`: returns the numerator of rational number `x` reduced to lowest terms,
    /// preserving the exactness of `x`.
    #[op("numerator", 1, FOLD | TRUTHY)] Numerator,
    /// `(denominator x)`: returns the positive denominator of rational number `x` reduced to lowest
    /// terms, preserving the exactness of `x`.
    #[op("denominator", 1, FOLD | TRUTHY)] Denominator,
    /// `(floor x)`: rounds real number `x` to the nearest integer toward negative infinity,
    /// preserving inexact representation for flonums.
    #[op("floor", 1, FOLD | TRUTHY)] Floor,
    /// `(ceiling x)`: rounds real number `x` to the nearest integer toward positive infinity,
    /// preserving inexact representation for flonums.
    #[op("ceiling", 1, FOLD | TRUTHY)] Ceiling,
    /// `(truncate x)`: rounds real number `x` to the nearest integer toward zero, preserving inexact
    /// representation for flonums.
    #[op("truncate", 1, FOLD | TRUTHY)] Truncate,
    /// `(round x)`: rounds real number `x` to the nearest integer, breaking ties toward the nearest
    /// even integer (round-to-even) and preserving inexact representation for flonums.
    #[op("round", 1, FOLD | TRUTHY)] Round,
    /// `(integer-sqrt n)`: returns the integer square root `⌊√n⌋` of non-negative exact integer `n`.
    #[op("integer-sqrt", 1, FOLD | TRUTHY)] IntegerSqrt,
    /// `(exact z)`: converts number `z` to an exact representation, raising a fault if `z` is
    /// infinite or NaN.
    #[op("exact", 1, FOLD | TRUTHY)] Exact,
    /// `(inexact z)`: converts number `z` to an inexact representation.
    #[op("inexact", 1, FOLD | TRUTHY)] Inexact,
    /// `(string->number s [radix])`: parses string `s` as a number using the specified `radix`
    /// (2, 8, 10, or 16; default 10 unless overridden by an explicit radix prefix), returning `#f`
    /// if parsing fails.
    #[op("string->number", ragwort_common_core::arity::Shape::between(1, 2), FOLD)] StringToNumber,
    /// `(exp z)`: computes the exponential `e^z`, returning exact `1` when `z` is exact `0`.
    #[op("exp", 1, FOLD | TRUTHY)] Exp,
    /// `(log z [base])`: computes the natural logarithm of `z`, or the logarithm of `z` with respect
    /// to the given `base`.
    #[op("log", ragwort_common_core::arity::Shape::between(1, 2), FOLD | TRUTHY)] Log,
    /// `(sin z)`: computes the sine of `z`.
    #[op("sin", 1, FOLD | TRUTHY)] Sin,
    /// `(cos z)`: computes the cosine of `z`.
    #[op("cos", 1, FOLD | TRUTHY)] Cos,
    /// `(tan z)`: computes the tangent of `z`.
    #[op("tan", 1, FOLD | TRUTHY)] Tan,
    /// `(asin z)`: computes the arc sine of `z`.
    #[op("asin", 1, FOLD | TRUTHY)] Asin,
    /// `(acos z)`: computes the arc cosine of `z`.
    #[op("acos", 1, FOLD | TRUTHY)] Acos,
    /// `(atan z)` or `(atan y x)`: computes the arc tangent of `z`, or the angle (argument) of the
    /// Cartesian coordinate `(x, y)`.
    #[op("atan", ragwort_common_core::arity::Shape::between(1, 2), FOLD | TRUTHY)] Atan,
    /// `(sqrt z)`: computes the principal square root of `z`, returning an exact result when `z` is an
    /// exact number whose square root is rational.
    #[op("sqrt", 1, FOLD | TRUTHY)] Sqrt,
    /// `(make-rectangular x y)`: constructs the complex number `x + yi` from real components `x`
    /// and `y`.
    #[op("make-rectangular", 2, FOLD | TRUTHY)] MakeRectangular,
    /// `(make-polar m a)`: constructs a complex number from polar magnitude `m` and angle `a`.
    #[op("make-polar", 2, FOLD | TRUTHY)] MakePolar,
    /// `(real-part z)`: returns the real component of complex number `z`.
    #[op("real-part", 1, FOLD | TRUTHY)] RealPart,
    /// `(imag-part z)`: returns the imaginary component of complex number `z`, returning exact `0`
    /// if `z` is real.
    #[op("imag-part", 1, FOLD | TRUTHY)] ImagPart,
    /// `(magnitude z)`: returns the magnitude (absolute value) of complex number `z`.
    #[op("magnitude", 1, FOLD | TRUTHY)] Magnitude,
    /// `(angle z)`: returns the angle (argument in radians) of complex number `z`.
    #[op("angle", 1, FOLD | TRUTHY)] Angle,
    /// `(number->string z [radix])`: formats number `z` as a string in radix 2, 8, 10, or 16
    /// (default 10); non-decimal radixes format inexact numbers by converting them to exact
    /// rationals first.
    #[op("number->string", ragwort_common_core::arity::Shape::between(1, 2), TRUTHY)] NumberToString,
    /// `+`: adds numbers, computing fixnum addition in place and delegating other numeric
    /// representations to generic addition.
    #[op("+", -1, FOLD | REORDER | TRUTHY | COMMUTE | DIRECT, returns = Kinds::of(Kind::Number), needs_all = Kinds::of(Kind::Number))] Add,
    /// `-`: unary `(- z)` computes arithmetic negation; variadic `(- z1 z2 ...)` subtracts each
    /// subsequent number from the first.
    #[op("-", -2, FOLD | REORDER | TRUTHY | DIRECT, returns = Kinds::of(Kind::Number), needs_all = Kinds::of(Kind::Number))] Sub,
    /// `*`: multiplies numbers, computing fixnum multiplication in place and delegating other
    /// numeric representations to generic multiplication.
    #[op("*", -1, FOLD | REORDER | TRUTHY | COMMUTE | DIRECT, returns = Kinds::of(Kind::Number), needs_all = Kinds::of(Kind::Number))] Mul,
    /// `(= z1 z2 ...)`: returns `#t` if all numeric arguments are numerically equal, regardless of
    /// exactness, and `#f` otherwise. Any comparison involving NaN evaluates to `#f`.
    #[op("=", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] NumEq,
    /// `(< x1 x2 ...)`: returns `#t` if the real arguments form a strictly monotonically increasing
    /// sequence. All arguments are type-checked even if an early comparison fails; comparing against
    /// NaN yields `#f`.
    #[op("<", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] Lt,
    /// `(> x1 x2 ...)`: returns `#t` if the real arguments form a strictly monotonically decreasing
    /// sequence, and `#f` otherwise.
    #[op(">", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] Gt,
    /// `(<= x1 x2 ...)`: returns `#t` if the real arguments form a monotonically non-decreasing
    /// sequence, and `#f` otherwise.
    #[op("<=", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] Le,
    /// `(>= x1 x2 ...)`: returns `#t` if the real arguments form a monotonically non-increasing
    /// sequence, and `#f` otherwise.
    #[op(">=", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] Ge,
    /// `number?`: returns `#t` if `x` is any number (equivalent to `complex?`), and `#f` otherwise.
    #[op("number?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Number))] IsNumber,
    /// `real?`: returns `#t` if `x` is a real number (a number whose imaginary part is zero), and `#f`
    /// otherwise.
    #[op("real?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::inside(Kind::Number, Intrinsic::IsNumber))] IsReal,
    /// `rational?`: returns `#t` if `x` is a rational number (an exact rational number or a finite
    /// flonum), and `#f` otherwise.
    #[op("rational?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::inside(Kind::Number, Intrinsic::IsReal))] IsRational,
    /// `integer?`: returns `#t` if `x` is an integer (either an exact integer or an inexact flonum
    /// with no fractional part), and `#f` otherwise.
    #[op("integer?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::inside(Kind::Number, Intrinsic::IsRational))] IsInteger,
    /// `exact-integer?`: returns `#t` if `x` is an exact integer, and `#f` otherwise.
    #[op("exact-integer?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::inside(Kind::Number, Intrinsic::IsInteger))] IsExactInteger,
    #[area(FixnumArea::dispatch)]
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
    #[op("fixnum?", 1, FOLD | DISCARD | PREDICATE | DIRECT, returns = facts::BOOLEAN, test = facts::inside(Kind::Number, Intrinsic::IsExactInteger))] IsFixnum,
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
    #[area(TextArea::dispatch)]
    /// `(string-length s)`: returns the character count (Unicode scalar values) of string `s`.
    #[op("string-length", 1, FOLD | TRUTHY)] StringLength,
    /// `(string-append s ...)`: concatenates string arguments into a newly constructed string, using
    /// shared immutable representations for long strings to avoid copying.
    #[op("string-append", -1, TRUTHY)] StringAppend,
    /// `(substring s start [end])`: extracts a substring of `s` over index range `[start, end)`
    /// (defaulting `end` to the length of `s`). `start` and `end` are character indices or string cursors.
    #[op("substring", ragwort_common_core::arity::Shape::between(2, 3), TRUTHY)] Substring,
    /// `(string-ref s k)`: returns the `k`th character (zero-indexed Unicode scalar value) of string `s`.
    /// `k` can also be a string cursor, which gives the character at the cursor.
    #[op("string-ref", 2, FOLD | TRUTHY)] StringRef,
    /// `(string=? s1 s2 ...)`: returns `#t` if all string arguments contain identical sequences
    /// of characters; all arguments are checked for correct types even if a comparison fails.
    #[op("string=?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringEq,
    /// `(string<? s1 s2 ...)`: returns `#t` if the string arguments form a strictly increasing
    /// sequence in lexicographical order by Unicode code point.
    #[op("string<?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringLt,
    /// `(string>? s1 s2 ...)`: returns `#t` if the string arguments form a strictly decreasing
    /// sequence in lexicographical order by Unicode code point.
    #[op("string>?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringGt,
    /// `(string<=? s1 s2 ...)`: returns `#t` if the string arguments form a monotonically
    /// non-decreasing sequence in lexicographical order by Unicode code point.
    #[op("string<=?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringLe,
    /// `(string>=? s1 s2 ...)`: returns `#t` if the string arguments form a monotonically
    /// non-increasing sequence in lexicographical order by Unicode code point.
    #[op("string>=?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringGe,
    /// `(string->list s [start [end]])`: returns a newly allocated list of characters from string
    /// `s` within the optional index range `[start, end)`.
    #[op("string->list", ragwort_common_core::arity::Shape::between(1, 3), TRUTHY)] StringToList,
    /// `(string-join strs [sep])`: concatenates the elements of string list `strs`, inserting
    /// delimiter `sep` (default `" "`) between adjacent elements.
    #[op("string-join", ragwort_common_core::arity::Shape::between(1, 2), TRUTHY)] StringJoin,
    /// `(char->integer c)`: returns the Unicode code point of character `c` as an exact integer.
    #[op("char->integer", 1, FOLD | TRUTHY)] CharToInteger,
    /// `(integer->char n)`: converts an exact integer code point `n` into a character, requiring
    /// `n` to be a valid Unicode scalar value (in `0..=0xD7FF` or `0xE000..=0x10FFFF`).
    #[op("integer->char", 1, FOLD | TRUTHY)] IntegerToChar,
    /// `(char-alphabetic? c)`: returns `#t` if character `c` possesses the Unicode `Alphabetic`
    /// property, and `#f` otherwise.
    #[op("char-alphabetic?", 1, FOLD)] IsCharAlphabetic,
    /// `(char-numeric? c)`: returns `#t` if character `c` is a decimal digit in any Unicode script,
    /// and `#f` otherwise.
    #[op("char-numeric?", 1, FOLD)] IsCharNumeric,
    /// `(char-whitespace? c)`: returns `#t` if character `c` possesses the Unicode `White_Space`
    /// property, and `#f` otherwise.
    #[op("char-whitespace?", 1, FOLD)] IsCharWhitespace,
    /// `(char-upper-case? c)`: returns `#t` if character `c` possesses the Unicode `Uppercase`
    /// property, and `#f` otherwise.
    #[op("char-upper-case?", 1, FOLD)] IsCharUpperCase,
    /// `(char-lower-case? c)`: returns `#t` if character `c` possesses the Unicode `Lowercase`
    /// property, and `#f` otherwise.
    #[op("char-lower-case?", 1, FOLD)] IsCharLowerCase,
    /// `(digit-value c)`: returns the numeric value (0–9) of character `c` if it represents a
    /// decimal digit in any Unicode script, or `#f` otherwise.
    #[op("digit-value", 1, FOLD)] DigitValue,
    /// `(char-upcase c)`: returns the uppercase mapping of character `c` if the mapping produces
    /// a single character, or `c` unchanged if multi-character expansion is required.
    #[op("char-upcase", 1, FOLD | TRUTHY)] CharUpcase,
    /// `(char-downcase c)`: returns the lowercase mapping of character `c` if the mapping
    /// produces a single character, or `c` unchanged otherwise.
    #[op("char-downcase", 1, FOLD | TRUTHY)] CharDowncase,
    /// `(char-foldcase c)`: returns the Unicode case-folded equivalent of character `c` if the
    /// result is a single character, or `c` unchanged otherwise.
    #[op("char-foldcase", 1, FOLD | TRUTHY)] CharFoldcase,
    /// `(char-ci=? c1 c2 ...)`: case-insensitive character equality; returns `#t` if all arguments
    /// are equal after Unicode case-folding.
    #[op("char-ci=?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] CharCiEq,
    /// `(char-ci<? c1 c2 ...)`: returns `#t` if the characters form a strictly increasing sequence
    /// after Unicode case-folding.
    #[op("char-ci<?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] CharCiLt,
    /// `(char-ci>? c1 c2 ...)`: returns `#t` if the characters form a strictly decreasing sequence
    /// after Unicode case-folding.
    #[op("char-ci>?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] CharCiGt,
    /// `(char-ci<=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-decreasing
    /// sequence after Unicode case-folding.
    #[op("char-ci<=?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] CharCiLe,
    /// `(char-ci>=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-increasing
    /// sequence after Unicode case-folding.
    #[op("char-ci>=?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] CharCiGe,
    /// `(make-string k [c])`: allocates a newly constructed string of length `k` filled with
    /// character `c` (defaulting to space `' '`).
    #[op("make-string", ragwort_common_core::arity::Shape::between(1, 2), TRUTHY)] MakeString,
    /// `(list->string chars)`: constructs and returns a string from a proper list of characters `chars`.
    #[op("list->string", 1, TRUTHY)] ListToString,
    /// `(string-upcase s)`: returns a newly allocated string containing the full Unicode uppercase
    /// mapping of `s`, expanding single characters to multi-character sequences where standard
    /// mappings require.
    #[op("string-upcase", 1, TRUTHY)] StringUpcase,
    /// `(string-downcase s)`: returns a newly allocated string containing the full Unicode
    /// lowercase mapping of `s`.
    #[op("string-downcase", 1, TRUTHY)] StringDowncase,
    /// `(string-foldcase s)`: returns a newly allocated string transformed according to full
    /// Unicode case folding, normalizing case distinctions for case-insensitive comparisons.
    #[op("string-foldcase", 1, TRUTHY)] StringFoldcase,
    /// `(string-ci=? s1 s2 ...)`: returns `#t` if all string arguments are identical after applying
    /// full Unicode case folding.
    #[op("string-ci=?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringCiEq,
    /// `(string-ci<? s1 s2 ...)`: returns `#t` if the strings form a strictly increasing sequence
    /// under Unicode case-folded lexicographical comparison.
    #[op("string-ci<?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringCiLt,
    /// `(string-ci>? s1 s2 ...)`: returns `#t` if the strings form a strictly decreasing sequence
    /// under Unicode case-folded lexicographical comparison.
    #[op("string-ci>?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringCiGt,
    /// `(string-ci<=? s1 s2 ...)`: returns `#t` if the strings form a monotonically non-decreasing
    /// sequence under Unicode case-folded lexicographical comparison.
    #[op("string-ci<=?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringCiLe,
    /// `(string-ci>=? s1 s2 ...)`: returns `#t` if the strings form a monotonically non-increasing
    /// sequence under Unicode case-folded lexicographical comparison.
    #[op("string-ci>=?", ragwort_common_core::arity::Shape::at_least(1), FOLD)] StringCiGe,
    /// `(string->vector s [start [end]])`: allocates a mutable vector containing the characters of
    /// string `s` within index range `[start, end)`.
    #[op("string->vector", ragwort_common_core::arity::Shape::between(1, 3), TRUTHY)] StringToVector,
    /// `(vector->string v [start [end]])`: constructs a string from the characters in vector `v`
    /// within index range `[start, end)`.
    #[op("vector->string", ragwort_common_core::arity::Shape::between(1, 3), TRUTHY)] VectorToString,
    /// `(string->utf8 s [start [end]])`: returns the UTF-8 bytes of the characters of `s` in range `[start, end)`
    /// as a read-only bytevector. A large part of a long string is not copied. `bytevector-copy` gives bytes that can be written.
    #[op("string->utf8", ragwort_common_core::arity::Shape::between(1, 3), TRUTHY)] StringToUtf8,
    /// `(utf8->string bv [start [end]])`: decodes the bytes of bytevector `bv` in range `[start, end)`
    /// into a string, raising a fault if the bytes do not form valid UTF-8.
    #[op("utf8->string", ragwort_common_core::arity::Shape::between(1, 3), TRUTHY)] Utf8ToString,
    /// `(string-prefix? s prefix)`: returns `#t` if string `s` begins with `prefix`, and `#f`
    /// otherwise.
    #[op("string-prefix?", 2, FOLD)] IsStringPrefix,
    /// `(string-suffix? s suffix)`: returns `#t` if string `s` ends with `suffix`, and `#f`
    /// otherwise.
    #[op("string-suffix?", 2, FOLD)] IsStringSuffix,
    /// `(string-contains? s part)`: returns `#t` if substring `part` occurs anywhere within
    /// string `s`, and `#f` otherwise.
    #[op("string-contains?", 2, FOLD)] IsStringContains,
    /// `(string-find s part [start])`: returns the character index of the first occurrence of
    /// `part` in `s` at or after `start`, or `#f` if not found. `start` is a character index or a string cursor.
    #[op("string-find", ragwort_common_core::arity::Shape::between(2, 3), FOLD)] StringFind,
    /// `(string-find-last s part [end])`: returns the character index of the last occurrence of
    /// `part` in `s` ending before index `end`, or `#f` if not found. `end` is a character index or a string cursor.
    #[op("string-find-last", ragwort_common_core::arity::Shape::between(2, 3), FOLD)] StringFindLast,
    /// `(string-find-cursor s part [start])`: like `string-find`, but returns a string cursor at the occurrence.
    /// No characters are counted, so the search takes the same time in any text.
    #[op("string-find-cursor", ragwort_common_core::arity::Shape::between(2, 3))] StringFindCursor,
    /// `(string-find-last-cursor s part [end])`: like `string-find-last`, but returns a string cursor at the occurrence.
    #[op("string-find-last-cursor", ragwort_common_core::arity::Shape::between(2, 3))] StringFindLastCursor,
    /// `(string-cursor-start s)`: returns the cursor at the first character of string `s`.
    #[op("string-cursor-start", 1, TRUTHY)] StringCursorStart,
    /// `(string-cursor-end s)`: returns the cursor after the last character of string `s`.
    #[op("string-cursor-end", 1, TRUTHY)] StringCursorEnd,
    /// `(string-cursor-next s cursor)`: returns the cursor one character after `cursor` in string `s`. It is an error at the end of `s`.
    #[op("string-cursor-next", 2, TRUTHY)] StringCursorNext,
    /// `(string-cursor-prev s cursor)`: returns the cursor one character before `cursor` in string `s`. It is an error at the start of `s`.
    #[op("string-cursor-prev", 2, TRUTHY)] StringCursorPrev,
    /// `(string-cursor->index s cursor)`: returns the character index of `cursor` in string `s`. The characters before it are counted.
    #[op("string-cursor->index", 2, TRUTHY)] StringCursorToIndex,
    /// `(string-index->cursor s k)`: returns the cursor at character index `k` of string `s`. The characters before it are counted.
    #[op("string-index->cursor", 2, TRUTHY)] StringIndexToCursor,
    /// `(string-cursor<? a b)`: returns `#t` if cursor `a` is before cursor `b`. It is an error if the two were made for different texts.
    #[op("string-cursor<?", 2)] StringCursorLt,
    /// `(string-cursor-offset cursor)`: returns the byte offset that `cursor` holds, as an exact integer.
    #[op("string-cursor-offset", 1, TRUTHY)] StringCursorOffset,
    /// `(string-offset->cursor s offset)`: returns the cursor at byte offset `offset` of string `s`. It is an error if no character starts there.
    #[op("string-offset->cursor", 2, TRUTHY)] StringOffsetToCursor,
    /// `(string-byte-length s)`: returns the number of bytes that string `s` takes as UTF-8.
    #[op("string-byte-length", 1, FOLD | TRUTHY)] StringByteLength,
    /// `(string-byte-ref s offset)`: returns the byte at byte offset `offset` of the UTF-8 of string `s`, as an exact integer.
    #[op("string-byte-ref", 2, FOLD | TRUTHY)] StringByteRef,
    /// `(string-split s sep trim? repeat?)`: splits `s` by delimiter string `sep` (or runs of
    /// whitespace if `sep` is `#f`), returning a list of substrings with optional boundary trimming
    /// (`trim?`) and collapsing of repeated delimiters (`repeat?`).
    #[op("string-split", 4, TRUTHY)] StringSplit,
    /// `(string-trim s sep left? right? repeat?)`: strips occurrences of delimiter `sep` (or
    /// whitespace if `sep` is `#f`) from the start (`left?`) and/or end (`right?`) of string `s`,
    /// collapsing repeated occurrences if `repeat?` is true.
    #[op("string-trim", 5, TRUTHY)] StringTrim,
    /// `(string-replace s from to all?)`: replaces occurrences of substring `from` with `to` in
    /// string `s`, substituting all matches if `all?` is true or only the first match if `#f`.
    #[op("string-replace", 4, TRUTHY)] StringReplace,
    /// `(symbol->string s)`: returns the string representation of interned symbol `s`.
    #[op("symbol->string", 1)] SymbolToString,
    /// `(string->symbol s)`: interns string `s` and returns the corresponding canonical symbol.
    #[op("string->symbol", 1)] StringToSymbol,
    /// `(gensym [base])`: returns a new symbol that is not interned, so it is `eq?` to no other symbol. Its name is `base`, a
    /// string or a symbol, and a number. Without `base` it starts with `g`.
    #[op("gensym", ragwort_common_core::arity::Shape::between(0, 1), TRUTHY)] Gensym,
    /// `(string->uninterned-symbol s)`: returns a new symbol named `s` that is not interned.
    #[op("string->uninterned-symbol", 1, TRUTHY)] StringToUninternedSymbol,
    /// `(symbol-interned? symbol)`: whether `symbol` is the interned symbol of its name.
    #[op("symbol-interned?", 1, FOLD)] IsSymbolInterned,
    /// `(keyword->string k)`: returns the string name of keyword `k`, excluding its leading `#:`. 
    #[op("keyword->string", 1)] KeywordToString,
    /// `(string->keyword s)`: constructs an interned keyword corresponding to identifier string
    /// `s` (read as `#:s`).
    #[op("string->keyword", 1)] StringToKeyword,
    /// `(external-kind x)`: returns the name of the kind of external reference `x`, as a symbol. The host chose the name.
    #[op("external-kind", 1, REORDER | TRUTHY)] ExternalKind,
    /// `(keyword? x)`: returns `#t` if `x` is a keyword (e.g. `#:name`), and `#f` otherwise.
    #[op("keyword?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Keyword))] IsKeyword,
    /// `(symbol? x)`: returns `#t` if `x` is an interned symbol, and `#f` otherwise.
    #[op("symbol?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Symbol))] IsSymbol,
    /// `(string? x)`: returns `#t` if `x` is a string, and `#f` otherwise.
    #[op("string?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::String))] IsString,
    /// `(string-interpolate printer part ...)`: concatenates `part ...` into a string, passing non-string parts through `printer` (like `display`). If `printer` is `#f`, falls back to the arena's printer (or requires all parts to be strings if none is configured). Emitted by the expander for interpolated strings; see [`crate::printer`].
    #[op("string-interpolate", -1, TRUTHY, returns = Kinds::of(Kind::String))] StringInterpolate,
    /// `char?`: returns `#t` if `x` is a character (Unicode scalar value), and `#f` otherwise.
    #[op("char?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Char))] IsChar,
    /// `(string-cursor? x)`: returns `#t` if `x` is a string cursor (an O(1) position tied to a specific string's text; passing it to a different string raises an error), and `#f` otherwise.
    #[op("string-cursor?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::StringCursor))] IsStringCursor,
    /// `(string-cursor=? a b)`: returns `#t` if cursors `a` and `b` denote the same position in the same text (equivalent to `eqv?`).
    #[op("string-cursor=?", 2, DIRECT)] StringCursorEq,
    /// `(string-cursor-after cursor c)`: returns the cursor immediately following character `c` (which must be the character at `cursor`), avoiding a string read.
    #[op("string-cursor-after", 2, FOLD | TRUTHY | DIRECT)] StringCursorAfter,
    /// `(char=? c1 c2 ...)`: returns `#t` if all character arguments have identical Unicode code
    /// points; validates character types across all arguments even if an inequality is found.
    #[op("char=?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharEq,
    /// `(char<? c1 c2 ...)`: returns `#t` if the characters form a strictly increasing sequence
    /// by Unicode code point value.
    #[op("char<?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharLt,
    /// `(char>? c1 c2 ...)`: returns `#t` if the characters form a strictly decreasing sequence
    /// by Unicode code point value.
    #[op("char>?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharGt,
    /// `(char<=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-decreasing
    /// sequence by Unicode code point value.
    #[op("char<=?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharLe,
    /// `(char>=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-increasing
    /// sequence by Unicode code point value.
    #[op("char>=?", -2, FOLD | DIRECT, returns = facts::BOOLEAN)] CharGe,
    #[area(BuilderArea::dispatch)]
    /// `(string-builder-add! builder length x)`: appends character or string `x` to the first `length` bytes of `builder`.
    /// Returns the builder that holds the result: `builder` itself if `length` is all it holds and it has room, or else a new one.
    /// So the first `length` bytes of a builder never change, and a loop that a continuation enters again builds the right string.
    #[op("string-builder-add!", 3, TRUTHY)] StringBuilderAdd,
    /// `(string-builder->string builder length)`: returns the string of the first `length` bytes of `builder`.
    #[op("string-builder->string", 2, TRUTHY)] StringBuilderToString,
    /// `(string-buffer-add! buffer x)`: appends character or string `x` to string buffer `buffer`.
    #[op("string-buffer-add!", 2, TRUTHY)] StringBufferAdd,
    /// `(string-buffer-length buffer)`: returns the number of characters in string buffer `buffer`.
    #[op("string-buffer-length", 1, REORDER | TRUTHY)] StringBufferLength,
    /// `(string-buffer->string buffer)`: returns the string of the characters in string buffer `buffer`. The buffer can still be
    /// added to. That does not change the string.
    #[op("string-buffer->string", 1, TRUTHY)] StringBufferToString,
    /// `(make-string-builder bytes)`: allocates a string builder with initial capacity `bytes` and committed length 0.
    #[op("make-string-builder", 1, TRUTHY, makes = StringBuilder)] MakeStringBuilder,
    /// `(string-builder? x)`: returns `#t` if `x` is a string builder, and `#f` otherwise.
    #[op("string-builder?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::StringBuilder))] IsStringBuilder,
    /// `(string-builder-length-after length x)`: returns `length` plus the UTF-8 byte length of character or string `x`.
    #[op("string-builder-length-after", 2, FOLD | TRUTHY | DIRECT)] StringBuilderLengthAfter,
    /// `(make-string-buffer bytes)`: allocates an empty mutable string buffer with initial capacity `bytes`.
    #[op("make-string-buffer", 1, TRUTHY, makes = StringBuffer)] MakeStringBuffer,
    /// `(string-buffer? x)`: returns `#t` if `x` is a string buffer, and `#f` otherwise.
    #[op("string-buffer?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::StringBuffer))] IsStringBuffer,
    #[area(VectorsArea::dispatch)]
    /// `(make-bytevector k [byte])`: allocates a mutable bytevector of length `k` initialized with
    /// `byte` (defaulting to 0).
    #[op("make-bytevector", ragwort_common_core::arity::Shape::between(1, 2), TRUTHY)] MakeBytevector,
    /// `(bytevector-length bv)`: returns the length in bytes of bytevector `bv`.
    #[op("bytevector-length", 1, FOLD | TRUTHY)] BytevectorLength,
    /// `(bytevector-copy bv [start [end]])`: returns a new mutable bytevector with the bytes of `bv` in range `[start, end)`.
    /// It is the way to get bytes that can be written from a read-only bytevector, such as the result of `string->utf8` or 
    /// an immutable external bytevector.
    #[op("bytevector-copy", ragwort_common_core::arity::Shape::between(1, 3), TRUTHY)] BytevectorCopy,
    /// `(bytevector-mutable? bv)`: returns `#t` if the bytes of bytevector `bv` can be written, and `#f` if `bv` is read-only:
    /// a literal, the result of `string->utf8`, or bytes that the host handed over as read-only.
    #[op("bytevector-mutable?", 1, FOLD)] IsBytevectorMutable,
    /// `(bytevector-int-ref bv k big kind)`: decodes an integer starting at byte offset `k` in
    /// bytevector `bv`; `big` specifies endianness (`#t` for big-endian, `#f` for little-endian), and
    /// `kind` indicates byte width (1 to 8), with negative values indicating signed integers and
    /// positive values indicating unsigned.
    #[op("bytevector-int-ref", 4, FOLD | TRUTHY | CHANGES)] BytevectorRef,
    /// `(bytevector-int-set! bv k n big kind)`: encodes exact integer `n` into mutable bytevector
    /// `bv` at byte offset `k` using the endianness `big` and byte-width/signedness format `kind`,
    /// returning `#<void>`.
    #[op("bytevector-int-set!", 5, TRUTHY)] BytevectorSet,
    /// `(make-vector k [fill])`: allocates a mutable vector of length `k` with each element
    /// initialized to `fill` (defaulting to `0`).
    #[op("make-vector", ragwort_common_core::arity::Shape::between(1, 2), TRUTHY)] MakeVector,
    /// `(vector x ...)`: allocates and returns a mutable vector containing the argument elements `x ...`.
    #[op("vector", -1, DISCARD | TRUTHY)] MakeVectorOf,
    /// `(vector-length v)`: returns the number of elements in vector `v`.
    #[op("vector-length", 1, FOLD | TRUTHY)] VectorLength,
    /// `(vector-set! v k x)`: mutates index `k` of vector `v` to hold `x`, returning `#<void>`.
    #[op("vector-set!", 3, TRUTHY)] VectorSet,
    /// `(vector->list v)`: constructs and returns a newly allocated list containing the elements
    /// of vector `v`.
    #[op("vector->list", 1, TRUTHY)] VectorToList,
    /// `(list->vector xs)`: allocates and returns a mutable vector populated with the elements of
    /// proper list `xs`.
    #[op("list->vector", 1, TRUTHY)] ListToVector,
    /// `(bytevector? x)`: returns `#t` if `x` is a bytevector, and `#f` otherwise.
    #[op("bytevector?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Bytevector))] IsBytevector,
    /// `(vector? x)`: returns `#t` if `x` is a vector, and `#f` otherwise.
    #[op("vector?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Vector))] IsVector,
    /// `(vector-ref v k)`: returns the element at zero-based index `k` in vector `v`.
    #[op("vector-ref", 2, FOLD | CHANGES, needs_first = Kinds::of(Kind::Vector).or(Kinds::of(Kind::External)))] VectorRef,
    #[area(TablesArea::dispatch)]
    /// `(make-table [room])`: allocates an empty table. With `room`, the table can take that many
    /// entries before it has to grow.
    #[op("make-table", ragwort_common_core::arity::Shape::between(0, 1), TRUTHY)] MakeTable,
    /// `(table-delete! t key)`: removes the entry of `key` from table `t`. Returns `#t` if `t` had
    /// one, and `#f` otherwise.
    #[op("table-delete!", 2)] TableDelete,
    /// `(table-clear! t)`: removes every entry from table `t`, returning `#<void>`.
    #[op("table-clear!", 1, TRUTHY)] TableClear,
    /// `(table->vector t)`: allocates a mutable vector of the keys and values of table `t`: each key
    /// followed by its value, in the order the entries were added.
    #[op("table->vector", 1, TRUTHY)] TableToVector,
    /// `(table-copy t)`: allocates a table with the entries of table `t`, in the same order. The new
    /// table can be changed, whatever `t` is. If `t` has a shape or a meta table, the new table has it too.
    #[op("table-copy", 1, TRUTHY)] TableCopy,
    /// `(table-meta t)`: returns the meta table of table `t`, or `#f` if it has none.
    #[op("table-meta", 1)] TableMeta,
    /// `(table-set-meta! t meta)`: sets the meta table of table `t` to the table `meta`, or clears it with `#f`. A
    /// frozen table keeps its meta table.
    #[op("table-set-meta!", 2, TRUTHY)] SetTableMeta,
    /// `(table? x)`: returns `#t` if `x` is a table, and `#f` otherwise.
    #[op("table?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Table))] IsTable,
    /// `(table key value ...)`: allocates a table with an entry for each `key` and `value`, in that
    /// order. A key given twice keeps its first position and takes its last value.
    #[op("table", ragwort_common_core::arity::Shape::EVEN, TRUTHY)] MakeTableOf,
    /// `(make-shaped-table shape value ...)`: allocates a table with the keys of `shape` and corresponding `value ...` in key order. Compiler-emitted for `table` calls with constant keys; see `ragwort_common_types::table::Shape`.
    #[op("make-shaped-table", -2, TRUTHY | COMPILER_ONLY)] MakeShapedTable,
    /// `(table-ref t key default)`: returns the value of `key` in table `t`, or `default` if `t` has
    /// no such key.
    #[op("table-ref", 3, REORDER)] TableRef,
    /// `(table-set! t key value)`: sets `key` to `value` in table `t` (appending new keys at the end), returning `#<void>`.
    #[op("table-set!", 3, TRUTHY)] TableSet,
    /// `(table-has? t key)`: returns `#t` if table `t` has an entry for `key`, and `#f` otherwise.
    #[op("table-has?", 2, REORDER)] TableHas,
    /// `(table-length t)`: returns the number of entries in table `t`.
    #[op("table-length", 1, REORDER | TRUTHY)] TableLength,
    /// `(table-freeze! t)`: permanently freezes table `t` against further mutation and returns it.
    #[op("table-freeze!", 1, TRUTHY)] TableFreeze,
    /// `(table-frozen? t)`: returns `#t` if table `t` is frozen, and `#f` otherwise.
    #[op("table-frozen?", 1, REORDER)] IsTableFrozen,
    #[area(StructsArea::dispatch)]
    /// `(struct-fields type)`: returns a list of symbols representing field names declared by
    /// `type`, ordering inherited supertype fields before subtype fields. Private fields are left out.
    #[op("struct-fields", 1, TRUTHY)] StructFields,
    /// `(struct-field-mutable? type k)`: returns `#t` if the field at position `k` of
    /// `(struct-fields type)` is declared mutable, and `#f` otherwise.
    #[op("struct-field-mutable?", 2, FOLD | REORDER)] IsStructFieldMutable,
    /// `(struct-type s)`: returns the struct type descriptor associated with struct instance `s`.
    #[op("struct-type", 1, FOLD | REORDER | TRUTHY)] StructType,
    /// `(struct->list s)`: returns a newly allocated list containing the field values of struct
    /// instance `s`, ordered according to `(struct-fields (struct-type s))`. Private fields are left out.
    #[op("struct->list", 1, TRUTHY)] StructToList,
    /// `(struct-field-writable? type k)`: returns `#t` if a program can assign the field at position `k` of
    /// `(struct-fields type)`, and `#f` otherwise. A mutable field that only the host writes is not writable.
    #[op("struct-field-writable?", 2, FOLD | REORDER)] IsStructFieldWritable,
    /// `(make-struct-type name parent fields field-flags flags)`: internal compiler intrinsic
    /// constructing a new struct type descriptor; see [`ragwort_common_core::structs::Structs::make_type`]. Flagged as
    /// [compiler-only](Intrinsic::is_compiler_only).
    #[op("make-struct-type", 5, TRUTHY | COMPILER_ONLY)] MakeStructType,
    /// `(make-struct type v ...)`: internal compiler intrinsic allocating an instance of struct
    /// `type`, supplying field values corresponding to all declared fields. Flagged as
    /// [compiler-only](Intrinsic::is_compiler_only).
    #[op("make-struct", -2, TRUTHY | COMPILER_ONLY)] MakeStruct,
    /// `(struct? v)`: returns `#t` if `v` is an instance of any struct type, and `#f` otherwise.
    #[op("struct?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Struct))] IsStruct,
    /// `(struct-type? v)`: returns `#t` if `v` is a struct type descriptor (e.g. `struct:name`),
    /// and `#f` otherwise.
    #[op("struct-type?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::StructType))] IsStructType,
    /// `(struct-derived-from? v type)`: returns `#t` if `v` is an instance of `type` or any
    /// descendant subtype in its inheritance hierarchy, and `#f` otherwise.
    #[op("struct-derived-from?", 2, FOLD | REORDER)] IsStructDerivedFrom,
    /// `(variant-index v type)`: returns `v`'s 0-based variant index within enum `type`, or `#f` if `v` is not an instance of `type`. See [`ragwort_common_core::structs::Structs::variant_index`].
    #[op("variant-index", 2, FOLD | REORDER)] VariantIndex,
    /// `(struct-ref s type k)`: internal compiler intrinsic reading field index `k` of struct
    /// instance `s`, validating that `s` instantiates `type`. Flagged as
    /// [compiler-only](Intrinsic::is_compiler_only).
    #[op("struct-ref", 3, REORDER | COMPILER_ONLY)] StructRef,
    /// `(struct-field s k)`: unchecked field accessor emitted by the compiler when the instance
    /// type and field offset `k` have been statically verified. Flagged as
    /// [compiler-only](Intrinsic::is_compiler_only).
    #[op("struct-field", 2, DISCARD | COMPILER_ONLY)] StructField,
    /// `(struct-fixed-field s k)`: unchecked immutable field accessor emitted by the compiler
    /// for statically verified struct types and immutable fields, enabling common subexpression
    /// elimination. Flagged as [compiler-only](Intrinsic::is_compiler_only).
    #[op("struct-fixed-field", 2, DISCARD | COMPILER_ONLY)] StructFixedField,
    /// `(struct-set! s type k v)`: internal compiler intrinsic mutating field index `k` of struct
    /// instance `s` to `v`, validating `type` conformance and raising [`Fault::Immutable`](crate::Fault::Immutable) if the
    /// field is not mutable. Flagged as [compiler-only](Intrinsic::is_compiler_only).
    #[op("struct-set!", 4, COMPILER_ONLY)] StructSet,
    /// `(set-struct-field-check! type k predicate)`: sets the predicate of field `k`, which `type` declares with one. The code
    /// of a `struct` form calls it once for each such field.
    #[op("set-struct-field-check!", 3, COMPILER_ONLY)] SetStructFieldCheck,
    /// `(set-struct-meta! type meta)`: sets the meta table of `type` to the table `meta`, and freezes `meta`. With `#f`, `type`
    /// has none. The code of a `struct` or `enum` form with `#:meta` calls it once.
    #[op("set-struct-meta!", 2, COMPILER_ONLY)] SetStructMeta,
    /// `(struct-meta v)`: returns the meta table of `v`, a struct type or an instance of one, or `#f` if it has none. A type
    /// without `#:meta` has the meta table of its nearest supertype with `#:meta`. The compiler folds it on a value of known type.
    #[op("struct-meta", 1)] StructMeta,
    /// `(struct-meta-ref v key)`: returns the entry for `key` in the meta table of `v`, a struct type or an instance of one, or `#f`
    /// if it has no meta table or the table has no such key. With a constant key it is emitted as `Op::StructMetaRefHinted`.
    #[op("struct-meta-ref", 2)] StructMetaRef,
    /// `(struct-field-check type k)`: returns the predicate of field `k` of `type`, or `#f`. A constructor of a subtype gets the
    /// predicates of the fields that it inherits this way.
    #[op("struct-field-check", 2, REORDER | COMPILER_ONLY)] StructFieldCheck,
    /// `(dot-ref v name owner)`: evaluates `v.name`. For tables, returns the entry for `name` or `#nil` if absent. For structs, returns field `name` (using module token `owner` to permit private field access; see [`ragwort_common_core::structs::Structs::field_named`]), failing with [`Fault::NoField`](crate::Fault::NoField) if absent. Flagged as [compiler-only](Intrinsic::is_compiler_only).
    #[op("dot-ref", 3, REORDER | COMPILER_ONLY)] DotRef,
    /// `(dot-set! v name owner value)`: sets `v.name` to `value` using the same lookup rules as `dot-ref`, inserting missing keys into tables and requiring mutable fields on structs. Flagged as [compiler-only](Intrinsic::is_compiler_only).
    #[op("dot-set!", 4, TRUTHY | COMPILER_ONLY)] DotSet,
    #[area(ControlArea::dispatch)]
    /// `(procedure-keywords f)`: returns a pair of two sorted lists. Its head lists the keywords
    /// procedure `f` requires and its tail the keywords `f` accepts. Both are empty if `f` accepts
    /// no keywords.
    #[op("procedure-keywords", 1)] ProcedureKeywords,
    /// `(make-winder before after)`: constructs a dynamic winder object with `before` and `after`
    /// thunks for stack unwinding and rewinding in `dynamic-wind`.
    #[op("make-winder", 2, DISCARD | TRUTHY)] MakeWinder,
    /// `(default-continuation-prompt-tag)`: returns the default continuation prompt tag for
    /// delimited continuations.
    #[op("default-continuation-prompt-tag", 0, FOLD | DISCARD | TRUTHY)] DefaultPromptTag,
    /// `(make-continuation-prompt-tag [name])`: allocates a fresh unique continuation prompt tag,
    /// optionally annotated with symbol `name`.
    #[op("make-continuation-prompt-tag", ragwort_common_core::arity::Shape::between(0, 1), TRUTHY)] MakePromptTag,
    /// `(make-error message irritant ...)`: constructs a [`Condition`](crate::objects::Condition) of kind [`Fault::Error`](crate::Fault::Error)
    /// containing `message` and optional `irritants`, raised by standard `error`.
    #[op("make-error", ragwort_common_core::arity::Shape::at_least(1), TRUTHY)] MakeError,
    /// `(error-object-message c)`: returns the error message string from condition `c`, or a
    /// descriptive textual representation of the fault kind for VM-generated faults.
    #[op("error-object-message", 1, TRUTHY)] ErrorObjectMessage,
    /// `(error-object-kind c)`: returns the fault kind symbol corresponding to condition `c` from
    /// [`Fault::KINDS`](crate::Fault::KINDS).
    #[op("error-object-kind", 1, TRUTHY)] ErrorObjectKind,
    /// `(keyword-procedure plain core keywords required)`: constructs a keyword-accepting procedure
    /// wrapper from a plain procedure, core implementation, list of accepted keywords, and list of
    /// required keywords; see `ragwort_bytecode_vm::keyword`. Flagged as [compiler-only](Intrinsic::is_compiler_only):
    /// the core takes the internal "unsupplied" value for an omitted keyword, which code must not see.
    #[op("keyword-procedure", 4, COMPILER_ONLY)] MakeKeywordProcedure,
    /// `(values x)`: returns `x`; fails with [`Fault::ValueCount`](crate::Fault::ValueCount) for any other argument count because intrinsics return a single value. Tail-position `values` compiles to [`Op::ReturnValues`](ragwort_bytecode_core::Op::ReturnValues) instead.
    #[op("values", -1, DISCARD)] Values,
    /// `(taken take index)`: the value at `index` of the values that the request `take` took. See `Request::Take`. It is
    /// [compiler-only](Intrinsic::is_compiler_only), and it never runs: the compiler reads the value from where the
    /// call left it.
    #[op("taken", 2, DISCARD | COMPILER_ONLY)] Taken,
    /// `(procedure? x)`: returns `#t` if `x` is callable (a closure, continuation, or keyword
    /// procedure), and `#f` otherwise.
    #[op("procedure?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Procedure))] IsProcedure,
    /// `(continuation? x)`: returns `#t` if `x` is a continuation object ([`objects::Continuation`](ragwort_bytecode_core::objects::Continuation)),
    /// whether delimited/composable or undelimited, and `#f` otherwise.
    #[op("continuation?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::inside(Kind::Procedure, Intrinsic::IsProcedure))] IsContinuation,
    /// `(coroutine? x)`: returns `#t` if `x` is a coroutine object, and `#f` otherwise.
    #[op("coroutine?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Coroutine))] IsCoroutine,
    /// `(error-object? x)`: returns `#t` if `x` is an error condition object ([`Condition`](crate::objects::Condition)),
    /// whether created by `make-error` or VM faults, and `#f` otherwise.
    #[op("error-object?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Error))] IsErrorObject,
    #[area(SyntaxArea::dispatch)]
    /// `(syntax-e stx)`: unwraps the immediate syntax layer of `stx`, returning an interned symbol,
    /// list/vector of syntax objects, or literal datum.
    #[op("syntax-e", 1)] SyntaxE,
    /// `(syntax->datum stx)`: recursively unwraps syntax object `stx` and all nested syntax
    /// wrappers, producing a pure Scheme datum.
    #[op("syntax->datum", 1)] SyntaxToDatum,
    /// `(datum->syntax context datum)`: wraps `datum` as a syntax object inheriting lexical scopes
    /// and source spans from `context` (or empty scopes if `context` is `#f`); existing nested
    /// syntax objects retain their original scoping.
    #[op("datum->syntax", 2)] DatumToSyntax,
    /// `(bound-identifier=? a b)`: returns `#t` if identifiers `a` and `b` share identical symbolic
    /// names and identical lexical scope sets, meaning a binding for `a` would capture `b`.
    #[op("bound-identifier=?", 2)] BoundIdentifierEq,
    /// `(free-identifier=? a b)`: returns `#t` if identifiers `a` and `b` resolve to the same lexical
    /// or top-level binding in their respective lexical environments.
    #[op("free-identifier=?", 2)] FreeIdentifierEq,
    /// `(generate-temporaries list name)`: generates a list of fresh temporary identifiers
    /// corresponding to the elements of `list`, each tagged with a unique scope to prevent
    /// unintended capture; identifiers take their base symbol from the corresponding element (if an
    /// identifier) or default to `name`.
    #[op("generate-temporaries", 2)] GenerateTemporaries,
    /// `(make-syntax-error message form subform ...)`: constructs a macro syntax error condition
    /// with explanatory `message`, identifying malformed `form` and relevant `subform` context.
    #[op("make-syntax-error", -3, TRUTHY)] MakeSyntaxError,
    /// `(syntax? x)`: returns `#t` if `x` is a syntax object, and `#f` otherwise.
    #[op("syntax?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Syntax))] IsSyntax,
    /// `(identifier? x)`: returns `#t` if syntax object `x` wraps a symbol, and `#f` otherwise.
    #[op("identifier?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::inside(Kind::Syntax, Intrinsic::IsSyntax))] IsIdentifier,
    /// `(syntax-match pattern input)`: matches syntax `input` against compiled
    /// [`SyntaxPattern`](crate::objects::SyntaxPattern), returning a vector of matched pattern
    /// variable bindings on success, or `#f` if the pattern does not match.
    #[op("syntax-match", 2)] SyntaxMatch,
    /// `(syntax-build template value ...)`: instantiates
    /// [`SyntaxTemplate`](crate::objects::SyntaxTemplate) using the vector/list of pattern variable
    /// bindings `value ...` to construct a new syntax object.
    #[op("syntax-build", -2)] SyntaxBuild,
    #[area(WeakArea::dispatch)]
    /// `(weak? x)`: returns `#t` if `x` is a weak reference, and `#f` otherwise.
    #[op("weak?", 1, FOLD | DISCARD | PREDICATE, rule = WeakArea::is_weak)] IsWeak,
    /// `(ephemeron-table? x)`: returns `#t` if `x` is an ephemeron table, and `#f` otherwise.
    #[op("ephemeron-table?", 1, FOLD | DISCARD | PREDICATE, rule = WeakArea::is_ephemeron_table)] IsEphemeronTable,
    /// `(make-weak x)`: allocates a weak reference to `x`. It does not keep `x` alive. A value that is not an object, such as a
    /// fixnum, is held as it is.
    #[op("make-weak", 1, DISCARD | TRUTHY | CONSTRUCTS, makes = Weak)] MakeWeak,
    /// `(weak/upgrade w)`: returns the value of weak reference `w`, or `#nil` once a collection has freed it. The result depends on
    /// when collections run, so calls are not folded or reordered.
    #[op("weak/upgrade", 1)] WeakUpgrade,
    /// `(make-ephemeron-table)`: allocates an empty ephemeron table. It compares keys by identity, and an entry stays only while
    /// its key is alive.
    #[op("make-ephemeron-table", 0, DISCARD | TRUTHY | CONSTRUCTS, makes = EphemeronTable)] MakeEphemeronTable,
    /// `(ephemeron-table-ref t key default)`: returns the value for `key` in ephemeron table `t`, or `default` if it has none.
    #[op("ephemeron-table-ref", 3, REORDER)] EphemeronTableRef,
    /// `(ephemeron-table-set! t key value)`: sets the value for `key` in ephemeron table `t`, returning `#<void>`.
    #[op("ephemeron-table-set!", 3, TRUTHY)] EphemeronTableSet,
    /// `(ephemeron-table-delete! t key)`: removes the entry for `key` from ephemeron table `t`. Returns whether it had one.
    #[op("ephemeron-table-delete!", 2)] EphemeronTableDelete,
    /// `(ephemeron-table-has? t key)`: returns `#t` if ephemeron table `t` has an entry for `key`, and `#f` otherwise.
    #[op("ephemeron-table-has?", 2, REORDER)] EphemeronTableHas,
    /// `(ephemeron-table-length t)`: returns the number of entries alive in ephemeron table `t`.
    #[op("ephemeron-table-length", 1, REORDER | TRUTHY)] EphemeronTableLength,
    /// `(ephemeron-table->vector t)`: allocates a vector of the keys and values of the entries alive in ephemeron table `t`: each
    /// key followed by its value. The vector holds them, so they stay alive while it does.
    #[op("ephemeron-table->vector", 1, TRUTHY)] EphemeronTableToVector,
    #[area(BaseArea::dispatch)]
    /// `(eq? a b)`: returns `#t` if `a` and `b` share identical pointer or immediate value identity,
    /// and `#f` otherwise.
    #[op("eq?", 2, FOLD | DISCARD | COMMUTE | DIRECT, rule = BaseArea::rule_same, returns = facts::BOOLEAN)] Eq,
    /// `(eqv? a b)`: returns `#t` if `a` and `b` satisfy `eq?` or are numbers with identical numeric
    /// value and exactness, and `#f` otherwise.
    #[op("eqv?", 2, FOLD | DISCARD | COMMUTE | DIRECT, rule = BaseArea::rule_same, returns = facts::BOOLEAN)] Eqv,
    /// `(equal? a b)`: returns `#t` if `a` and `b` satisfy `eqv?` or are recursively structurally
    /// equivalent (comparing strings, pairs, vectors, boxes, or tables by content). Terminates on cyclic
    /// structures and deducts one VM fuel unit per 1,024 comparisons, raising [`Fault::OutOfFuel`](crate::Fault::OutOfFuel)
    /// if fuel is exhausted.
    #[op("equal?", 2, FOLD | COMMUTE | CHANGES, rule = BaseArea::rule_same, returns = facts::BOOLEAN)] Equal,
    /// `(box? x)`: returns `#t` if `x` is a box, and `#f` otherwise.
    #[op("box?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Box))] IsBox,
    /// `(not x)`: boolean negation, returning `#t` if `x` is false (`#f`, `#nil` or `#none`), and `#f`
    /// for any other value.
    #[op("not", 1, FOLD | DISCARD | DIRECT, returns = facts::BOOLEAN)] Not,
    /// `(nil? x)`: returns `#t` if `x` is `#nil`, and `#f` otherwise.
    #[op("nil?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Nil))] IsNil,
    /// `(none? x)`: returns `#t` if `x` is `#none`, and `#f` otherwise.
    #[op("none?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::None))] IsNone,
    /// `(void? x)`: returns `#t` if `x` is the void value, and `#f` otherwise.
    #[op("void?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Void))] IsVoid,
    /// `(type-of x)`: returns the type-kind symbol of `x` (e.g. `pair`, `string`). See [`ragwort_common_core::kind::Kind`].
    #[op("type-of", 1, FOLD | DISCARD | TRUTHY, returns = Kinds::of(Kind::Symbol))] TypeOf,
    /// `(kind-index x)`: returns the numeric kind discriminant of `x` for compiler `switch` dispatch. Discriminants are unstable across versions; user code should use `type-of`.
    #[op("kind-index", 1, FOLD | DISCARD | TRUTHY | COMPILER_ONLY, returns = Kinds::of(Kind::Number))] KindIndex,
    /// `(kind-in? x kinds)`: returns `#t` if `x`'s kind discriminant bit is set in fixnum bitmask `kinds` (compiler-emitted for `type-of` comparisons and type-predicate disjunctions). Non-fixnum `kinds` acts as an empty bitmask and never faults.
    #[op("kind-in?", 2, FOLD | DISCARD | COMPILER_ONLY, returns = facts::BOOLEAN)] IsKindIn,
    /// `(boolean? x)`: returns `#t` if `x` is a boolean (`#t` or `#f`), and `#f` otherwise.
    #[op("boolean?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Boolean))] IsBoolean,
    /// `(external? x)`: returns `#t` if `x` is an external reference, a value of a host type, and `#f` otherwise.
    #[op("external?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::External))] IsExternal,
    /// `(void x ...)`: ignores all arguments and returns the Scheme void value `#<void>`.
    #[op("void", -1, FOLD | DISCARD | TRUTHY, rule = BaseArea::rule_void)] Void,
    /// `(box x)`: allocates and returns a newly created mutable box initialized with value `x`.
    #[op("box", 1, DISCARD | TRUTHY, makes = Box)] MakeBox,
    /// `(unbox b)`: dereferences box `b`, returning its current stored value.
    #[op("unbox", 1, REORDER, rule = BaseArea::rule_unbox, needs_first = Kinds::of(Kind::Box))] Unbox,
    /// `(set-box! b x)`: mutates box `b` to store value `x`, returning `#<void>`.
    #[op("set-box!", 2, TRUTHY, needs_first = Kinds::of(Kind::Box))] SetBox,
    /// `(module-ref m k)`: retrieves exported variable `k` from [`objects::Module`](crate::objects::Module) `m`, or raises
    /// [`Fault::Unbound`](crate::Fault::Unbound) if undefined (used when referencing exported mutable bindings across module
    /// boundaries).
    #[op("module-ref", 2)] ModuleRef,
}
