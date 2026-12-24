//! Numbers in the arena, for `ragwort-common-num`. Fixnums and most flonums are stored inline in the
//! value word. A bignum is a [`Big`] object with its digits in its items. A ratio is a [`Ratio`]
//! object, and a complex number is a [`Complex`] object.

use ragwort_common_num::bigint::{Digits, RWDigits};
pub use ragwort_common_num::*;

pub use crate::gc::Error;
use std::marker::PhantomData;

use crate::gc::{Gc, Meter, Metered, Mutation, Object, ObjectGroup, Unmetered, Value, slot};

#[cfg(test)]
#[path = "tests/nums.rs"]
mod tests;

/// Every kind of number object, except boxed flonums.
#[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
#[group(base = crate::string::Text::END)]
pub enum Numbers<'gc> {
    Big(Gc<'gc, Big>),
    Ratio(Gc<'gc, Ratio>),
    Complex(Gc<'gc, Complex>),
}

/// A bignum as a sign and a magnitude, with no leading zero digits. It is never zero and never
/// in fixnum range. The magnitude is the first `digits` items. The remaining items are spare
/// capacity from construction and are zero.
#[derive(Object)]
#[items(u64)]
pub struct Big {
    negative: bool,
    digits: u64,
}

/// A fraction in lowest terms whose denominator is above one. Both parts are [`Integer`]s.
#[derive(Object)]
pub struct Ratio {
    num: slot::Value,
    den: slot::Value,
}

/// A complex number with a nonzero imaginary part. The parts are [`Real`]s, both exact,
/// both flonums, or an exact zero real part and a flonum imaginary part.
#[derive(Object)]
pub struct Complex {
    re: slot::Value,
    im: slot::Value,
}

macro_rules! views {
    ($($(#[$doc:meta])* $name:ident,)*) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct $name<'gc>(Value<'gc>);

        impl<'gc> $name<'gc> {
            pub fn value(self) -> Value<'gc> {
                self.0
            }
        }
    )*};
}

views! {
    /// A fixnum or a [`Big`].
    Integer,
    /// An [`Integer`] or a [`Ratio`].
    Rational,
    /// A [`Rational`] or a flonum.
    Real,
    /// A [`Real`] or a [`Complex`].
    Number,
}

/// The units of work that one digit operation counts as. See [`Mutation::spend_work`].
///
/// A digit operation takes about as long as copying 16 bytes of text, which is one unit each.
pub const DIGIT_WORK: u64 = 16;

/// The arena as a [`Host`] for `ragwort-common-num`.
#[derive(Clone, Copy)]
pub struct Nums<'a, 'gc, M = Metered> {
    mc: &'a Mutation<'gc>,
    meter: PhantomData<M>,
}

impl<'gc, M: Meter> Nums<'_, 'gc, M> {
    /// Returns the number of digits in the bignums of `number`. A comparison or a hash of `number` reads at most that many.
    pub fn digits(&self, number: Number<'gc>) -> u64 {
        match Numbers::of(number.0) {
            Some(Numbers::Big(big)) => big.digits(self.mc),
            Some(Numbers::Ratio(ratio)) => self.digits(Number(ratio.num(self.mc))) + self.digits(Number(ratio.den(self.mc))),
            Some(Numbers::Complex(complex)) => self.digits(Number(complex.re(self.mc))) + self.digits(Number(complex.im(self.mc))),
            None => 0,
        }
    }

    /// Counts the work of hashing `number`, which reads every digit.
    #[inline]
    pub fn charge_hash(&self, number: Number<'gc>) -> Result<(), Error> {
        self.charge(self.digits(number))
    }

    /// Counts the work of comparing `left` with `right`, which reads the digits of the shorter one.
    #[inline]
    pub fn charge_compare(&self, left: Number<'gc>, right: Number<'gc>) -> Result<(), Error> {
        self.charge(self.digits(left).min(self.digits(right)))
    }
}

impl<'a, 'gc> Nums<'a, 'gc> {
    pub fn new(mc: &'a Mutation<'gc>) -> Self {
        Self { mc, meter: PhantomData }
    }
}

impl<'a, 'gc> Nums<'a, 'gc, Unmetered> {
    /// Returns the arena as a host whose work is not counted against the allowance. See [`Unmetered`].
    pub fn unmetered(mc: &'a Mutation<'gc>) -> Self {
        Self { mc, meter: PhantomData }
    }
}

impl<'a, 'gc, M: Meter> Nums<'a, 'gc, M> {
    pub fn mutation(&self) -> &'a Mutation<'gc> {
        self.mc
    }

    #[inline]
    pub fn integer(&self, value: Value<'gc>) -> Option<Integer<'gc>> {
        if value.is_fixnum() || matches!(Numbers::of(value), Some(Numbers::Big(_))) {
            Some(Integer(value))
        } else {
            None
        }
    }

    #[inline]
    pub fn rational(&self, value: Value<'gc>) -> Option<Rational<'gc>> {
        if value.is_fixnum() || matches!(Numbers::of(value), Some(Numbers::Big(_) | Numbers::Ratio(_))) {
            Some(Rational(value))
        } else {
            None
        }
    }

    #[inline]
    pub fn real(&self, value: Value<'gc>) -> Option<Real<'gc>> {
        if value.is_flonum() || self.rational(value).is_some() {
            Some(Real(value))
        } else {
            None
        }
    }

    #[inline]
    pub fn number(&self, value: Value<'gc>) -> Option<Number<'gc>> {
        if value.is_flonum() || value.is_fixnum() || Numbers::of(value).is_some() {
            Some(Number(value))
        } else {
            None
        }
    }
}

impl<'gc, M: Meter> ComplexHost for Nums<'_, 'gc, M> {
    type Number = Number<'gc>;

    #[inline]
    fn complex_view(&self, number: Number<'gc>) -> ComplexView<Real<'gc>> {
        match Numbers::of(number.0) {
            Some(Numbers::Complex(complex)) => ComplexView::Complex { re: Real(complex.re(self.mc)), im: Real(complex.im(self.mc)) },
            _ => ComplexView::Real(Real(number.0)),
        }
    }

    #[inline]
    fn of_real(&self, real: Real<'gc>) -> Number<'gc> {
        Number(real.0)
    }

    fn complex(&self, re: Real<'gc>, im: Real<'gc>) -> Result<Number<'gc>, Error> {
        Ok(Number(Value::object(self.mc, Complex::new(self.mc, re.0, im.0)?)))
    }
}

impl<'gc, M: Meter> RealHost for Nums<'_, 'gc, M> {
    type Real = Real<'gc>;

    #[inline]
    fn real_view(&self, real: Real<'gc>) -> RealView<Rational<'gc>> {
        match real.0.as_flonum(self.mc) {
            Some(flonum) => RealView::Flonum(flonum),
            None => RealView::Exact(Rational(real.0)),
        }
    }

    #[inline]
    fn of_rational(&self, rational: Rational<'gc>) -> Real<'gc> {
        Real(rational.0)
    }

    #[inline]
    fn flonum(&self, float: f64) -> Result<Real<'gc>, Error> {
        Ok(Real(Value::flonum(self.mc, float)?))
    }
}

impl<'gc, M: Meter> RationalHost for Nums<'_, 'gc, M> {
    type Rational = Rational<'gc>;

    #[inline]
    fn rational_view(&self, rational: Rational<'gc>) -> RationalView<Integer<'gc>> {
        match Numbers::of(rational.0) {
            Some(Numbers::Ratio(ratio)) => RationalView::Ratio { num: Integer(ratio.num(self.mc)), den: Integer(ratio.den(self.mc)) },
            _ => RationalView::Integer(Integer(rational.0)),
        }
    }

    #[inline]
    fn of_int(&self, integer: Integer<'gc>) -> Rational<'gc> {
        Rational(integer.0)
    }

    fn ratio(&self, num: Integer<'gc>, den: Integer<'gc>) -> Result<Rational<'gc>, Error> {
        Ok(Rational(Value::object(self.mc, Ratio::new(self.mc, num.0, den.0)?)))
    }
}

impl<'gc, M: Meter> Host for Nums<'_, 'gc, M> {
    type Int = Integer<'gc>;
    type Error = Error;

    #[inline]
    fn view(&self, integer: Integer<'gc>) -> IntView<'_> {
        if let Some(fixnum) = integer.0.as_fixnum() {
            return IntView::Small(fixnum);
        }
        let Some(Numbers::Big(big)) = Numbers::of(integer.0) else { panic!("integers are fixnums or bigs") };
        let digits = &big.items(self.mc).words()[..big.digits(self.mc) as usize];
        IntView::Big { negative: big.negative(self.mc), digits: Digits::new(digits) }
    }

    #[inline]
    fn small(&self, number: i64) -> Option<Integer<'gc>> {
        Value::fixnum(number).map(Integer)
    }

    fn big(&self, negative: bool, len: usize, init: impl FnOnce(RWDigits<'_>) -> usize) -> Result<Integer<'gc>, Error> {
        let big = self.mc.alloc_zeroed::<Big, 2>([u64::from(negative), 0], len)?;
        let kept = init(RWDigits::of_cells(big.items(self.mc).words())).min(len);
        big.set_digits(self.mc, kept as u64);
        Ok(Integer(Value::object(self.mc, big)))
    }

    fn scratch(&self, digits: usize) -> Result<(), Error> {
        Ok(self.mc.ensure(digits.saturating_mul(size_of::<u64>()))?)
    }

    #[inline]
    fn charge(&self, work: u64) -> Result<(), Error> {
        Ok(M::spend(self.mc, work.saturating_mul(DIGIT_WORK))?)
    }

    #[inline]
    fn small_add(&self, left: Integer<'gc>, right: Integer<'gc>) -> Option<Integer<'gc>> {
        left.0.fixnum_add(right.0).map(Integer)
    }

    #[inline]
    fn small_sub(&self, left: Integer<'gc>, right: Integer<'gc>) -> Option<Integer<'gc>> {
        left.0.fixnum_sub(right.0).map(Integer)
    }

    #[inline]
    fn small_mul(&self, left: Integer<'gc>, right: Integer<'gc>) -> Option<Integer<'gc>> {
        left.0.fixnum_mul(right.0).map(Integer)
    }
}
