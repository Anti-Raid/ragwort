//! Racket's numeric tower over any heap: fixnums, bignums, exact rationals, flonums and
//! complex numbers. Each layer has a host trait that the heap implements: [`Host`] for integers,
//! then [`RationalHost`], [`RealHost`] and [`ComplexHost`]. The library implements the arithmetic on top of these traits.

pub mod bigint;
mod cfloat;
pub mod complex;
pub mod int;
pub mod literal;
pub mod rational;
pub mod real;

#[cfg(test)]
#[path = "tests/complex.rs"]
mod complex_tests;
#[cfg(test)]
#[path = "tests/int.rs"]
mod int_tests;
#[cfg(test)]
#[path = "tests/rational.rs"]
mod rational_tests;
#[cfg(test)]
#[path = "tests/real.rs"]
mod real_tests;
#[cfg(test)]
mod testing;

pub use complex::{ComplexHost, ComplexView, Complexes};
pub use int::{Host, IntView, Ints, NumError, Rounding};
pub use rational::{RationalHost, RationalView, Rationals};
pub use real::{RealHost, RealView, Reals};
