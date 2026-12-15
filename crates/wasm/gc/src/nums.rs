//! Flonums and full numeric tower operations (`ragwort-common-num` in the arena).

use std::cmp::Ordering;

use ragwort_common_types::gc::Value;
use ragwort_common_types::num::rational::Round;
use ragwort_common_types::num::{Complexes, Ints, Nums, Rationals, Reals};

use crate::{ERR_TYPE, OK, SMALL, code, room, set_last_error, with_arena_mut, with_mutation_i32, with_mutation_u64};

pub fn flonum(val: f64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        Value::flonum(mc, val).map_err(code)
    })
}

pub fn as_flonum(val: u64) -> f64 {
    with_arena_mut(f64::NAN, |rt| {
        let decoded = rt.arena.mutate(|mc| Value::from_bits(val).as_flonum(mc));
        match decoded {
            Some(num) => {
                set_last_error(OK);
                num
            }
            None => {
                set_last_error(ERR_TYPE);
                f64::NAN
            }
        }
    })
}

pub fn num_from_i64(n: i64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let int = Ints(&nums).from_i64(n).map_err(code)?;
        Ok(int.value())
    })
}

pub fn make_ratio(num: u64, den: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let num = nums.integer(Value::from_bits(num)).ok_or(ERR_TYPE)?;
        let den = nums.integer(Value::from_bits(den)).ok_or(ERR_TYPE)?;
        let out = Rationals(&nums).from_parts(num, den).map_err(code)?;
        Ok(out.value())
    })
}

pub fn make_complex(re: u64, im: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let re = nums.real(Value::from_bits(re)).ok_or(ERR_TYPE)?;
        let im = nums.real(Value::from_bits(im)).ok_or(ERR_TYPE)?;
        let out = Complexes(&nums).rectangular(re, im).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_add(a: u64, b: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.number(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.number(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let out = Complexes(&nums).add(a, b).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_sub(a: u64, b: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.number(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.number(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let out = Complexes(&nums).sub(a, b).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_mul(a: u64, b: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.number(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.number(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let out = Complexes(&nums).mul(a, b).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_div(a: u64, b: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.number(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.number(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let out = Complexes(&nums).div(a, b).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_equal(a: u64, b: u64) -> i32 {
    with_mutation_i32(|mc| {
        let nums = Nums::new(mc);
        let a = nums.number(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.number(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let eq = Complexes(&nums).equal(a, b).map_err(code)?;
        Ok(i32::from(eq))
    })
}

/// Compares two real numbers: `0` = less, `1` = equal, `2` = greater, `3` = unordered (NaN), or
/// negative error code.
pub fn num_compare(a: u64, b: u64) -> i32 {
    with_mutation_i32(|mc| {
        let nums = Nums::new(mc);
        let a = nums.real(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.real(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        match Reals(&nums).compare(a, b).map_err(code)? {
            Some(Ordering::Less) => Ok(0),
            Some(Ordering::Equal) => Ok(1),
            Some(Ordering::Greater) => Ok(2),
            None => Ok(3),
        }
    })
}

pub fn num_quotient(a: u64, b: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.real(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.real(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let out = Reals(&nums).quotient(a, b).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_remainder(a: u64, b: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.real(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.real(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let out = Reals(&nums).remainder(a, b).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_modulo(a: u64, b: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.real(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.real(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let out = Reals(&nums).modulo(a, b).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_expt(a: u64, b: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.number(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let b = nums.number(Value::from_bits(b)).ok_or(ERR_TYPE)?;
        let out = Complexes(&nums).expt(a, b).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_sqrt(a: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.number(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let out = Complexes(&nums).sqrt(a).map_err(code)?;
        Ok(out.value())
    })
}

fn num_round_mode(a: u64, mode: Round) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.real(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let out = Reals(&nums).round(a, mode).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_floor(a: u64) -> u64 {
    num_round_mode(a, Round::Floor)
}

pub fn num_ceiling(a: u64) -> u64 {
    num_round_mode(a, Round::Ceiling)
}

pub fn num_truncate(a: u64) -> u64 {
    num_round_mode(a, Round::Truncate)
}

pub fn num_round(a: u64) -> u64 {
    num_round_mode(a, Round::Nearest)
}

pub fn num_inexact(a: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.number(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let out = Complexes(&nums).inexact(a).map_err(code)?;
        Ok(out.value())
    })
}

pub fn num_exact(a: u64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        let nums = Nums::new(mc);
        let a = nums.number(Value::from_bits(a)).ok_or(ERR_TYPE)?;
        let out = Complexes(&nums).exact(a).map_err(code)?;
        Ok(out.value())
    })
}
