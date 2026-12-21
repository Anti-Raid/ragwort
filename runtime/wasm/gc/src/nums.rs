//! Flonums and full numeric tower operations (`ragwort-common-num` in the arena).

use ragwort_common_types::gc::Value;
use ragwort_common_types::num::{Complexes, Ints, Nums, Rationals};

use crate::{ERR_TYPE, OK, SMALL, code, room, set_last_error, with_arena_mut, with_mutation_u64};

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

