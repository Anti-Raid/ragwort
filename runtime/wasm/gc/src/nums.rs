//! Flonums and exact integers (`ragwort-common-num` in the arena).

use ragwort_common_types::gc::Value;
use ragwort_common_types::num::{Ints, Nums};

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
