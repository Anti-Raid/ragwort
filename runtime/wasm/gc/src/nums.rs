//! Flonums and exact integers (`ragwort-common-num` in the arena).

use ragwort_common_types::gc::Value;
use ragwort_common_types::num::{Ints, Nums};

use crate::{SMALL, code, room, with_mutation_u64};

pub fn flonum(val: f64) -> u64 {
    with_mutation_u64(|mc| {
        room(mc, SMALL)?;
        Value::flonum(mc, val).map_err(code)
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
