//! The limit on the plain values that an external table or vector caches.
//!
//! A vector cache keeps the indices of its plain values in a ring, oldest first. A table cache finds its oldest plain value
//! among its entries, which stay in insertion order. Once a cache holds the limit, each new plain value pushes out the oldest
//! one, so a cache never holds more plain values than its limit, however many keys a program reads.
//! A table, vector or other object is never pushed out: it keeps its identity only while it is cached.

use crate::Error;
use crate::gc::{Gc, Mutation, Value};
use crate::kind::Basic;
use crate::objects::{self, VectorFields};

/// The number of plain values that an external table or vector caches unless its host chooses another limit.
pub const CACHE_LIMIT: usize = 256;

/// The limit word of an external object that caches every value it reads.
pub(crate) const UNLIMITED: u64 = u64::MAX;

/// The number of keys a ring holds when it is first made. It doubles up to the limit.
const FIRST_RING: u64 = 8;

/// Returns `limit` as the word an external object keeps: the limit, or [`UNLIMITED`].
pub(crate) fn limit_word(limit: Option<usize>) -> u64 {
    match limit {
        Some(limit) => limit as u64,
        None => UNLIMITED,
    }
}

/// Returns whether a cache may drop `value`. Asked again, the host makes an equal value.
pub(crate) fn evictable(value: Value<'_>) -> bool {
    matches!(
        Basic::of(value),
        Basic::Boolean | Basic::Null | Basic::Nil | Basic::None | Basic::Void | Basic::Number | Basic::Char | Basic::String | Basic::Symbol
    )
}

/// The keys of the plain values that a cache holds, oldest first. `slots` is a ring that grows to the limit, and `next` is
/// where the next key goes.
pub(crate) struct Ring<'gc> {
    pub(crate) slots: Option<Gc<'gc, objects::Vector>>,
    pub(crate) next: u64,
}

impl<'gc> Ring<'gc> {
    /// Adds `key`, and returns the oldest key once the ring holds `limit` keys. `limit` is neither `0` nor [`UNLIMITED`].
    pub(crate) fn push(&mut self, mc: &Mutation<'gc>, limit: u64, key: Value<'gc>) -> Result<Option<Value<'gc>>, Error> {
        let mut slots = match self.slots {
            Some(slots) => slots,
            None => objects::Vector::new(mc, FIRST_RING.min(limit) as usize, Value::BROKEN)?,
        };
        let held = slots.items(mc).len();
        if self.next as usize >= held {
            if (held as u64) < limit {
                // Growing copies every key, so it is charged as work. It happens only while the ring is below the limit.
                mc.spend_work(held as u64)?;
                let grown = objects::Vector::new(mc, (2 * held as u64).min(limit) as usize, Value::BROKEN)?;
                let old = slots.items(mc);
                let new = grown.items(mc);
                for position in 0..held {
                    new.set(mc, position, old.get(position));
                }
                slots = grown;
            } else {
                self.next = 0;
            }
        }
        self.slots = Some(slots);
        let items = slots.items(mc);
        let position = self.next as usize;
        let oldest = items.get(position);
        items.set(mc, position, key);
        self.next += 1;
        if oldest == Value::BROKEN {
            Ok(None)
        } else {
            Ok(Some(oldest))
        }
    }
}
