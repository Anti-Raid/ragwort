//! Pairs. They are immutable, as in Racket. Each pair stores the length of the list that starts
//! at it, so `length` and `list?` take constant time. An immutable pair cannot become part of a
//! cycle, so the stored length is always exact.

use crate::gc::{Arena, Gc, Mutation, OutOfMemory, Value};
use crate::objects::{self, Data, PairFields};

#[cfg(test)]
#[path = "tests/pair.rs"]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Pair<'gc>(Gc<'gc, objects::Pair>);

impl<'gc> Pair<'gc> {
    #[inline(always)]
    pub fn of(value: Value<'gc>) -> Option<Self> {
        match Data::of(value) {
            Some(Data::Pair(pair)) => Some(Self(pair)),
            _ => None,
        }
    }

    #[inline(always)]
    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        Value::object(mc, self.0)
    }

    #[inline(always)]
    pub fn head(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.0.head(mc)
    }

    #[inline(always)]
    pub fn tail(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.0.tail(mc)
    }

    /// Returns the length of the list that starts at this pair, or `None` if the chain of pairs
    /// does not end in `()`.
    #[inline(always)]
    pub fn list_len(self, mc: &Mutation<'gc>) -> Option<u64> {
        Some(u64::from(self.0.length(mc))).filter(|&length| length != 0)
    }
}

/// Pair operations for one mutation.
#[derive(Clone, Copy)]
pub struct Pairs<'a, 'gc> {
    mc: &'a Mutation<'gc>,
}

impl<'a, 'gc> Pairs<'a, 'gc> {
    /// Registers the internal pair object descriptor on `arena` so compiled code can allocate pairs inline before Rust does.
    pub fn register(arena: &mut Arena) -> Result<(), OutOfMemory> {
        arena.register::<objects::Pair>()
    }

    /// Returns the bytes that `count` new pairs take from the budget.
    pub const fn room(count: usize) -> usize {
        // A header, the head and the tail.
        crate::gc::room_for_words(count.saturating_mul(3))
    }

    #[inline(always)]
    pub fn new(mc: &'a Mutation<'gc>) -> Self {
        Self { mc }
    }

    #[inline(always)]
    pub fn pair(&self, value: Value<'gc>) -> Option<Pair<'gc>> {
        Pair::of(value)
    }

    #[inline(always)]
    pub fn cons(&self, head: Value<'gc>, tail: Value<'gc>) -> Result<Pair<'gc>, OutOfMemory> {
        Ok(Pair(objects::Pair::new(self.mc, head, tail, self.length_with(tail))?))
    }

    /// Returns the length that a pair with this `tail` stores: that of the list it starts, or 0 if it starts none.
    #[inline(always)]
    fn length_with(&self, tail: Value<'gc>) -> u32 {
        match Pair::of(tail) {
            Some(pair) => Self::one_longer(pair.0.length(self.mc)),
            None => u32::from(tail == Value::NULL),
        }
    }

    /// Returns the stored length of a pair whose tail is a pair with the stored length `length`.
    #[inline(always)]
    fn one_longer(length: u32) -> u32 {
        if length == 0 {
            0
        } else {
            length.saturating_add(1)
        }
    }

    /// Returns a list of `items`.
    pub fn list(&self, items: &[Value<'gc>]) -> Result<Value<'gc>, OutOfMemory> {
        self.list_with_tail(items.iter().copied(), Value::NULL)
    }

    /// Prepends `items`, in order, to a proper or dotted `tail`.
    pub fn list_with_tail<I>(&self, items: I, mut tail: Value<'gc>) -> Result<Value<'gc>, OutOfMemory>
    where
        I: IntoIterator<Item = Value<'gc>>,
        I::IntoIter: DoubleEndedIterator,
    {
        let mut length = self.length_with(tail);
        for head in items.into_iter().rev() {
            tail = Value::object(self.mc, objects::Pair::new(self.mc, head, tail, length)?);
            length = Self::one_longer(length);
        }
        Ok(tail)
    }

    /// Returns the length of `value` if it is a list. A list is `()` or a pair whose chain of pairs ends in `()`.
    #[inline(always)]
    pub fn list_len(&self, value: Value<'gc>) -> Option<u64> {
        match Pair::of(value) {
            Some(pair) => pair.list_len(self.mc),
            None => if value == Value::NULL {
                Some(0)
            } else {
                None
            },
        }
    }

    #[inline(always)]
    pub fn is_list(&self, value: Value<'gc>) -> bool {
        self.list_len(value).is_some()
    }

    /// Returns an iterator over the heads of the chain of pairs that starts at `value`. [`Elements::rest`] returns the value that follows the pairs yielded so far.
    pub fn elements(&self, value: Value<'gc>) -> Elements<'a, 'gc> {
        Elements { mc: self.mc, rest: value }
    }
}

/// An iterator over the heads of a chain of pairs, returned by [`Pairs::elements`].
pub struct Elements<'a, 'gc> {
    mc: &'a Mutation<'gc>,
    rest: Value<'gc>,
}

impl<'gc> Elements<'_, 'gc> {
    /// Returns the value that the iterator has not consumed yet: the tail of the last pair yielded. It is `()` once a proper list is exhausted.
    pub fn rest(&self) -> Value<'gc> {
        self.rest
    }
}

impl<'gc> Iterator for Elements<'_, 'gc> {
    type Item = Value<'gc>;

    fn next(&mut self) -> Option<Value<'gc>> {
        let pair = Pair::of(self.rest)?;
        self.rest = pair.tail(self.mc);
        Some(pair.head(self.mc))
    }
}
