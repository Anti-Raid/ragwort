//! Continuation marks. See `docs/split/internal/calling-convention-and-control.md`, "Continuation Marks".
//!
//! The marks in effect are a chain of [`WasmMark`]s. The marks whose key was made by `make-inherited-mark-key` are in a second chain
//! as well, with one mark for each key. Every mark has the inherited marks in effect at it, so a new coroutine gets them without a
//! search, and a read of an inherited key looks at no other mark.

use ragwort_common_core::equal::STEP_WORK;
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::symbol::Symbol;
use ragwort_wasm_layout::objects::{WasmMark, WasmMarkFields};

use crate::{ERR_TYPE, code, note_allocated};

#[cfg(test)]
#[path = "tests/marks.rs"]
mod tests;

/// Bytes assumed for each mark that is made.
const MADE: usize = 64;

/// The marks in effect at one point of a program, innermost first: a [`WasmMark`], or the empty list if there are none.
#[derive(Clone, Copy, PartialEq)]
pub struct Marks<'gc>(Value<'gc>);

impl<'gc> Marks<'gc> {
    pub const NONE: Self = Self(Value::NULL);

    pub fn from_bits(bits: u64) -> Self {
        Self(Value::from_bits(bits))
    }

    pub fn value(self) -> Value<'gc> {
        self.0
    }

    fn first(self, mc: &Mutation<'gc>) -> Result<Option<Gc<'gc, WasmMark>>, i32> {
        if self == Self::NONE {
            return Ok(None);
        }
        self.0.downcast::<WasmMark>(mc).map(Some).ok_or(ERR_TYPE)
    }

    /// Returns the inherited marks in effect, at most one for each key. All marks of the chain are inherited ones.
    pub fn inherited(self, mc: &Mutation<'gc>) -> Result<Self, i32> {
        let Some(mark) = self.first(mc)? else { return Ok(Self::NONE) };
        let inherited = mark.inherited(mc);
        if inherited == Value::FALSE {
            return Ok(self);
        }
        Ok(Self(inherited))
    }

    /// Returns the value of the innermost mark for `key`.
    pub fn get(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, i32> {
        let mut at = self;
        if Self::is_inherited(mc, key) {
            at = self.inherited(mc)?;
        }
        while let Some(mark) = at.first(mc)? {
            if mark.key(mc) == key {
                return Ok(Some(mark.value(mc)));
            }
            mc.spend_work(STEP_WORK).map_err(code)?;
            at = Self(mark.next(mc));
        }
        Ok(None)
    }

    /// Returns these marks with `value` for `key`. `under` is the part of them that does not belong to the running frame. A mark for
    /// `key` above it is replaced.
    pub fn set(self, mc: &Mutation<'gc>, under: Self, key: Value<'gc>, value: Value<'gc>) -> Result<Self, i32> {
        let mut above: Vec<Gc<'gc, WasmMark>> = Vec::new();
        let mut at = self;
        while at != under {
            let mark = at.first(mc)?.ok_or(ERR_TYPE)?;
            mc.spend_work(1).map_err(code)?;
            at = Self(mark.next(mc));
            if mark.key(mc) == key {
                let mut made = at.push(mc, key, value)?;
                for mark in above.into_iter().rev() {
                    made = made.push(mc, mark.key(mc), mark.value(mc))?;
                }
                return Ok(made);
            }
            above.push(mark);
        }
        self.push(mc, key, value)
    }

    fn push(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>) -> Result<Self, i32> {
        let inherited = self.inherited(mc)?;
        if !Self::is_inherited(mc, key) {
            return self.link(mc, key, value, inherited.0);
        }
        let others = inherited.without(mc, key)?;
        if others == self {
            // The new mark and the ones below it are exactly the inherited marks, so one chain serves as both.
            return self.link(mc, key, value, Value::FALSE);
        }
        let inherited = others.link(mc, key, value, Value::FALSE)?;
        self.link(mc, key, value, inherited.0)
    }

    /// Returns these inherited marks without the one for `key`.
    fn without(self, mc: &Mutation<'gc>, key: Value<'gc>) -> Result<Self, i32> {
        let mut above: Vec<Gc<'gc, WasmMark>> = Vec::new();
        let mut at = self;
        while let Some(mark) = at.first(mc)? {
            mc.spend_work(1).map_err(code)?;
            at = Self(mark.next(mc));
            if mark.key(mc) == key {
                for mark in above.into_iter().rev() {
                    at = at.link(mc, mark.key(mc), mark.value(mc), Value::FALSE)?;
                }
                return Ok(at);
            }
            above.push(mark);
        }
        Ok(self)
    }

    fn link(self, mc: &Mutation<'gc>, key: Value<'gc>, value: Value<'gc>, inherited: Value<'gc>) -> Result<Self, i32> {
        note_allocated(MADE);
        let mark = WasmMark::new(mc, key, value, self.0, inherited).map_err(code)?;
        Ok(Self(Value::object(mc, mark)))
    }

    fn is_inherited(mc: &Mutation<'gc>, key: Value<'gc>) -> bool {
        Symbol::of(key).is_some_and(|key| key.is_inherited(mc))
    }
}
