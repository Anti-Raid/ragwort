//! Short intrinsics that run without the accounting of [`Machine::intrinsic`].

use ragwort_common_types::string::{self, Strings};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::table::Tables;
use ragwort_common_types::vector::Vectors;

use super::*;

impl<'gc> Machine<'_, 'gc> {
    /// Returns the result of `intrinsic` on `args` in its common cases, or `None` for [`Machine::intrinsic`] to run it. A case that fails
    /// has changed nothing, so the intrinsic can run again and make the error.
    #[inline]
    pub(super) fn direct(&self, intrinsic: Intrinsic, args: &[Value<'gc>]) -> Option<Value<'gc>> {
        let mc = self.mc;
        Some(match (intrinsic, args) {
            (Intrinsic::Quotient, &[left, right]) => Value::fixnum(left.as_fixnum()?.checked_div(right.as_fixnum()?)?)?,
            (Intrinsic::Remainder, &[left, right]) => Value::fixnum(left.as_fixnum()?.checked_rem(right.as_fixnum()?)?)?,
            (Intrinsic::Modulo, &[left, right]) => {
                let (left, right) = (left.as_fixnum()?, right.as_fixnum()?);
                let remainder = left.checked_rem(right)?;
                if remainder != 0 && (remainder < 0) != (right < 0) {
                    Value::fixnum(remainder + right)?
                } else {
                    Value::fixnum(remainder)?
                }
            }
            (Intrinsic::BitwiseAnd, &[left, right]) => Value::fixnum(left.as_fixnum()? & right.as_fixnum()?)?,
            (Intrinsic::BitwiseIor, &[left, right]) => Value::fixnum(left.as_fixnum()? | right.as_fixnum()?)?,
            (Intrinsic::BitwiseXor, &[left, right]) => Value::fixnum(left.as_fixnum()? ^ right.as_fixnum()?)?,
            (Intrinsic::ArithmeticShift, &[number, count]) => {
                let (number, count) = (number.as_fixnum()?, count.as_fixnum()?);
                if count <= 0 {
                    Value::fixnum(number >> count.max(-63).unsigned_abs())?
                } else {
                    let count = u32::try_from(count).ok().filter(|&count| count < 62)?;
                    let shifted = number << count;
                    Value::fixnum(shifted).filter(|_| shifted >> count == number)?
                }
            }
            (Intrinsic::Max, &[left, right]) if left.is_fixnum() && right.is_fixnum() => Value::fixnum(left.as_fixnum()?.max(right.as_fixnum()?))?,
            (Intrinsic::Min, &[left, right]) if left.is_fixnum() && right.is_fixnum() => Value::fixnum(left.as_fixnum()?.min(right.as_fixnum()?))?,
            (Intrinsic::Max | Intrinsic::Min, &[left, right]) => {
                let (left, right) = self.floats(left, right)?;
                if left.is_nan() || right.is_nan() {
                    return None;
                }
                // The first of two equal numbers counts.
                if (intrinsic == Intrinsic::Max && right > left) || (intrinsic == Intrinsic::Min && right < left) {
                    Value::flonum(mc, right).ok()?
                } else {
                    Value::flonum(mc, left).ok()?
                }
            }
            (Intrinsic::Add, &[first, second, third]) => {
                let (first, second) = self.floats(first, second)?;
                Value::flonum(mc, first + second + self.float(third)?).ok()?
            }
            (Intrinsic::Sub, &[number]) if !number.is_fixnum() => Value::flonum(mc, -number.as_flonum(mc)?).ok()?,
            (Intrinsic::Abs, &[number]) if number.is_fixnum() => Value::fixnum(number.as_fixnum()?.abs())?,
            (Intrinsic::Floor | Intrinsic::Ceiling | Intrinsic::Truncate | Intrinsic::Round | Intrinsic::Exact, &[number]) if number.is_fixnum() => number,
            (Intrinsic::Abs | Intrinsic::Sqrt | Intrinsic::Floor | Intrinsic::Ceiling | Intrinsic::Truncate | Intrinsic::Round | Intrinsic::Exact | Intrinsic::Inexact, &[number]) => {
                self.float_function(intrinsic, number)?
            }
            (Intrinsic::CharEq, &[left, right]) => Value::boolean(left.as_char()? == right.as_char()?),
            (Intrinsic::CharToInteger, &[character]) => Value::fixnum(i64::from(u32::from(character.as_char()?)))?,
            (Intrinsic::StringLength, &[text]) => {
                let strings = Strings::new(mc);
                Value::fixnum(string::len(&strings, strings.string(text)?) as i64)?
            }
            (Intrinsic::StringEq, &[left, right]) => {
                let strings = Strings::new(mc);
                let (left, right) = (strings.string(left)?, strings.string(right)?);
                mc.spend_work(string::len(&strings, left).min(string::len(&strings, right)) as u64).ok()?;
                Value::boolean(string::equal(&strings, left, right).ok()?)
            }
            (Intrinsic::Eqv | Intrinsic::Equal, &[left, right]) => Value::boolean(Self::same(left, right)?),
            (Intrinsic::StringRef, &[text, index]) => {
                let strings = Strings::new(mc);
                let index = usize::try_from(index.as_fixnum()?).ok()?;
                Value::char(string::char_at(&strings, strings.string(text)?, index).ok()?)
            }
            (Intrinsic::Length, &[list]) => Value::fixnum(i64::try_from(Pairs::new(mc).list_len(list)?).ok()?)?,
            (Intrinsic::TableLength, &[table]) => Value::fixnum(Table::of(table)?.len(mc) as i64)?,
            (Intrinsic::TableRef, &[table, key, default]) => self.searched(table, key)?.unwrap_or(default),
            (Intrinsic::TableRef, &[table, key]) => self.read_key(table, key)?,
            (Intrinsic::TableHas, &[table, key]) => Value::boolean(self.searched(table, key)?.is_some()),
            (Intrinsic::TableSet, &[table, key, value]) => self.write_key(table, key, value)?,
            (Intrinsic::SetTableMeta, &[table, meta]) => {
                Table::of(table)?.set_meta(mc, Some(Table::of(meta)?)).ok()?;
                Value::VOID
            }
            (Intrinsic::MakeVectorOf, items) => {
                let vector = Vectors::new(mc).make(items.len(), Value::VOID).ok()?;
                for (index, &item) in items.iter().enumerate() {
                    vector.items(mc).set(mc, index, item);
                }
                vector.value(mc)
            }
            (Intrinsic::MakeBox, &[value]) => Value::object(mc, objects::Box::new(mc, value).ok()?),
            (Intrinsic::MakeShapedTable | Intrinsic::MakeCheckedTable, [kind, values @ ..]) => {
                let shape = intrinsic.makes_table_of(mc, *kind, values.len())?;
                Tables::new(mc).literal(shape, values.iter().map(|value| Some(*value))).ok()?.value(mc)
            }
            _ => return None,
        })
    }

    /// Returns the result of an intrinsic on one flonum, or on a fixnum for `inexact`, or `None` if it is no real number or no short computation.
    fn float_function(&self, intrinsic: Intrinsic, number: Value<'gc>) -> Option<Value<'gc>> {
        if intrinsic == Intrinsic::Inexact
            && let Some(integer) = number.as_fixnum()
        {
            return Value::flonum(self.mc, integer as f64).ok();
        }
        let float = number.as_flonum(self.mc)?;
        let result = match intrinsic {
            Intrinsic::Abs => float.abs(),
            Intrinsic::Sqrt if float >= 0.0 => float.sqrt(),
            Intrinsic::Floor => float.floor(),
            Intrinsic::Ceiling => float.ceil(),
            Intrinsic::Truncate => float.trunc(),
            Intrinsic::Round => float.round_ties_even(),
            Intrinsic::Exact if float.trunc() == float && float.abs() < (1_i64 << 62) as f64 => return Value::fixnum(float as i64),
            Intrinsic::Inexact => float,
            _ => return None,
        };
        Value::flonum(self.mc, result).ok()
    }

    /// Returns whether `left` and `right` are the same by `eqv?` and `equal?`, or `None` if their words do not tell.
    #[inline]
    pub(super) fn same(left: Value<'gc>, right: Value<'gc>) -> Option<bool> {
        if left == right {
            return Some(true);
        }
        for value in [left, right] {
            // Two different words with one of these are never the same.
            if value.is_fixnum() || value.as_char().is_some() || Symbol::of(value).is_some() {
                return Some(false);
            }
        }
        None
    }

    /// Reads `key`, which no cell remembers, from `table`.
    #[inline(never)]
    pub(super) fn keyed_get(&mut self, table: Value<'gc>, key: Value<'gc>) -> Run<'gc, Value<'gc>> {
        match self.read_key(table, key) {
            Some(value) => Ok(value),
            None => self.intrinsic(Intrinsic::TableRef, &[table, key]),
        }
    }

    /// Writes `value` to `key`, which no cell remembers, in `table`.
    #[inline(never)]
    pub(super) fn keyed_set(&mut self, table: Value<'gc>, key: Value<'gc>, value: Value<'gc>) -> Run<'gc, ()> {
        if self.write_key(table, key, value).is_none() {
            self.intrinsic(Intrinsic::TableSet, &[table, key, value])?;
        }
        Ok(())
    }

    /// Returns the value of `key` in `table`, or `None` if the intrinsic has to run.
    #[inline]
    pub(super) fn read_key(&self, table: Value<'gc>, key: Value<'gc>) -> Option<Value<'gc>> {
        match self.searched(table, key)? {
            Some(value) => Some(value),
            None if Table::of(table)?.is_strict(self.mc) => None,
            None => Some(Value::NIL),
        }
    }

    /// Writes `value` to `key` in `table` and returns void, or returns `None` if the intrinsic has to run.
    #[inline]
    pub(super) fn write_key(&self, table: Value<'gc>, key: Value<'gc>, value: Value<'gc>) -> Option<Value<'gc>> {
        self.searchable(table, key)?.set(self.mc, key, value).ok()?;
        Some(Value::VOID)
    }

    /// Searches `table` for `key`. Returns `None` if [`Machine::searchable`] does.
    pub(super) fn searched(&self, table: Value<'gc>, key: Value<'gc>) -> Option<Option<Value<'gc>>> {
        self.searchable(table, key)?.get(self.mc, key).ok()
    }

    /// Returns `table` after paying for a search for `key`, or `None` if the table has to build its index again first.
    fn searchable(&self, table: Value<'gc>, key: Value<'gc>) -> Option<Table<'gc>> {
        let table = Table::of(table)?;
        if table.is_stale(self.mc) {
            return None;
        }
        let strings = Strings::new(self.mc);
        if let Some(text) = strings.string(key) {
            self.mc.spend_work(string::len(&strings, text) as u64).ok()?;
        }
        Some(table)
    }
}
