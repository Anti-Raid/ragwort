//! How a bytecode frame that waits for a call goes on in compiled code.
//!
//! A frame holds the registers of its function, and a record of compiled code holds the values that the rest of the function reads. The
//! compiled function has the calls of the bytecode, so a frame that waits for one of them can become the record of the same call. For each
//! such call, a table says which function the record resumes in and where the frame has the values. A call that the compiler left out, or
//! that needs a value which the frame does not have, is not in the table. A frame that waits for it goes on as bytecode.

use ragwort_common_types::bytevector::{AnyBytevector, Bytevectors};
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::vector::{Vector, Vectors};

use crate::front::CompileError;
use crate::wasm::codegen::{Handover, Origin};

/// The items of a table: the table slot of the form's body, the rows, and then the constants.
const BODY: usize = 0;
const ROWS: usize = 1;
const CONSTANTS: usize = 2;

/// The rows are numbers of 16 bits. A row has the operation after the call in two of them, the low half first, then the resume function, counted from the form's
/// body, and the number of the values. The rest are the values: the top bits say what a number stands for.
const REGISTER: u16 = 0;
const UPVALUE: u16 = 1 << 14;
const CONSTANT: u16 = 2 << 14;
const KIND: u16 = 3 << 14;
const ROW_HEAD: usize = 4;

/// The table of a function.
#[derive(Clone, Copy)]
pub struct Handovers<'gc>(Vector<'gc>);

/// Where a waiting frame has a value for its record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Held<'gc> {
    /// In this register, counted from the closure, which comes before the first one.
    Register(usize),
    /// In this captured variable of the closure.
    Upvalue(usize),
    Constant(Value<'gc>),
}

/// What a waiting frame becomes.
pub struct Found<'gc> {
    /// The table slot of the function that the record resumes in.
    pub resume: u32,
    /// The values of the record after its header.
    pub values: Vec<Held<'gc>>,
}

impl<'gc> Handovers<'gc> {
    /// Returns the table that has `calls`, or `None` if it would be empty.
    pub(super) fn new<'c>(mc: &Mutation<'gc>, calls: impl Iterator<Item = &'c Handover<'gc>>) -> Result<Option<Self>, CompileError>
    where
        'gc: 'c,
    {
        let (mut rows, mut constants) = (Vec::new(), Vec::new());
        for call in calls {
            let start = (rows.len(), constants.len());
            if Self::row(call, &mut rows, &mut constants).is_none() {
                rows.truncate(start.0);
                constants.truncate(start.1);
            }
        }
        if rows.is_empty() {
            return Ok(None);
        }
        mc.spend_work((rows.len() + constants.len()) as u64)?;
        let mut bytes = Vec::with_capacity(2 * rows.len());
        for number in rows {
            bytes.extend(number.to_le_bytes());
        }
        let rows = Bytevectors::new(mc).immutable_from_slice(&bytes).map_err(|_| CompileError::OutOfMemory)?;
        let mut items = vec![Value::FALSE, rows.value(mc)];
        items.append(&mut constants);
        Ok(Some(Handovers(Vectors::new(mc).from_slice(&items).map_err(|_| CompileError::OutOfMemory)?)))
    }

    /// Adds the row of `call`. Returns `None` if a number does not fit.
    fn row(call: &Handover<'gc>, rows: &mut Vec<u16>, constants: &mut Vec<Value<'gc>>) -> Option<()> {
        rows.extend([call.next as u16, (call.next >> 16) as u16, u16::try_from(call.resume).ok()?, u16::try_from(call.values.len()).ok()?]);
        for value in &call.values {
            let (kind, number) = match *value {
                Origin::This => (REGISTER, 0),
                Origin::Register(register) => (REGISTER, register as usize + 1),
                Origin::Upvalue(index) => (UPVALUE, index as usize),
                Origin::Constant(value) => {
                    constants.push(value);
                    (CONSTANT, constants.len() - 1)
                }
            };
            rows.push(kind | u16::try_from(number).ok().filter(|number| number & KIND == 0)?);
        }
        Some(())
    }

    /// Returns the table that [`Handovers::value`] returned as `value`, or `None` for `#f`.
    pub fn from_value(value: Value<'gc>) -> Option<Self> {
        Vector::of(value).map(Handovers)
    }

    pub fn value(self, mc: &Mutation<'gc>) -> Value<'gc> {
        self.0.value(mc)
    }

    /// Notes that the body of the form is in slot `body` of the function table.
    pub fn link(self, mc: &Mutation<'gc>, body: u32) {
        if let Some(body) = Value::fixnum(i64::from(body)) {
            self.0.items(mc).set(mc, BODY, body);
        }
    }

    /// Returns what a frame becomes that goes on with operation `next` after its call, or `None` if it has to stay as it is.
    pub fn find(self, mc: &Mutation<'gc>, next: u32) -> Result<Option<Found<'gc>>, CompileError> {
        let items = self.0.items(mc);
        let Some(body) = items.get(BODY).as_fixnum().and_then(|body| u32::try_from(body).ok()) else { return Ok(None) };
        let Some(rows) = AnyBytevector::of(items.get(ROWS)) else { return Ok(None) };
        mc.spend_work(rows.len(mc) as u64 / 16 + 1)?;
        let bytes = rows.bytes(mc, 0, rows.len(mc));
        let mut rest = bytes.as_chunks::<2>().0;
        while let Some((head, after)) = rest.split_first_chunk::<ROW_HEAD>() {
            let [low, high, resume, count] = head.map(u16::from_le_bytes);
            let Some((values, others)) = after.split_at_checked(usize::from(count)) else { return Ok(None) };
            rest = others;
            if u32::from(low) | u32::from(high) << 16 != next {
                continue;
            }
            let mut found = Found { resume: body + u32::from(resume), values: Vec::with_capacity(values.len()) };
            for value in values {
                let value = u16::from_le_bytes(*value);
                let number = usize::from(value & !KIND);
                found.values.push(match value & KIND {
                    REGISTER => Held::Register(number),
                    UPVALUE => Held::Upvalue(number),
                    _ => Held::Constant(items.get(CONSTANTS + number)),
                });
            }
            return Ok(Some(found));
        }
        Ok(None)
    }
}
