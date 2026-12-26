//! Makes the table that says where the operations of a function are in the source. See [`LiteSites`].

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_wasm_layout::lite::{LiteInlined, LiteSite, LiteSites};

use crate::front::hash::HashMap;
use crate::front::ir::Origins;
use crate::front::{CompileError, Position};

/// The units of compile work that a row or an inlined call costs.
const ROW_WORK: u64 = 16;

/// A position whose source is a value of the table.
#[derive(Clone, Copy)]
struct Place {
    source: u16,
    offset: u32,
}

/// The table of one function while it is made.
pub(super) struct SiteTable<'a, 'gc> {
    origins: &'a Origins<'gc>,
    /// The names and sources, each one once.
    pub(super) values: Vec<Value<'gc>>,
    numbers: HashMap<u64, u16>,
    /// The definition of the function.
    own: Place,
    inlined: Vec<LiteInlined>,
    /// The number in the table of each inlined call of `origins` met so far.
    known: HashMap<u32, u16>,
}

impl<'a, 'gc> SiteTable<'a, 'gc> {
    /// Starts the table of the function of lambda `lambda`, or of a top-level form.
    pub(super) fn new(origins: &'a Origins<'gc>, lambda: Option<u32>) -> Self {
        let described = lambda.map(|lambda| origins.get(lambda)).unwrap_or_default();
        let name = match lambda {
            Some(_) => described.name.unwrap_or(Value::FALSE),
            None => Value::VOID,
        };
        let (source, offset) = described.at.map_or((Value::FALSE, 0), |at| (at.source, at.offset));
        // The first two values have fixed positions. They can be the same value.
        let mut numbers = HashMap::default();
        numbers.insert(name.to_bits(), LiteSites::NAME);
        numbers.insert(source.to_bits(), LiteSites::SOURCE);
        let own = Place { source: LiteSites::SOURCE, offset };
        Self { origins, values: vec![name, source], numbers, own, inlined: Vec::new(), known: HashMap::default() }
    }

    /// Makes the table for the sites `starts`: the first operation of each range, and the number of its site in `origins`. The values
    /// will start at item `first` of the code.
    pub(super) fn finish(&mut self, mc: &Mutation<'gc>, first: usize, starts: &[(u32, u32)]) -> Result<LiteSites, CompileError> {
        mc.spend_work((starts.len() as u64).saturating_mul(ROW_WORK))?;
        let mut rows = Vec::with_capacity(starts.len());
        for &(start, site) in starts {
            let (mut place, mut inlined) = (self.own, 0);
            if let Some(site) = self.origins.sites.get(site) {
                place = self.place(site.at)?;
                inlined = self.call(mc, site.inlined)?;
            }
            rows.push(LiteSite { start, offset: place.offset, source: place.source, inlined });
        }
        let values = u32::try_from(first).map_err(|_| CompileError::TooLarge)?;
        Ok(LiteSites { values, offset: self.own.offset, rows: rows.into(), inlined: std::mem::take(&mut self.inlined).into() })
    }

    fn value(&mut self, value: Value<'gc>) -> Result<u16, CompileError> {
        if let Some(&number) = self.numbers.get(&value.to_bits()) {
            return Ok(number);
        }
        let number = u16::try_from(self.values.len()).map_err(|_| CompileError::TooLarge)?;
        self.values.push(value);
        self.numbers.insert(value.to_bits(), number);
        Ok(number)
    }

    fn place(&mut self, at: Position<'gc>) -> Result<Place, CompileError> {
        Ok(Place { source: self.value(at.source)?, offset: at.offset })
    }

    /// Returns the number in the table of inlined call `call` of `origins`, and adds it and those around it at their first use. Returns 0
    /// if there is no such call, or if the table is full. The operations then count as code of the function itself.
    fn call(&mut self, mc: &Mutation<'gc>, call: u32) -> Result<u16, CompileError> {
        let origins = self.origins;
        // The calls that the table does not have yet, from the inside out.
        let mut missing = Vec::new();
        let mut next = call;
        let mut outer = 0;
        while let Some(scope) = (next as usize).checked_sub(1).and_then(|index| origins.sites.inlined.get(index)) {
            if let Some(&number) = self.known.get(&next) {
                outer = number;
                break;
            }
            // An inlined call has a higher number than the call around it. A call that breaks this rule ends the walk.
            let around = origins.sites.get(scope.call).filter(|site| site.inlined < next);
            missing.push((next, scope.name, around));
            let Some(around) = around else { break };
            next = around.inlined;
        }
        mc.spend_work((missing.len() as u64).saturating_mul(ROW_WORK))?;
        for (number, name, around) in missing.into_iter().rev() {
            let Ok(added) = u16::try_from(self.inlined.len() + 1) else { return Ok(0) };
            let place = match around {
                Some(around) => self.place(around.at)?,
                None => self.own,
            };
            let name = self.value(name)?;
            self.inlined.push(LiteInlined { offset: place.offset, name, source: place.source, outer });
            self.known.insert(number, added);
            outer = added;
        }
        Ok(outer)
    }
}
