//! Execution fuel. See [`Fuel`].

use ragwort_common_types::gc::Mutation;
use ragwort_common_types::gc::Value;

use crate::Fault;

/// Tracks remaining execution fuel for cooperative multitasking and bounded execution: calls and branches consume one unit from `run`, pausing execution when exhausted. Computationally heavy intrinsics deduct from `run` and then `rest`. Pausing execution (e.g. for GC step cycles) transfers remaining `run` fuel to `rest`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fuel {
    pub run: u64,
    pub rest: u64,
}

impl Fuel {
    /// Returns the total remaining execution fuel (`run + rest`), saturating on overflow.
    #[inline]
    pub fn left(self) -> u64 {
        self.run.saturating_add(self.rest)
    }

    /// Forces the virtual machine to pause at the next call or branch by moving all active `run` fuel into `rest`.
    #[inline]
    pub fn pause(&mut self) {
        (self.run, self.rest) = (0, self.left());
    }

    /// Returns newly allocated `value`, pausing the VM fuel budget if GC step thresholds have
    /// been reached so the execution step can yield and the garbage collector can proceed at the next
    /// call or jump boundary.
    #[inline(always)]
    pub fn made<'gc>(&mut self, mc: &Mutation<'gc>, value: Value<'gc>) -> Value<'gc> {
        if mc.step_due() {
            self.pause();
        }
        value
    }

    /// Returns how many bytes of text the remaining fuel covers (1 unit per 1,024 bytes).
    #[inline]
    pub fn bytes_left(self) -> u64 {
        self.left().saturating_mul(crate::equal::PER_FUEL)
    }

    /// Charges `work` units of work: a unit of fuel for each [`PER_FUEL`](crate::equal::PER_FUEL) units. What is left over
    /// counts against the work allowance, so that many small operations between two calls add up. See
    /// [`Mutation::spend_work`].
    #[inline]
    pub fn spend_work(&mut self, mc: &Mutation<'_>, work: u64) -> Result<(), Fault> {
        self.spend(work / crate::equal::PER_FUEL)?;
        mc.spend_work(work % crate::equal::PER_FUEL)?;
        Ok(())
    }

    /// Charges for writing `bytes` bytes of text.
    #[inline]
    pub fn spend_bytes(&mut self, mc: &Mutation<'_>, bytes: usize) -> Result<(), Fault> {
        self.spend_work(mc, bytes as u64)
    }

    /// Deducts `units` of fuel, consuming from `run` first and then `rest`. Returns [`Fault::OutOfFuel`] if the total remaining fuel is insufficient.
    #[inline]
    pub fn spend(&mut self, units: u64) -> Result<(), Fault> {
        let past = units.saturating_sub(self.run);
        if past > self.rest {
            return Err(Fault::OutOfFuel);
        }
        (self.run, self.rest) = (self.run - (units - past), self.rest - past);
        Ok(())
    }
}
