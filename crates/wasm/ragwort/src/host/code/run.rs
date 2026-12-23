//! Running compiled code until it ends. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15, and
//! `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.

use ragwort_wasm_engine::layout::{ERROR_SENTINEL, PAUSE_NOW, STATUS_PAUSED, STATUS_RAISED, VALUE_VALUES, VALUE_VOID};
use ragwort_wasm_engine::{Access, Engine};

use crate::host::Fault;
use crate::host::base::{Addresses, BaseHost, Export, Word, records};

/// The most units of work that a run does between two pauses. The collector can only do its work at a pause.
const SLICE: u64 = 1 << 26;

/// How a run ended.
pub enum Ended {
    Returned(Word),
    Raised(Word),
}

/// A run of compiled code inside an export of the runtime.
pub struct Run<'r, 'c, E: Engine + 'c> {
    runtime: &'r mut E::Cx<'c>,
    addresses: Addresses,
    support: &'r E::Code,
}

impl<'r, 'c, E: Engine + 'c> Run<'r, 'c, E> {
    /// Creates a run that enters through the functions of the support module `support`.
    pub fn new(runtime: &'r mut E::Cx<'c>, addresses: Addresses, support: &'r E::Code) -> Self {
        Self { runtime, addresses, support }
    }

    /// Calls the function `entry` of the support module with `args`, and goes on after each pause until the run ends.
    pub fn finish(mut self, entry: &str, args: &[u64]) -> Result<Ended, Fault> {
        let mut ended = self.enter(entry, args)?;
        loop {
            if let Some(ended) = ended {
                return Ok(ended);
            }
            // The step cannot end inside the export that started the run, so the collection runs in the step.
            self.host().call_status(Export::CollectInStep, &[])?;
            ended = self.enter("continue_run", &[])?;
        }
    }

    fn host(&mut self) -> BaseHost<'_> {
        BaseHost::new(self.runtime, self.addresses)
    }

    /// Runs compiled code until it ends or pauses. Returns `None` for a pause.
    fn enter(&mut self, entry: &str, args: &[u64]) -> Result<Option<Ended>, Fault> {
        let mut host = self.host();
        let pause_at = host.work_left()?.saturating_sub(SLICE);
        host.call_status(Export::SetPause, &[pause_at])?;
        let result = E::call_code(self.runtime, self.support, entry, args).map_err(BaseHost::trapped)?;
        if self.runtime.trapped().is_some() {
            return Err(Fault::Malformed);
        }
        if result == VALUE_VALUES {
            return Ok(Some(Ended::Returned(self.first_value()?)));
        }
        if result != ERROR_SENTINEL {
            return Ok(Some(Ended::Returned(Word::from_bits(result))));
        }

        let mut host = self.host();
        // The next export call clears the status, so it is read first.
        let status = host.last_status()?;
        let window = host.view_record::<records::Window>()?;
        match status {
            STATUS_RAISED => return Ok(Some(Ended::Raised(window.value().word()))),
            // Without a later pause point, only an allocation asks for a pause. Any other pause means that the work ran out.
            STATUS_PAUSED if pause_at > 0 || window.pause_at() == PAUSE_NOW => return Ok(None),
            _ => {}
        }
        host.call_status(Export::UnwindRun, &[])?;
        if status == STATUS_PAUSED {
            return Err(Fault::OutOfFuel);
        }
        Err(BaseHost::failed(status))
    }

    /// Returns the first of the returned values, for a caller that wants one, or `#<void>` if there is none. They lie above the used
    /// part of the stack until the next export call.
    fn first_value(&mut self) -> Result<Word, Fault> {
        let host = self.host();
        let window = host.view_record::<records::Window>()?;
        if window.count() == 0 {
            return Ok(Word::from_bits(VALUE_VOID));
        }
        Ok(Word::from_bits(host.view()?.word(u64::from(window.sp()))?))
    }
}
