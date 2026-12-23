//! Error objects made by the host. See `docs/wasm-abi/exports.md`, section 5.16.

use ragwort_wasm_engine::layout::{VALUE_FALSE, VALUE_NULL, VALUE_VOID};

use crate::host::base::{Export, Slot, Word};
use crate::host::{Fault, Host, Root};

include!(concat!(env!("OUT_DIR"), "/error_kinds.rs"));

/// A call of the host in the traceback of an error object. See [`Host::new_error`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TraceCall<'a> {
    /// The name of the procedure. A report shows `(anonymous)` without one.
    pub procedure: Option<&'a str>,
    pub file: Option<&'a str>,
    /// The line in `file`, from 1. A report does not show it without a file.
    pub line: Option<u32>,
}

impl Host<'_> {
    /// Returns a new error object, which is not raised. [`Host::resume_error`] raises it in a program. May collect.
    ///
    /// A program reads it with `error-object-kind`, `error-object-message` and `error-object-irritants`. Without a `message`, its
    /// report has the words of the kind, such as "value out of range", and `error-object-message` returns void. `irritants` are the
    /// values that the error is about.
    ///
    /// `calls` are the calls of the host that led to the error, innermost first. The traceback shows them before the calls of the
    /// program, which the first raise adds. It has at most 64 calls in all, so it leaves out any that come later.
    ///
    /// Fails with [`Fault::OutOfRange`] in these cases:
    /// - `kind` ends a program, so no guard ever sees it: `Malformed`, `OutOfMemory`, `Finished`, `OutOfFuel` or `Cancelled`.
    /// - One of the first 64 `calls` has a name of more than 4,096 bytes, or the line 0.
    ///
    /// ```
    /// use ragwort::host::{ErrorKind, Fault, Host, Resumed, Root, TraceCall};
    ///
    /// /// Raises an error where the program on `co` waits for the answer from `url`.
    /// fn time_out(host: &mut Host<'_>, co: &Root, url: &str) -> Result<Resumed, Fault> {
    ///     let url = host.push_string(url)?;
    ///     let calls = [TraceCall { procedure: Some("fetch"), file: Some(file!()), line: Some(line!()) }];
    ///     let error = host.new_error(ErrorKind::Error, Some("the request timed out"), &[url], &calls)?;
    ///     host.base_mut().pop_args(1)?;
    ///     host.resume_error(co, &error)
    /// }
    /// ```
    pub fn new_error(
        &mut self, kind: ErrorKind, message: Option<&str>, irritants: &[Slot], calls: &[TraceCall<'_>],
    ) -> Result<Root, Fault> {
        let top = self.base.stack_top()?;
        let error = self.new_error_above(kind, message, irritants, calls).and_then(|error| self.root_slot(error));
        let popped = self.base.pop_to(top);
        let error = error?;
        popped?;
        Ok(error)
    }

    /// Pushes the error object that [`Host::new_error`] makes, and returns its slot. Leaves what it is made from on the stack below it.
    pub fn new_error_above(
        &mut self, kind: ErrorKind, message: Option<&str>, irritants: &[Slot], calls: &[TraceCall<'_>],
    ) -> Result<Slot, Fault> {
        let message = match message {
            Some(message) => self.push_string(message)?,
            None => self.base.push_args(&[Word::from_bits(VALUE_VOID)])?,
        };
        let irritants = self.push_list(irritants)?;
        let mut shown = Vec::with_capacity(calls.len());
        for call in calls {
            shown.push(self.push_trace_call(call)?);
        }
        let calls = self.push_list(&shown)?;
        let message = self.base.slot(message)?.word().bits();
        let irritants = self.base.slot(irritants)?.word().bits();
        let calls = self.base.slot(calls)?.word().bits();
        let error = self.base.call_value(Export::MakeErrorObject, &[kind as u64, message, irritants, calls])?.word();
        self.base.push_args(&[error])
    }

    /// Pushes `call` as the list `(name file line)`, with `#f` for each part that it does not have. Leaves the parts on the stack.
    fn push_trace_call(&mut self, call: &TraceCall<'_>) -> Result<Slot, Fault> {
        let missing = Word::from_bits(VALUE_FALSE);
        let procedure = match call.procedure {
            Some(name) => self.push_symbol(name)?,
            None => self.base.push_args(&[missing])?,
        };
        let file = match call.file {
            Some(name) => self.push_string(name)?,
            None => self.base.push_args(&[missing])?,
        };
        let line = match call.line {
            Some(line) => self.base.push_args(&[Word::from_u32(line)])?,
            None => self.base.push_args(&[missing])?,
        };
        self.push_list(&[procedure, file, line])
    }

    /// Pushes a list of the values at `items`. Leaves the shorter lists that it is built from on the stack.
    fn push_list(&mut self, items: &[Slot]) -> Result<Slot, Fault> {
        let mut list = self.base.push_args(&[Word::from_bits(VALUE_NULL)])?;
        for item in items.iter().rev() {
            list = self.push_cons(*item, list)?;
        }
        Ok(list)
    }
}
