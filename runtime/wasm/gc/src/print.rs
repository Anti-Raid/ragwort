//! The printer of the runtime: the Scheme printer of `ragwort-printer-scheme`, written for compiled code
//! ([`WasmCode`]). It is the arena's printer, so `to-string` and interpolated strings write values with it, and hosts print
//! values and render raised errors with `gch_print` and `gch_render_error`. See
//! `docs/wasm-abi/values-and-errors.md`, section 2.

use ragwort_common_core::PrinterDef;
use ragwort_common_core::report::Report;
use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::string::{self, Strings};
use ragwort_printer_scheme::{Mode, PrintError};
use ragwort_wasm_layout::{PRINT_DISPLAY, PRINT_WRITE};

use crate::coroutines::records::debug::WasmCode;
use crate::{ERR_INVALID_ARG, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, code, with_mutation_u64};

/// The printer of Scheme for compiled code, which the runtime makes the arena's printer.
pub static PRINTER: PrinterDef = ragwort_printer_scheme::printer::<WasmCode>();

/// Returns `value` written as text, as `write` writes it for `mode` `print_mode.write` and as `display` does for
/// `print_mode.display`, in a new string. Each byte costs a unit of work.
///
/// Data that is shared without a cycle can be exponentially longer as text than in memory. So the text may only take the room
/// that [`Mutation::outside_room`] gives and the work left. Longer text fails with `ERR_OUT_OF_MEMORY` or `ERR_OUT_OF_WORK`.
pub fn print_value(value: u64, mode: u32) -> u64 {
    with_mutation_u64(|mc| {
        let mode = mode_of(mode)?;
        let room = mc.outside_room();
        let paid = usize::try_from(mc.work_left()).unwrap_or(usize::MAX);
        let limit = room.min(paid);
        let mut text = String::new();
        let printed = ragwort_printer_scheme::print_with(mc, WasmCode, Value::from_bits(value), mode, limit, &mut text);
        // Writing the text took work even if the print failed.
        mc.spend_work(text.len() as u64).map_err(|_| ERR_OUT_OF_WORK)?;
        if printed == Err(PrintError::TooLong) && limit == paid {
            return Err(ERR_OUT_OF_WORK);
        }
        printed.map_err(status_of)?;
        Ok(string::from_str(&Strings::new(mc), &text).map_err(code)?.value())
    })
}

/// Returns the text that a host shows for `raised`, a value that a program raised and nothing caught, in a new string: as
/// the VM renders it, `error:` and the message of an error object or `uncaught:` and any other value written, then one
/// line for each call of its traceback. That is `trace`, which the run returned beside `raised`, unless `raised` is an error object,
/// which holds its own. The value is written in at most `limit` bytes. Each byte costs a unit of work.
pub fn render_error(raised: u64, trace: u64, limit: u32) -> u64 {
    with_mutation_u64(|mc| {
        let report = Report::of(mc, WasmCode, Value::from_bits(raised), Value::from_bits(trace));
        let text = ragwort_printer_scheme::render_with(mc, WasmCode, &report, limit as usize);
        string_of(mc, &text)
    })
}

/// Returns the printer's mode of the `print_mode` number `mode`.
fn mode_of(mode: u32) -> Result<Mode, i32> {
    if mode == PRINT_WRITE {
        Ok(Mode::Write)
    } else if mode == PRINT_DISPLAY {
        Ok(Mode::Display)
    } else {
        Err(ERR_INVALID_ARG)
    }
}

/// Returns the status of a print that failed.
fn status_of(error: PrintError) -> i32 {
    match error {
        PrintError::TooLong => ERR_OUT_OF_MEMORY,
        PrintError::Arena(ragwort_common_types::Error::OutOfWork) => ERR_OUT_OF_WORK,
        PrintError::Arena(_) => ERR_OUT_OF_MEMORY,
    }
}

/// Makes a string of `text`, charging a unit of work for each of its bytes.
fn string_of<'gc>(mc: &Mutation<'gc>, text: &str) -> Result<Value<'gc>, i32> {
    mc.spend_work(text.len() as u64).map_err(|_| ERR_OUT_OF_WORK)?;
    Ok(string::from_str(&Strings::new(mc), text).map_err(code)?.value())
}
