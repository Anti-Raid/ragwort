//! The import `ragwort.host_code`, which runs compiled code for an export of the runtime: an export that calls procedures,
//! such as an expander's calls of macro transformers, runs each one through it. See `ABI.md`, section 4.19.
//!
//! The export released the runtime first, so the exports that the host calls here, and those that the procedure calls, run
//! nested in it. None of them collects.

use std::cell::RefCell;
use std::rc::Rc;

use ragwort_common_core::Fault;
use ragwort_common_front::Ran;
use ragwort_common_types::gc::Value;
use ragwort_wasm_layout::{ERR_BUSY, ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK};

use crate::backend::Wasm;
use crate::cx::Calls;
use crate::engine::{Access, Engine, Export};
use crate::program::{Links, enter_run};
use crate::state::HostState;

/// The operation that calls a procedure.
const CALL: u32 = 0;

/// What a call answers when the procedure returned.
const RETURNED: i32 = 0;
/// What a call answers when the procedure raised.
const RAISED: i32 = 1;

/// Runs operation `op` of the import `ragwort.host_code` on `runtime`, whose host state is `state` and whose links are
/// `links`. The only operation, `0`, calls the procedure `a` with the items of the list `b` and runs it to completion. It
/// writes the value that the procedure returned or raised to the `u64` at `exchange`, and answers `0` if it returned or `1`
/// if it raised. A failure answers a negated status: `ERR_BUSY` while compiled code runs or the host holds `state`,
/// `ERR_OUT_OF_WORK` once the work allowance is spent, and `ERR_INVALID_ARG` if the procedure yielded.
pub fn host_code<E: Engine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, op: u32, a: u64, b: u64, exchange: u32) -> i32 {
    if op != CALL {
        return -ERR_INVALID_ARG;
    }
    match call::<E>(runtime, state, links, a, b) {
        Ok((status, value)) => match runtime.write(exchange, &value.to_le_bytes()) {
            Ok(()) => status,
            Err(_) => -ERR_INVALID_ARG,
        },
        Err(status) => -status,
    }
}

/// Calls `procedure` with the items of the list `args` in a coroutine of its own, and returns what [`host_code`] answers with
/// the value, or the status of its failure.
fn call<E: Engine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, procedure: u64, args: u64) -> Result<(i32, u64), i32> {
    let Some(support) = links.support() else { return Err(ERR_NOT_INITIALIZED) };
    let (coroutine, val, list) = {
        let Ok(mut held) = state.try_borrow_mut() else { return Err(ERR_BUSY) };
        if held.running {
            return Err(ERR_BUSY);
        }
        let mut calls = Calls { access: &mut *runtime, error_word: held.last_error_word };
        // A segment of 0 slots is the runtime's default.
        let coroutine = calls.value(Export::MakeCoroutine, &[procedure, 0]).map_err(status)?;
        calls.keep(&mut held, coroutine).map_err(status)?;
        // The first resume passes one value as itself and others as a list, as `Backend::resume` does.
        let (val, list) = if args == Value::NULL.to_bits() {
            (Value::VALUES.to_bits(), Value::NULL.to_bits())
        } else if calls.value(Export::Cdr, &[args]).map_err(status)? == Value::NULL.to_bits() {
            (calls.value(Export::Car, &[args]).map_err(status)?, Value::NULL.to_bits())
        } else {
            (Value::VALUES.to_bits(), args)
        };
        (coroutine, val, list)
    };
    let mut ran = enter_run::<E>(runtime, state, &support, "enter_resume", &[coroutine, val, list]);
    loop {
        match ran {
            Ok(Ran::<Wasm<E>>::Paused) => ran = enter_run::<E>(runtime, state, &support, "continue_run", &[]),
            Ok(Ran::Done(value)) => return Ok((RETURNED, value.bits())),
            Ok(Ran::Raised(raised)) => return Ok((RAISED, raised.bits())),
            Ok(Ran::Yielded { .. }) => return Err(ERR_INVALID_ARG),
            Err(fault) => return Err(status(fault)),
        }
    }
}

/// Returns the runtime's status for `fault`.
fn status(fault: Fault) -> i32 {
    match fault {
        Fault::OutOfFuel => ERR_OUT_OF_WORK,
        Fault::OutOfMemory => ERR_OUT_OF_MEMORY,
        _ => ERR_INVALID_ARG,
    }
}
