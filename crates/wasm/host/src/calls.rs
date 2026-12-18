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
use crate::program::{Links, LoadError, enter_run, link_live, run_program};
use crate::state::HostState;

/// The operation that calls a procedure.
const CALL: u32 = 0;
/// The operation that links a program value that a compile in the runtime made, and runs its body.
const LOAD: u32 = 1;

/// What a call answers when the procedure returned.
const RETURNED: i32 = 0;
/// What a call answers when the procedure raised.
const RAISED: i32 = 1;

/// Runs operation `op` of the import `ragwort.host_code` on `runtime`, whose host state is `state` and whose links are
/// `links`. Operation `0` calls the procedure `a` with the items of the list `b`. Operation `1` links the program value `a`,
/// which a compile in the runtime made, with the module `b`, and runs its body. Each runs to completion, writes the value that
/// the code returned or raised to the `u64` at `exchange`, and answers `0` if it returned or `1` if it raised. A failure answers
/// a negated status: `ERR_BUSY` while compiled code runs or the host holds `state`, `ERR_OUT_OF_WORK` once the work allowance
/// is spent, and `ERR_INVALID_ARG` if the code yielded or `op` is unknown.
pub fn host_code<E: Engine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, op: u32, a: u64, b: u64, exchange: u32) -> i32 {
    let ran = match op {
        CALL => call::<E>(runtime, state, links, a, b),
        LOAD => load::<E>(runtime, state, links, a, b),
        _ => Err(ERR_INVALID_ARG),
    };
    match ran {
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
    let support = ensure_support::<E>(runtime, links)?;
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
    let ran = enter_run::<E>(runtime, state, &support, "enter_resume", &[coroutine, val, list]);
    finish::<E>(runtime, state, &support, ran)
}

/// Links the program value `program` with `module` and runs its body, and returns what [`host_code`] answers with the value, or
/// the status of its failure.
fn load<E: Engine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, program: u64, module: u64) -> Result<(i32, u64), i32> {
    let support = ensure_support::<E>(runtime, links)?;
    if state.try_borrow_mut().map_or(true, |held| held.running) {
        return Err(ERR_BUSY);
    }
    let program = link_live::<E>(runtime, state, links, program, module).map_err(|error| match error {
        LoadError::Fault(fault) => status(fault),
        _ => ERR_INVALID_ARG,
    })?;
    let ran = run_program::<E>(runtime, state, &support, &program);
    finish::<E>(runtime, state, &support, ran)
}

/// Ensures the support module is linked in `links`, compiling it through `E::load_code` if no program has linked yet.
fn ensure_support<E: Engine>(runtime: &mut E::Cx<'_>, links: &Links<E>) -> Result<Rc<E::Code>, i32> {
    if let Some(support) = links.support() {
        return Ok(support);
    }
    let module = E::load_code(runtime, &ragwort_wasm_compiler::support::SupportModule::bytes()).map_err(|_| ERR_NOT_INITIALIZED)?;
    links.ensure_support(runtime, || Ok(module)).map_err(|error| match error {
        LoadError::Fault(fault) => status(fault),
        _ => ERR_NOT_INITIALIZED,
    })?;
    links.support().ok_or(ERR_NOT_INITIALIZED)
}

/// Goes on with the run that `ran` began until it ends, and returns what [`host_code`] answers.
fn finish<'gc, E: Engine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, support: &E::Code, mut ran: Result<Ran<'gc, Wasm<E>>, Fault>) -> Result<(i32, u64), i32> {
    loop {
        match ran {
            Ok(Ran::<Wasm<E>>::Paused) => {
                // The step cannot end inside the export, so the collection that a pause is for runs inside it.
                collect_in_step::<E>(runtime, state)?;
                ran = enter_run::<E>(runtime, state, support, "continue_run", &[]);
            }
            Ok(Ran::Done(value)) => return Ok((RETURNED, value.bits())),
            Ok(Ran::Raised(raised)) => return Ok((RAISED, raised.bits())),
            Ok(Ran::Yielded { .. }) => return Err(ERR_INVALID_ARG),
            Err(fault) => return Err(status(fault)),
        }
    }
}

/// Collects inside the step at a pause of a run, keeping what the host's scope holds. See [`finish`].
fn collect_in_step<E: Engine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>) -> Result<(), i32> {
    let Ok(mut held) = state.try_borrow_mut() else { return Err(ERR_BUSY) };
    let mut calls = Calls { access: &mut *runtime, error_word: held.last_error_word };
    // The values that the host holds go to the scope's slots first, so the collection keeps them.
    calls.flush(&mut held).map_err(status)?;
    calls.status(Export::CollectInStep, &[]).map_err(status)?;
    Ok(())
}

/// Returns the runtime's status for `fault`.
fn status(fault: Fault) -> i32 {
    match fault {
        Fault::OutOfFuel => ERR_OUT_OF_WORK,
        Fault::OutOfMemory => ERR_OUT_OF_MEMORY,
        _ => ERR_INVALID_ARG,
    }
}
