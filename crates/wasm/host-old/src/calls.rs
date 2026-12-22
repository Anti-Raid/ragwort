//! The import `ragwort.host_code`, which runs compiled code for an export of the runtime: an export that calls procedures,
//! such as an expander's calls of macro transformers, runs each one through it. See `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.19.
//!
//! The export released the runtime first, so the exports that the host calls here, and those that the procedure calls, run
//! nested in it. None of them collects.

use std::cell::RefCell;
use std::rc::Rc;

use ragwort_embedding_host::Fault;
use ragwort_embedding_host::host::Called;

use crate::backend::Ran;
use crate::cx::Calls;
use crate::engine::{Access, Export, HostAccess, HostEngine};
use crate::layout::{
    STATUS_BUSY as ERR_BUSY, STATUS_INVALID_ARG as ERR_INVALID_ARG, STATUS_NOT_INITIALIZED as ERR_NOT_INITIALIZED,
    STATUS_OUT_OF_MEMORY as ERR_OUT_OF_MEMORY, STATUS_OUT_OF_WORK as ERR_OUT_OF_WORK, VALUE_NULL, VALUE_VALUES,
};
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
pub fn host_code<E: HostEngine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, op: u32, a: u64, b: u64, exchange: u32) -> i32 {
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
fn call<E: HostEngine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, procedure: u64, args: u64) -> Result<(i32, u64), i32> {
    if state.try_borrow().map_or(true, |held| held.running) {
        return Err(ERR_BUSY);
    }
    answer(run_call::<E>(runtime, state, links, procedure, args))
}

/// Calls `procedure` with the items of the list `args` as a callback of a host call, on the state `state` that the host call
/// lent it (see [`HostState::lend`]), and returns how it ended. It runs in a coroutine of its own above the values that the
/// host holds, and the step's pauses collect inside the step, as [`host_code`]'s calls do. A procedure that yields fails with
/// [`Fault::NoCoroutine`], as on the VM. See `docs/wasm-abi/host-calls-objects-scope-and-direct-reads.md`, section 4.9.
pub fn call_procedure<E: HostEngine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, procedure: u64, args: u64) -> Result<Called<u64>, Fault> {
    run_call::<E>(runtime, state, links, procedure, args)
}

/// Runs `procedure` with the items of the list `args` in a coroutine of its own, to its end.
fn run_call<E: HostEngine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, procedure: u64, args: u64) -> Result<Called<u64>, Fault> {
    let support = ensure_support::<E>(runtime, links).map_err(fault)?;
    let mark;
    let (coroutine, val, list) = {
        let Ok(mut held) = state.try_borrow_mut() else { return Err(Fault::NotPending) };
        let mut calls = Calls { access: &mut *runtime, error_word: held.last_error_word };
        // The values that the host holds, such as a callback's procedure and arguments, go to the stack before anything
        // allocates.
        calls.flush(&mut held)?;
        // A segment of 0 slots is the runtime's default.
        let coroutine = calls.value(Export::MakeCoroutine, &[procedure, 0])?;
        mark = held.held.mark();
        calls.keep(&mut held, coroutine)?;
        // The first resume passes one value as itself and others as a list, as `Wasm::resume` does.
        let (val, list) = if args == VALUE_NULL {
            (VALUE_VALUES, VALUE_NULL)
        } else if calls.value(Export::Cdr, &[args])? == VALUE_NULL {
            (calls.value(Export::Car, &[args])?, VALUE_NULL)
        } else {
            (VALUE_VALUES, args)
        };
        (coroutine, val, list)
    };
    let ran = enter_run::<E>(runtime, state, &support, "enter_resume", &[coroutine, val, list]);
    let finished = finish::<E>(runtime, state, &support, ran);
    // The coroutine is of no use once the call has ended, so it leaves the current stack.
    let Ok(mut held) = state.try_borrow_mut() else { return Err(Fault::NotPending) };
    let mut calls = Calls { access: &mut *runtime, error_word: held.last_error_word };
    calls.release(&mut held, mark)?;
    // The code that asked for the call goes on from `sp`, so it finds it where it was.
    calls.settle(&mut held)?;
    finished
}

/// Returns what [`host_code`] answers for a call or load that ended as `ended`.
fn answer(ended: Result<Called<u64>, Fault>) -> Result<(i32, u64), i32> {
    match ended {
        Ok(Called::Done(value)) => Ok((RETURNED, value)),
        Ok(Called::Raised(value)) => Ok((RAISED, value)),
        Err(failed) => Err(status(failed)),
    }
}

/// Links the program value `program` with `module` and runs its body, and returns what [`host_code`] answers with the value, or
/// the status of its failure.
fn load<E: HostEngine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, links: &Links<E>, program: u64, module: u64) -> Result<(i32, u64), i32> {
    let support = ensure_support::<E>(runtime, links)?;
    if state.try_borrow_mut().map_or(true, |held| held.running) {
        return Err(ERR_BUSY);
    }
    let program = link_live::<E>(runtime, state, links, program, module).map_err(|error| match error {
        LoadError::Fault(fault) => status(fault),
        _ => ERR_INVALID_ARG,
    })?;
    let ran = run_program::<E>(runtime, state, &support, &program);
    answer(finish::<E>(runtime, state, &support, ran))
}

/// Ensures the support module is linked in `links`, compiling the bytes that the runtime gives (`gc_support_module`) through
/// `E::load_code` if no program has linked yet.
fn ensure_support<E: HostEngine>(runtime: &mut E::Cx<'_>, links: &Links<E>) -> Result<Rc<E::Code>, i32> {
    if let Some(support) = links.support() {
        return Ok(support);
    }
    let bytes = support_bytes(runtime).map_err(|_| ERR_NOT_INITIALIZED)?;
    let module = E::load_code(runtime, &bytes).map_err(|_| ERR_NOT_INITIALIZED)?;
    links.ensure_support(runtime, &module).map_err(|error| match error {
        LoadError::Fault(fault) => status(fault),
        _ => ERR_NOT_INITIALIZED,
    })?;
    links.support().ok_or(ERR_NOT_INITIALIZED)
}

/// Returns a copy of the support module's bytes, which the runtime keeps at `gc_support_module()`.
fn support_bytes(runtime: &mut dyn HostAccess) -> Result<Vec<u8>, Fault> {
    let mut calls = Calls { access: runtime, error_word: 0 };
    let start = calls.raw(Export::SupportModule, &[])? as u32 as usize;
    let len = calls.raw(Export::SupportModuleLen, &[])? as u32 as usize;
    let bytes = calls.memory()?.get(start..start.saturating_add(len)).ok_or(Fault::Malformed)?;
    Ok(bytes.to_vec())
}

/// Goes on with the run that `ran` began until it ends, and returns how it ended. A run that yields fails with
/// [`Fault::NoCoroutine`].
fn finish<'gc, E: HostEngine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>, support: &E::Code, mut ran: Result<Ran<'gc>, Fault>) -> Result<Called<u64>, Fault> {
    loop {
        match ran {
            Ok(Ran::Paused) => {
                // The step cannot end inside the export or host call, so the collection that a pause is for runs inside it.
                collect_in_step::<E>(runtime, state)?;
                ran = enter_run::<E>(runtime, state, support, "continue_run", &[]);
            }
            Ok(Ran::Done(value)) => return Ok(Called::Done(value.bits())),
            Ok(Ran::Raised(raised)) => return Ok(Called::Raised(raised.bits())),
            Ok(Ran::Yielded { .. }) => return Err(Fault::NoCoroutine),
            Err(fault) => return Err(fault),
        }
    }
}

/// Collects inside the step at a pause of a run, keeping what the host holds. See [`finish`].
fn collect_in_step<E: HostEngine>(runtime: &mut E::Cx<'_>, state: &Rc<RefCell<HostState>>) -> Result<(), Fault> {
    let Ok(mut held) = state.try_borrow_mut() else { return Err(Fault::NotPending) };
    let mut calls = Calls { access: &mut *runtime, error_word: held.last_error_word };
    // The values that the host holds go to the current stack first, so the collection keeps them.
    calls.flush(&mut held)?;
    calls.status(Export::CollectInStep, &[])?;
    Ok(())
}

/// Returns the runtime's status for `fault`. A state that something else holds is busy.
fn status(fault: Fault) -> i32 {
    match fault {
        // A cancelled run stops the export as the end of the allowance does; the host tells the two apart by its token.
        Fault::OutOfFuel | Fault::Cancelled => ERR_OUT_OF_WORK,
        Fault::OutOfMemory => ERR_OUT_OF_MEMORY,
        Fault::NotPending => ERR_BUSY,
        _ => ERR_INVALID_ARG,
    }
}

/// Returns the fault for the status `status` of [`ensure_support`].
fn fault(status: i32) -> Fault {
    match status {
        ERR_OUT_OF_WORK => Fault::OutOfFuel,
        ERR_OUT_OF_MEMORY => Fault::OutOfMemory,
        ERR_BUSY => Fault::NotPending,
        _ => Fault::Malformed,
    }
}
