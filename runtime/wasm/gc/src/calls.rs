//! Calls of compiled procedures from inside an export, such as an expander's calls of macro transformers. See `docs/wasm-abi/compiled-programs-and-loading.md`,
//! section 4.19.
//!
//! An export holds the runtime while it runs, so compiled code that it ran could not call the runtime's exports. An export
//! that calls procedures runs [`released`] instead: it keeps only the arena, in a mutation that it holds open, and the host
//! runs each procedure through the import `ragwort.host_code`. The exports that the host and the procedure call meanwhile
//! run nested in that mutation. A nested mutation never collects, so the values of the export stay where they are, and what
//! needs the arena alone (a step, a collection, `gc_init`, `gc_reset`) fails with [`ERR_BUSY`](crate::ERR_BUSY) until it
//! returns.

use std::cell::Cell;
use std::rc::Rc;

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::pair::Pairs;

use ragwort_wasm_layout::{HOST_CODE_ENTER, HOST_CODE_LOAD, HOST_CODE_RAISED, HOST_CODE_RETURNED};

use crate::{ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERROR_SENTINEL, RUNTIME, code, coroutines, last_error, report_u64, set_last_error};

thread_local! {
    /// Where the host writes the value that a call returned or raised.
    static EXCHANGE: Cell<u64> = const { Cell::new(0) };
}

/// How a call of a procedure ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Called<'gc> {
    Returned(Value<'gc>),
    Raised(Value<'gc>),
}

/// Runs `body` in a mutation of the arena with the runtime released, so that the procedures that it [`call`]s can call the
/// runtime's exports. Fails with [`ERR_NOT_INITIALIZED`] before `gc_init`.
pub fn released<R>(body: impl for<'gc> FnOnce(&Mutation<'gc>) -> Result<R, i32>) -> Result<R, i32> {
    let arena = RUNTIME.with(|cell| cell.borrow().as_ref().map(|rt| Rc::clone(&rt.arena)));
    let Some(arena) = arena else { return Err(ERR_NOT_INITIALIZED) };
    arena.mutate(body)
}

/// Calls `procedure` with the items of the list `args`, in a coroutine of its own, and runs it to completion. Only code inside
/// [`released`] may call it: otherwise the procedure's calls of the runtime fail. Fails with the status of a fault of the run,
/// such as running out of work.
pub fn call<'gc>(_mc: &Mutation<'gc>, procedure: Value<'gc>, args: Value<'gc>) -> Result<Called<'gc>, i32> {
    let coroutine = coroutines::make_coroutine(procedure.to_bits(), 0);
    if coroutine == ERROR_SENTINEL {
        return Err(last_error() as i32);
    }
    host_code(HOST_CODE_ENTER, coroutine, args.to_bits())
}

/// Links `program`, a program value made by a live compile in this runtime, with `module` and runs its body to completion.
/// Only code inside [`released`] may call it.
pub fn load<'gc>(_mc: &Mutation<'gc>, program: Value<'gc>, module: Value<'gc>) -> Result<Called<'gc>, i32> {
    host_code(HOST_CODE_LOAD, program.to_bits(), module.to_bits())
}

/// Links `program` with `module` and runs its body to completion, as [`load`] does, but from outside [`released`]. The exports
/// that the host and the body call meanwhile run as at the top level, so they may collect inside the step: the caller keeps
/// what it needs in a root. Returns whether the body returned, and the value that it returned or raised.
pub(crate) fn run_load(program: u64, module: u64) -> Result<(bool, u64), i32> {
    match host_code(HOST_CODE_LOAD, program, module)? {
        Called::Returned(value) => Ok((true, value.to_bits())),
        Called::Raised(raised) => Ok((false, raised.to_bits())),
    }
}

/// Runs operation `op` of `ragwort.host_code` with `(a, b)` and reads the returned or raised value from `EXCHANGE`.
fn host_code<'gc>(op: u32, a: u64, b: u64) -> Result<Called<'gc>, i32> {
    let exchange = EXCHANGE.with(|cell| cell.as_ptr() as usize as u32);
    let status = crate::abi::host_code(op, a, b, exchange);
    // The exports that ran in the call left their own errors and questions to the host.
    crate::hosted::begin();
    let value = Value::from_bits(EXCHANGE.get());
    if status < 0 {
        return Err(-status);
    }
    match status as u32 {
        HOST_CODE_RETURNED => Ok(Called::Returned(value)),
        HOST_CODE_RAISED => Ok(Called::Raised(value)),
        _ => Err(ERR_INVALID_ARG),
    }
}

/// Calls `procedure` with the items of the list `args`, as [`call`] does, and returns `(#t . value)` if it returned `value`
/// or `(#f . raised)` if it raised `raised`.
pub fn call_procedure(procedure: u64, args: u64) -> u64 {
    let made = released(|mc| {
        let (returned, value) = match call(mc, Value::from_bits(procedure), Value::from_bits(args))? {
            Called::Returned(value) => (Value::TRUE, value),
            Called::Raised(raised) => (Value::FALSE, raised),
        };
        let pair = Pairs::new(mc).cons(returned, value).map_err(code)?;
        Ok(pair.value(mc).to_bits())
    });
    if let Err(status) = made {
        set_last_error(status);
    }
    report_u64(made)
}
