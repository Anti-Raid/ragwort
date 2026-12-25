//! Calls of compiled procedures from inside an export, such as an expander's calls of macro transformers. See `docs/wasm-abi/compiled-programs-and-loading.md`,
//! section 4.19.
//!
//! An export holds the runtime while it runs, so compiled code that it ran could not call the runtime's exports. An export
//! that calls procedures runs [`released`] instead: it keeps only the arena, in a mutation that it holds open, and the host
//! runs each procedure through the import `ragwort.host_code`. The exports that the host and the procedure call meanwhile
//! run nested in that mutation. A nested mutation never collects, so the values of the export stay where they are, and what
//! needs the arena alone (a collection, `gc_init`, `gc_reset`) fails with [`ERR_BUSY`](crate::ERR_BUSY) until it
//! returns.

use std::cell::Cell;
use std::rc::Rc;

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::pair::Pairs;

use ragwort_wasm_layout::{
    HOST_CODE_CALL, HOST_CODE_CLOSE, HOST_CODE_LINK, HOST_CODE_RAISED, HOST_CODE_RESUME, HOST_CODE_RESUME_ERROR,
    HOST_CODE_HOST_YIELDED, HOST_CODE_RETURNED, HOST_CODE_YIELDED,
};

use crate::{ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERROR_SENTINEL, RUNTIME, code, coroutines, last_error, report_u64, set_last_error};

thread_local! {
    /// Where the host writes the value that a call returned or raised.
    static EXCHANGE: Cell<u64> = const { Cell::new(0) };
    /// How many operations of `ragwort.host_code` are under way.
    static RUNNING: Cell<u32> = const { Cell::new(0) };
}

/// Returns whether an export runs compiled code through `ragwort.host_code`.
pub(crate) fn running() -> bool {
    RUNNING.get() > 0
}

/// How a call of a procedure ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Called<'gc> {
    Returned(Value<'gc>),
    Raised(Value<'gc>),
}

/// How an operation of `ragwort.host_code` ended. The values are bits, as some of them outlive the mutation. A value is `VALUES`
/// if there is not exactly one: then they lie above `sp`, and the next call into the runtime may overwrite them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ended {
    Returned(u64),
    Raised(u64),
    Yielded(u64),
    HostYielded(u64),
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
    called(host_code(HOST_CODE_RESUME, coroutine, args.to_bits())?)
}

/// Returns what a call that wants one value makes of `ended`: the first of several values, or `#<void>` if there is none. A
/// procedure that yielded did not end, so the call fails.
fn called<'gc>(ended: Ended) -> Result<Called<'gc>, i32> {
    match ended {
        Ended::Returned(value) => Ok(Called::Returned(Value::from_bits(coroutines::first_returned(value)?))),
        Ended::Raised(raised) => {
            // The caller reports an error of its own, so the calls are not needed.
            coroutines::records::take_trace();
            Ok(Called::Raised(Value::from_bits(raised)))
        }
        Ended::Yielded(_) | Ended::HostYielded(_) => Err(ERR_INVALID_ARG),
    }
}

/// Links `program`, a program value made by a live compile in this runtime, with `module` and runs its body to completion.
/// Only code inside [`released`] may call it.
pub fn load<'gc>(_mc: &Mutation<'gc>, program: Value<'gc>, module: Value<'gc>) -> Result<Called<'gc>, i32> {
    let body = link(program.to_bits(), module.to_bits())?;
    called(host_code(HOST_CODE_CALL, body, Value::NULL.to_bits())?)
}

/// Links `program` with `module` and returns the closure of its body, which takes no arguments. From outside [`released`] this may
/// collect inside the step, so the caller keeps what it needs in a root.
pub(crate) fn link(program: u64, module: u64) -> Result<u64, i32> {
    match host_code(HOST_CODE_LINK, program, module)? {
        Ended::Returned(closure) => Ok(closure),
        _ => Err(ERR_INVALID_ARG),
    }
}

/// Runs operation `op` of `ragwort.host_code` with `(a, b)` and reads its value from `EXCHANGE`.
fn host_code(op: u32, a: u64, b: u64) -> Result<Ended, i32> {
    let exchange = EXCHANGE.with(|cell| cell.as_ptr() as usize as u32);
    RUNNING.set(RUNNING.get() + 1);
    // These two run code on the running stack, so a yield there would leave this call. The others run code on another coroutine, or none.
    let status = if matches!(op, HOST_CODE_CALL | HOST_CODE_CLOSE) {
        let outer = coroutines::pin_running();
        let status = crate::abi::host_code(op, a, b, exchange);
        coroutines::pin(outer);
        status
    } else {
        crate::abi::host_code(op, a, b, exchange)
    };
    RUNNING.set(RUNNING.get() - 1);
    let value = EXCHANGE.get();
    if status < 0 {
        return Err(-status);
    }
    match status as u32 {
        HOST_CODE_RETURNED => Ok(Ended::Returned(value)),
        HOST_CODE_RAISED => Ok(Ended::Raised(value)),
        HOST_CODE_YIELDED => Ok(Ended::Yielded(value)),
        HOST_CODE_HOST_YIELDED => Ok(Ended::HostYielded(value)),
        _ => Err(ERR_INVALID_ARG),
    }
}

/// Runs operation `op` of `ragwort.host_code` from outside [`released`], so that the run may collect inside the step. Returns a
/// list whose first item says how the run ended, and whose others are its values: `#t` if it returned them, `#nil` if it yielded
/// them, `#none` if a host call in it yielded them to the host, and `#f` if it raised the first one. The second one is then the
/// trace of the raise, or `#f` for an error object, which holds its own.
fn run(op: u32, a: u64, b: u64) -> Result<u64, i32> {
    let (how, value) = match host_code(op, a, b)? {
        Ended::Returned(value) => (Value::TRUE, value),
        Ended::Raised(raised) => return coroutines::records::listed_raise(raised),
        Ended::Yielded(value) => (Value::NIL, value),
        Ended::HostYielded(value) => (Value::NONE, value),
    };
    coroutines::records::listed_run(how, value)
}

/// Reports the result of an export that calls the host.
fn report_run(made: Result<u64, i32>) -> u64 {
    if let Err(status) = made {
        set_last_error(status);
    }
    report_u64(made)
}

/// Calls `procedure` with the items of the list `arguments` on the running stack, the main one if no compiled code runs, and returns
/// how that ended as `run` does. The code cannot yield there. A value that is no procedure, or one that does not take that many
/// arguments, raises. Fails with `ERR_TYPE` if `arguments` is no proper list.
pub fn run_procedure(procedure: u64, arguments: u64) -> u64 {
    let ran = crate::begin_run([procedure, arguments]).and_then(|[procedure, arguments]| {
        coroutines::check_list(arguments)?;
        run(HOST_CODE_CALL, procedure, arguments)
    });
    report_run(ran)
}

/// Resumes coroutine `co` with the items of the list `values`, the arguments of its procedure if it is new, and runs it until it
/// yields or ends. Returns how that ended as `run` does. A coroutine that cannot be resumed raises, as in `co/resume`. Fails with
/// `ERR_TYPE` if `co` is no coroutine or `values` no proper list.
pub fn run_coroutine(co: u64, values: u64) -> u64 {
    let ran = crate::begin_run([co, values]).and_then(|[co, values]| {
        coroutines::check_resume(co, values)?;
        run(HOST_CODE_RESUME, co, values)
    });
    report_run(ran)
}

/// Resumes coroutine `co` by raising `error` where it yielded, so its guards see it, and runs it until it yields or ends. Returns how
/// that ended as `run` does. A new coroutine fails with `error` and runs none of its code. One that cannot be resumed raises, as in
/// `co/resume-error`. Fails with `ERR_TYPE` if `co` is no coroutine.
pub fn run_coroutine_error(co: u64, error: u64) -> u64 {
    let ran = crate::begin_run([co, error]).and_then(|[co, error]| {
        coroutines::check_coroutine(co)?;
        run(HOST_CODE_RESUME_ERROR, co, error)
    });
    report_run(ran)
}

/// Closes coroutine `co`, or resets it to `renew` unless that is `#f`. The `after` thunks of its `dynamic-wind`s run first. Returns
/// how that ended as `run` does: a thunk may raise, and the coroutine is closed or reset all the same. Fails with `ERR_TYPE` if
/// `co` is no coroutine, the main one, or one that runs, or if `renew` is neither `#f` nor a procedure.
pub fn run_close(co: u64, renew: u64) -> u64 {
    let ran = crate::begin_run([co, renew]).and_then(|[co, renew]| {
        coroutines::check_close(co, renew)?;
        run(HOST_CODE_CLOSE, co, renew)
    });
    report_run(ran)
}

/// Calls `procedure` with the items of the list `args`, as [`call`] does, and returns `(#t . value)` if it returned `value`
/// or `(#f . raised)` if it raised `raised`.
pub fn call_procedure(procedure: u64, args: u64) -> u64 {
    let made = crate::begin_run([procedure, args]).and_then(|[procedure, args]| released(|mc| {
        let (returned, value) = match call(mc, Value::from_bits(procedure), Value::from_bits(args))? {
            Called::Returned(value) => (Value::TRUE, value),
            Called::Raised(raised) => (Value::FALSE, raised),
        };
        let pair = Pairs::new(mc).cons(returned, value).map_err(code)?;
        Ok(pair.value(mc).to_bits())
    }));
    report_run(made)
}
