//! Calls of compiled procedures from inside an export, such as an expander's calls of macro transformers. See `docs/wasm-abi/compiled-programs-and-loading.md`,
//! section 4.19.
//!
//! An export holds the runtime while it runs, so compiled code that it ran could not call the runtime's exports. An export
//! that calls procedures runs [`released`] instead: it keeps only the arena, in a mutation that it holds open. The exports that the
//! procedure and the host functions in it call meanwhile run nested in that mutation. A nested mutation never collects, so the values of
//! the export stay where they are, and what needs the arena alone (a collection, `gc_init`, `gc_reset`) fails with
//! [`ERR_BUSY`](crate::ERR_BUSY) until it returns.
//!
//! Compiled code is in the runtime's own function table. The runtime enters it through the functions of the support module, and goes on with it after
//! each pause (`run_code`). It needs the host only to link a form (`link`).

use std::cell::Cell;
use std::rc::Rc;

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_types::pair::Pairs;
pub use ragwort_compiler::Called;

use ragwort_wasm_layout::{STATUS_HOST_YIELDED, STATUS_PAUSED, STATUS_RAISED, STATUS_YIELDED, Support};

use crate::coroutines::lite::{self, Finished, Start};
use crate::coroutines::records;
use crate::marks::Marks;
use crate::{
    ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERROR_SENTINEL, LiteClosure, RUNTIME, code, coroutines, last_error, report_u64,
    set_last_error,
};

thread_local! {
    /// How many runs of compiled code and links of forms are under way.
    static RUNNING: Cell<u32> = const { Cell::new(0) };
}

/// Returns whether an export runs compiled code, or has the host link some.
pub(crate) fn running() -> bool {
    RUNNING.get() > 0
}

/// How a run of compiled code ended. The values are bits, as some of them outlive the mutation. A value is `VALUES`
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
pub fn call<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>, args: Value<'gc>) -> Result<Called<'gc>, i32> {
    if procedure.downcast::<LiteClosure>(mc).is_some() {
        return called(run_lite(Start::Call, procedure.to_bits(), args.to_bits())?);
    }
    let coroutine = coroutines::new_coroutine(procedure.to_bits(), 0, Marks::NONE.value().to_bits());
    if coroutine == ERROR_SENTINEL {
        return Err(last_error() as i32);
    }
    called(run_code(Support::EnterResume, coroutine, args.to_bits())?)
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
    called(run_code(Support::EnterApply, body, Value::NULL.to_bits())?)
}

/// Links `program` with `module` and returns the closure of its body, which takes no arguments. From outside [`released`] this may
/// collect, so the caller keeps what it needs in a root.
pub(crate) fn link(program: u64, module: u64) -> Result<u64, i32> {
    RUNNING.set(RUNNING.get() + 1);
    let body = crate::abi::host_link(program, module);
    let closure = if body < 0 {
        Err(body.saturating_neg())
    } else {
        body_closure(body as u32)
    };
    RUNNING.set(RUNNING.get() - 1);
    closure
}

/// Returns a closure of the form body in slot `body` of the function table. Nothing else keeps the form alive, so this comes before
/// any other call that may collect.
fn body_closure(body: u32) -> Result<u64, i32> {
    // The host's last export call recorded arguments that no longer matter.
    crate::start_call();
    let closure = crate::control::make_closure(body, 0, 0);
    if closure == ERROR_SENTINEL {
        return Err(last_error() as i32);
    }
    Ok(closure)
}

/// Enters compiled code through the function `entry` of the support module with `(a, b)`, and runs it until it ends or yields. The code runs
/// above the code that is already running, if any, and shares its work. Fails with [`ERR_OUT_OF_WORK`], [`ERR_OUT_OF_MEMORY`], or
/// [`ERR_INVALID_ARG`] for any other fatal error.
fn run_code(entry: Support, a: u64, b: u64) -> Result<Ended, i32> {
    RUNNING.set(RUNNING.get() + 1);
    // These two run code on the running stack, so a yield there would leave this call. The others run code on another coroutine.
    let ended = if matches!(entry, Support::EnterApply | Support::EnterClose) {
        let outer = coroutines::pin_running();
        let ended = drive(entry, a, b);
        coroutines::pin(outer);
        ended
    } else {
        drive(entry, a, b)
    };
    RUNNING.set(RUNNING.get() - 1);
    ended
}

/// Does the work of [`run_code`] in the lite tier. See [`lite::run`].
fn run_lite(start: Start, first: u64, rest: u64) -> Result<Ended, i32> {
    RUNNING.set(RUNNING.get() + 1);
    let ended = lite::run(start, first, rest);
    RUNNING.set(RUNNING.get() - 1);
    Ok(match ended? {
        Finished::Returned(value) => Ended::Returned(value),
        Finished::Raised(raised) => Ended::Raised(raised),
        Finished::Yielded(value) => Ended::Yielded(value),
        Finished::HostYielded(value) => Ended::HostYielded(value),
    })
}

/// Does the work of [`run_code`]: enters the code, and goes on with it after each pause.
fn drive(entry: Support, a: u64, b: u64) -> Result<Ended, i32> {
    let entry = records::support(entry)?;
    let go_on = records::support(Support::ContinueRun)?;
    coroutines::start_slice()?;
    let mut result = enter(entry, a, b);
    loop {
        if result != ERROR_SENTINEL {
            return Ok(Ended::Returned(result));
        }
        let fatal = match last_error() as i32 {
            STATUS_RAISED => return Ok(Ended::Raised(coroutines::window_value())),
            STATUS_YIELDED => return Ok(Ended::Yielded(coroutines::window_value())),
            STATUS_HOST_YIELDED => return Ok(Ended::HostYielded(coroutines::window_value())),
            STATUS_PAUSED => match coroutines::end_pause() {
                Ok(()) => {
                    result = enter(go_on, 0, 0);
                    continue;
                }
                Err(status) => status,
            },
            status => status,
        };
        // The run stopped part way. What it left on the stack goes, and the coroutines that it entered are dead.
        records::unwind_run();
        return Err(match fatal {
            ERR_OUT_OF_WORK | ERR_OUT_OF_MEMORY => fatal,
            _ => ERR_INVALID_ARG,
        });
    }
}

/// Calls the function `(a: i64, b: i64) -> i64` in slot `slot` of the function table.
#[cfg(target_arch = "wasm32")]
#[allow(unsafe_code)]
fn enter(slot: u32, a: u64, b: u64) -> u64 {
    // SAFETY: a function pointer is a slot of the function table on wasm32. `slot` is not 0, as it is above the first slot of the support module. The engine
    // checks at the call that the slot holds a function of this type, and traps otherwise.
    let entry = unsafe { std::mem::transmute::<usize, extern "C" fn(u64, u64) -> u64>(slot as usize) };
    entry(a, b)
}

/// A native build has no compiled code.
#[cfg(not(target_arch = "wasm32"))]
fn enter(_slot: u32, _a: u64, _b: u64) -> u64 {
    set_last_error(ERR_NOT_INITIALIZED);
    ERROR_SENTINEL
}

/// Does the work of [`run_code`] from outside [`released`], so that the run may collect. Returns a
/// list whose first item says how the run ended, and whose others are its values: `#t` if it returned them, `#nil` if it yielded
/// them, `#none` if a host call in it yielded them to the host, and `#f` if it raised the first one. The second one is then the
/// trace of the raise, or `#f` for an error object, which holds its own.
fn run(entry: Support, a: u64, b: u64) -> Result<u64, i32> {
    listed(run_code(entry, a, b)?)
}

/// Returns the list of [`run`] for a run that ended as `ended`.
fn listed(ended: Ended) -> Result<u64, i32> {
    let (how, value) = match ended {
        Ended::Returned(value) => (Value::TRUE, value),
        Ended::Raised(raised) => return coroutines::records::listed_raise(raised),
        Ended::Yielded(value) => (Value::NIL, value),
        Ended::HostYielded(value) => (Value::NONE, value),
    };
    coroutines::records::listed_run(how, value)
}

/// Reports the result of an export that runs compiled code.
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
        if lite::is_procedure(procedure) {
            return listed(run_lite(Start::Call, procedure, arguments)?);
        }
        run(Support::EnterApply, procedure, arguments)
    });
    report_run(ran)
}

/// Resumes coroutine `co` with the items of the list `values`, the arguments of its procedure if it is new, and runs it until it
/// yields or ends. Returns how that ended as `run` does. A coroutine that cannot be resumed raises, as in `co/resume`. Fails with
/// `ERR_TYPE` if `co` is no coroutine or `values` no proper list.
pub fn run_coroutine(co: u64, values: u64) -> u64 {
    let ran = crate::begin_run([co, values]).and_then(|[co, values]| {
        coroutines::check_resume(co, values)?;
        if lite::is_coroutine(co, Value::FALSE.to_bits()) {
            return listed(run_lite(Start::Resume, co, values)?);
        }
        run(Support::EnterResume, co, values)
    });
    report_run(ran)
}

/// Resumes coroutine `co` by raising `error` where it yielded, so its guards see it, and runs it until it yields or ends. Returns how
/// that ended as `run` does. A new coroutine fails with `error` and runs none of its code. One that cannot be resumed raises, as in
/// `co/resume-error`. Fails with `ERR_TYPE` if `co` is no coroutine.
pub fn run_coroutine_error(co: u64, error: u64) -> u64 {
    let ran = crate::begin_run([co, error]).and_then(|[co, error]| {
        coroutines::check_coroutine(co)?;
        if lite::is_coroutine(co, Value::FALSE.to_bits()) {
            return listed(run_lite(Start::ResumeError, co, error)?);
        }
        run(Support::EnterRaiseIn, co, error)
    });
    report_run(ran)
}

/// Closes coroutine `co`, or resets it to `renew` unless that is `#f`. The `after` thunks of its `dynamic-wind`s run first. Returns
/// how that ended as `run` does: a thunk may raise, and the coroutine is closed or reset all the same. Fails with `ERR_TYPE` if
/// `co` is no coroutine, the main one, or one that runs, or if `renew` is neither `#f` nor a procedure.
pub fn run_close(co: u64, renew: u64) -> u64 {
    let ran = crate::begin_run([co, renew]).and_then(|[co, renew]| {
        coroutines::check_close(co, renew)?;
        if lite::is_coroutine(co, renew) {
            return listed(run_lite(Start::Close, co, renew)?);
        }
        run(Support::EnterClose, co, renew)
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
