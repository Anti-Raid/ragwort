//! Calls of compiled procedures from inside an export, such as an expander's calls of macro transformers. See `docs/wasm-abi/compiled-programs-and-loading.md`,
//! section 4.19.
//!
//! An export holds the runtime while it runs, so compiled code that it ran could not call the runtime's exports. An export
//! that calls procedures runs [`released`] instead: it keeps only the arena, in a mutation that it holds open. The exports that the
//! procedure and the host functions in it call meanwhile run nested in that mutation. A nested mutation never collects, so the values of
//! the export stay where they are, and what needs the arena alone (a collection, `gch_init`, `gch_reset`) fails with
//! [`ERR_BUSY`](crate::ERR_BUSY) until it returns.
//!
//! Compiled code is in the runtime's own function table. The runtime enters it through the functions of the support module, and goes on with it after
//! each pause (`run_code`). It needs the host only to link a form (`link`).

use std::cell::Cell;
use std::rc::Rc;

use ragwort_common_types::gc::{Mutation, Value};
pub use ragwort_compiler::Called;

use ragwort_wasm_layout::{STATUS_HOST_YIELDED, STATUS_PAUSED, STATUS_RAISED, STATUS_YIELDED, Support};

use crate::coroutines::lite::{self, Finished, Start};
use crate::support::support;
use crate::coroutines::{Renewed, records};
use crate::marks::Marks;
use crate::{
    ERR_INVALID_ARG, ERR_NOT_INITIALIZED, ERR_OUT_OF_MEMORY, ERR_OUT_OF_WORK, ERROR_SENTINEL, LiteClosure, RUNTIME, coroutines, last_error,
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
pub(crate) enum RunEnd {
    Returned(u64),
    Raised(u64),
    Yielded(u64),
    HostYielded(u64),
}

/// Runs `body` in a mutation of the arena with the runtime released, so that the procedures that it [`call`]s can call the
/// runtime's exports. Fails with [`ERR_NOT_INITIALIZED`] before `gch_init`.
pub fn released<R>(body: impl for<'gc> FnOnce(&Mutation<'gc>) -> Result<R, i32>) -> Result<R, i32> {
    let arena = RUNTIME.with(|cell| cell.borrow().as_ref().map(|rt| Rc::clone(&rt.arena)));
    let Some(arena) = arena else { return Err(ERR_NOT_INITIALIZED) };
    arena.mutate(body)
}

/// Calls `procedure` with the items of the list `args`, in a coroutine of its own, and runs it to completion. Only code inside
/// [`released`] may call it: otherwise the procedure's calls of the runtime fail. Fails with the status of a fault of the run,
/// such as running out of work.
pub fn call<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>, args: Value<'gc>) -> Result<Called<'gc>, i32> {
    let first = coroutines::push_call(procedure.to_bits(), args.to_bits())?;
    let ended = if procedure.downcast::<LiteClosure>(mc).is_some() {
        call_from(first, procedure.to_bits())
    } else {
        let coroutine = coroutines::new_coroutine(procedure.to_bits(), 0, Marks::NONE.value().to_bits());
        if coroutine == ERROR_SENTINEL {
            Err(last_error() as i32)
        } else {
            resume_from(first, first + 1, coroutine)
        }
    };
    if ended.is_err() {
        coroutines::cut_to_slot(first);
    }
    called(ended?)
}

/// Returns what a call that wants one value makes of `ended`: the first of several values, or `#<void>` if there is none. A
/// procedure that yielded did not end, so the call fails.
fn called<'gc>(ended: RunEnd) -> Result<Called<'gc>, i32> {
    match ended {
        RunEnd::Returned(value) => Ok(Called::Returned(Value::from_bits(coroutines::first_returned(value)?))),
        RunEnd::Raised(raised) => {
            // The caller reports an error of its own, so the calls are not needed.
            coroutines::records::take_trace();
            Ok(Called::Raised(Value::from_bits(raised)))
        }
        RunEnd::Yielded(_) | RunEnd::HostYielded(_) => Err(ERR_INVALID_ARG),
    }
}

/// Links `program`, a program value made by a live compile in this runtime, with `module` and runs its body to completion.
/// Only code inside [`released`] may call it.
pub fn load<'gc>(_mc: &Mutation<'gc>, program: Value<'gc>, module: Value<'gc>) -> Result<Called<'gc>, i32> {
    let body = link(program.to_bits(), module.to_bits())?;
    let first = coroutines::push_call(body, Value::NULL.to_bits())?;
    called(call_from(first, body)?)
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

/// Enters compiled code through the support function `entry` with `a`, and runs it until it ends or yields. The values from slot `from` of
/// the running stack go along, and the stack is cut to slot `first`: `b` stands for them, or is the second value of an entry that takes
/// none. The code runs above the code that is already running, if any, and shares its work. Fails with [`ERR_OUT_OF_WORK`],
/// [`ERR_OUT_OF_MEMORY`], or [`ERR_INVALID_ARG`] for any other fatal error.
fn run_code(entry: Support, first: usize, from: usize, a: u64, b: Option<u64>) -> Result<RunEnd, i32> {
    let values = records::open_run(entry, first, from)?;
    let b = b.unwrap_or(values);
    RUNNING.set(RUNNING.get() + 1);
    // These two run code on the running stack, so a yield there would leave this call. The others run code on another coroutine.
    let ended = if matches!(entry, Support::EnterCall | Support::EnterClose) {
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
fn run_lite(start: Start, first: usize, from: usize, lead: u64, rest: Option<u64>) -> Result<RunEnd, i32> {
    RUNNING.set(RUNNING.get() + 1);
    let ended = lite::run(start, first, from, lead, rest);
    RUNNING.set(RUNNING.get() - 1);
    Ok(match ended? {
        Finished::Returned(value) => RunEnd::Returned(value),
        Finished::Raised(raised) => RunEnd::Raised(raised),
        Finished::Yielded(value) => RunEnd::Yielded(value),
        Finished::HostYielded(value) => RunEnd::HostYielded(value),
    })
}

/// Does the work of [`run_code`]: enters the code, and goes on with it after each pause.
fn drive(entry: Support, a: u64, b: u64) -> Result<RunEnd, i32> {
    let entry = support(entry);
    let go_on = support(Support::ContinueRun);
    coroutines::start_slice()?;
    let mut result = enter(entry, a, b);
    loop {
        if result != ERROR_SENTINEL {
            return Ok(RunEnd::Returned(result));
        }
        let fatal = match last_error() as i32 {
            STATUS_RAISED => return Ok(RunEnd::Raised(coroutines::window_value())),
            STATUS_YIELDED => return Ok(RunEnd::Yielded(coroutines::window_value())),
            STATUS_HOST_YIELDED => return Ok(RunEnd::HostYielded(coroutines::window_value())),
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
    // SAFETY: a function pointer is a slot of the function table on wasm32. `slot` is not 0, as it is the address of a function. The engine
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

/// Calls the procedure in slot `first` of the running stack with the values above it, on that stack.
fn call_from(first: usize, procedure: u64) -> Result<RunEnd, i32> {
    if lite::is_procedure(procedure) {
        return run_lite(Start::Call, first, first + 1, procedure, None);
    }
    run_code(Support::EnterCall, first, first, procedure, None)
}

/// Resumes `co` with the values from slot `from` of the running stack on, and cuts the stack to slot `first`.
fn resume_from(first: usize, from: usize, co: u64) -> Result<RunEnd, i32> {
    if lite::is_coroutine(co, Value::FALSE.to_bits()) {
        return run_lite(Start::Resume, first, from, co, None);
    }
    run_code(Support::EnterResume, first, from, co, None)
}

/// Closes `co`, or resets it to `renew` unless that is `#f`, above what is on the running stack.
fn close(co: u64, renew: u64) -> Result<RunEnd, i32> {
    let top = coroutines::first_of(0)?;
    if lite::is_coroutine(co, renew) {
        return run_lite(Start::Close, top, top, co, Some(renew));
    }
    run_code(Support::EnterClose, top, top, co, Some(renew))
}

/// Calls the procedure below the top `count` slots with them as its arguments, in coroutine `co`, and runs it until it yields or ends. See
/// [`leave_run`](records::leave_run) for the results. The main coroutine runs it on the main stack, where it cannot yield. Any other one is
/// reset to it first, and runs its finalizers then, if it has some. Fails with `ERR_TYPE` if `co` is no coroutine or there is no procedure,
/// and with `ERR_BUSY` if `co` runs or is suspended. A procedure that does not take that many arguments raises.
pub fn run_in_coroutine(co: u64, count: u32) -> i32 {
    match coroutines::first_of((count as usize).saturating_add(1)) {
        Ok(first) => records::leave_run(first, run_renewed(first, co)),
        Err(status) => fail(status),
    }
}

/// Does the work of [`run_in_coroutine`] for the procedure in slot `first`.
fn run_renewed(first: usize, co: u64) -> Result<RunEnd, i32> {
    let [co] = crate::begin_run([co])?;
    let (renewed, procedure) = coroutines::renew(co, first)?;
    match renewed {
        Renewed::Main => return call_from(first, procedure),
        Renewed::Ready => {}
        Renewed::Closes => {
            // A finalizer can pause, and a collection then may move the coroutine.
            let kept = coroutines::keep(co)?;
            let closed = close(co, procedure)?;
            if matches!(closed, RunEnd::Raised(_)) {
                coroutines::cut_to_slot(first);
                return Ok(closed);
            }
            let co = coroutines::kept(kept)?;
            coroutines::cut_to_slot(kept);
            return resume_from(first, first + 1, co);
        }
    }
    resume_from(first, first + 1, co)
}

/// Resumes coroutine `co` with the top `count` slots, the arguments of its procedure if it is new, and runs it until it yields or ends. See
/// [`leave_run`](records::leave_run) for the results. A coroutine that cannot be resumed raises, as in `co/resume`. Fails with `ERR_TYPE` if
/// `co` is no coroutine.
pub fn resume_coroutine(co: u64, count: u32) -> i32 {
    match coroutines::first_of(count as usize) {
        Ok(first) => records::leave_run(first, resume_checked(first, co)),
        Err(status) => fail(status),
    }
}

/// Does the work of [`resume_coroutine`] for the values from slot `first` on.
fn resume_checked(first: usize, co: u64) -> Result<RunEnd, i32> {
    let [co] = crate::begin_run([co])?;
    coroutines::check_coroutine(co)?;
    resume_from(first, first, co)
}

/// Resumes coroutine `co` by raising `error` where it yielded, so its guards see it, and runs it until it yields or ends. See
/// [`leave_run`](records::leave_run) for the results. A new coroutine fails with `error` and runs none of its code. One that cannot be
/// resumed raises, as in `co/resume-error`. Fails with `ERR_TYPE` if `co` is no coroutine.
pub fn resume_coroutine_error(co: u64, error: u64) -> i32 {
    match coroutines::first_of(0) {
        Ok(first) => records::leave_run(first, raise_checked(first, co, error)),
        Err(status) => fail(status),
    }
}

/// Does the work of [`resume_coroutine_error`] above slot `first`.
fn raise_checked(first: usize, co: u64, error: u64) -> Result<RunEnd, i32> {
    let [co, error] = crate::begin_run([co, error])?;
    coroutines::check_coroutine(co)?;
    if lite::is_coroutine(co, Value::FALSE.to_bits()) {
        return run_lite(Start::ResumeError, first, first, co, Some(error));
    }
    run_code(Support::EnterRaiseIn, first, first, co, Some(error))
}

/// Closes coroutine `co`, or resets it to `renew` unless that is `#f`. The `after` thunks of its `dynamic-wind`s run first. See
/// [`leave_run`](records::leave_run) for the results: a thunk may raise, and the coroutine is closed or reset all the same. Fails with
/// `ERR_TYPE` if `co` is no coroutine, the main one, or one that runs, or if `renew` is neither `#f` nor a procedure.
pub fn run_close(co: u64, renew: u64) -> i32 {
    match coroutines::first_of(0) {
        Ok(first) => records::leave_run(first, close_checked(co, renew)),
        Err(status) => fail(status),
    }
}

/// Does the work of [`run_close`].
fn close_checked(co: u64, renew: u64) -> Result<RunEnd, i32> {
    let [co, renew] = crate::begin_run([co, renew])?;
    coroutines::check_close(co, renew)?;
    close(co, renew)
}

/// Records `status` as the last error and returns it as a failure.
fn fail(status: i32) -> i32 {
    set_last_error(status);
    -status
}
