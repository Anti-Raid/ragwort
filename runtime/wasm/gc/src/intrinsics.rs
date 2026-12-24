//! Runs the intrinsics of `ragwort-common-intrinsics` for compiled code. See `docs/wasm-abi/coroutines-records-and-calls.md` §4.8.

use std::cell::{Cell, RefCell};

use ragwort_common_types::gc::raw::Raw;
use ragwort_common_types::gc::{Gc, Mutation, ScratchVec, Segment, Value, slot};
use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_core::{Fault, Fuel};
use ragwort_common_intrinsics::{Direct, Intrinsic, IntrinsicBackend, Operation};

/// Wasm runtime backend for [`IntrinsicBackend`].
pub struct WasmBackend;

impl IntrinsicBackend for WasmBackend {
    #[inline(always)]
    fn kinds() -> &'static [ragwort_common_core::kind::Kind] {
        &ragwort_wasm_layout::KINDS
    }

    const CONTINUATION_TYPE: Option<u16> =
        Some(ragwort_common_types::layout::ObjectLayout::of::<crate::WasmContinuation>().number);
}

use crate::{ERR_NEEDS_COLLECTION, ERR_OUT_OF_BOUNDS, ERROR_SENTINEL, ErrorCode, OK, Runtime, SMALL, note_allocated, room, set_last_error, with_arena_mut};

thread_local! {
    /// The fault of the last [`call`], if it failed with one.
    static LAST_FAULT: Cell<Option<Fault>> = const { Cell::new(None) };
    /// The intrinsic and the argument bits of the last call that failed with a fault, for the error object that compiled
    /// code raises next. A collection inside the step keeps them ([`origin_arguments`]), and a new step forgets them.
    static LAST_ORIGIN: RefCell<Option<(u16, Vec<u64>)>> = const { RefCell::new(None) };
}

/// Notes that `intrinsic` failed on the argument bits `arguments`. See [`take_origin`].
#[cold]
#[inline(never)]
fn note_origin(intrinsic: Intrinsic, arguments: &[Cell<u64>]) {
    let mut bits = Vec::with_capacity(arguments.len());
    for argument in arguments {
        bits.push(argument.get());
    }
    LAST_ORIGIN.with(|last| *last.borrow_mut() = Some((intrinsic.to_u16(), bits)));
}

/// Notes that `intrinsic`, which compiled code runs inline with a runtime call as its slow path, failed with `fault` on the
/// argument bits `arguments`, as a failed [`call`] notes it. The error object that compiled code raises next then
/// blames it, as the VM's does.
pub(crate) fn note_inline_failure(intrinsic: Intrinsic, fault: Fault, arguments: &[u64]) {
    LAST_ORIGIN.with(|last| *last.borrow_mut() = Some((intrinsic.to_u16(), arguments.to_vec())));
    LAST_FAULT.set(Some(fault));
}

/// Returns the intrinsic and the argument bits of the last failed call, if it failed with `fault`, and forgets them.
pub(crate) fn take_origin(fault: Fault) -> Option<(u16, Vec<u64>)> {
    if LAST_FAULT.get() != Some(fault) {
        return None;
    }
    LAST_ORIGIN.with(|last| last.borrow_mut().take())
}

/// The most arguments that a call copies onto the Rust stack. More go into a charged scratch vector.
const ON_STACK: usize = 8;

/// Why an intrinsic call failed.
enum Failed {
    /// A status of the runtime itself, such as a collection that ran out of memory.
    Status(i32),
    /// The operation failed with this fault.
    Fault(Fault),
}

impl Failed {
    /// Records the failure for the last-error word and `gc_last_fault`.
    #[cold]
    #[inline(never)]
    fn report(self) {
        match self {
            Failed::Status(status) => {
                LAST_FAULT.set(None);
                set_last_error(status);
            }
            Failed::Fault(fault) => {
                LAST_FAULT.set(Some(fault));
                set_last_error(fault.code());
            }
        }
    }
}

/// Runs the intrinsic of `O` on the top `count` slots below `sp` of the running segment, deepest first, and pops them by
/// lowering `sp`. Compiled code stores the arguments there and raises `sp` itself, with no call. Returns the result, or
/// [`ERROR_SENTINEL`] with the error in the last-error word.
///
/// Fails with `ERR_OUT_OF_BOUNDS`, and pops nothing, when fewer than `count` slots are in use. Every other failure pops the
/// arguments too.
///
/// Each export of an intrinsic is a copy of this function that calls the intrinsic directly.
pub fn call<O: Direct>(count: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let count = count as usize;
        let in_use = rt.stacks.used().unwrap_or(0);
        if count > in_use {
            Failed::Status(ERR_OUT_OF_BOUNDS).report();
            return ERROR_SENTINEL;
        }
        let result = rt.run_intrinsic::<O>(count);
        // The arguments go even when the allowance is spent: popping them is cleanup.
        rt.stacks.pop(count);
        rt.pause_if_due();
        match result {
            Ok(bits) => {
                LAST_FAULT.set(None);
                set_last_error(OK);
                bits
            }
            Err(failed) => {
                failed.report();
                ERROR_SENTINEL
            }
        }
    })
}

/// Makes a mutable vector of the top `count` slots below `sp`, deepest first, and pops them as [`call`] does. A failure is not
/// noted for the next raise, since no program called this.
pub fn vector(count: u32) -> u64 {
    let made = call::<Operation<{ Intrinsic::MakeVectorOf.to_u16() }>>(count);
    forget_failure();
    made
}

/// Reports `fault` as the failure of a runtime call, for the last-error word and [`take_origin`], as a failed intrinsic does.
pub(crate) fn report_fault(fault: Fault) {
    LAST_ORIGIN.with(|last| *last.borrow_mut() = None);
    Failed::Fault(fault).report();
}

/// Returns the argument bits that the next raise may blame, for a collection inside the step to keep.
pub(crate) fn origin_arguments() -> Vec<u64> {
    LAST_ORIGIN.with(|last| last.borrow().as_ref().map_or(Vec::new(), |(_, arguments)| arguments.clone()))
}

/// Forgets the last failure, so that no later raise blames it.
pub(crate) fn forget_failure() {
    LAST_FAULT.set(None);
    LAST_ORIGIN.with(|last| *last.borrow_mut() = None);
}

/// Returns the fault of the last [`call`] as an index into [`Fault::KINDS`], or `-1` if it did not fail with one.
/// Forgets the failure: a host that reads it has handled it, so a later raise must not blame it.
pub fn last_fault() -> i32 {
    let fault = LAST_FAULT.get();
    forget_failure();
    match fault {
        Some(fault) => i32::try_from(fault.kind()).unwrap_or(i32::MAX),
        None => -1,
    }
}

/// Returns the fault of the last [`call`], if it failed with one.
pub(crate) fn last_fault_value() -> Option<Fault> {
    LAST_FAULT.get()
}

impl Runtime {
    /// Runs one intrinsic on the top `count` slots below `sp`. See [`call`].
    fn run_intrinsic<O: Direct>(&mut self, count: usize) -> Result<u64, Failed> {
        if !O::INTRINSIC.def().takes(count) {
            return Err(Failed::Fault(Fault::Arity));
        }
        // An operation in the runtime runs in a step that it does not hold, so it never asks for a collection itself. The
        // call asks first, as for a small allocation. The arguments are below `sp`, which the collection keeps.
        let asked = self.arena.mutate(|mc| room(mc, SMALL));
        let collected = asked == Err(ERR_NEEDS_COLLECTION);
        if collected {
            self.collect_for_call().map_err(Failed::Status)?;
        }
        let mut may_retry = !collected;
        loop {
            let result = self.call_intrinsic::<O>(count);
            // Only the operation knows how much it allocates, so a collection that would have made the room may not have run.
            // Every operation allocates before it changes anything, or changes the same thing when it runs again.
            if result == Err(Fault::OutOfMemory) && may_retry && self.collect_for_retry().map_err(Failed::Status)? {
                forget_failure();
                may_retry = false;
                continue;
            }
            return result.map_err(Failed::Fault);
        }
    }

    /// Calls the intrinsic of `O` on the top `count` slots below `sp`, and notes what it allocated.
    fn call_intrinsic<O: Direct>(&mut self, count: usize) -> Result<u64, Fault> {
        let Runtime { arena, stacks, .. } = self;
        let (result, allocated) = arena.mutate(|mc| {
            let before = mc.made();
            let result = match stacks.arguments(mc, count) {
                Ok((segment, first)) => {
                    let result = Runtime::call_value::<O>(mc, segment, first, count);
                    if result.is_err()
                        && let Some(arguments) = segment.item_slots::<slot::u64>(mc).words().get(first..first + count)
                    {
                        note_origin(O::INTRINSIC, arguments);
                    }
                    result
                }
                Err(_) => Err(Fault::Malformed),
            };
            (result, mc.made().saturating_sub(before))
        });
        // The operation did not ask before it allocated, so the next call asks for what it took.
        note_allocated(allocated);
        result
    }

    /// Calls the intrinsic of `O` on the `count` slots of `segment` from `first` up.
    fn call_value<'gc, O: Direct>(mc: &Mutation<'gc>, segment: Gc<'gc, Segment>, first: usize, count: usize) -> Result<u64, Fault> {
        let words = segment.item_slots::<slot::u64>(mc).words();
        let slots = words.get(first..first + count).ok_or(Fault::Malformed)?;
        let mut few = [Value::NULL; ON_STACK];
        let mut many = ScratchVec::new(mc);
        let args = if count <= ON_STACK {
            for (arg, word) in few.iter_mut().zip(slots) {
                *arg = Value::from_bits(word.get());
            }
            &few[..count]
        } else {
            Runtime::copy_many(&mut many, slots)?;
            &many[..]
        };
        Runtime::metered::<O>(mc, args)
    }

    /// Copies the values of `slots` to `args`, for more than [`ON_STACK`] of them.
    #[cold]
    #[inline(never)]
    fn copy_many<'gc>(args: &mut ScratchVec<'gc, Value<'gc>>, slots: &[Cell<u64>]) -> Result<(), Fault> {
        args.reserve(slots.len()).map_err(|_| Fault::OutOfMemory)?;
        for word in slots {
            args.push(Value::from_bits(word.get())).map_err(|_| Fault::OutOfMemory)?;
        }
        Ok(())
    }

    /// Calls the intrinsic of `O` on `args`, paying from the one allowance that compiled code counts down: whole units of [`PER_FUEL`]
    /// as fuel, and the rest as work, as in a run of the VM. Work beyond the allowance leaves it at zero.
    fn metered<'gc, O: Direct>(mc: &Mutation<'gc>, args: &[Value<'gc>]) -> Result<u64, Fault> {
        let left = mc.work_left();
        let units = left / PER_FUEL;
        let mut fuel = Fuel { run: units, rest: 0 };
        let mut fault = Fault::WrongType;
        // The work that the operation counts itself may use the whole allowance. It pays for it below.
        let outer = mc.begin_work(left);
        let value = O::run::<WasmBackend>(mc, &mut fuel, &mut fault, args);
        let worked = mc.end_work(outer);
        let spent = (units - fuel.left()).saturating_mul(PER_FUEL).saturating_add(worked);
        let failed = value == Value::VALUES;
        if (failed && fault == Fault::OutOfFuel) || mc.spend_work(spent).is_err() {
            // Out of fuel, or more work than is left: the allowance is spent, as at the end of a run of the VM.
            let _spent_all = mc.spend_work(u64::MAX);
        }
        if failed {
            return Err(fault);
        }
        Ok(value.to_bits())
    }
}

#[cfg(test)]
#[path = "tests/intrinsics.rs"]
mod tests;
