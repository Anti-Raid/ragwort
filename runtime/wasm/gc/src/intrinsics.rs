//! Runs the intrinsics of `ragwort-common-intrinsics` for compiled code. See `docs/wasm-abi/coroutines-records-and-calls.md` §4.8.

use std::cell::{Cell, RefCell};

use ragwort_common_types::gc::{Mutation, ScratchVec, Value};
use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_core::{Fault, Fuel};
use ragwort_common_intrinsics::{Def, Direct, EntryFn, Intrinsic, IntrinsicBackend, Operation};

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

use crate::{ERR_OUT_OF_BOUNDS, ERROR_SENTINEL, ErrorCode, OK, Runtime, SMALL, note_allocated, room, set_last_error, with_arena_mut};

thread_local! {
    /// The fault of the last [`call`], if it failed with one.
    static LAST_FAULT: Cell<Option<Fault>> = const { Cell::new(None) };
    /// The intrinsic and the argument bits of the last call that failed with a fault, for the error object that compiled
    /// code raises next. A collection for a call keeps them ([`origin_arguments`]), and a new run forgets them.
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

/// Why the direct call of an intrinsic did not return a result.
enum Stopped {
    /// The intrinsic does not take that many arguments.
    Arity,
    /// A collection should run before the call.
    Room,
    /// The operation failed with this fault.
    Fault(Fault),
}

/// Why an intrinsic call failed.
enum Failed {
    /// A status of the runtime itself, such as a collection that ran out of memory.
    Status(i32),
    /// The operation failed with this fault.
    Fault(Fault),
}

impl Failed {
    /// Records the failure for the last-error word and `gch_last_fault`.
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
        let Some(first) = rt.stacks.used().unwrap_or(0).checked_sub(count) else {
            Failed::Status(ERR_OUT_OF_BOUNDS).report();
            return ERROR_SENTINEL;
        };
        match rt.call_direct::<O>(first, count) {
            Ok(bits) => {
                rt.stacks.pop(count);
                LAST_FAULT.set(None);
                bits
            }
            Err(stopped) => rt.call_again(O::INTRINSIC, O::run::<WasmBackend>, first, count, stopped),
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

/// Returns the argument bits that the next raise may blame, for a collection for a call to keep.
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
    /// Calls the intrinsic of `O` on the `count` slots from `first` up, the top ones below `sp`. It notes what the operation allocated, and asks
    /// compiled code to pause if the collector owes work.
    ///
    /// An operation never asks for a collection itself. So the call asks first, as for a small allocation.
    #[inline(always)]
    fn call_direct<O: Direct>(&self, first: usize, count: usize) -> Result<u64, Stopped> {
        if !Def::arity_takes(O::ARITY, count) {
            return Err(Stopped::Arity);
        }
        self.arena.mutate(|mc| {
            if room(mc, SMALL).is_err() {
                return Err(Stopped::Room);
            }
            let Some(slots) = self.stacks.words(mc).get(first..first + count) else { return Err(Stopped::Fault(Fault::Malformed)) };
            let before = mc.made();
            let result = if count <= ON_STACK {
                Runtime::metered(mc, O::run::<WasmBackend>, &Runtime::few(slots)[..count])
            } else {
                Runtime::metered_many(mc, O::run::<WasmBackend>, slots)
            };
            self.settle_call(mc, before);
            result.map_err(Stopped::Fault)
        })
    }

    /// Notes what an operation allocated since `before`, and asks compiled code to pause if the collector owes work.
    #[inline(always)]
    fn settle_call(&self, mc: &Mutation<'_>, before: usize) {
        // The operation did not ask before it allocated, so the next call asks for what it took.
        note_allocated(mc.made().saturating_sub(before));
        if mc.should_collect() {
            self.stacks.pause_now();
        }
    }

    /// Does what is left of a call of `intrinsic` that `stopped`: collects and calls it once more if that can help, else reports the failure. Pops the
    /// arguments, also when the allowance is spent: that is cleanup.
    #[cold]
    #[inline(never)]
    fn call_again(&mut self, intrinsic: Intrinsic, entry: EntryFn, first: usize, count: usize, stopped: Stopped) -> u64 {
        let result = self.retried(entry, first, count, stopped);
        if let Err(Failed::Fault(fault)) = result
            && fault != Fault::Arity
        {
            self.arena.mutate(|mc| {
                if let Some(arguments) = self.stacks.words(mc).get(first..first + count) {
                    note_origin(intrinsic, arguments);
                }
            });
        }
        self.stacks.pop(count);
        self.pause_if_due();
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
    }

    /// Calls `entry` once more after a collection, if it `stopped` for want of memory.
    fn retried(&mut self, entry: EntryFn, first: usize, count: usize, stopped: Stopped) -> Result<u64, Failed> {
        match stopped {
            Stopped::Arity => return Err(Failed::Fault(Fault::Arity)),
            // The arguments are below `sp`, which the collection keeps.
            Stopped::Room => self.collect_for_call().map_err(Failed::Status)?,
            // Only the operation knows how much it allocates, so a collection that would have made the room may not have run.
            // Every operation allocates before it changes anything, or changes the same thing when it runs again.
            Stopped::Fault(Fault::OutOfMemory) => {
                if !self.collect_for_retry().map_err(Failed::Status)? {
                    return Err(Failed::Fault(Fault::OutOfMemory));
                }
                forget_failure();
            }
            Stopped::Fault(fault) => return Err(Failed::Fault(fault)),
        }
        self.arena.mutate(|mc| {
            let slots = self.stacks.words(mc).get(first..first + count).ok_or(Failed::Fault(Fault::Malformed))?;
            let before = mc.made();
            let result = Runtime::metered_many(mc, entry, slots);
            self.settle_call(mc, before);
            result.map_err(Failed::Fault)
        })
    }

    /// Returns the values of the first [`ON_STACK`] of `slots`, and `Value::NULL` for each one that is missing.
    ///
    /// A loop over the slots would become `memory.copy`, which engines run outside Wasm when its length is not constant. That costs more than
    /// most intrinsics.
    #[inline(always)]
    pub(crate) fn few<'gc>(slots: &[Cell<u64>]) -> [Value<'gc>; ON_STACK] {
        [
            Self::value_or_null(slots, 0),
            Self::value_or_null(slots, 1),
            Self::value_or_null(slots, 2),
            Self::value_or_null(slots, 3),
            Self::value_or_null(slots, 4),
            Self::value_or_null(slots, 5),
            Self::value_or_null(slots, 6),
            Self::value_or_null(slots, 7),
        ]
    }

    #[inline(always)]
    fn value_or_null<'gc>(slots: &[Cell<u64>], index: usize) -> Value<'gc> {
        match slots.get(index) {
            Some(slot) => Value::from_bits(slot.get()),
            None => Value::NULL,
        }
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

    /// Does the work of [`Runtime::metered`] on the values of `slots`, of any number.
    #[inline(never)]
    fn metered_many<'gc>(mc: &Mutation<'gc>, entry: EntryFn, slots: &[Cell<u64>]) -> Result<u64, Fault> {
        let mut args = ScratchVec::new(mc);
        Runtime::copy_many(&mut args, slots)?;
        Runtime::metered(mc, entry, &args)
    }

    /// Calls `entry` on `args`, paying from the one allowance that compiled code counts down: whole units of [`PER_FUEL`]
    /// as fuel, and the rest as work, which the operation spends itself. Work beyond the allowance leaves it at zero.
    #[inline(always)]
    fn metered<'gc>(mc: &Mutation<'gc>, entry: EntryFn, args: &[Value<'gc>]) -> Result<u64, Fault> {
        let units = mc.work_left() / PER_FUEL;
        let mut fuel = Fuel { run: units, rest: 0 };
        let mut fault = Fault::WrongType;
        let value = entry(mc, &mut fuel, &mut fault, args);
        let failed = value == Value::VALUES;
        if (failed && fault == Fault::OutOfFuel) || mc.spend_work((units - fuel.left()).saturating_mul(PER_FUEL)).is_err() {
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
