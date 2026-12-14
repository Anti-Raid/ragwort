//! Runs the intrinsics of `ragwort-wasm-intrinsics` for compiled code. See ABI.md §4.8.

use std::cell::Cell;

use ragwort_types::gc::{Mutation, ScratchVec, Value};
use ragwort_types::vector::AnyVector;
use ragwort_vm_core::equal::PER_FUEL;
use ragwort_vm_core::{Fault, Fuel, IntrinsicFn, ValueFns};
use ragwort_wasm_intrinsics::TABLES;

use crate::{ERR_NEEDS_COLLECTION, ERR_OUT_OF_BOUNDS, ERROR_SENTINEL, ErrorCode, OK, Runtime, SMALL, note_allocated, room, set_last_error, with_arena_mut};

thread_local! {
    /// The fault of the last [`intrinsic`] call, as an index into [`Fault::KINDS`], or `-1` if it did not fail with one.
    static LAST_FAULT: Cell<i32> = const { Cell::new(-1) };
}

/// The most arguments that a call copies onto the Rust stack. More go into a charged scratch vector.
const ON_STACK: usize = 8;

/// Why an intrinsic call failed.
enum Failed {
    /// A status of the runtime itself, such as a collection that ran out of memory.
    Status(i32),
    /// The operation, or the lookup of it, failed with this fault.
    Fault(Fault),
}

impl Failed {
    /// Records the failure for `gc_last_error` and `gc_last_fault`.
    fn report(self) {
        match self {
            Failed::Status(status) => {
                LAST_FAULT.set(-1);
                set_last_error(status);
            }
            Failed::Fault(fault) => {
                LAST_FAULT.set(i32::try_from(fault.kind()).unwrap_or(i32::MAX));
                set_last_error(fault.code());
            }
        }
    }
}

/// Runs operation `op` of the group at position `group` of the standard groups on the top `count` slots of the shadow
/// stack, deepest first, and pops them. Returns the result, or [`ERROR_SENTINEL`] with the error in `gc_last_error`.
///
/// Fails with `ERR_OUT_OF_BOUNDS`, and pops nothing, when the shadow stack holds fewer than `count` slots. Every other
/// failure pops the arguments too.
pub fn intrinsic(group: u32, op: u32, count: u32) -> u64 {
    with_arena_mut(ERROR_SENTINEL, |rt| {
        let count = count as usize;
        if count > rt.shadow_depth {
            Failed::Status(ERR_OUT_OF_BOUNDS).report();
            return ERROR_SENTINEL;
        }
        let result = rt.run_intrinsic(group, op, count);
        // The arguments go even when the allowance is spent: popping them is cleanup, which the call's pushes paid for.
        rt.clear_shadow(count);
        match result {
            Ok(bits) => {
                LAST_FAULT.set(-1);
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

/// Returns the fault of the last [`intrinsic`] call as an index into [`Fault::KINDS`], or `-1` if it did not fail with one.
pub fn last_fault() -> i32 {
    LAST_FAULT.get()
}

impl Runtime {
    /// Runs one intrinsic on the top `count` slots of the shadow stack. See [`intrinsic`].
    fn run_intrinsic(&mut self, group: u32, op: u32, count: usize) -> Result<u64, Failed> {
        let fns = Runtime::value_fns(group, op, count).map_err(Failed::Fault)?;
        // An operation in the runtime runs in a step that it does not hold, so it never asks for a collection itself. The
        // call asks first, as for a small allocation. The arguments are on the shadow stack, which the collection keeps.
        let asked = self.arena.mutate(|mc| room(mc, SMALL));
        if asked == Err(ERR_NEEDS_COLLECTION) {
            self.collect_for_call().map_err(Failed::Status)?;
        }
        let shadow = self.roots;
        let depth = self.shadow_depth;
        let (result, allocated) = self.arena.mutate(|mc| {
            let before = mc.used();
            let result = Runtime::call_value(mc, fns, shadow, depth - count, depth);
            (result, mc.used().saturating_sub(before))
        });
        // The operation did not ask before it allocated, so the next call asks for what it took.
        note_allocated(allocated);
        result.map_err(Failed::Fault)
    }

    /// Returns the entry points of a value operation that takes `count` arguments.
    fn value_fns(group: u32, op: u32, count: usize) -> Result<ValueFns, Fault> {
        let table = TABLES.get(group as usize).ok_or(Fault::Malformed)?;
        let operation = table.ops.get(op as usize).ok_or(Fault::Malformed)?;
        // A reply operation calls procedures or changes the continuation, which compiled code does itself.
        let IntrinsicFn::Value(fns) = operation.run else {
            return Err(Fault::Malformed);
        };
        if !operation.takes(count) {
            return Err(Fault::Arity);
        }
        Ok(fns)
    }

    /// Calls `fns` on slots `first..end` of the shadow stack in root slot `shadow`.
    fn call_value<'gc>(mc: &Mutation<'gc>, fns: ValueFns, shadow: usize, first: usize, end: usize) -> Result<u64, Fault> {
        let Some(AnyVector::Mutable(stack)) = AnyVector::of(mc.root(shadow)) else {
            return Err(Fault::Malformed);
        };
        let items = stack.items(mc);
        let count = end - first;
        if count <= ON_STACK {
            let mut args = [Value::NULL; ON_STACK];
            for (index, slot) in args.iter_mut().take(count).enumerate() {
                *slot = items.get(first + index);
            }
            return Runtime::metered(mc, fns, &args[..count]);
        }
        let mut args = ScratchVec::new(mc);
        args.reserve(count).map_err(|_| Fault::OutOfMemory)?;
        for index in first..end {
            args.push(items.get(index)).map_err(|_| Fault::OutOfMemory)?;
        }
        Runtime::metered(mc, fns, &args)
    }

    /// Calls `fns` on `args`, paying from the one allowance that compiled code counts down: whole units of [`PER_FUEL`]
    /// as fuel, and the rest as work, as in a run of the VM. Work beyond the allowance leaves it at zero.
    fn metered<'gc>(mc: &Mutation<'gc>, fns: ValueFns, args: &[Value<'gc>]) -> Result<u64, Fault> {
        let left = mc.work_left();
        let units = left / PER_FUEL;
        let mut fuel = Fuel { run: units, rest: 0 };
        let mut fault = Fault::WrongType;
        // The work that the operation counts itself may use the whole allowance. It pays for it below.
        let outer = mc.begin_work(left);
        let value = (fns.slice)(mc, &mut fuel, None, &mut fault, args);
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
