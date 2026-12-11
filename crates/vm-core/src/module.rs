//! Runtime representation of modules: defines the module instances storing top-level variables, and the types that intrinsic
//! operations implemented in Rust receive and return. An operation passes values of the host's own types to a program as external
//! references. See [`ragwort_types::external`] and [`crate::intrinsics`](mod@crate::intrinsics).

use std::any::Any;
use std::fmt;

use ragwort_types::gc::{Frame, Gc, Mutation, OutOfMemory, Value};
use ragwort_types::vector::Vectors;

use crate::objects::{Module, ModuleFields, Task};
use crate::{Fault, Fuel};

/// The result returned by a host function invocation to the virtual machine.
pub enum Reply<'gc> {
    Value(Value<'gc>),
    /// Invokes the specified procedure with arguments provided in a Scheme list as a tail call replacing the host call.
    Call(Value<'gc>, Value<'gc>),
    /// Raises an exception condition with the specified value, equivalent to calling `raise`.
    Raise(Value<'gc>),
    /// Hands the values in the proper list to the host and waits for it. The run ends with `ragwort_vm::Outcome::Yielded`. No coroutine
    /// sees the yield: the task that made the call waits, and so does every task that waits for it. The host resumes them as a whole.
    /// See `ragwort_vm::Machine::resume_coroutine`.
    ///
    /// The values that the host resumes with are the values of the call. A value that the host raises is raised at the call.
    /// A task that is being closed cannot wait: the call fails with [`Fault::NotPending`].
    HostYield(Value<'gc>),
    /// Suspends the coroutine that made the call, as `co/yield` does. Its resumer gets the values in the proper list. The values that
    /// resume the coroutine are the values of the call, and a value raised into it with `co/resume-error` is raised at the call.
    /// Outside any coroutine, the call fails with [`Fault::NoCoroutine`]: the machine's first task does not yield this way.
    Yield(Value<'gc>),
    /// Calls `procedure` with the values in the proper list `args`, and goes on in another reply operation of the same group when
    /// it returns. `then` is the number of that operation in its group. Its arguments are `state` and then the values that the
    /// procedure returned. Its reply is the reply of the first operation's call, and it can be another reply of this kind.
    ///
    /// The procedure runs as an ordinary call: it can wait, raise, and be captured in a continuation. A continuation that is entered
    /// again runs the second operation again with the same `state`. So what the operations keep between calls goes in `state`, which
    /// they should not change in place.
    CallThen { procedure: Value<'gc>, args: Value<'gc>, then: u16, state: Value<'gc> },
    /// Works as [`Reply::CallThen`], and also catches what the call raises. The operation numbered `catch` then runs instead of
    /// `then`, with `state` and the raised value, after the `dynamic-wind` exits between the raise and the call. Its reply is the
    /// reply of the first operation's call. A fault that stops the machine, such as running out of fuel, is not caught.
    ///
    /// The record of the call catches only while the call runs: a raise in `then` or `catch` goes past it.
    TryCallThen { procedure: Value<'gc>, args: Value<'gc>, then: u16, catch: u16, state: Value<'gc> },
    /// Ends the run with `ragwort_vm::Outcome::HostCall`, so the host makes the call between steps and the collector can run
    /// meanwhile. The arguments stay in the caller's registers, where `ragwort_vm::Machine::pending_call` reads them.
    /// `ragwort_vm::Machine::answer` gives the call's reply.
    ///
    /// Allowed in every task, the machine's first task included, and in the `dynamic-wind` exits that
    /// `ragwort_vm::Machine::unwind` and `ragwort_vm::Machine::kill_coroutine` run. Nothing else runs before the answer.
    HostCall,
}

/// Provides host functions with execution context: access to the garbage collector mutation context and VM fuel management.
pub struct HostContext<'s, 'gc> {
    pub mc: &'s Mutation<'gc>,
    pub fuel: &'s mut Fuel,
    /// The running task, or `None` when the compiler runs an operation to fold a call.
    pub task: Option<Gc<'gc, Task>>,
}

impl<'s, 'gc> HostContext<'s, 'gc> {
    #[inline]
    pub fn mc(&self) -> &'s Mutation<'gc> {
        self.mc
    }

    /// Deducts `units` of execution fuel for computational work performed by the host call, returning [`Fault::OutOfFuel`] if remaining fuel is exceeded.
    #[inline]
    pub fn charge(&mut self, units: u64) -> Result<(), Fault> {
        self.fuel.spend(units)
    }
}

/// Accessor for host function arguments located directly within the caller's execution frame registers.
#[derive(Clone, Copy)]
pub struct HostArgs<'s, 'gc> {
    frame: Frame<'s, 'gc>,
    base: u8,
    len: u8,
}

impl<'s, 'gc> HostArgs<'s, 'gc> {
    #[inline]
    pub fn registers(frame: Frame<'s, 'gc>, base: u8, len: u8) -> Self {
        HostArgs { frame, base, len }
    }

    #[inline]
    pub fn len(self) -> usize {
        usize::from(self.len)
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn get(self, index: usize) -> Option<Value<'gc>> {
        let index = u8::try_from(index).ok().filter(|&index| index < self.len)?;
        Some(self.frame.get(self.base + index))
    }

    /// Returns the arguments after the first `count`. There are none if `count` is the number of arguments or more.
    #[inline]
    pub fn after(self, count: usize) -> Self {
        let skipped = u8::try_from(count).map_or(self.len, |count| count.min(self.len));
        HostArgs { frame: self.frame, base: self.base + skipped, len: self.len - skipped }
    }

    #[inline]
    pub fn iter(self) -> impl ExactSizeIterator<Item = Value<'gc>> + use<'s, 'gc> {
        (0..self.len()).map(move |i| self.get(i).expect("an argument below the count"))
    }
}

impl fmt::Debug for HostArgs<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_list().entries(self.iter()).finish()
    }
}

/// Module objects and their compiler interfaces: `Modules(mc).interface::<T>(module)`.
#[derive(Clone, Copy)]
pub struct Modules<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Modules<'_, 'gc> {
    /// Creates a new [`Module`] named `name` with uninitialized top-level variable slots corresponding to `names`.
    pub fn make(self, name: Value<'gc>, names: &[Value<'gc>]) -> Result<Gc<'gc, Module>, OutOfMemory> {
        let mc = self.0;
        let vector = Vectors::new(mc).immutable_from_slice(names)?.value(mc);
        let interface: Box<dyn Any> = Box::new(());
        Module::new(mc, name, vector, mc.frozen(interface)?, names.len(), Value::UNDEFINED)
    }

    /// Downcasts and returns a reference to the compiler export interface stored in `module` if it matches type `T`.
    pub fn interface<T: Any>(self, module: Gc<'gc, Module>) -> Option<&'gc T> {
        let mc = self.0;
        module.interface(mc)?.downcast_ref()
    }

    /// Stores compiler export metadata `interface` into `module`.
    pub fn set_interface<T: Any>(self, module: Gc<'gc, Module>, interface: T) -> Result<(), OutOfMemory> {
        let mc = self.0;
        let interface: Box<dyn Any> = Box::new(interface);
        module.set_interface(mc, mc.frozen(interface)?);
        Ok(())
    }

    /// Returns `true` if an encoded arity integer (formatted as in [`Bytecode`](crate::objects::Bytecode)) accepts `count` arguments.
    #[inline]
    pub fn takes(arity: i64, count: usize) -> bool {
        let count = count as i64;
        if arity == count {
            true
        } else if arity < 0 {
            count >= -(arity + 1)
        } else {
            crate::frame::Shape::of(arity).takes(count as u64)
        }
    }
}

