//! Runtime representation of modules: defines the module instances storing top-level variables, and the types that intrinsic
//! operations implemented in Rust receive and return. An operation passes values of the host's own types to a program as external
//! references. See [`ragwort_common_types::external`] and [`crate::intrinsics`](mod@crate::intrinsics).

use std::any::Any;

use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::vector::Vectors;

use crate::objects::{Module, ModuleFields};
use crate::Fuel;

/// Provides host functions with execution context: access to the garbage collector mutation context and VM fuel management.
pub struct HostContext<'s, 'gc> {
    pub mc: &'s Mutation<'gc>,
    pub fuel: &'s mut Fuel,
}

impl<'s, 'gc> HostContext<'s, 'gc> {
    #[inline]
    pub fn mc(&self) -> &'s Mutation<'gc> {
        self.mc
    }
}

/// Module objects and their compiler interfaces: `Modules(mc).interface::<T>(module)`.
#[derive(Clone, Copy)]
pub struct Modules<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'gc> Modules<'_, 'gc> {
    /// Creates a new [`Module`] named `name` with uninitialized top-level variable slots corresponding to `names`.
    pub fn make(self, name: Symbol<'gc>, names: &[Value<'gc>]) -> Result<Gc<'gc, Module>, OutOfMemory> {
        let mc = self.0;
        let vector = Vectors::new(mc).immutable_from_slice(names)?.value(mc);
        let interface: Box<dyn Any> = Box::new(());
        Module::new(mc, name.value(mc), vector, mc.frozen(interface)?, names.len(), Value::UNDEFINED)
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

    /// Returns `true` if an encoded arity integer (formatted as by [`crate::arity::Shape::encode`]) accepts `count` arguments.
    #[inline]
    pub fn takes(arity: i64, count: usize) -> bool {
        let count = count as i64;
        if arity == count {
            true
        } else if arity < 0 {
            count >= -(arity + 1)
        } else {
            crate::arity::Shape::of(arity).takes(count as u64)
        }
    }
}

