//! Reads of the objects that belong to a bytecode function, without checks.

#![allow(unsafe_code)]

use std::marker::PhantomData;

use ragwort_common_types::layout::ObjectLayout;

use super::*;

/// The first item of an object, in words from its header.
const fn items<T: ragwort_common_types::gc::Object>() -> usize {
    (ObjectLayout::of::<T>().items_offset() / 8) as usize
}

const CODE_ITEMS: usize = items::<LiteCode>();
const CODE_MODULE: usize = 1 + LiteCode::MODULE.index();
const MODULE_ITEMS: usize = items::<objects::Module>();
const CLOSURE_ITEMS: usize = items::<WasmClosure>();
const CLOSURE_FUNCTION: usize = 1 + WasmClosure::FUNC_IDX.index();
// The closures of functions with one clause and with several have what the loop reads at the same offsets.
const _: () = assert!(CLOSURE_ITEMS == items::<WasmCaseClosure>() && CLOSURE_FUNCTION == 1 + WasmCaseClosure::TABLE_BASE.index());

/// The words that hold the objects.
#[derive(Clone, Copy)]
pub(super) struct Words<'gc> {
    first: *const Cell<u64>,
    _marker: PhantomData<&'gc Cell<u64>>,
}

impl<'gc> Words<'gc> {
    pub(super) fn new(mc: &Mutation<'gc>) -> Self {
        Self { first: mc.object_words().as_ptr(), _marker: PhantomData }
    }

    /// Returns word `at` of the object at word `object`.
    ///
    /// # Safety
    ///
    /// The object must have that word.
    #[inline(always)]
    unsafe fn word(self, object: u32, at: usize) -> u64 {
        // SAFETY: the object is in the arena's memory, which stays for `'gc`, and any bits are a `u64`.
        unsafe { (*self.first.add(object as usize + at)).get() }
    }

    fn object(value: Value<'gc>) -> u32 {
        (value.to_bits() >> 32) as u32
    }

    /// Returns the table slot of the function of `closure`.
    ///
    /// # Safety
    ///
    /// `closure` must be a [`WasmClosure`] or a [`WasmCaseClosure`].
    #[inline(always)]
    pub(super) unsafe fn function(self, closure: Value<'gc>) -> u32 {
        // SAFETY: both types have the field.
        unsafe { self.word(Self::object(closure), CLOSURE_FUNCTION) as u32 }
    }

    /// Returns the code of `closure`, which comes after the captured variables.
    ///
    /// # Safety
    ///
    /// `closure` must be one of the bytecode function with `body`.
    #[inline(always)]
    pub(super) unsafe fn code(self, closure: Value<'gc>, body: &LiteBody) -> Gc<'gc, LiteCode> {
        // SAFETY: whoever makes such a closure gives it this item.
        Gc::forge((unsafe { self.word(Self::object(closure), CLOSURE_ITEMS + body.upvalues as usize) } >> 32) as u32)
    }

    /// Returns captured variable `index` of `closure`.
    ///
    /// # Safety
    ///
    /// `closure` must be a closure of a bytecode function with that variable.
    #[inline(always)]
    pub(super) unsafe fn captured(self, closure: Value<'gc>, index: usize) -> Value<'gc> {
        // SAFETY: the caller says that the item exists.
        Value::from_bits(unsafe { self.word(Self::object(closure), CLOSURE_ITEMS + index) })
    }

    /// Returns constant `index` of `code`.
    ///
    /// # Safety
    ///
    /// An operation of `code` must name the constant.
    #[inline(always)]
    pub(super) unsafe fn constant(self, code: Gc<'gc, LiteCode>, index: usize) -> Value<'gc> {
        // SAFETY: the emitter gives a function every constant that its operations name.
        Value::from_bits(unsafe { self.word(code.region_index(), CODE_ITEMS + index) })
    }

    /// Returns the value of variable `slot` of the module of `code`.
    ///
    /// # Safety
    ///
    /// An operation of `code` must name the variable.
    #[inline(always)]
    pub(super) unsafe fn variable(self, code: Gc<'gc, LiteCode>, slot: usize) -> Value<'gc> {
        // SAFETY: the code of a function has a module from the start, and the module has every variable that the front end gave a slot.
        Value::from_bits(unsafe {
            let module = self.word(code.region_index(), CODE_MODULE) as u32;
            self.word(module, MODULE_ITEMS + slot)
        })
    }
}
