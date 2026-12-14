//! The handle types: one for each kind of object.

use std::fmt;
use std::marker::PhantomData;

use ragwort_common_types::bytevector::AnyBytevector;
use ragwort_common_types::external::ExternalRef;
use ragwort_common_types::gc::{self, ForeignRoot, Gc, Handle, Mutation, OutOfMemory, WeakHandle};
use ragwort_common_types::num::Nums;
use ragwort_common_types::string::{Str, Strings};
use ragwort_common_types::table;
use ragwort_common_types::vector::EveryVector;
use ragwort_common_types::{pair, symbol, syntax};
use ragwort_bytecode_vm::objects;

mod sealed {
    use ragwort_common_types::gc::{Handle, Mutation, OutOfMemory, Value};

    /// Makes a handle type of a handle that is known to hold a value of the type's kind.
    pub trait Wrap: Sized {
        fn wrap(handle: Handle) -> Self;

        /// Returns a weak handle of `value`, or `None` if `value` is of another kind.
        fn weak_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Option<super::Weak<Self>>, OutOfMemory>;
    }
}

/// Defines the handle types. Each entry gives the type, the view that the arena crates have for the kind, a noun for messages, and a block that
/// returns the view of a value, or `None` if the value is of another kind.
macro_rules! handles {
    ($($(#[$doc:meta])* $name:ident: $view:ty, $noun:literal, ($mc:ident, $value:ident) $find:block)*) => {$(
        $(#[$doc])*
        ///
        /// The handle keeps the value alive and has no lifetime. It is made and read inside a step.
        #[derive(Clone, PartialEq, Eq, Debug)]
        pub struct $name(Handle);

        impl $name {
            fn view<'gc>($mc: &Mutation<'gc>, $value: gc::Value<'gc>) -> Option<$view> $find

            /// Returns a handle of `value`, which the caller knows to be of this kind.
            pub(crate) fn known<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<Self, OutOfMemory> {
                debug_assert!(Self::view(mc, value).is_some(), concat!("the value is a ", $noun));
                Ok(Self(Handle::new(mc, value)?))
            }

            /// Returns a handle of `value`, or `None` if `value` is of another kind.
            pub fn of<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<Option<Self>, OutOfMemory> {
                if Self::view(mc, value).is_none() {
                    return Ok(None);
                }
                Ok(Some(Self(Handle::new(mc, value)?)))
            }

            /// Returns the value as the arena's view of its kind. Fails if the handle is of an object of another arena.
            #[inline]
            pub fn get<'gc>(&self, mc: &Mutation<'gc>) -> Result<$view, ForeignRoot> {
                Ok(Self::view(mc, self.0.get(mc)?).expect(concat!("the handle holds a ", $noun)))
            }

            /// Returns the value. Fails if the handle is of an object of another arena.
            #[inline]
            pub fn value<'gc>(&self, mc: &Mutation<'gc>) -> Result<gc::Value<'gc>, ForeignRoot> {
                self.0.get(mc)
            }

            /// Returns the handle without its kind.
            pub fn handle(&self) -> &Handle {
                &self.0
            }

            /// Returns the handle without its kind.
            pub fn into_handle(self) -> Handle {
                self.0
            }

            /// Returns a weak handle of the same value. It does not keep the value alive.
            pub fn downgrade(&self) -> Weak<Self> {
                Weak { handle: self.0.downgrade(), kind: PhantomData }
            }

            /// Returns a weak handle of `value`, or `None` if `value` is of another kind. No handle that keeps the value alive is
            /// made on the way.
            pub fn weak_of<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<Option<Weak<Self>>, OutOfMemory> {
                if Self::view(mc, value).is_none() {
                    return Ok(None);
                }
                Ok(Some(Weak { handle: WeakHandle::new(mc, value)?, kind: PhantomData }))
            }
        }

        impl sealed::Wrap for $name {
            fn wrap(handle: Handle) -> Self {
                Self(handle)
            }

            fn weak_of<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<Option<Weak<Self>>, OutOfMemory> {
                $name::weak_of(mc, value)
            }
        }
    )*};
}

handles! {
    /// A handle of a string. A string of up to 7 bytes is not an object, and its handle costs the arena nothing.
    RagwortString: Str<'gc>, "string", (mc, value) { Strings::new(mc).string(value) }

    /// A handle of a symbol.
    Symbol: symbol::Symbol<'gc>, "symbol", (_mc, value) { symbol::Symbol::of(value) }

    /// A handle of a keyword, such as `#:name`.
    Keyword: symbol::Keyword<'gc>, "keyword", (_mc, value) { symbol::Keyword::of(value) }

    /// A handle of a number of any kind: an integer of any size, a ratio, a flonum or a complex number.
    Number: ragwort_common_types::num::Number<'gc>, "number", (mc, value) { Nums::new(mc).number(value) }

    /// A handle of a bytevector: mutable, read-only, or over bytes that the host owns.
    Bytevector: AnyBytevector<'gc>, "bytevector", (_mc, value) { AnyBytevector::of(value) }

    /// A handle of a pair.
    Pair: pair::Pair<'gc>, "pair", (_mc, value) { pair::Pair::of(value) }

    /// A handle of a vector: mutable, read-only, or over items that the host owns.
    Vector: EveryVector<'gc>, "vector", (_mc, value) { EveryVector::of(value) }

    /// A handle of a table.
    Table: table::Table<'gc>, "table", (_mc, value) { table::Table::of(value) }

    /// A handle of an instance of a struct type.
    Struct: Gc<'gc, objects::Struct>, "struct", (mc, value) { value.downcast::<objects::Struct>(mc) }

    /// A handle of a procedure: a closure, a continuation or a keyword procedure.
    Procedure: gc::Value<'gc>, "procedure", (mc, value) { if ragwort_bytecode_vm::Procedures(mc).is_procedure(value) {
        Some(value)
    } else {
        None
    } }

    /// A handle of a coroutine.
    Coroutine: Gc<'gc, objects::Task>, "coroutine", (mc, value) { value.downcast::<objects::Task>(mc) }

    /// A handle of a value of a host type.
    External: ExternalRef<'gc>, "external value", (_mc, value) { ExternalRef::of(value) }

    /// A handle of a box.
    BoxRef: Gc<'gc, objects::Box>, "box", (mc, value) { value.downcast::<objects::Box>(mc) }

    /// A handle of a string builder.
    StringBuilder: Gc<'gc, objects::StringBuilder>, "string builder", (mc, value) { value.downcast::<objects::StringBuilder>(mc) }

    /// A handle of a string buffer.
    StringBuffer: Gc<'gc, objects::StringBuffer>, "string buffer", (mc, value) { value.downcast::<objects::StringBuffer>(mc) }

    /// A handle of a prompt tag: one that a program made, or the default tag.
    PromptTag: gc::Value<'gc>, "prompt tag", (mc, value) { if value == gc::Value::DEFAULT_TAG || value.downcast::<objects::Tag>(mc).is_some() {
        Some(value)
    } else {
        None
    } }

    /// A handle of an error object.
    ErrorObject: Gc<'gc, objects::Condition>, "error object", (mc, value) { value.downcast::<objects::Condition>(mc) }

    /// A handle of a syntax object.
    Syntax: syntax::Syntax<'gc>, "syntax object", (_mc, value) { syntax::Syntax::of(value) }

    /// A handle of a struct type.
    StructType: Gc<'gc, objects::StructType>, "struct type", (mc, value) { value.downcast::<objects::StructType>(mc) }

    /// A handle of a weak reference that a program made. It keeps the reference alive, not what the reference refers to. It is not a
    /// [`Weak`], which is a handle that keeps nothing alive.
    WeakRef: Gc<'gc, objects::WeakRef>, "weak reference", (mc, value) { value.downcast::<objects::WeakRef>(mc) }

    /// A handle of an ephemeron table.
    EphemeronTable: Gc<'gc, objects::EphemeronTable>, "ephemeron table", (mc, value) { value.downcast::<objects::EphemeronTable>(mc) }

    /// A handle of a value of any kind. [`Value`](crate::Value) uses it for the kinds that have no handle type of their own.
    Other: gc::Value<'gc>, "value", (_mc, value) { Some(value) }
}

/// A string cursor: a position in the text of a string. It is no object, so it is plain data.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StringCursor {
    offset: usize,
    text: u32,
}

impl StringCursor {
    /// Returns `value` as a cursor, or `None` if `value` is of another kind.
    pub fn of(value: gc::Value<'_>) -> Option<Self> {
        let (offset, text) = value.as_cursor()?;
        Some(Self { offset, text })
    }

    /// Returns the cursor as a value of an arena. It needs no step.
    pub fn value<'gc>(self) -> gc::Value<'gc> {
        gc::Value::cursor(self.offset, self.text).expect("the parts come from a cursor")
    }

    /// Returns the position, as a count of bytes from the start of the text.
    pub fn offset(self) -> usize {
        self.offset
    }

    /// Returns the hash of the text that the cursor is a position in. An operation refuses a cursor of another text by it.
    pub fn text(self) -> u32 {
        self.text
    }
}

/// A handle that does not keep its value alive. `T` is the handle type that it was made of.
///
/// [`Weak::upgrade`] returns a handle while the object is alive, and `None` once a collection has freed it.
pub struct Weak<T> {
    handle: WeakHandle,
    kind: PhantomData<fn() -> T>,
}

impl<T: sealed::Wrap> Weak<T> {
    /// Returns a handle that keeps the value alive, or `None` if the object has been freed. It needs no step.
    pub fn upgrade(&self) -> Option<T> {
        self.handle.upgrade().map(T::wrap)
    }
}

impl<T: sealed::Wrap> Weak<T> {
    /// Returns a weak handle of `value`, or `None` if `value` is not of the kind of `T`. It is `T::weak_of`, written from this side:
    /// `Weak::<Table>::of(mc, value)`.
    pub fn of<'gc>(mc: &Mutation<'gc>, value: gc::Value<'gc>) -> Result<Option<Self>, OutOfMemory> {
        T::weak_of(mc, value)
    }
}

impl<T> Weak<T> {
    /// Returns the weak handle without its kind.
    pub fn handle(&self) -> &WeakHandle {
        &self.handle
    }
}

impl<T> Clone for Weak<T> {
    fn clone(&self) -> Self {
        Self { handle: self.handle.clone(), kind: PhantomData }
    }
}

impl<T> fmt::Debug for Weak<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_tuple("Weak").field(&self.handle).finish()
    }
}
