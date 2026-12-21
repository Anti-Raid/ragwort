//! Host calls: Rust functions that a program calls by name, on every back end.
//!
//! A host call is a type that implements [`HostCall`]. `#[host_call]` makes one from a plain function, and
//! `#[derive(HostLibrary)]` gathers several into a [`HostLibrary`]. A call is generic over its context [`HostCx`], so
//! each back end runs its own copy, with its value operations inlined.
//!
//! The compiler trusts only the [`HostFlags`] of a call and the arity of its arguments. A call can call back into the program,
//! so it is never folded, and it runs as a call that can appear in a continuation.
//!
//! ```text
//! #[host_call(name = "string-shout", flags = DISCARD | REORDER)]
//! fn shout(text: String) -> String {
//!     text.to_uppercase()
//! }
//!
//! #[host_call(name = "call-twice")]
//! fn call_twice<'gc, C: HostCx<'gc>>(cx: &mut C, procedure: C::Value) -> Result<Reply<C::Value>, Fault> {
//!     if let Called::Raised(raised) = cx.call(procedure, &[])? {
//!         return Ok(Reply::Raise(raised));
//!     }
//!     Ok(cx.call(procedure, &[])?.into())
//! }
//!
//! #[derive(HostLibrary)]
//! enum TextHosts {
//!     Shout,
//!     CallTwice,
//! }
//! ```
//!
//! `#[host_call]` keeps the function and adds a unit struct named after it in camel case, which implements [`HostCall`]. The
//! parameters after an optional first `&mut C` context are read with [`FromArg`], and a parameter of type `C::Value` or
//! `C::Handle` takes the argument as it is. The result goes through [`IntoValue`]. It can also be `C::Value`, a [`Reply`], or a
//! `Result` of any of these whose error converts into a [`Fault`]. The arity is the number of parameters.
//!
//! A parameter of type `C::Table`, `C::Shape`, `C::Symbol`, `C::Vector` or `C::Str` is checked once with [`HostKind`], and a
//! result of one of these types is returned as its value. Rust's coherence rules forbid a [`FromArg`] impl for an associated
//! type, so the macro reads these types itself.
//!
//! The context is generic: a first parameter `&mut T` for a type `T` that is not a type parameter, such as the VM's context, is
//! refused. A call then runs on every back end.
//!
//! ```compile_fail
//! use ragwort_common_core::host::host_call;
//!
//! struct OneBackEnd;
//!
//! // error: host calls are generic over the context: take `cx: &mut C` with `C: HostCx<'gc>`
//! #[host_call(crate = ragwort_common_core::host, name = "one-back-end")]
//! fn one_back_end(cx: &mut OneBackEnd) -> bool {
//!     true
//! }
//! ```
//!
//! [`HostTable`] and [`HostVector`] are tables and vectors whose data the host keeps. A program reads them in place:
//! [`HostCx::external_table`] and [`HostCx::external_vector`] wrap them, on every back end.
//!
//! In `#[derive(HostLibrary)]`, each variant names a host call type: the type of the variant's name, or the one written in
//! `#[host(Type)]`. The entries are numbered in order from 0.
//!
//! The generated code names `ragwort::host`, the module of the embedder crate. Inside ragwort, `#[host_call(crate = path)]` and
//! `#[host_library(crate = path)]` name the module to use in its place, such as `ragwort_common_core::host`.

use std::any::Any;
use std::marker::PhantomData;
use std::ops::Range;
use std::rc::Rc;
use std::sync::Arc;

use ragwort_common_types::cache::CACHE_LIMIT;
use ragwort_common_types::external::ExternalKind;
// Host-owned tables and vectors read keys and stored values as these.
pub use ragwort_common_types::table::{Key, Refused};

use crate::Traits;
use crate::{Argument, Expected};

// The code of the macros names these here.
pub use crate::ExpectedArity;
pub use crate::module::Reply;
pub use crate::fault::Fault;

pub use ragwort_common_derive::{HostLibrary, host_call};

bitflags::bitflags! {
    /// What the compiler may assume about the calls of a host function. Nothing else is trusted.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct HostFlags: u8 {
        /// A call whose result is unused can be dropped. The function must then have no effect that matters, and it must not
        /// refuse its arguments: the error of a dropped call is lost.
        const DISCARD = 1;
        /// Calls have no effect that another such call could see, so they can run in any order. A call may still fault.
        const REORDER = 1 << 1;
        /// The call runs for its first argument: a procedure, a symbol, or a pair whose car is a symbol. Its errors are named
        /// after that argument and do not list it. See [`Traits::FOR_FIRST`].
        const FOR_FIRST = 1 << 2;
    }
}

/// A prebuilt module stores the flags of the host calls that it calls.
impl ragwort_common_types::Wire for HostFlags {
    const SHAPE: u64 = ragwort_common_types::wire::shape_of("HostFlags");

    fn write(&self, out: &mut ragwort_common_types::wire::Writer) {
        out.u8(self.bits());
    }

    fn read(input: &mut ragwort_common_types::wire::Reader<'_>) -> Result<Self, ragwort_common_types::wire::Malformed> {
        HostFlags::from_bits(input.u8()?).ok_or(ragwort_common_types::wire::Malformed)
    }
}

impl HostFlags {
    /// Returns the [`Traits`] that the compiler uses for a call. A host call can see the running task, so without
    /// [`HostFlags::REORDER`] it stays in place.
    pub const fn traits(self) -> Traits {
        let mut traits = Traits::DYNAMIC;
        if self.contains(HostFlags::DISCARD) {
            traits = traits.union(Traits::DISCARD);
        }
        if self.contains(HostFlags::REORDER) {
            traits = traits.union(Traits::REORDER);
        }
        if self.contains(HostFlags::FOR_FIRST) {
            traits = traits.union(Traits::FOR_FIRST);
        }
        traits
    }
}

/// The declaration of a host call: the name that a program calls it by, the numbers of arguments it takes, and its flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostDef {
    pub name: &'static str,
    pub arity: ExpectedArity,
    pub flags: HostFlags,
}

/// A host call. See the [module docs](self).
pub trait HostCall {
    const DEF: HostDef;

    /// Runs the call on the arguments in `cx`. Their number is one that [`HostDef::arity`] takes.
    fn call<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<Reply<C::Value>, Fault>;
}

/// Host calls that a runtime installs together. A program names entry `n` of the library by its name in `DEFS[n]`.
pub trait HostLibrary {
    const DEFS: &'static [HostDef];

    /// Runs entry `entry` on the arguments in `cx`. An entry past the end fails with [`Fault::Malformed`].
    fn run<'gc, C: HostCx<'gc>>(entry: u16, cx: &mut C) -> Result<Reply<C::Value>, Fault>;
}

/// How a call into the program from a host call ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Called<V> {
    /// The first value that the procedure returned, or void if it returned none.
    Done(V),
    /// The value that the procedure raised and did not catch.
    Raised(V),
}

/// A host call replies with how its call ended: it returns the value, or raises it again.
impl<V> From<Called<V>> for Reply<V> {
    fn from(called: Called<V>) -> Self {
        match called {
            Called::Done(value) => Reply::Value(value),
            Called::Raised(raised) => Reply::Raise(raised),
        }
    }
}

/// What a host call can do on a back end: read its arguments, pay fuel, read and make values, keep values, and call procedures.
///
/// A value stays valid until the call returns: a collection during a host call keeps every value that the call is given,
/// makes or reads (see [`HostCx::scope`]). A [`HostCx::Handle`] keeps a value past it, and a [`Kept`] keeps a typed one.
///
/// The typed values, such as [`HostCx::Table`], are values that a check found to be of that type. Their operations take them
/// without checking again. Readers that may ask the back end, such as for a bignum or the data of an external reference, take
/// `&mut self`: on wasm they call the runtime's exports.
pub trait HostCx<'gc>: Sized {
    type Value: Typed<Kind = AsValue>;
    /// What keeps a value alive past a call: a root of the back end. [`Kept`] wraps it with the type of the value. It borrows
    /// nothing, so a host can store it anywhere.
    type Handle: Clone + 'static;
    /// A table: one of the program's, or one that the host keeps (see [`HostTable`]).
    type Table: Typed<Kind = AsTable>;
    /// The keys, in order, of the tables that share it. Tables of a shape store their values by position.
    type Shape: Typed<Kind = AsShape>;
    type Symbol: Typed<Kind = AsSymbol>;
    /// A vector: one of the program's, or one that the host keeps (see [`HostVector`]).
    type Vector: Typed<Kind = AsVector>;
    /// A string. Its text stays in the back end's heap until [`HostCx::str_text`] copies it.
    type Str: Typed<Kind = AsStr>;

    /// Returns the number of arguments.
    fn len(&self) -> usize;

    /// Returns whether the call has no arguments.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns argument `position`, or `None` if there are fewer arguments.
    fn arg(&self, position: usize) -> Option<Self::Value>;

    /// Takes `units` of fuel for work that the call does. Fails with [`Fault::OutOfFuel`] if less is left.
    fn charge(&mut self, units: u64) -> Result<(), Fault>;

    fn void(&self) -> Self::Value;
    fn boolean(&self, boolean: bool) -> Self::Value;
    /// Returns the boolean that `value` is, or `None` if it is no boolean.
    fn as_boolean(&self, value: Self::Value) -> Option<bool>;
    /// Returns whether `value` is a true value: anything but `#f`, `#nil` and `#none`.
    fn is_true(&self, value: Self::Value) -> bool;
    fn char(&self, character: char) -> Self::Value;
    fn as_char(&self, value: Self::Value) -> Option<char>;
    fn integer(&mut self, integer: i64) -> Result<Self::Value, Fault>;
    /// Returns the exact integer that `value` is, or `None` if it is no exact integer or does not fit an `i64`.
    fn as_integer(&mut self, value: Self::Value) -> Option<i64>;
    fn real(&mut self, real: f64) -> Result<Self::Value, Fault>;
    /// Returns `value` as an `f64` if it is a flonum or an exact integer that fits an `i64`.
    fn as_real(&mut self, value: Self::Value) -> Option<f64>;

    /// Makes a string. It costs fuel by its length.
    fn string(&mut self, text: &str) -> Result<Self::Str, Fault>;
    /// Returns a copy of the string `value`, or `None` if it is no string. It costs fuel by its length.
    fn as_string(&mut self, value: Self::Value) -> Result<Option<String>, Fault>;
    fn as_str(&mut self, value: Self::Value) -> Option<Self::Str>;
    fn str_value(&self, string: Self::Str) -> Self::Value;
    /// Returns the number of characters of `string`.
    fn str_len(&mut self, string: Self::Str) -> Result<usize, Fault>;
    /// Returns the number of UTF-8 bytes of `string`.
    fn str_byte_len(&mut self, string: Self::Str) -> Result<usize, Fault>;
    /// Returns a copy of the text of `string`. It costs fuel by its length.
    fn str_text(&mut self, string: Self::Str) -> Result<String, Fault>;
    /// Makes a string of the host's `text` without copying it. Wasm reads it into its memory only when an operation needs the
    /// characters; the length, `eq?` and passing it on need no read. Text shorter than 64 bytes is copied at once. The arena
    /// counts its bytes.
    fn external_string<T: HostText>(&mut self, text: T) -> Result<Self::Str, Fault>;
    /// Returns a clone of the host's text that `string` was made of by [`HostCx::external_string`], with the byte range of
    /// `string` in it, or `None` if `string` is not a part of such a text of type `T`. Nothing is read into the arena.
    fn host_text<T: HostText + Clone>(&mut self, string: Self::Str) -> Option<(T, Range<usize>)>;

    /// Returns the interned symbol named `name`. It costs fuel by the length of the name.
    fn symbol(&mut self, name: &str) -> Result<Self::Symbol, Fault>;
    fn as_symbol(&mut self, value: Self::Value) -> Option<Self::Symbol>;
    fn symbol_value(&self, symbol: Self::Symbol) -> Self::Value;
    /// Returns a copy of the name of `symbol`. It costs fuel by its length.
    fn symbol_text(&mut self, symbol: Self::Symbol) -> Result<String, Fault>;

    /// Makes a proper list of `items`. It costs fuel by its length.
    fn list(&mut self, items: &[Self::Value]) -> Result<Self::Value, Fault>;
    /// Returns the items of the proper list `value`, or `None` if it is no proper list. It costs fuel by its length.
    fn list_items(&mut self, value: Self::Value) -> Result<Option<Vec<Self::Value>>, Fault>;

    /// Makes a vector of `items`. It costs fuel by its length.
    fn vector(&mut self, items: &[Self::Value]) -> Result<Self::Vector, Fault>;
    fn as_vector(&mut self, value: Self::Value) -> Option<Self::Vector>;
    fn vector_value(&self, vector: Self::Vector) -> Self::Value;
    fn vector_len(&mut self, vector: Self::Vector) -> Result<usize, Fault>;
    /// Returns item `index` of `vector`. An index past the end fails with [`Fault::OutOfRange`].
    fn vector_ref(&mut self, vector: Self::Vector, index: usize) -> Result<Self::Value, Fault>;
    /// Returns the items of `vector`. It costs fuel by its length.
    fn vector_items(&mut self, vector: Self::Vector) -> Result<Vec<Self::Value>, Fault>;

    /// Makes a table of `entries`. It costs fuel by their number.
    fn table(&mut self, entries: &[(Self::Value, Self::Value)]) -> Result<Self::Table, Fault>;
    fn as_table(&mut self, value: Self::Value) -> Option<Self::Table>;
    fn table_value(&self, table: Self::Table) -> Self::Value;
    fn table_len(&mut self, table: Self::Table) -> Result<usize, Fault>;
    /// Returns the value of `key` in `table`, or `None` if it has none.
    fn table_get(&mut self, table: Self::Table, key: Self::Value) -> Result<Option<Self::Value>, Fault>;
    /// Sets `key` to `value` in `table`. A frozen or read-only table fails with [`Fault::Immutable`].
    fn table_set(&mut self, table: Self::Table, key: Self::Value, value: Self::Value) -> Result<(), Fault>;
    /// Returns the keys of `table`, in its order. It costs fuel by their number.
    fn table_keys(&mut self, table: Self::Table) -> Result<Vec<Self::Value>, Fault>;
    /// Returns the shape of the tables whose keys are `keys`, in this order. It costs fuel by their number. Keys that compare by
    /// identity, duplicates, and more keys than a shape holds fail with [`Fault::WrongType`] or [`Fault::OutOfRange`].
    fn shape(&mut self, keys: &[Self::Value]) -> Result<Self::Shape, Fault>;
    fn as_shape(&mut self, value: Self::Value) -> Option<Self::Shape>;
    fn shape_value(&self, shape: Self::Shape) -> Self::Value;
    /// Makes a table of `shape` whose values are `values`, in the order of its keys. It costs fuel by their number.
    fn shaped_table(&mut self, shape: Self::Shape, values: &[Self::Value]) -> Result<Self::Table, Fault>;

    /// Makes a table whose entries `table` keeps. The program reads it in place. A `shape` that holds every key of `table` lets the
    /// VM read it by position. The arena counts `bytes` for it.
    fn external_table<T: HostTable>(&mut self, table: T, shape: Option<Self::Shape>, bytes: usize) -> Result<Self::Table, Fault>;
    /// Makes a vector whose items `vector` keeps. The program reads it in place. The arena counts `bytes` for it.
    fn external_vector<T: HostVector>(&mut self, vector: T, bytes: usize) -> Result<Self::Vector, Fault>;

    /// Makes an external reference to `data`, of the host type that `kind` describes. The arena counts `bytes` for it. See
    /// [`ragwort_common_types::external`].
    fn external<T: Any>(&mut self, kind: &'static ExternalKind<T>, data: T, bytes: usize) -> Result<Self::Value, Fault>;
    /// Returns the data of the external reference `value`, or `None` if it is no external reference to a `T`.
    fn as_external<T: Any>(&mut self, value: Self::Value) -> Option<&T>;

    /// Keeps `value` past the call, untyped. [`HostCx::handle`] keeps a typed value.
    fn root(&mut self, value: Self::Value) -> Result<Self::Handle, Fault>;
    /// Returns the value that `handle` keeps. A handle of another runtime fails with [`Fault::WrongType`].
    fn root_value(&mut self, handle: &Self::Handle) -> Result<Self::Value, Fault>;

    /// Runs `body` on `data` and `carried`, then drops the values that it made or read, all but the one that it returns. A
    /// loop that makes values it does not keep runs each round in a scope, so that a collection during the call can free them.
    ///
    /// `body` is a function or a closure that captures nothing, and `data` can hold no value, so no value of the scope
    /// outlives it:
    ///
    /// ```compile_fail
    /// use ragwort_common_core::Fault;
    /// use ragwort_common_core::host::HostCx;
    ///
    /// fn leaked<'gc, C: HostCx<'gc>>(cx: &mut C) -> Result<(), Fault> {
    ///     let mut kept = Vec::new();
    ///     cx.scope(&mut (), &[], |cx, _, _| {
    ///         let text = cx.string("dropped with the scope")?;
    ///         kept.push(cx.str_value(text));
    ///         Ok(cx.void())
    ///     })?;
    ///     Ok(())
    /// }
    /// ```
    ///
    /// A back end that does not collect during a call just runs `body`.
    fn scope<D: 'static>(
        &mut self,
        data: &mut D,
        carried: &[Self::Value],
        body: ScopeBody<Self, D, Self::Value>,
    ) -> Result<Self::Value, Fault> {
        body(self, data, carried)
    }

    /// Keeps the typed value `value` past the call. [`HostCx::handle_value`] gives it back as the same type.
    fn handle<T: Typed>(&mut self, value: T) -> Result<Kept<Self::Handle, T::Kind>, Fault>
    where
        T::Kind: HostKind<'gc, Self, Typed = T>,
    {
        let untyped = T::Kind::value(self, value);
        Ok(Kept { handle: self.root(untyped)?, kind: PhantomData })
    }

    /// Returns the typed value that `kept` keeps. A handle of another runtime fails with [`Fault::WrongType`].
    fn handle_value<K: HostKind<'gc, Self>>(&mut self, kept: &Kept<Self::Handle, K>) -> Result<K::Typed, Fault> {
        let value = self.root_value(&kept.handle)?;
        // The handle was made from a `K`, so the check finds one.
        K::of(self, value).ok_or(Fault::WrongType)
    }

    /// Calls `procedure` with `args` and runs it to its end, on the fuel that the call has left. The call pays for what it used.
    ///
    /// The procedure runs nested, inside this call: a yield in it fails with [`Fault::NoCoroutine`], as at the root.
    fn call(&mut self, procedure: Self::Value, args: &[Self::Value]) -> Result<Called<Self::Value>, Fault>;
}

/// The body of a [`HostCx::scope`]: it takes the context `C`, the data and the carried values, and returns the value that
/// outlives the scope.
pub type ScopeBody<C, D, V> = fn(&mut C, &mut D, &[V]) -> Result<V, Fault>;

/// A typed value of a context, such as [`HostCx::Table`]: a value that a check found to be of one type. It has no operations of
/// its own: the context has them. `Kind` names the type, so [`HostCx::handle`] keeps it as a typed handle.
pub trait Typed: Copy {
    type Kind;
}

impl Typed for ragwort_common_types::gc::Value<'_> {
    type Kind = AsValue;
}

/// A type of value that a context has a typed value for, such as [`AsTable`] for [`HostCx::Table`]. The macros read typed
/// parameters with it, and a [`Kept`] names it.
pub trait HostKind<'gc, C: HostCx<'gc>> {
    type Typed: Copy;
    /// What an argument of another type should have been.
    const EXPECTED: Expected;

    /// Returns `value` as a typed value, or `None` if it is of another type.
    fn of(cx: &mut C, value: C::Value) -> Option<Self::Typed>;
    fn value(cx: &C, typed: Self::Typed) -> C::Value;
}

/// The [`HostKind`] of any value.
#[derive(Clone, Copy, Debug)]
pub struct AsValue;

impl<'gc, C: HostCx<'gc>> HostKind<'gc, C> for AsValue {
    type Typed = C::Value;
    const EXPECTED: Expected = Expected::Other;

    fn of(_cx: &mut C, value: C::Value) -> Option<C::Value> {
        Some(value)
    }

    fn value(_cx: &C, typed: C::Value) -> C::Value {
        typed
    }
}

/// Declares a [`HostKind`] for each typed value of a context: `Marker = Type, check, value, expected;`.
macro_rules! host_kinds {
    ($($(#[$doc:meta])* $marker:ident = $typed:ident, $check:ident, $value:ident, $expected:ident;)*) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, Debug)]
        pub struct $marker;

        impl<'gc, C: HostCx<'gc>> HostKind<'gc, C> for $marker {
            type Typed = C::$typed;
            const EXPECTED: Expected = Expected::$expected;

            #[inline]
            fn of(cx: &mut C, value: C::Value) -> Option<C::$typed> {
                cx.$check(value)
            }

            #[inline]
            fn value(cx: &C, typed: C::$typed) -> C::Value {
                cx.$value(typed)
            }
        }
    )*};
}

host_kinds! {
    /// The [`HostKind`] of [`HostCx::Table`].
    AsTable = Table, as_table, table_value, Table;
    /// The [`HostKind`] of [`HostCx::Shape`]. A shape has no [`Expected`] of its own.
    AsShape = Shape, as_shape, shape_value, Other;
    /// The [`HostKind`] of [`HostCx::Symbol`].
    AsSymbol = Symbol, as_symbol, symbol_value, Symbol;
    /// The [`HostKind`] of [`HostCx::Vector`].
    AsVector = Vector, as_vector, vector_value, Vector;
    /// The [`HostKind`] of [`HostCx::Str`].
    AsStr = Str, as_str, str_value, String;
}

/// Reads argument `position`, `value`, as a typed value of kind `K`. The macros read typed parameters with it. A value of
/// another type fails with [`Fault::WrongArgument`].
#[inline]
pub fn typed_arg<'gc, C: HostCx<'gc>, K: HostKind<'gc, C>>(cx: &mut C, value: C::Value, position: usize) -> Result<K::Typed, Fault> {
    K::of(cx, value).ok_or(Argument::new(position, K::EXPECTED).wrong_type())
}

/// Returns the typed value `typed` of kind `K` as a value. The macros return typed results with it.
#[inline]
pub fn typed_value<'gc, C: HostCx<'gc>, K: HostKind<'gc, C>>(cx: &C, typed: K::Typed) -> C::Value {
    K::value(cx, typed)
}

/// A handle that keeps a typed value of kind `K` past a call. [`HostCx::handle_value`] gives the value back as that type, so a
/// string kept as a `Kept<_, AsStr>` is read again as a [`HostCx::Str`], without copying its text. `H` is the context's
/// [`HostCx::Handle`].
pub struct Kept<H, K> {
    handle: H,
    kind: PhantomData<fn() -> K>,
}

impl<H: Clone, K> Clone for Kept<H, K> {
    fn clone(&self) -> Self {
        Self { handle: self.handle.clone(), kind: PhantomData }
    }
}

impl<H: std::fmt::Debug, K> std::fmt::Debug for Kept<H, K> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_struct("Kept").field("handle", &self.handle).finish()
    }
}

impl<H, K> Kept<H, K> {
    /// Returns the untyped handle.
    pub fn handle(&self) -> &H {
        &self.handle
    }
}

/// Where a [`HostTable`] or [`HostVector`] puts a value that it returns. Each back end makes the value in its own heap, so the
/// same host type serves every back end. A failure, such as running out of memory, is kept and returned by the operation that
/// asked, so the methods return nothing.
pub trait HostOut {
    fn void(&mut self);
    /// Puts `#none`, the value of a missing field.
    fn none(&mut self);
    fn boolean(&mut self, boolean: bool);
    fn char(&mut self, character: char);
    fn integer(&mut self, integer: i64);
    fn real(&mut self, real: f64);
    fn string(&mut self, text: &str);
    fn symbol(&mut self, name: &str);
    /// Puts a table whose entries `table` keeps, which the arena counts as `bytes`.
    fn table(&mut self, table: Box<dyn HostTable>, bytes: usize);
    /// Puts a vector whose items `vector` keeps, which the arena counts as `bytes`.
    fn vector(&mut self, vector: Box<dyn HostVector>, bytes: usize);
}

/// Text that the host keeps for a string: see [`HostCx::external_string`]. It must return the same text on every call. A host
/// that forwards strings back to itself can use a cheap clone, such as `Rc<str>` or `Arc<str>`, for [`HostCx::host_text`].
pub trait HostText: Any {
    fn text(&self) -> &str;
}

impl HostText for String {
    fn text(&self) -> &str {
        self
    }
}

impl HostText for Box<str> {
    fn text(&self) -> &str {
        self
    }
}

impl HostText for Rc<str> {
    fn text(&self) -> &str {
        self
    }
}

impl HostText for Arc<str> {
    fn text(&self) -> &str {
        self
    }
}

impl HostText for &'static str {
    fn text(&self) -> &str {
        self
    }
}

/// The host's text as the arena's external text. Each back end keeps it so: the VM in its arena, wasm on the host's side.
pub struct HostedText<T>(pub T);

impl<T: HostText> ragwort_common_types::string::External for HostedText<T> {
    fn text(&self) -> &str {
        self.0.text()
    }

    fn as_any(&self) -> Option<&dyn Any> {
        Some(&self.0)
    }
}

/// A table whose entries the host keeps. A program reads it in place, on every back end: see [`HostCx::external_table`].
///
/// It is object safe, so each back end stores a `Box<dyn HostTable>` and needs no copy of the code for each type. Values go out
/// through a [`HostOut`] and come in as a [`Key`], which are the same on every back end.
///
/// The VM caches the values it reads, as for an [`ExternalTable`](ragwort_common_types::table::ExternalTable). Wasm caches
/// them the same way. The invariants of `ExternalTable` hold here too: `has` agrees with `get`, and `keys` lists each key of
/// `len` once, in a stable order while the table is unchanged.
pub trait HostTable: 'static {
    /// Returns whether programs can modify the table. It is read once, when the table is made.
    fn writable(&self) -> bool {
        false
    }

    fn len(&self) -> usize;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn has(&self, key: Key<'_>) -> bool;

    /// Puts the value of `key` in `out` and returns `true`, or returns `false` if the table has no entry for `key`.
    fn get(&self, key: Key<'_>, out: &mut dyn HostOut) -> bool;

    /// Returns every key once.
    fn keys(&self) -> Vec<Key<'_>>;

    /// Puts the value at `position` of the table's shape in `out`, for a table made with a shape, as [`HostTable::get`] does.
    /// `None`, the default, has the VM ask by key.
    fn get_at(&self, position: usize, out: &mut dyn HostOut) -> Option<bool> {
        let _ = (position, out);
        None
    }

    /// Sets `key` to `value`. A value that a [`Key`] cannot say is refused before the call.
    fn set(&mut self, key: Key<'_>, value: Key<'_>) -> Result<(), Refused> {
        let _ = (key, value);
        Err(Refused)
    }

    /// Removes the entry of `key`, and returns whether there was one.
    fn delete(&mut self, key: Key<'_>) -> bool {
        let _ = key;
        false
    }

    /// Removes every entry.
    fn clear(&mut self) {}

    /// Returns how many plain values a back end caches, as
    /// [`ExternalTable::cache_limit`](ragwort_common_types::table::ExternalTable::cache_limit) says. It is read once, when the
    /// table is made.
    fn cache_limit(&self) -> Option<usize> {
        Some(CACHE_LIMIT)
    }
}

/// A vector whose items the host keeps. A program reads it in place, on every back end: see [`HostCx::external_vector`]. It is
/// object safe for the reason [`HostTable`] is.
pub trait HostVector: 'static {
    /// Returns whether programs can modify the vector. It is read once, when the vector is made.
    fn writable(&self) -> bool {
        false
    }

    /// Returns the number of items. It is read once, when the vector is made.
    fn len(&self) -> usize;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Puts item `index` in `out`. `index` is less than the length.
    fn get(&self, index: usize, out: &mut dyn HostOut);

    /// Sets item `index` to `value`. A value that a [`Key`] cannot say is refused before the call.
    fn set(&mut self, index: usize, value: Key<'_>) -> Result<(), Refused> {
        let _ = (index, value);
        Err(Refused)
    }

    /// Returns how many plain items a back end caches, as [`HostTable::cache_limit`] does for a table. It is read once, when
    /// the vector is made.
    fn cache_limit(&self) -> Option<usize> {
        Some(CACHE_LIMIT)
    }
}

/// A Rust type that a host call reads from an argument.
pub trait FromArg<'gc, C: HostCx<'gc>>: Sized {
    /// Reads `value`, argument `position`. A value of another type fails with [`Fault::WrongArgument`].
    fn from_arg(cx: &mut C, value: C::Value, position: usize) -> Result<Self, Fault>;
}

/// A Rust type that a host call returns as a value.
pub trait IntoValue<'gc, C: HostCx<'gc>> {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault>;
}

/// Returns argument `position` of `cx`. The derives read arguments with it. A missing argument fails with [`Fault::Arity`].
#[inline]
pub fn arg<'gc, C: HostCx<'gc>>(cx: &C, position: usize) -> Result<C::Value, Fault> {
    cx.arg(position).ok_or(Fault::Arity)
}

impl<'gc, C: HostCx<'gc>> FromArg<'gc, C> for bool {
    fn from_arg(cx: &mut C, value: C::Value, position: usize) -> Result<Self, Fault> {
        cx.as_boolean(value).ok_or(Argument::new(position, Expected::Boolean).wrong_type())
    }
}

impl<'gc, C: HostCx<'gc>> FromArg<'gc, C> for char {
    fn from_arg(cx: &mut C, value: C::Value, position: usize) -> Result<Self, Fault> {
        cx.as_char(value).ok_or(Argument::new(position, Expected::Char).wrong_type())
    }
}

impl<'gc, C: HostCx<'gc>> FromArg<'gc, C> for i64 {
    fn from_arg(cx: &mut C, value: C::Value, position: usize) -> Result<Self, Fault> {
        cx.as_integer(value).ok_or(Argument::new(position, Expected::I64).wrong_type())
    }
}

/// Reads an integer type narrower than `i64`: a value of another type is wrong, an integer that does not fit is out of range.
macro_rules! narrow_integer {
    ($($integer:ty => $expected:ident),*) => {$(
        impl<'gc, C: HostCx<'gc>> FromArg<'gc, C> for $integer {
            fn from_arg(cx: &mut C, value: C::Value, position: usize) -> Result<Self, Fault> {
                let argument = Argument::new(position, Expected::$expected);
                let wide = cx.as_integer(value).ok_or(argument.wrong_type())?;
                <$integer>::try_from(wide).map_err(|_| argument.out_of_range())
            }
        }
    )*};
}

narrow_integer!(i32 => I32, u32 => U32, u64 => U64, usize => U64);

impl<'gc, C: HostCx<'gc>> FromArg<'gc, C> for f64 {
    fn from_arg(cx: &mut C, value: C::Value, position: usize) -> Result<Self, Fault> {
        cx.as_real(value).ok_or(Argument::new(position, Expected::Real).wrong_type())
    }
}

impl<'gc, C: HostCx<'gc>> FromArg<'gc, C> for String {
    fn from_arg(cx: &mut C, value: C::Value, position: usize) -> Result<Self, Fault> {
        cx.as_string(value)?.ok_or(Argument::new(position, Expected::String).wrong_type())
    }
}

impl<'gc, C: HostCx<'gc>, T: FromArg<'gc, C>> FromArg<'gc, C> for Vec<T> {
    fn from_arg(cx: &mut C, value: C::Value, position: usize) -> Result<Self, Fault> {
        let items = cx.list_items(value)?.ok_or(Argument::new(position, Expected::List).wrong_type())?;
        let mut read = Vec::with_capacity(items.len());
        for item in items {
            // The fault names the list argument, and says that one of its items was wrong.
            let converted = T::from_arg(cx, item, position).map_err(in_element)?;
            read.push(converted);
        }
        Ok(read)
    }
}

/// Marks the argument fault `fault` as one in an element of the argument.
fn in_element(fault: Fault) -> Fault {
    match fault {
        Fault::WrongArgument(argument) => Fault::WrongArgument(argument.in_element()),
        Fault::ArgumentOutOfRange(argument) => Fault::ArgumentOutOfRange(argument.in_element()),
        fault => fault,
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for () {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        Ok(cx.void())
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for bool {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        Ok(cx.boolean(self))
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for char {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        Ok(cx.char(self))
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for i64 {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        cx.integer(self)
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for i32 {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        cx.integer(i64::from(self))
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for u32 {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        cx.integer(i64::from(self))
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for usize {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        let integer = i64::try_from(self).map_err(|_| Fault::OutOfRange)?;
        cx.integer(integer)
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for f64 {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        cx.real(self)
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for String {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        let made = cx.string(&self)?;
        Ok(cx.str_value(made))
    }
}

impl<'gc, C: HostCx<'gc>> IntoValue<'gc, C> for &str {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        let made = cx.string(self)?;
        Ok(cx.str_value(made))
    }
}

impl<'gc, C: HostCx<'gc>, T: IntoValue<'gc, C>> IntoValue<'gc, C> for Vec<T> {
    fn into_value(self, cx: &mut C) -> Result<C::Value, Fault> {
        let mut items = Vec::with_capacity(self.len());
        for item in self {
            items.push(item.into_value(cx)?);
        }
        cx.list(&items)
    }
}
