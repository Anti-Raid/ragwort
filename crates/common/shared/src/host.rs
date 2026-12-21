//! The data of host calls that the runtime and the embedder side both read: declarations, replies, the keys of host tables,
//! and the kinds of external references.

use crate::ExpectedArity;
// The docs of `Reply` name its faults.
#[cfg(doc)]
use crate::Fault;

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
        /// after that argument and do not list it. See `Traits::FOR_FIRST` of `ragwort-common-core`.
        const FOR_FIRST = 1 << 2;
    }
}

/// The declaration of a host call: the name that a program calls it by, the numbers of arguments it takes, and its flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostDef {
    pub name: &'static str,
    pub arity: ExpectedArity,
    pub flags: HostFlags,
}

/// The result returned by a host function invocation to the virtual machine. `V` is the back end's value type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply<V> {
    Value(V),
    /// Invokes the specified procedure with arguments provided in a Scheme list as a tail call replacing the host call.
    Call(V, V),
    /// Raises an exception condition with the specified value, equivalent to calling `raise`.
    Raise(V),
    /// Hands the values in the proper list to the host and waits for it. The run ends with `Outcome::Yielded`. No coroutine
    /// sees the yield: the task that made the call waits, and so does every task that waits for it. The host resumes them as a whole.
    ///
    /// The values that the host resumes with are the values of the call. A value that the host raises is raised at the call.
    /// A task that is being closed cannot wait: the call fails with [`Fault::NotPending`].
    HostYield(V),
    /// Suspends the coroutine that made the call, as `co/yield` does. Its resumer gets the values in the proper list. The values that
    /// resume the coroutine are the values of the call, and a value raised into it with `co/resume-error` is raised at the call.
    /// Outside any coroutine, the call fails with [`Fault::NoCoroutine`]: the machine's first task does not yield this way.
    Yield(V),
}

/// Key passed to `ExternalTable` host methods.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Key<'a> {
    String(&'a str),
    Symbol(&'a str),
    Integer(i64),
    Float(f64),
    Char(char),
    Boolean(bool),
}

/// Returned by `ExternalTable::set` when the host rejects a key or value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused;

/// The host's description of a type `T` whose values it hands to the arena. See the module docs of
/// `ragwort_common_types::external`.
pub struct ExternalKind<T: 'static> {
    /// The name the printer shows for a reference of the kind.
    pub name: &'static str,
    /// How two values are compared and hashed, or `None` if a reference is equal only to itself.
    pub by_value: Option<ByValue<T>>,
}

/// The equality and hash functions for values of type `T`. They are supplied together, because
/// a table needs both and they must agree.
pub struct ByValue<T: 'static> {
    pub equal: fn(&T, &T) -> bool,
    pub hash: fn(&T) -> u64,
}

impl<T: 'static> ExternalKind<T> {
    /// Creates a kind in which each reference is equal only to itself.
    pub const fn by_identity(name: &'static str) -> Self {
        Self { name, by_value: None }
    }

    /// Creates a kind whose references are equal when `equal` returns `true` for their values.
    pub const fn by_value(name: &'static str, equal: fn(&T, &T) -> bool, hash: fn(&T) -> u64) -> Self {
        Self { name, by_value: Some(ByValue { equal, hash }) }
    }
}

/// The number of plain values that an external table or vector caches unless its host chooses another limit.
pub const CACHE_LIMIT: usize = 256;
