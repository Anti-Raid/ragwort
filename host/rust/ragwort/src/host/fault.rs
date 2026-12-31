//! Why a host operation failed ([`Fault`]).

use std::fmt;

use crate::host::ErrorKind;

/// Why a host operation failed.
///
/// These are the failures of the host's own calls. An error that a program raises is a value of the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// The runtime trapped, or its memory does not hold what it should.
    Malformed,
    /// The operation needs more memory than the runtime's budget has left.
    OutOfMemory,
    /// The engine's limit on fuel or time was reached, or the runtime's work limit was.
    OutOfFuel,
    /// A value has the wrong type, or a [`Root`](crate::host::Root) belongs to another runtime.
    WrongType,
    /// There is no such slot or index.
    OutOfRange,
    /// The object cannot be changed.
    Immutable,
    /// A sealed table lacks the key that was to be set.
    NoField,
    /// Two names that must differ are the same, such as two keys of a shape or two types of a module.
    Duplicate,
    /// An enum without variants. See [`Host::new_enum`](crate::host::Host::new_enum).
    NoVariants,
    /// The engine cannot link more compiled code: with wasmtime, a runtime takes about 10,000 modules, and those of scripts that are gone count too.
    /// [`Runtime::compact`](crate::host::Runtime::compact) makes room.
    TooManyModules,
    /// The coroutine yielded and can still go on, so it is not free for other code. See
    /// [`Host::run_in_coroutine`](crate::host::Host::run_in_coroutine).
    Suspended,
    /// The coroutine is running: a [host function](crate::host::HostCall) can run code on any coroutine but the one that called it
    /// and those that wait for that one. Also the failure of an export that needs the runtime to itself, such as a collection.
    Busy,
    /// Too many [host function](crate::host::HostCall)s run code inside each other: see
    /// [`MAX_NESTED_RUNS`](crate::host::MAX_NESTED_RUNS).
    TooDeep,
}

impl Fault {
    /// Returns the kind of the error object that a program gets for this failure of a [host function](crate::host::HostCall).
    pub const fn kind(self) -> ErrorKind {
        match self {
            Fault::Malformed => ErrorKind::Malformed,
            Fault::OutOfMemory => ErrorKind::OutOfMemory,
            Fault::OutOfFuel => ErrorKind::OutOfFuel,
            Fault::WrongType => ErrorKind::WrongType,
            Fault::OutOfRange | Fault::Duplicate | Fault::NoVariants | Fault::TooManyModules | Fault::TooDeep => ErrorKind::OutOfRange,
            Fault::Immutable => ErrorKind::Immutable,
            Fault::NoField => ErrorKind::NoField,
            Fault::Suspended | Fault::Busy => ErrorKind::NotPending,
        }
    }

    /// Returns whether this failure of a [host function](crate::host::HostCall) ends the run, so that no `guard` catches it.
    pub const fn ends_run(self) -> bool {
        matches!(self, Fault::Malformed | Fault::OutOfMemory | Fault::OutOfFuel)
    }
}

impl fmt::Display for Fault {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self {
            Fault::Malformed => "the runtime is broken",
            Fault::OutOfMemory => "out of memory",
            Fault::OutOfFuel => "out of fuel",
            Fault::WrongType => "wrong type",
            Fault::OutOfRange => "out of range",
            Fault::Immutable => "immutable object",
            Fault::NoField => "no such field",
            Fault::Duplicate => "duplicate name",
            Fault::NoVariants => "an enum needs a variant",
            Fault::TooManyModules => "too many loaded scripts: compact the runtime",
            Fault::Suspended => "the coroutine is suspended: resume or reset it",
            Fault::Busy => "the coroutine is running",
            Fault::TooDeep => "too many host functions run code inside each other",
        };
        formatter.write_str(message)
    }
}

impl std::error::Error for Fault {}
