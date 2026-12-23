//! Why a host operation failed ([`Fault`]).

use std::fmt;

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
    /// The coroutine yielded and can still go on, so it is not free for a load. See [`Host::load`](crate::host::Host::load).
    Suspended,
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
            Fault::Suspended => "the coroutine is suspended: resume or reset it",
        };
        formatter.write_str(message)
    }
}

impl std::error::Error for Fault {}
