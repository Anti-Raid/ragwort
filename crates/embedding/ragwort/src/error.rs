//! The errors of the API.

use std::fmt;

use crate::static_types::Value;
use ragwort_bytecode_vm::Fault;

use crate::ConversionError;

/// The reason why a call of the API failed.
#[derive(Debug)]
pub enum Error {
    /// The module did not compile. The message is `file:line:column: problem`.
    Compile(String),
    /// The program raised a value that nothing caught. `message` is the report, with its traceback.
    Raised { message: String, value: Value },
    /// The run used up its fuel. Its `dynamic-wind` exits ran with the cleanup fuel.
    OutOfFuel,
    /// The run was cancelled through the [`CancelToken`](crate::CancelToken) of the `Ragwort`, or the call started while the
    /// token was set. The `dynamic-wind` exits of a run ran with the cleanup fuel.
    Cancelled,
    /// The arena has no room left. The `Ragwort` cannot be used again: later calls fail with [`Error::Poisoned`].
    OutOfMemory,
    /// The executor stopped with a fault that is not an error of the program. The `Ragwort` can still be used.
    Fault(Fault),
    /// The `Ragwort` cannot be used again: its arena ran out of memory, the cleanup of a run that ran out of fuel or was
    /// cancelled did not finish, or a call panicked.
    Poisoned,
    /// The call was made while the collector of the `Ragwort` works.
    Busy,
    /// A host function nested more runs than [`Limits::depth`](crate::Limits::depth) allows.
    TooDeep,
    /// A module or value of another `Ragwort`.
    Foreign,
    /// No prebuilt module of this name is in the bundle, or the module may not use it.
    UnknownModule(String),
    /// A value did not convert to a Rust type, or a Rust value to a value.
    Conversion(ConversionError),
    /// The module provides no value of this name. The name is not provided, or it is a macro, a compile-time variable or a
    /// struct name that is provided for `match` only.
    NotProvided(String),
    /// The `Ragwort` of the module was dropped.
    Dropped,
    /// The host libraries of a runtime were refused. See [`Ragwort::with_hosts`](crate::Ragwort::with_hosts).
    Hosts(String),
}

impl From<crate::static_types::Error> for Error {
    fn from(error: crate::static_types::Error) -> Self {
        match error {
            crate::static_types::Error::OutOfMemory => Self::OutOfMemory,
            crate::static_types::Error::Foreign => Self::Foreign,
            crate::static_types::Error::OutOfFuel => Self::OutOfFuel,
            crate::static_types::Error::Fault(fault) => Self::Fault(fault),
        }
    }
}

impl From<ragwort_common_types::gc::OutOfMemory> for Error {
    fn from(_: ragwort_common_types::gc::OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<ragwort_common_types::gc::ForeignRoot> for Error {
    fn from(_: ragwort_common_types::gc::ForeignRoot) -> Self {
        Self::Foreign
    }
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Compile(message) | Self::Raised { message, .. } => formatter.write_str(message),
            Self::OutOfFuel => formatter.write_str("out of fuel"),
            Self::Cancelled => formatter.write_str("cancelled"),
            Self::OutOfMemory => formatter.write_str("out of memory"),
            Self::Fault(fault) => {
                let code = Fault::KINDS.get(fault.kind()).unwrap_or(&"unknown");
                write!(formatter, "the executor stopped: {} ({code})", fault.message())
            }
            Self::Poisoned => formatter.write_str("the runtime cannot be used again"),
            Self::Busy => formatter.write_str("the runtime is collecting"),
            Self::TooDeep => formatter.write_str("too many nested runs"),
            Self::Foreign => formatter.write_str("the value belongs to another runtime"),
            Self::UnknownModule(name) => write!(formatter, "unknown module `{name}`"),
            Self::Conversion(error) => write!(formatter, "{error}"),
            Self::NotProvided(name) => write!(formatter, "the module provides no value `{name}`"),
            Self::Dropped => formatter.write_str("the runtime was dropped"),
            Self::Hosts(problem) => write!(formatter, "host libraries refused: {problem}"),
        }
    }
}

impl std::error::Error for Error {}
