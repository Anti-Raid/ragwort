//! The errors of the API.

use std::fmt;

use ragwort_static_types::Value;
use ragwort_vm::Fault;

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
    /// The arena has no room left. The `Ragwort` cannot be used again: later calls fail with [`Error::Poisoned`].
    OutOfMemory,
    /// The executor stopped with a fault that is not an error of the program. The `Ragwort` can still be used.
    Fault(Fault),
    /// The `Ragwort` cannot be used again: its arena ran out of memory, the cleanup of a run that ran out of fuel did not finish,
    /// or a call panicked.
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
}

impl From<ragwort_static_types::Error> for Error {
    fn from(error: ragwort_static_types::Error) -> Self {
        match error {
            ragwort_static_types::Error::OutOfMemory => Self::OutOfMemory,
            ragwort_static_types::Error::Foreign => Self::Foreign,
            ragwort_static_types::Error::OutOfFuel => Self::OutOfFuel,
            ragwort_static_types::Error::Fault(fault) => Self::Fault(fault),
        }
    }
}

impl From<ragwort_types::gc::OutOfMemory> for Error {
    fn from(_: ragwort_types::gc::OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<ragwort_types::gc::ForeignRoot> for Error {
    fn from(_: ragwort_types::gc::ForeignRoot) -> Self {
        Self::Foreign
    }
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Compile(message) | Self::Raised { message, .. } => formatter.write_str(message),
            Self::OutOfFuel => formatter.write_str("out of fuel"),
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
        }
    }
}

impl std::error::Error for Error {}
