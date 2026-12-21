//! The errors of the API.

use std::fmt;

use ragwort_embedding_host::Fault;

use crate::Shown;

/// The reason why a call of the API failed.
#[derive(Debug)]
pub enum Error {
    /// The module did not compile. The message is `file:line:column: problem`.
    Compile(String),
    /// The program raised a value that nothing caught. `message` is the report, with its traceback.
    Raised { message: String, value: Shown },
    /// The run used up its fuel. Its `dynamic-wind` exits did not run.
    OutOfFuel,
    /// The run was cancelled through the [`CancelToken`](crate::CancelToken) of the `Ragwort`, or the call started while the
    /// token was set. The `dynamic-wind` exits of a run did not run.
    Cancelled,
    /// The arena has no room left.
    OutOfMemory,
    /// The executor stopped with a fault that is not an error of the program. The `Ragwort` can still be used.
    Fault(Fault),
    /// The `Ragwort` cannot be used again: an engine trap stopped the runtime part way, or a call panicked.
    Poisoned,
    /// The call was made while the `Ragwort` runs, such as from a host call.
    Busy,
    /// A module or value of another `Ragwort`.
    Foreign,
    /// No prebuilt module of this name is in the bundle, or the module may not use it.
    UnknownModule(String),
    /// The module provides no value of this name. The name is not provided, or it is a macro, a compile-time variable or a
    /// struct name that is provided for `match` only.
    NotProvided(String),
    /// The `Ragwort` of the module was dropped.
    Dropped,
    /// The host libraries of a bundle were refused. See [`Bundle::build_with_hosts`](crate::Bundle::build_with_hosts).
    Hosts(String),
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
            Self::Busy => formatter.write_str("the runtime is running"),
            Self::Foreign => formatter.write_str("the value belongs to another runtime"),
            Self::UnknownModule(name) => write!(formatter, "unknown module `{name}`"),
            Self::NotProvided(name) => write!(formatter, "the module provides no value `{name}`"),
            Self::Dropped => formatter.write_str("the runtime was dropped"),
            Self::Hosts(problem) => write!(formatter, "host libraries refused: {problem}"),
        }
    }
}

impl std::error::Error for Error {}
