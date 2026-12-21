//! The host-call API of the embedder side: [`host::HostCx`], `#[host_call]`, the faults and replies of calls, and
//! [`CancelToken`]. It talks to no runtime itself: each back end implements [`host::HostCx`].

pub mod cancel;
pub mod host;

pub use cancel::CancelToken;
pub use ragwort_common_shared::{Argument, ByValue, Described, Expected, ExpectedArity, ExternalKind, Fault, Key, NumError, Refused, Reply, StrError};
