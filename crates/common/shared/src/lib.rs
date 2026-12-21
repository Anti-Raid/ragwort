//! Plain data that the runtime and the embedder side both use: faults, arities, and the declarations and replies of host calls.
//!
//! It depends on no other crate of Ragwort, so the embedder side can use it without linking the runtime. The runtime's crates
//! re-export it where these types used to live.

pub mod arity;
pub mod fault;
pub mod host;

pub use arity::ExpectedArity;
pub use fault::{Argument, Described, Expected, Fault, NumError, StrError};
pub use host::{ByValue, CACHE_LIMIT, ExternalKind, HostDef, HostFlags, Key, Refused, Reply};
