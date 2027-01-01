//! Checks the types of ragwort modules.
//!
//! Ragwort runs typed code as if it had no types. This program reads the types: it is a host that loads the normal runtime, lets it expand a module ([`ragwort::host::expanded`]), and gives the code
//! to the checker in `ragwort-typechk`.
//!
//! A module can only be expanded once the modules that it requires were loaded and run, since their macros run during its expansion. So a [`Session`] takes the modules in that order.

mod cache;
mod danger;
mod early;
mod known;
mod session;
mod translate;

pub use cache::Cache;
pub use session::{Compiled, Located, Report, Session, SessionError, Verdict};
