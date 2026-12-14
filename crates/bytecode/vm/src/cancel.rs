//! Cooperative cancellation for a running [`Machine`](crate::Machine).

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// Thread-safe cancellation flag for a [`Machine`](crate::Machine).
///
/// Checked at the start of each [`Machine::run`](crate::Machine::run) slice, never inside the inner
/// dispatch loop, so cancellation takes effect within one fuel slice with zero hot-loop overhead.
/// See [`Machine::set_slice`](crate::Machine::set_slice) and
/// [`Machine::set_cancel_token`](crate::Machine::set_cancel_token).
///
/// Clones share the same underlying flag.
#[derive(Clone, Debug, Default)]
pub struct CancelToken {
    cancelled: Arc<AtomicBool>,
}

impl CancelToken {
    /// Creates an uncancelled token.
    pub fn new() -> Self {
        Self::default()
    }

    /// Marks the token as cancelled; attached machines will stop with `Fault::Cancelled` on their next slice.
    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Relaxed);
    }

    /// Returns whether the token is currently cancelled.
    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Relaxed)
    }

    /// Clears the cancellation flag so attached machines can run again.
    pub fn reset(&self) {
        self.cancelled.store(false, Ordering::Relaxed);
    }
}
