//! Cancelling a machine from outside its run. See [`CancelToken`].

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// A flag that stops a machine. Any thread can set it, for example when a timeout passes or the process shuts down.
///
/// A machine reads the flag of its token where a run starts, never inside the instruction loop. A run ends after one slice of fuel
/// at the latest, so a set flag stops the machine within one slice. See [`Machine::set_slice`](crate::Machine::set_slice) and
/// [`Machine::set_cancel_token`](crate::Machine::set_cancel_token).
///
/// Clones share the flag.
#[derive(Clone, Debug, Default)]
pub struct CancelToken {
    cancelled: Arc<AtomicBool>,
}

impl CancelToken {
    /// Returns a token whose flag is not set.
    pub fn new() -> Self {
        Self::default()
    }

    /// Sets the flag. Every machine with this token stops at its next run.
    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Relaxed);
    }

    /// Returns whether the flag is set.
    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Relaxed)
    }

    /// Clears the flag, so that the machines with this token run again.
    pub fn reset(&self) {
        self.cancelled.store(false, Ordering::Relaxed);
    }
}
