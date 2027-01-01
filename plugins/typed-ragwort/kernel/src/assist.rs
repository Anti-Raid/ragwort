//! Questions that an elaborator has while it writes a term. No rule of the kernel uses the answers: the finished term is checked from the start.

use crate::kernel::Kernel;
use crate::refusal::Refusal;
use crate::store::{Context, Entry};
use crate::term::{Mode, TermId};

impl Kernel {
    /// Adds a variable to a context without a check of its type.
    pub fn extend(&mut self, context: Context, entry: Entry) -> Result<Context, Refusal> {
        self.store.push(context, entry)
    }

    /// Returns the mode of an [`Up`](crate::Term::Up) from one type to the other, or nothing if values of the type `from` do not fit `to`.
    pub fn fits(&mut self, context: Context, from: TermId, to: TermId) -> Result<Option<Mode>, Refusal> {
        if Refusal::optional(self.sub(context, from, to))?.is_some() {
            return Ok(Some(Mode::Total));
        }
        Ok(Refusal::optional(self.wide(context, from, to))?.map(|()| Mode::Prog))
    }
}
