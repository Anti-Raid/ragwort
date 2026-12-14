//! Delimited continuation prompts, structured as in Racket CS on Chez Scheme. A task's full
//! continuation consists of its active chain of frame records followed by a list of [`Prompt`]s (the
//! metacontinuation). Each prompt encapsulates the continuation to which it returns, while its inner
//! body executes with an empty continuation chain, ensuring the active chain extends only to the
//! nearest prompt. When the chain underflows, the topmost prompt is popped and its outer continuation
//! resumes.
//!
//! Capturing a continuation up to a prompt extracts the active chain along with any intermediate
//! prompts above the target. Invoking a captured composable continuation encloses the caller's
//! continuation in a fresh prompt and reinstates the captured segments without copying records.

use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::pair::{Pair, Pairs};

use crate::Fault;
use ragwort_common_core::equal::STEP_WORK;
use crate::objects::{Closure, Continuation, ContinuationFields, Frames, FramesFields, Prompt, PromptFields, Task, TaskFields, Winder};
use ragwort_common_core::objects::Tag;
use crate::segments::Chains;

/// Composable continuation (`call-with-composable-continuation`). See [`Continuation`].
pub const COMPOSABLE: u32 = 0;
/// Escape continuation (`call/cc` or `call/1cc`).
pub const ESCAPE: u32 = 1;
/// Exit continuation (`call/ec`).
pub const EXIT: u32 = 2;
/// One-shot `call/1cc` continuation with no dedicated frame record (captured with no active frames); transitions to [`USED`] on first invocation. See [`Delimited::use_once`].
pub const ONCE: u32 = 3;
/// A [`ONCE`] continuation after its first invocation.
pub const USED: u32 = 4;

/// Prompt and continuation operations on a task: `Delimited(mc).abort(task, tag)`.
#[derive(Clone, Copy)]
pub struct Delimited<'m, 'gc>(pub &'m Mutation<'gc>);

impl<'m, 'gc> Delimited<'m, 'gc> {
    /// Returns `true` if `kind` is an escape continuation (`call/cc` or `call/1cc`).
    #[inline]
    pub fn is_escape(kind: u32) -> bool {
        matches!(kind, ESCAPE | ONCE | USED)
    }

    /// Returns the default continuation prompt tag used by root prompts and `call/cc`.
    #[inline]
    pub const fn default_tag() -> Value<'gc> {
        Value::DEFAULT_TAG
    }

    /// Pushes a delimited prompt for `tag` with the specified abort `handler` onto the metacontinuation,
    /// saving the active continuation and starting an empty continuation chain for the prompt's body.
    #[inline]
    pub fn push(self, task: Gc<'gc, Task>, tag: Value<'gc>, handler: Value<'gc>) -> Result<(), Fault> {
        let mc = self.0;
        let prompt = Prompt::new(mc, tag, handler, task.chain(mc), task.attachments(mc), task.winders(mc), task.prompts(mc))?;
        task.set_prompts(mc, Value::object(mc, prompt));
        self.empty(task);
        Ok(())
    }

    /// Leaves the innermost prompt of `task` if `prompts` is still the task's prompt list, and drops what runs inside it. An unwind
    /// calls this when the `after` thunks inside the prompt have run. So a raise in a later thunk does not run them again.
    pub fn leave(self, task: Gc<'gc, Task>, prompts: Value<'gc>) -> Result<(), Fault> {
        let mc = self.0;
        if task.prompts(mc) == prompts {
            self.pop(task)?;
        }
        Ok(())
    }

    /// Pops the topmost prompt and reinstates its continuation when the active continuation chain
    /// exhausts. Returns `Ok(false)` if no prompts remain, indicating the task has completed.
    #[inline]
    pub fn pop(self, task: Gc<'gc, Task>) -> Result<bool, Fault> {
        let mc = self.0;
        let Some(innermost) = task.prompts(mc).downcast::<Prompt>(mc) else { return Ok(false) };
        self.restore(task, innermost);
        task.set_prompts(mc, innermost.next(mc));
        Ok(true)
    }

    /// Aborts to the nearest prompt matching `tag`, discarding the delimited continuation up to and
    /// including that prompt, and resuming the prompt's outer continuation. Returns the prompt's handler
    /// procedure, or `None` if aborting to the root default prompt.
    pub fn abort(self, task: Gc<'gc, Task>, tag: Value<'gc>) -> Result<Option<Value<'gc>>, Fault> {
        let mc = self.0;
        match self.find(task, tag)? {
            Some(found) => {
                self.restore(task, found.prompt);
                task.set_prompts(mc, found.under);
                Ok(Some(found.prompt.handler(mc)))
            }
            None => {
                self.empty(task);
                task.set_prompts(mc, Value::NULL);
                Ok(None)
            }
        }
    }

    /// Finds the prompt for the fast path of [`Delimited::abort`]: no winders are active above the prompt for `tag`, and its
    /// handler is a closure. Returns `None` otherwise. It modifies nothing: [`Delimited::abort_to`] does the abort.
    pub fn abortable(self, task: Gc<'gc, Task>, tag: Value<'gc>) -> Result<Option<Abortable<'gc>>, Fault> {
        let mc = self.0;
        if task.winders(mc) != Value::NULL || self.tag_of(tag).is_err() {
            return Ok(None);
        }
        for entry in self.each(task.prompts(mc)) {
            let (prompt, under) = entry?;
            if prompt.tag(mc) == tag {
                let Some(handler) = prompt.handler(mc).downcast::<Closure>(mc) else { return Ok(None) };
                return Ok(Some(Abortable { prompt, under, handler }));
            }
            if prompt.winders(mc) != Value::NULL {
                return Ok(None);
            }
        }
        Ok(None)
    }

    /// Aborts to the prompt that [`Delimited::abortable`] found. This drops the frames above the stack's base, so the caller
    /// must not go back to them.
    pub fn abort_to(self, task: Gc<'gc, Task>, found: &Abortable<'gc>) {
        self.restore(task, found.prompt);
        task.set_prompts(self.0, found.under);
    }

    /// Captures the delimited continuation up to the nearest prompt matching `tag` as a continuation of `kind`. Promotes captured
    /// one-shot records so they are copied on subsequent multi-shot resumptions.
    ///
    /// With `one_shot` (used by `call/1cc` after [`Segments::split`]), the head record stays one-shot so its frames can be reclaimed in place on its single use.
    ///
    /// [`Segments::split`]: crate::segments::Segments::split
    pub fn capture(self, task: Gc<'gc, Task>, tag: Value<'gc>, kind: u32, one_shot: bool) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let prompts = match self.find(task, tag)? {
            Some(found) => {
                found.above.iter().for_each(|entry| Chains(mc).promote(entry.chain(mc)));
                // The prompt's own chain is not captured. But an abort to the prompt makes it the task's chain, with the
                // captured frames above it on the segment. As a one-shot chain, a guard in it would then reclaim them.
                Chains(mc).promote(found.prompt.chain(mc));
                self.list(&found.above, Value::NULL)?
            }
            None => {
                for entry in self.each(task.prompts(mc)) {
                    Chains(mc).promote(entry?.0.chain(mc));
                }
                task.prompts(mc)
            }
        };
        let chain = task.chain(mc);
        match chain.downcast::<Frames>(mc) {
            Some(head) if one_shot => Chains(mc).promote(head.next(mc)),
            _ => Chains(mc).promote(chain),
        }
        Ok(Value::object(mc, Continuation::new(mc, chain, task.attachments(mc), task.winders(mc), prompts, kind)?))
    }

    /// Pushes a `call/ec` prompt with a unique tag and no handler, returning its exit continuation. See
    /// [`Request::CallEc`](ragwort_common_core::Request::CallEc).
    #[inline]
    pub fn exit(self, task: Gc<'gc, Task>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let tag = Value::object(mc, Tag::new(mc, Value::VOID)?);
        self.push(task, tag, Value::FALSE)?;
        Ok(Value::object(mc, Continuation::new(mc, Value::FALSE, Value::NULL, Value::NULL, tag, EXIT)?))
    }

    /// Returns [`Fault::ContinuationUsed`] if `continuation` is an already-consumed one-shot continuation (kind [`USED`] or head record missing its segment; see [`crate::segments::Segments::underflow`]).
    pub fn unused(self, continuation: Gc<'gc, Continuation>) -> Result<(), Fault> {
        let mc = self.0;
        if continuation.kind(mc) == USED {
            return Err(Fault::ContinuationUsed);
        }
        if let Some(record) = continuation.chain(mc).downcast::<Frames>(mc)
            && record.segment(mc).is_none()
        {
            return Err(Fault::ContinuationUsed);
        }
        Ok(())
    }

    /// Checks [`Delimited::unused`] and marks a [`ONCE`] continuation as [`USED`]. Only detects invocations; normal returns from `call/1cc` consume the continuation elsewhere.
    pub fn use_once(self, continuation: Gc<'gc, Continuation>) -> Result<(), Fault> {
        let mc = self.0;
        self.unused(continuation)?;
        if continuation.kind(mc) == ONCE {
            continuation.set_kind(mc, USED);
        }
        Ok(())
    }

    /// Fast-path abort for an [`EXIT`] continuation when its prompt is innermost and no winders are active. Returns `true` if popped. See [`Delimited::exit_tag`].
    pub fn try_exit(self, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<bool, Fault> {
        let mc = self.0;
        if continuation.kind(mc) != EXIT || task.winders(mc) != Value::NULL {
            return Ok(false);
        }
        let Some(innermost) = task.prompts(mc).downcast::<Prompt>(mc) else { return Ok(false) };
        if innermost.tag(mc) != continuation.prompts(mc) {
            return Ok(false);
        }
        self.pop(task)
    }

    /// Returns the prompt tag for exit continuation `continuation`, or [`Fault::ContinuationUsed`] if its `call/ec` prompt is no longer active in `task`.
    pub fn exit_tag(self, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let tag = continuation.prompts(mc);
        for entry in self.each(task.prompts(mc)) {
            if entry?.0.tag(mc) == tag {
                return Ok(tag);
            }
        }
        Err(Fault::ContinuationUsed)
    }

    /// Composes continuation `continuation` on top of the current continuation. Preserves the active continuation in
    /// an untagged prompt unless the current continuation is already empty (such as in tail position under
    /// a prompt).
    pub fn compose_continuation(self, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<(), Fault> {
        let mc = self.0;
        if continuation.kind(mc) == EXIT {
            return Err(Fault::WrongType);
        }
        self.unused(continuation)?;
        if task.chain(mc) != Value::FALSE || task.attachments(mc) != Value::NULL || task.winders(mc) != Value::NULL {
            self.push(task, Value::VOID, Value::VOID)?;
        }
        let mut above = Vec::new();
        for entry in self.each(continuation.prompts(mc)) {
            above.push(entry?.0);
        }
        task.set_prompts(mc, self.list(&above, task.prompts(mc))?);
        self.install(task, continuation.chain(mc), continuation.attachments(mc), continuation.winders(mc));
        Ok(())
    }

    /// Discards all continuation frames and intermediate prompts up to the nearest default prompt while
    /// leaving that default prompt intact, matching escape continuation invocation behavior.
    pub fn clear_to_default(self, task: Gc<'gc, Task>) -> Result<(), Fault> {
        let mc = self.0;
        let mut from = task.prompts(mc);
        for entry in self.each(task.prompts(mc)) {
            let (prompt, under) = entry?;
            if prompt.tag(mc) == Self::default_tag() {
                break;
            }
            from = under;
        }
        task.set_prompts(mc, from);
        self.empty(task);
        Ok(())
    }

    /// Fast-path jump for an escape continuation when no prompts sit above the default prompt (in `task` or `continuation`) and winders match, avoiding [`Delimited::clear_to_default`] and [`Delimited::compose_continuation`].
    pub fn try_escape(self, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<bool, Fault> {
        let mc = self.0;
        if !Self::is_escape(continuation.kind(mc)) || continuation.prompts(mc) != Value::NULL || continuation.winders(mc) != task.winders(mc) {
            return Ok(false);
        }
        if let Some(innermost) = task.prompts(mc).downcast::<Prompt>(mc)
            && innermost.tag(mc) != Self::default_tag()
        {
            return Ok(false);
        }
        self.use_once(continuation)?;
        self.install(task, continuation.chain(mc), continuation.attachments(mc), continuation.winders(mc));
        Ok(true)
    }

    /// Retrieves the value of the nearest continuation mark associated with `key` across all prompt
    /// segments, returning `default` if no matching mark is found.
    pub fn mark(self, task: Gc<'gc, Task>, key: Value<'gc>, default: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        if let Some(value) = self.nearest(task.attachments(mc), key)? {
            return Ok(value);
        }
        for entry in self.each(task.prompts(mc)) {
            if let Some(value) = self.nearest(entry?.0.attachments(mc), key)? {
                return Ok(value);
            }
        }
        Ok(default)
    }

    /// Retrieves the value of the nearest continuation mark for `key` within the current prompt slice (up
    /// to the nearest prompt boundary), or returns `default` if absent.
    #[inline]
    pub fn frame_mark(self, task: Gc<'gc, Task>, key: Value<'gc>, default: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        Ok(self.nearest(task.attachments(mc), key)?.unwrap_or(default))
    }

    /// Collects the nearest mark for `key` within each prompt segment (innermost first) up to the prompt
    /// matching `tag` (or to the bottom of the stack if `tag` is `None`), substituting `default` for
    /// segments containing no mark for `key`.
    pub fn part_marks(
        self,
        task: Gc<'gc,
        Task>,
        key: Value<'gc>,
        default: Value<'gc>,
        tag: Option<Value<'gc>>,
    ) -> Result<Value<'gc>, Fault> {
        self.nearest_each(&self.parts(task, tag)?, key, default)
    }

    /// Collects all active [`Winder`]s in `task` up to the nearest prompt matching `tag` (or all winders
    /// if `tag` is `None`), ordered innermost first, pairing each winder with the enclosing winders in its
    /// prompt segment.
    #[inline]
    pub fn winds(self, task: Gc<'gc, Task>, tag: Option<Value<'gc>>) -> Result<Vec<Wind<'gc>>, Fault> {
        let mc = self.0;
        Ok(Self::flat(self.winds_in(task.winders(mc), task.prompts(mc), tag)?))
    }

    /// Works like [`Delimited::winds`], and keeps the winders of each prompt segment apart.
    #[inline]
    pub fn winds_by_part(self, task: Gc<'gc, Task>, tag: Option<Value<'gc>>) -> Result<Vec<Part<'gc>>, Fault> {
        let mc = self.0;
        self.winds_in(task.winders(mc), task.prompts(mc), tag)
    }

    /// Retrieves the complete list of [`Winder`] pairs throughout continuation `continuation`.
    #[inline]
    pub fn winds_of(self, continuation: Gc<'gc, Continuation>) -> Result<Vec<Wind<'gc>>, Fault> {
        let mc = self.0;
        Ok(Self::flat(self.winds_in(continuation.winders(mc), continuation.prompts(mc), None)?))
    }

    /// Collects winders across the innermost `parts` prompt segments of `task`, plus the winders of the
    /// subsequent segment down to `winders` (retaining the entries in `winders` themselves).
    pub fn winds_above(self, task: Gc<'gc, Task>, parts: usize, winders: Value<'gc>) -> Result<Vec<Part<'gc>>, Fault> {
        let mc = self.0;
        let mut all = Vec::new();
        let mut under = self.each(task.prompts(mc));
        let mut prompt = task.prompts(mc);
        let mut from = task.winders(mc);
        for _ in 0..parts {
            let mut winds = Vec::new();
            self.gather(from, Value::NULL, &mut winds)?;
            all.push(Part { winds, prompt });
            let (left, below) = under.next().ok_or(Fault::Malformed)??;
            (from, prompt) = (left.winders(mc), below);
        }
        let mut winds = Vec::new();
        self.gather(from, winders, &mut winds)?;
        all.push(Part { winds, prompt });
        Ok(all)
    }

    /// Collects the winders of `task` down to `winders`, which is a tail of the task's winder list.
    pub fn winds_to(self, task: Gc<'gc, Task>, winders: Value<'gc>) -> Result<Vec<Wind<'gc>>, Fault> {
        let mc = self.0;
        let mut winds = Vec::new();
        self.gather(task.winders(mc), winders, &mut winds)?;
        Ok(winds)
    }

    fn flat(parts: Vec<Part<'gc>>) -> Vec<Wind<'gc>> {
        let mut winds = Vec::new();
        for part in parts {
            winds.extend(part.winds);
        }
        winds
    }

    /// Gathers winders starting from `winders` and descending through enclosing `prompts` up to the
    /// nearest prompt matching `tag` (or through all prompts if `tag` is `None`).
    ///
    /// Most unwinds leave no winder. They get no parts, so nothing is allocated for them.
    fn winds_in(self, winders: Value<'gc>, prompts: Value<'gc>, tag: Option<Value<'gc>>) -> Result<Vec<Part<'gc>>, Fault> {
        let mc = self.0;
        if !self.any_winders(winders, prompts, tag)? {
            return Ok(Vec::new());
        }
        let mut parts = Vec::new();
        let mut winds = Vec::new();
        self.gather(winders, Value::NULL, &mut winds)?;
        let mut at = prompts;
        for entry in self.each(prompts) {
            let (prompt, below) = entry?;
            parts.push(Part { winds, prompt: at });
            if tag.is_some_and(|tag| prompt.tag(mc) == tag) {
                return Ok(parts);
            }
            winds = Vec::new();
            self.gather(prompt.winders(mc), Value::NULL, &mut winds)?;
            at = below;
        }
        parts.push(Part { winds, prompt: at });
        match tag {
            Some(tag) if tag != Self::default_tag() => Err(Fault::NoPrompt),
            _ => Ok(parts),
        }
    }

    /// Returns whether [`Delimited::winds_in`] has a winder to gather. It fails as `winds_in` does when no prompt has the tag.
    fn any_winders(self, winders: Value<'gc>, prompts: Value<'gc>, tag: Option<Value<'gc>>) -> Result<bool, Fault> {
        let mc = self.0;
        let mut any = winders != Value::NULL;
        for entry in self.each(prompts) {
            let (prompt, _) = entry?;
            if tag.is_some_and(|tag| prompt.tag(mc) == tag) {
                return Ok(any);
            }
            any = any || prompt.winders(mc) != Value::NULL;
        }
        match tag {
            Some(tag) if tag != Self::default_tag() => Err(Fault::NoPrompt),
            _ => Ok(any),
        }
    }

    /// Extracts the continuation marks from each prompt segment of `task` (innermost first) up to the
    /// prompt matching `tag`, or across all prompts if `tag` is `None`.
    fn parts(self, task: Gc<'gc, Task>, tag: Option<Value<'gc>>) -> Result<Vec<Value<'gc>>, Fault> {
        let mc = self.0;
        let mut parts = vec![task.attachments(mc)];
        for entry in self.each(task.prompts(mc)) {
            let (prompt, _) = entry?;
            if tag.is_some_and(|tag| prompt.tag(mc) == tag) {
                return Ok(parts);
            }
            parts.push(prompt.attachments(mc));
        }
        match tag {
            Some(tag) if tag != Self::default_tag() => Err(Fault::NoPrompt),
            _ => Ok(parts),
        }
    }

    fn nearest(self, mut marks: Value<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Fault> {
        let mc = self.0;
        while let Some(cell) = Pair::of(marks) {
            let mark = Pair::of(cell.head(mc)).ok_or(Fault::Malformed)?;
            if mark.head(mc) == key {
                return Ok(Some(mark.tail(mc)));
            }
            mc.spend_work(STEP_WORK)?;
            marks = cell.tail(mc);
        }
        Ok(None)
    }

    fn nearest_each(self, parts: &[Value<'gc>], key: Value<'gc>, default: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let pairs = Pairs::new(mc);
        let mut list = Value::NULL;
        for &marks in parts.iter().rev() {
            list = pairs.cons(self.nearest(marks, key)?.unwrap_or(default), list)?.value(mc);
        }
        Ok(list)
    }

    /// Validates that `value` is a valid continuation prompt tag (either the default tag or a `Tag`
    /// object), returning it or `Err(Fault::WrongType)`.
    #[inline]
    pub fn tag_of(self, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        if value == Self::default_tag() || value.downcast::<Tag>(mc).is_some() {
            Ok(value)
        } else {
            Err(Fault::WrongType)
        }
    }

    fn find(self, task: Gc<'gc, Task>, tag: Value<'gc>) -> Result<Option<Found<'gc>>, Fault> {
        let mc = self.0;
        let mut above = Vec::new();
        for entry in self.each(task.prompts(mc)) {
            let (prompt, under) = entry?;
            if prompt.tag(mc) == tag {
                return Ok(Some(Found { above, prompt, under }));
            }
            above.push(prompt);
        }
        if tag == Self::default_tag() {
            return Ok(None);
        }
        Err(Fault::NoPrompt)
    }

    fn restore(self, task: Gc<'gc, Task>, prompt: Gc<'gc, Prompt>) {
        let mc = self.0;
        self.install(task, prompt.chain(mc), prompt.attachments(mc), prompt.winders(mc));
    }

    /// Clears the active continuation chain, marks, and winders in `task`, establishing an empty
    /// delimited continuation up to the nearest prompt.
    #[inline]
    pub fn empty(self, task: Gc<'gc, Task>) {
        self.install(task, Value::FALSE, Value::NULL, Value::NULL);
    }

    /// Installs `chain`, `attachments`, and `winders` as `task`'s active continuation up to the nearest prompt.
    pub fn install(self, task: Gc<'gc, Task>, chain: Value<'gc>, attachments: Value<'gc>, winders: Value<'gc>) {
        let mc = self.0;
        task.set_chain(mc, chain);
        task.set_attachments(mc, attachments);
        task.set_winders(mc, winders);
    }

    /// Iterates over `prompts` from innermost to outermost.
    #[inline]
    pub fn each(self, prompts: Value<'gc>) -> Prompts<'m, 'gc> {
        let mc = self.0;
        Prompts { mc, at: prompts }
    }

    /// Appends winders from `from` down to `stop` into `winds`, each paired with its enclosing winder list.
    fn gather(self, mut from: Value<'gc>, stop: Value<'gc>, winds: &mut Vec<Wind<'gc>>) -> Result<(), Fault> {
        let mc = self.0;
        while from != stop {
            mc.spend_work(STEP_WORK)?;
            let cell = Pair::of(from).ok_or(Fault::Malformed)?;
            winds.push((cell.head(mc).downcast::<Winder>(mc).ok_or(Fault::Malformed)?, cell.tail(mc)));
            from = cell.tail(mc);
        }
        Ok(())
    }

    /// Clones `prompts` (innermost first) onto `under`, copying each node because its `next` pointer changes.
    fn list(self, prompts: &[Gc<'gc, Prompt>], under: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let mut list = under;
        for &prompt in prompts.iter().rev() {
            let copy = Prompt::new(mc, prompt.tag(mc), prompt.handler(mc), prompt.chain(mc), prompt.attachments(mc), prompt.winders(mc), list)?;
            list = Value::object(mc, copy);
        }
        Ok(list)
    }
}

/// Represents a [`Winder`] paired with the list of outer winders enclosing it within its prompt
/// segment.
pub type Wind<'gc> = (Gc<'gc, Winder>, Value<'gc>);

/// The winders of one prompt segment, innermost first.
pub struct Part<'gc> {
    pub winds: Vec<Wind<'gc>>,
    /// The prompt list of the task while the segment runs. Its first prompt ends the segment.
    pub prompt: Value<'gc>,
}

/// A prompt that [`Delimited::abortable`] found, with the prompts under it and its handler.
pub struct Abortable<'gc> {
    prompt: Gc<'gc, Prompt>,
    under: Value<'gc>,
    pub handler: Gc<'gc, Closure>,
}

/// Search result locating a target prompt: contains the prompt itself, intermediate prompts above it,
/// and the remaining prompt list below it.
struct Found<'gc> {
    above: Vec<Gc<'gc, Prompt>>,
    prompt: Gc<'gc, Prompt>,
    under: Value<'gc>,
}

/// Iterator over a prompt list (innermost first), yielding `(prompt, remaining_prompts)`.
pub struct Prompts<'m, 'gc> {
    mc: &'m Mutation<'gc>,
    at: Value<'gc>,
}

impl<'gc> Iterator for Prompts<'_, 'gc> {
    type Item = Result<(Gc<'gc, Prompt>, Value<'gc>), Fault>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.at == Value::NULL {
            return None;
        }
        let Some(prompt) = self.at.downcast::<Prompt>(self.mc) else {
            self.at = Value::NULL;
            return Some(Err(Fault::Malformed));
        };
        if let Err(spent) = self.mc.spend_work(STEP_WORK) {
            self.at = Value::NULL;
            return Some(Err(spent.into()));
        }
        self.at = prompt.next(self.mc);
        Some(Ok((prompt, self.at)))
    }
}

