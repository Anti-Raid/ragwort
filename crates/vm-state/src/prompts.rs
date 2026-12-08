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

use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_types::pair::{Pair, Pairs};

use crate::Fault;
use crate::objects::{Closure, Continuation, ContinuationFields, Frames, FramesFields, Prompt, PromptFields, Tag, Task, TaskFields, Winder};
use crate::segments::promote;

/// Composable continuation (`call-with-composable-continuation`). See [`Continuation`].
pub const COMPOSABLE: u32 = 0;
/// Escape continuation (`call/cc` or `call/1cc`).
pub const ESCAPE: u32 = 1;
/// Exit continuation (`call/ec`).
pub const EXIT: u32 = 2;
/// One-shot `call/1cc` continuation with no dedicated frame record (captured with no active frames); transitions to [`USED`] on first invocation. See [`use_once`].
pub const ONCE: u32 = 3;
/// A [`ONCE`] continuation after its first invocation.
pub const USED: u32 = 4;

/// Returns `true` if `kind` is an escape continuation (`call/cc` or `call/1cc`).
#[inline]
pub fn is_escape(kind: u32) -> bool {
    matches!(kind, ESCAPE | ONCE | USED)
}

/// Returns the default continuation prompt tag used by root prompts and `call/cc`.
#[inline]
pub const fn default_tag<'gc>() -> Value<'gc> {
    Value::DEFAULT_TAG
}

/// Pushes a delimited prompt for `tag` with the specified abort `handler` onto the metacontinuation,
/// saving the active continuation and starting an empty continuation chain for the prompt's body.
#[inline]
pub fn push<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Value<'gc>, handler: Value<'gc>) -> Result<(), Fault> {
    let prompt = Prompt::new(mc, tag, handler, task.chain(mc), task.attachments(mc), task.winders(mc), task.prompts(mc))?;
    task.set_prompts(mc, Value::object(mc, prompt));
    empty(mc, task);
    Ok(())
}

/// Leaves the innermost prompt of `task` if `prompts` is still the task's prompt list, and drops what runs inside it. An unwind
/// calls this when the `after` thunks inside the prompt have run. So a raise in a later thunk does not run them again.
pub fn leave<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, prompts: Value<'gc>) -> Result<(), Fault> {
    if task.prompts(mc) == prompts {
        pop(mc, task)?;
    }
    Ok(())
}

/// Pops the topmost prompt and reinstates its continuation when the active continuation chain
/// exhausts. Returns `Ok(false)` if no prompts remain, indicating the task has completed.
#[inline]
pub fn pop<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Result<bool, Fault> {
    let Some(innermost) = task.prompts(mc).downcast::<Prompt>(mc) else { return Ok(false) };
    restore(mc, task, innermost);
    task.set_prompts(mc, innermost.next(mc));
    Ok(true)
}

/// Aborts to the nearest prompt matching `tag`, discarding the delimited continuation up to and
/// including that prompt, and resuming the prompt's outer continuation. Returns the prompt's handler
/// procedure, or `None` if aborting to the root default prompt.
pub fn abort<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Value<'gc>) -> Result<Option<Value<'gc>>, Fault> {
    match find(mc, task, tag)? {
        Some(found) => {
            restore(mc, task, found.prompt);
            task.set_prompts(mc, found.under);
            Ok(Some(found.prompt.handler(mc)))
        }
        None => {
            empty(mc, task);
            task.set_prompts(mc, Value::NULL);
            Ok(None)
        }
    }
}

/// Fast-path [`abort`] when no winders are active above the target prompt and its handler is a closure; returns `None` without modifying state otherwise.
pub fn try_abort<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Value<'gc>) -> Result<Option<Gc<'gc, Closure>>, Fault> {
    if task.winders(mc) != Value::NULL || tag_of(mc, tag).is_err() {
        return Ok(None);
    }
    for entry in each(mc, task.prompts(mc)) {
        let (prompt, under) = entry?;
        if prompt.tag(mc) == tag {
            let Some(handler) = prompt.handler(mc).downcast::<Closure>(mc) else { return Ok(None) };
            restore(mc, task, prompt);
            task.set_prompts(mc, under);
            return Ok(Some(handler));
        }
        if prompt.winders(mc) != Value::NULL {
            return Ok(None);
        }
    }
    Ok(None)
}

/// Captures the delimited continuation up to the nearest prompt matching `tag` as a continuation of `kind`. Promotes captured
/// one-shot records so they are copied on subsequent multi-shot resumptions.
///
/// With `one_shot` (used by `call/1cc` after [`Segments::split`]), the head record stays one-shot so its frames can be reclaimed in place on its single use.
///
/// [`Segments::split`]: crate::segments::Segments::split
pub fn capture<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Value<'gc>, kind: u32, one_shot: bool) -> Result<Value<'gc>, Fault> {
    let prompts = match find(mc, task, tag)? {
        Some(found) => {
            found.above.iter().for_each(|entry| promote(mc, entry.chain(mc)));
            list(mc, &found.above, Value::NULL)?
        }
        None => {
            for entry in each(mc, task.prompts(mc)) {
                promote(mc, entry?.0.chain(mc));
            }
            task.prompts(mc)
        }
    };
    let chain = task.chain(mc);
    match chain.downcast::<Frames>(mc) {
        Some(head) if one_shot => promote(mc, head.next(mc)),
        _ => promote(mc, chain),
    }
    Ok(Value::object(mc, Continuation::new(mc, chain, task.attachments(mc), task.winders(mc), prompts, kind)?))
}

/// Pushes a `call/ec` prompt with a unique tag and no handler, returning its exit continuation. See
/// [`Request::CallEc`](ragwort_vm_core::Request::CallEc).
#[inline]
pub fn exit<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Result<Value<'gc>, Fault> {
    let tag = Value::object(mc, Tag::new(mc, Value::VOID)?);
    push(mc, task, tag, Value::FALSE)?;
    Ok(Value::object(mc, Continuation::new(mc, Value::FALSE, Value::NULL, Value::NULL, tag, EXIT)?))
}

/// Returns [`Fault::ContinuationUsed`] if `continuation` is an already-consumed one-shot continuation (kind [`USED`] or head record missing its segment; see [`crate::segments::Segments::underflow`]).
pub fn unused<'gc>(mc: &Mutation<'gc>, continuation: Gc<'gc, Continuation>) -> Result<(), Fault> {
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

/// Checks [`unused`] and marks a [`ONCE`] continuation as [`USED`]. Only detects invocations; normal returns from `call/1cc` consume the continuation elsewhere.
pub fn use_once<'gc>(mc: &Mutation<'gc>, continuation: Gc<'gc, Continuation>) -> Result<(), Fault> {
    unused(mc, continuation)?;
    if continuation.kind(mc) == ONCE {
        continuation.set_kind(mc, USED);
    }
    Ok(())
}

/// Fast-path abort for an [`EXIT`] continuation when its prompt is innermost and no winders are active. Returns `true` if popped. See [`exit_tag`].
pub fn try_exit<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<bool, Fault> {
    if continuation.kind(mc) != EXIT || task.winders(mc) != Value::NULL {
        return Ok(false);
    }
    let Some(innermost) = task.prompts(mc).downcast::<Prompt>(mc) else { return Ok(false) };
    if innermost.tag(mc) != continuation.prompts(mc) {
        return Ok(false);
    }
    pop(mc, task)
}

/// Returns the prompt tag for exit continuation `continuation`, or [`Fault::ContinuationUsed`] if its `call/ec` prompt is no longer active in `task`.
pub fn exit_tag<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<Value<'gc>, Fault> {
    let tag = continuation.prompts(mc);
    for entry in each(mc, task.prompts(mc)) {
        if entry?.0.tag(mc) == tag {
            return Ok(tag);
        }
    }
    Err(Fault::ContinuationUsed)
}

/// Composes continuation `continuation` on top of the current continuation. Preserves the active continuation in
/// an untagged prompt unless the current continuation is already empty (such as in tail position under
/// a prompt).
pub fn compose_continuation<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<(), Fault> {
    if continuation.kind(mc) == EXIT {
        return Err(Fault::WrongType);
    }
    unused(mc, continuation)?;
    if task.chain(mc) != Value::FALSE || task.attachments(mc) != Value::NULL || task.winders(mc) != Value::NULL {
        push(mc, task, Value::VOID, Value::VOID)?;
    }
    let mut above = Vec::new();
    for entry in each(mc, continuation.prompts(mc)) {
        above.push(entry?.0);
    }
    task.set_prompts(mc, list(mc, &above, task.prompts(mc))?);
    install(mc, task, continuation.chain(mc), continuation.attachments(mc), continuation.winders(mc));
    Ok(())
}

/// Discards all continuation frames and intermediate prompts up to the nearest default prompt while
/// leaving that default prompt intact, matching escape continuation invocation behavior.
pub fn clear_to_default<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Result<(), Fault> {
    let mut from = task.prompts(mc);
    for entry in each(mc, task.prompts(mc)) {
        let (prompt, under) = entry?;
        if prompt.tag(mc) == default_tag() {
            break;
        }
        from = under;
    }
    task.set_prompts(mc, from);
    empty(mc, task);
    Ok(())
}

/// Fast-path jump for an escape continuation when no prompts sit above the default prompt (in `task` or `continuation`) and winders match, avoiding [`clear_to_default`] and [`compose_continuation`].
pub fn try_escape<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<bool, Fault> {
    if !is_escape(continuation.kind(mc)) || continuation.prompts(mc) != Value::NULL || continuation.winders(mc) != task.winders(mc) {
        return Ok(false);
    }
    if let Some(innermost) = task.prompts(mc).downcast::<Prompt>(mc)
        && innermost.tag(mc) != default_tag()
    {
        return Ok(false);
    }
    use_once(mc, continuation)?;
    install(mc, task, continuation.chain(mc), continuation.attachments(mc), continuation.winders(mc));
    Ok(true)
}

/// Retrieves the value of the nearest continuation mark associated with `key` across all prompt
/// segments, returning `default` if no matching mark is found.
pub fn mark<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, key: Value<'gc>, default: Value<'gc>) -> Result<Value<'gc>, Fault> {
    if let Some(value) = nearest(mc, task.attachments(mc), key)? {
        return Ok(value);
    }
    for entry in each(mc, task.prompts(mc)) {
        if let Some(value) = nearest(mc, entry?.0.attachments(mc), key)? {
            return Ok(value);
        }
    }
    Ok(default)
}

/// Retrieves the value of the nearest continuation mark for `key` within the current prompt slice (up
/// to the nearest prompt boundary), or returns `default` if absent.
#[inline]
pub fn frame_mark<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, key: Value<'gc>, default: Value<'gc>) -> Result<Value<'gc>, Fault> {
    Ok(nearest(mc, task.attachments(mc), key)?.unwrap_or(default))
}

/// Collects the nearest mark for `key` within each prompt segment (innermost first) up to the prompt
/// matching `tag` (or to the bottom of the stack if `tag` is `None`), substituting `default` for
/// segments containing no mark for `key`.
pub fn part_marks<'gc>(
    mc: &Mutation<'gc>,
    task: Gc<'gc, Task>,
    key: Value<'gc>,
    default: Value<'gc>,
    tag: Option<Value<'gc>>,
) -> Result<Value<'gc>, Fault> {
    nearest_each(mc, &parts(mc, task, tag)?, key, default)
}

/// Collects all active [`Winder`]s in `task` up to the nearest prompt matching `tag` (or all winders
/// if `tag` is `None`), ordered innermost first, pairing each winder with the enclosing winders in its
/// prompt segment.
#[inline]
pub fn winds<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Option<Value<'gc>>) -> Result<Vec<Wind<'gc>>, Fault> {
    Ok(flat(winds_in(mc, task.winders(mc), task.prompts(mc), tag)?))
}

/// Works like [`winds`], and keeps the winders of each prompt segment apart.
#[inline]
pub fn winds_by_part<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Option<Value<'gc>>) -> Result<Vec<Part<'gc>>, Fault> {
    winds_in(mc, task.winders(mc), task.prompts(mc), tag)
}

/// Retrieves the complete list of [`Winder`] pairs throughout continuation `continuation`.
#[inline]
pub fn winds_of<'gc>(mc: &Mutation<'gc>, continuation: Gc<'gc, Continuation>) -> Result<Vec<Wind<'gc>>, Fault> {
    Ok(flat(winds_in(mc, continuation.winders(mc), continuation.prompts(mc), None)?))
}

/// Collects winders across the innermost `parts` prompt segments of `task`, plus the winders of the
/// subsequent segment down to `winders` (retaining the entries in `winders` themselves).
pub fn winds_above<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, parts: usize, winders: Value<'gc>) -> Result<Vec<Part<'gc>>, Fault> {
    let mut all = Vec::new();
    let mut under = each(mc, task.prompts(mc));
    let mut prompt = task.prompts(mc);
    let mut from = task.winders(mc);
    for _ in 0..parts {
        let mut winds = Vec::new();
        gather(mc, from, Value::NULL, &mut winds)?;
        all.push(Part { winds, prompt });
        let (left, below) = under.next().ok_or(Fault::Malformed)??;
        (from, prompt) = (left.winders(mc), below);
    }
    let mut winds = Vec::new();
    gather(mc, from, winders, &mut winds)?;
    all.push(Part { winds, prompt });
    Ok(all)
}

/// Collects the winders of `task` down to `winders`, which is a tail of the task's winder list.
pub fn winds_to<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, winders: Value<'gc>) -> Result<Vec<Wind<'gc>>, Fault> {
    let mut winds = Vec::new();
    gather(mc, task.winders(mc), winders, &mut winds)?;
    Ok(winds)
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

fn flat<'gc>(parts: Vec<Part<'gc>>) -> Vec<Wind<'gc>> {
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
fn winds_in<'gc>(mc: &Mutation<'gc>, winders: Value<'gc>, prompts: Value<'gc>, tag: Option<Value<'gc>>) -> Result<Vec<Part<'gc>>, Fault> {
    if !any_winders(mc, winders, prompts, tag)? {
        return Ok(Vec::new());
    }
    let mut parts = Vec::new();
    let mut winds = Vec::new();
    gather(mc, winders, Value::NULL, &mut winds)?;
    let mut at = prompts;
    for entry in each(mc, prompts) {
        let (prompt, below) = entry?;
        parts.push(Part { winds, prompt: at });
        if tag.is_some_and(|tag| prompt.tag(mc) == tag) {
            return Ok(parts);
        }
        winds = Vec::new();
        gather(mc, prompt.winders(mc), Value::NULL, &mut winds)?;
        at = below;
    }
    parts.push(Part { winds, prompt: at });
    match tag {
        Some(tag) if tag != default_tag() => Err(Fault::NoPrompt),
        _ => Ok(parts),
    }
}

/// Returns whether [`winds_in`] has a winder to gather. It fails as `winds_in` does when no prompt has the tag.
fn any_winders<'gc>(mc: &Mutation<'gc>, winders: Value<'gc>, prompts: Value<'gc>, tag: Option<Value<'gc>>) -> Result<bool, Fault> {
    let mut any = winders != Value::NULL;
    for entry in each(mc, prompts) {
        let (prompt, _) = entry?;
        if tag.is_some_and(|tag| prompt.tag(mc) == tag) {
            return Ok(any);
        }
        any = any || prompt.winders(mc) != Value::NULL;
    }
    match tag {
        Some(tag) if tag != default_tag() => Err(Fault::NoPrompt),
        _ => Ok(any),
    }
}

/// Extracts the continuation marks from each prompt segment of `task` (innermost first) up to the
/// prompt matching `tag`, or across all prompts if `tag` is `None`.
fn parts<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Option<Value<'gc>>) -> Result<Vec<Value<'gc>>, Fault> {
    let mut parts = vec![task.attachments(mc)];
    for entry in each(mc, task.prompts(mc)) {
        let (prompt, _) = entry?;
        if tag.is_some_and(|tag| prompt.tag(mc) == tag) {
            return Ok(parts);
        }
        parts.push(prompt.attachments(mc));
    }
    match tag {
        Some(tag) if tag != default_tag() => Err(Fault::NoPrompt),
        _ => Ok(parts),
    }
}

fn nearest<'gc>(mc: &Mutation<'gc>, mut marks: Value<'gc>, key: Value<'gc>) -> Result<Option<Value<'gc>>, Fault> {
    while let Some(cell) = Pair::of(marks) {
        let mark = Pair::of(cell.head(mc)).ok_or(Fault::Malformed)?;
        if mark.head(mc) == key {
            return Ok(Some(mark.tail(mc)));
        }
        marks = cell.tail(mc);
    }
    Ok(None)
}

fn nearest_each<'gc>(mc: &Mutation<'gc>, parts: &[Value<'gc>], key: Value<'gc>, default: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let pairs = Pairs::new(mc);
    let mut list = Value::NULL;
    for &marks in parts.iter().rev() {
        list = pairs.cons(nearest(mc, marks, key)?.unwrap_or(default), list)?.value(mc);
    }
    Ok(list)
}

/// Validates that `value` is a valid continuation prompt tag (either the default tag or a `Tag`
/// object), returning it or `Err(Fault::WrongType)`.
#[inline]
pub fn tag_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
    if value == default_tag() || value.downcast::<Tag>(mc).is_some() {
        Ok(value)
    } else {
        Err(Fault::WrongType)
    }
}

/// Search result locating a target prompt: contains the prompt itself, intermediate prompts above it,
/// and the remaining prompt list below it.
struct Found<'gc> {
    above: Vec<Gc<'gc, Prompt>>,
    prompt: Gc<'gc, Prompt>,
    under: Value<'gc>,
}

fn find<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Value<'gc>) -> Result<Option<Found<'gc>>, Fault> {
    let mut above = Vec::new();
    for entry in each(mc, task.prompts(mc)) {
        let (prompt, under) = entry?;
        if prompt.tag(mc) == tag {
            return Ok(Some(Found { above, prompt, under }));
        }
        above.push(prompt);
    }
    if tag == default_tag() {
        return Ok(None);
    }
    Err(Fault::NoPrompt)
}

fn restore<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, prompt: Gc<'gc, Prompt>) {
    install(mc, task, prompt.chain(mc), prompt.attachments(mc), prompt.winders(mc));
}

/// Clears the active continuation chain, marks, and winders in `task`, establishing an empty
/// delimited continuation up to the nearest prompt.
#[inline]
pub fn empty<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) {
    install(mc, task, Value::FALSE, Value::NULL, Value::NULL);
}

/// Installs `chain`, `attachments`, and `winders` as `task`'s active continuation up to the nearest prompt.
pub fn install<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, chain: Value<'gc>, attachments: Value<'gc>, winders: Value<'gc>) {
    task.set_chain(mc, chain);
    task.set_attachments(mc, attachments);
    task.set_winders(mc, winders);
}

/// Iterates over `prompts` from innermost to outermost.
#[inline]
pub fn each<'m, 'gc>(mc: &'m Mutation<'gc>, prompts: Value<'gc>) -> Prompts<'m, 'gc> {
    Prompts { mc, at: prompts }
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
        self.at = prompt.next(self.mc);
        Some(Ok((prompt, self.at)))
    }
}

/// Appends winders from `from` down to `stop` into `winds`, each paired with its enclosing winder list.
fn gather<'gc>(mc: &Mutation<'gc>, mut from: Value<'gc>, stop: Value<'gc>, winds: &mut Vec<Wind<'gc>>) -> Result<(), Fault> {
    while from != stop {
        let cell = Pair::of(from).ok_or(Fault::Malformed)?;
        winds.push((cell.head(mc).downcast::<Winder>(mc).ok_or(Fault::Malformed)?, cell.tail(mc)));
        from = cell.tail(mc);
    }
    Ok(())
}

/// Clones `prompts` (innermost first) onto `under`, copying each node because its `next` pointer changes.
fn list<'gc>(mc: &Mutation<'gc>, prompts: &[Gc<'gc, Prompt>], under: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let mut list = under;
    for &prompt in prompts.iter().rev() {
        let copy = Prompt::new(mc, prompt.tag(mc), prompt.handler(mc), prompt.chain(mc), prompt.attachments(mc), prompt.winders(mc), list)?;
        list = Value::object(mc, copy);
    }
    Ok(list)
}
