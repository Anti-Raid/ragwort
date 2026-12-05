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

/// The kind of a continuation that `call-with-composable-continuation` makes. See [`Continuation`].
pub(crate) const COMPOSABLE: u32 = 0;
/// The kind of a continuation that `call/cc` and `call/1cc` make.
pub(crate) const ESCAPE: u32 = 1;
/// The kind of a continuation that `call/ec` makes.
pub(crate) const EXIT: u32 = 2;
/// The kind of a continuation from `call/1cc` that holds no record of its own, because the call had no frames of its own to give it.
/// Its first use changes its kind to [`USED`]. See [`use_once`].
pub(crate) const ONCE: u32 = 3;
/// The kind of a continuation of kind [`ONCE`] after its first use.
pub(crate) const USED: u32 = 4;

/// Returns whether a continuation of `kind` is an escape continuation: one from `call/cc` or `call/1cc`.
pub(crate) fn is_escape(kind: u32) -> bool {
    matches!(kind, ESCAPE | ONCE | USED)
}

/// Returns the default continuation prompt tag used by root prompts and `call/cc`.
pub(crate) const fn default_tag<'gc>() -> Value<'gc> {
    Value::DEFAULT_TAG
}

/// Pushes a delimited prompt for `tag` with the specified abort `handler` onto the metacontinuation,
/// saving the active continuation and starting an empty continuation chain for the prompt's body.
pub(crate) fn push<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Value<'gc>, handler: Value<'gc>) -> Result<(), Fault> {
    let prompt = Prompt::new(mc, tag, handler, task.chain(mc), task.attachments(mc), task.winders(mc), task.prompts(mc))?;
    task.set_prompts(mc, Value::object(mc, prompt));
    empty(mc, task);
    Ok(())
}

/// Pops the topmost prompt and reinstates its continuation when the active continuation chain
/// exhausts. Returns `Ok(false)` if no prompts remain, indicating the task has completed.
pub(crate) fn pop<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Result<bool, Fault> {
    let Some(innermost) = task.prompts(mc).downcast::<Prompt>(mc) else { return Ok(false) };
    restore(mc, task, innermost);
    task.set_prompts(mc, innermost.next(mc));
    Ok(true)
}

/// Aborts to the nearest prompt matching `tag`, discarding the delimited continuation up to and
/// including that prompt, and resuming the prompt's outer continuation. Returns the prompt's handler
/// procedure, or `None` if aborting to the root default prompt.
pub(crate) fn abort<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Value<'gc>) -> Result<Option<Value<'gc>>, Fault> {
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

/// Aborts to the nearest prompt matching `tag`, as [`abort`] does, if that runs no winder and the prompt's handler is a closure.
/// Returns the handler, or `None` with nothing changed. No winder runs when neither the task nor any prompt above the target has
/// an active winder.
pub(crate) fn try_abort<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Value<'gc>) -> Result<Option<Gc<'gc, Closure>>, Fault> {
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
/// With `one_shot`, the head record of the task's chain stays one-shot. Only `call/1cc` passes it, after [`Segments::split`] gave the
/// record a segment of its own. Its frames are then taken back in place, and the continuation can be used once.
///
/// [`Segments::split`]: crate::segments::Segments::split
pub(crate) fn capture<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Value<'gc>, kind: u32, one_shot: bool) -> Result<Value<'gc>, Fault> {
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

/// Pushes the prompt of a `call/ec`, with a tag of its own and no handler, and returns its exit continuation. See
/// [`crate::Request::CallEc`].
pub(crate) fn exit<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Result<Value<'gc>, Fault> {
    let tag = Value::object(mc, Tag::new(mc, Value::VOID)?);
    push(mc, task, tag, Value::FALSE)?;
    Ok(Value::object(mc, Continuation::new(mc, Value::FALSE, Value::NULL, Value::NULL, tag, EXIT)?))
}

/// Fails with [`Fault::ContinuationUsed`] if `continuation` is a one-shot continuation that was used already. Either it is of kind
/// [`USED`], or its head record has no segment. See [`crate::segments::Segments::underflow`].
pub(crate) fn unused<'gc>(mc: &Mutation<'gc>, continuation: Gc<'gc, Continuation>) -> Result<(), Fault> {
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

/// Checks that `continuation` can be used, as [`unused`] does, for a call of it. A continuation of kind [`ONCE`] becomes [`USED`].
///
/// A use found this way is only a call. A return from the procedure that `call/1cc` called is a use too, but it is not seen here.
pub(crate) fn use_once<'gc>(mc: &Mutation<'gc>, continuation: Gc<'gc, Continuation>) -> Result<(), Fault> {
    unused(mc, continuation)?;
    if continuation.kind(mc) == ONCE {
        continuation.set_kind(mc, USED);
    }
    Ok(())
}

/// Aborts to the prompt of exit continuation `continuation`, if that needs nothing but popping the prompt. Returns whether it did.
/// It is that simple when the prompt is the task's innermost one, and no winder is active inside it. See [`exit_tag`].
pub(crate) fn try_exit<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<bool, Fault> {
    if continuation.kind(mc) != EXIT || task.winders(mc) != Value::NULL {
        return Ok(false);
    }
    let Some(innermost) = task.prompts(mc).downcast::<Prompt>(mc) else { return Ok(false) };
    if innermost.tag(mc) != continuation.prompts(mc) {
        return Ok(false);
    }
    pop(mc, task)
}

/// Returns the tag that exit continuation `continuation` aborts to. Fails with [`Fault::ContinuationUsed`] if its prompt is no longer
/// in `task`, because the `call/ec` that made it has returned.
pub(crate) fn exit_tag<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<Value<'gc>, Fault> {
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
pub(crate) fn compose_continuation<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<(), Fault> {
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
pub(crate) fn clear_to_default<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) -> Result<(), Fault> {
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

/// Jumps to `continuation`, an escape continuation, if that needs nothing but installing its chain, marks and winders. Returns
/// whether it did. The jump is that simple when no prompt is above the nearest default prompt, in the task or in the continuation,
/// and the task has the continuation's winders. Then no winder runs and no prompt changes, as [`clear_to_default`] and
/// [`compose_continuation`] would find.
pub(crate) fn try_escape<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, continuation: Gc<'gc, Continuation>) -> Result<bool, Fault> {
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
pub(crate) fn mark<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, key: Value<'gc>, default: Value<'gc>) -> Result<Value<'gc>, Fault> {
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
pub(crate) fn frame_mark<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, key: Value<'gc>, default: Value<'gc>) -> Result<Value<'gc>, Fault> {
    Ok(nearest(mc, task.attachments(mc), key)?.unwrap_or(default))
}

/// Collects the nearest mark for `key` within each prompt segment (innermost first) up to the prompt
/// matching `tag` (or to the bottom of the stack if `tag` is `None`), substituting `default` for
/// segments containing no mark for `key`.
pub(crate) fn part_marks<'gc>(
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
pub(crate) fn winds<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, tag: Option<Value<'gc>>) -> Result<Vec<Wind<'gc>>, Fault> {
    winds_in(mc, task.winders(mc), task.prompts(mc), tag)
}

/// Retrieves the complete list of [`Winder`] pairs throughout continuation `continuation`.
pub(crate) fn winds_of<'gc>(mc: &Mutation<'gc>, continuation: Gc<'gc, Continuation>) -> Result<Vec<Wind<'gc>>, Fault> {
    winds_in(mc, continuation.winders(mc), continuation.prompts(mc), None)
}

/// Collects winders across the innermost `parts` prompt segments of `task`, plus the winders of the
/// subsequent segment down to `winders` (retaining the entries in `winders` themselves).
pub(crate) fn winds_above<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, parts: usize, winders: Value<'gc>) -> Result<Vec<Wind<'gc>>, Fault> {
    let mut winds = Vec::new();
    let mut under = each(mc, task.prompts(mc));
    let mut from = task.winders(mc);
    for _ in 0..parts {
        gather(mc, from, Value::NULL, &mut winds)?;
        from = under.next().ok_or(Fault::Malformed)??.0.winders(mc);
    }
    gather(mc, from, winders, &mut winds)?;
    Ok(winds)
}

/// Represents a [`Winder`] paired with the list of outer winders enclosing it within its prompt
/// segment.
pub(crate) type Wind<'gc> = (Gc<'gc, Winder>, Value<'gc>);

/// Gathers winders starting from `winders` and descending through enclosing `prompts` up to the
/// nearest prompt matching `tag` (or through all prompts if `tag` is `None`).
fn winds_in<'gc>(mc: &Mutation<'gc>, winders: Value<'gc>, prompts: Value<'gc>, tag: Option<Value<'gc>>) -> Result<Vec<Wind<'gc>>, Fault> {
    let mut winds = Vec::new();
    gather(mc, winders, Value::NULL, &mut winds)?;
    for entry in each(mc, prompts) {
        let (prompt, _) = entry?;
        if tag.is_some_and(|tag| prompt.tag(mc) == tag) {
            return Ok(winds);
        }
        gather(mc, prompt.winders(mc), Value::NULL, &mut winds)?;
    }
    match tag {
        Some(tag) if tag != default_tag() => Err(Fault::NoPrompt),
        _ => Ok(winds),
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
pub(crate) fn tag_of<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Result<Value<'gc>, Fault> {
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
pub(crate) fn empty<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>) {
    install(mc, task, Value::FALSE, Value::NULL, Value::NULL);
}

/// Makes `chain`, `attachments` and `winders` the continuation of `task` up to its nearest prompt: its chain of records, its marks and its active winders.
pub(crate) fn install<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, chain: Value<'gc>, attachments: Value<'gc>, winders: Value<'gc>) {
    task.set_chain(mc, chain);
    task.set_attachments(mc, attachments);
    task.set_winders(mc, winders);
}

/// Returns the prompts in the list `prompts`, innermost first.
pub(crate) fn each<'m, 'gc>(mc: &'m Mutation<'gc>, prompts: Value<'gc>) -> Prompts<'m, 'gc> {
    Prompts { mc, at: prompts }
}

/// Walks a list of prompts, innermost first. Each item is a prompt and the list of the prompts under it.
pub(crate) struct Prompts<'m, 'gc> {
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

/// Appends the winders in the list `from`, down to the list `stop`, to `winds`. Each is paired with the winders that enclose it.
fn gather<'gc>(mc: &Mutation<'gc>, mut from: Value<'gc>, stop: Value<'gc>, winds: &mut Vec<Wind<'gc>>) -> Result<(), Fault> {
    while from != stop {
        let cell = Pair::of(from).ok_or(Fault::Malformed)?;
        winds.push((cell.head(mc).downcast::<Winder>(mc).ok_or(Fault::Malformed)?, cell.tail(mc)));
        from = cell.tail(mc);
    }
    Ok(())
}

/// Links copies of `prompts` (innermost first) on top of the prompts `under`. Each prompt is copied, because its `next` changes.
fn list<'gc>(mc: &Mutation<'gc>, prompts: &[Gc<'gc, Prompt>], under: Value<'gc>) -> Result<Value<'gc>, Fault> {
    let mut list = under;
    for &prompt in prompts.iter().rev() {
        let copy = Prompt::new(mc, prompt.tag(mc), prompt.handler(mc), prompt.chain(mc), prompt.attachments(mc), prompt.winders(mc), list)?;
        list = Value::object(mc, copy);
    }
    Ok(list)
}
