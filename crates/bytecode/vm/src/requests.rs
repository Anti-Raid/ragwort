//! Runs requests. See [`Execute`].

use ragwort_common_types::gc::Value;

use crate::{Fault, Request};
use crate::passed::Passed;
use crate::outer::{Outer, Then};
use crate::objects::Continuation;
use crate::prompts::{self, Delimited};
use crate::wind::Kind;
use crate::debug::Inspect;

/// Runs a [`Request`] in the machine.
pub(crate) trait Execute {
    fn run<'gc>(self, outer: &mut Outer<'_, 'gc>, args: Passed<'gc>, base: u8, tail: bool, spread: bool) -> Result<Then<'gc>, Fault>;
}

impl Execute for Request {
    /// Executes the request with `args`, which must satisfy [takes](Request::takes). `base` and `tail` give the position of the request, as for [`Outer::keep`]. `spread` is set if the last operand was a list of the rest.
    fn run<'gc>(self, outer: &mut Outer<'_, 'gc>, args: Passed<'gc>, base: u8, tail: bool, spread: bool) -> Result<Then<'gc>, Fault> {
        let (mc, task) = (outer.mc(), outer.task());
        Ok(match self {
            Request::Apply => Then::Call(args.get(mc, 0)?, args.skip(mc, 1)?.spread_last(mc)?),
            Request::Receive => {
                outer.push(Kind::Receive, args.get(mc, 0)?, Value::VOID)?;
                Then::Call(args.get(mc, 1)?, args.skip(mc, 2)?)
            }
            Request::Collect => {
                outer.push(Kind::Collect, Value::VOID, Value::VOID)?;
                Then::Call(args.get(mc, 0)?, args.skip(mc, 1)?)
            }
            Request::WithMark => {
                outer.segments.set_mark(args.get(mc, 0)?, args.get(mc, 1)?)?;
                Then::Call(args.get(mc, 2)?, args.skip(mc, 3)?)
            }
            Request::CallWithPrompt => {
                Delimited(mc).push(task, Delimited(mc).tag_of(args.get(mc, 0)?)?, args.get(mc, 1)?)?;
                Then::Call(args.get(mc, 2)?, args.skip(mc, 3)?)
            }
            Request::Abort => outer.abort(args.get(mc, 0)?, args.skip(mc, 1)?, base, tail)?,
            Request::Capture => {
                let continuation = Delimited(mc).capture(task, Delimited(mc).tag_of(args.get(mc, 0)?)?, prompts::COMPOSABLE, false)?;
                Then::Call(args.get(mc, 1)?, outer.pass(&[continuation])?)
            }
            Request::CallCc => {
                let continuation = Delimited(mc).capture(task, Delimited::default_tag(), prompts::ESCAPE, false)?;
                Then::Call(args.get(mc, 0)?, outer.pass(&[continuation])?)
            }
            Request::CallEc => {
                let continuation = Delimited(mc).exit(task)?;
                Then::Call(args.get(mc, 0)?, outer.pass(&[continuation])?)
            }
            Request::CallOneShot => {
                // The procedure is read first. The stack can move to another segment, and its registers are not kept.
                let procedure = args.get(mc, 0)?;
                let one_shot = outer.segments.split()?;
                let kind = if one_shot {
                    prompts::ESCAPE
                } else {
                    prompts::ONCE
                };
                let continuation = Delimited(mc).capture(task, Delimited::default_tag(), kind, one_shot)?;
                Then::Call(procedure, outer.pass(&[continuation])?)
            }
            Request::ComposeContinuation => {
                Delimited(mc).compose_continuation(task, args.get(mc, 0)?.downcast::<Continuation>(mc).ok_or(Fault::WrongType)?)?;
                args.skip(mc, 1)?.returned(mc)?
            }
            Request::Raise => Then::Raise(args.get(mc, 0)?),
            // An applied request in tail position replaced the library procedure that wraps it. That frame is no level.
            Request::DebugInfo => Inspect { mc, running: task, replaced: tail && !spread }.info(args)?,
            Request::DebugTraceback => Inspect { mc, running: task, replaced: tail && !spread }.traceback(args)?,
            // `Outer::request` performs these coroutine switches itself, so they never reach this function.
            Request::Resume | Request::Yield => return Err(Fault::Malformed),
            // The compiler emits a call and `Op::TakeValues` in its place.
            Request::Take => return Err(Fault::Malformed),
            Request::ResumeError => Then::ResumeError(args.get(mc, 0)?, args.get(mc, 1)?),
            Request::Close => Then::Close(args.get(mc, 0)?, Value::FALSE),
            Request::Reset => {
                let thunk = args.get(mc, 1)?;
                if !ragwort_bytecode_core::Procedures(mc).is_procedure(thunk) {
                    return Err(Fault::WrongType);
                }
                Then::Close(args.get(mc, 0)?, thunk)
            }
            Request::KeywordApply => crate::keyword::KeywordCalls(mc).apply(args.get(mc, 0)?, args.get(mc, 1)?, args.get(mc, 2)?, args.skip(mc, 3)?.spread_last(mc)?)?,
        })
    }
}
