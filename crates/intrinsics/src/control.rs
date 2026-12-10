//! Intrinsics for the running task's dynamic state, prompt tags, multiple values, procedures,
//! coroutines and error objects.

use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbols;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::report::Failure;
use crate::{Fault, coroutine, prompts};
use crate::objects::{self, Condition, ConditionFields, KeywordProcedureFields, Tag, Task, TaskFields};

use super::{CoreIntrinsic, Operands, boolean, is_procedure, made};

/// The intrinsics of this area.
pub(super) trait ControlOps {
    fn control<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
    fn condition<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl ControlOps for CoreIntrinsic {
    /// Evaluates a prompt tag, multiple-value, keyword procedure, continuation or coroutine intrinsic on
    /// `operands`.
    #[inline(never)]
    fn control<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            CoreIntrinsic::Values if operands.count() == 1 => operands.get(0),
            CoreIntrinsic::Values => return Err(Fault::ValueCount),
            // The compiler never emits a call of it.
            CoreIntrinsic::Taken => return Err(Fault::Malformed),
            CoreIntrinsic::MakeKeywordProcedure => {
                let (plain, core) = (operands.get(0), operands.get(1));
                if plain != Value::FALSE && !is_procedure(mc, plain) || !is_procedure(mc, core) {
                    return Err(Fault::WrongType);
                }
                made(mc, fuel, Value::object(mc, objects::KeywordProcedure::new(mc, plain, core, operands.get(2), operands.get(3))?))
            }
            CoreIntrinsic::IsContinuation => boolean(operands.get(0).downcast::<objects::Continuation>(mc).is_some()),
            CoreIntrinsic::IsCoroutine => boolean(coroutine::of(mc, operands.get(0)).is_some()),
            _ => unreachable!("{self:?} isn't a control procedure"),
        })
    }

    /// Evaluates an error-object intrinsic on `operands`.
    #[inline(never)]
    fn condition<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            CoreIntrinsic::MakeSyntaxError if operands.count() < 2 => return Err(Fault::Arity),
            CoreIntrinsic::MakeSyntaxError => {
                let pairs = Pairs::new(mc);
                let mut irritants = Value::NULL;
                for i in (1..operands.count()).rev() {
                    irritants = pairs.cons(operands.get(i), irritants)?.value(mc);
                }
                made(mc, fuel, Value::object(mc, Condition::new(mc, mc.frozen(Failure { fault: Fault::Syntax, operation: None })?, operands.get(0), irritants, Value::FALSE)?))
            }
            _ => unreachable!("{self:?} isn't an error-object procedure"),
        })
    }
}

ragwort_vm_core::group! {
    /// The operations of the group `control`.
    pub enum ControlGroup in "control" calls run {
        /// `(procedure-keywords f)`: returns a pair of two sorted lists. Its head lists the keywords
        /// procedure `f` requires and its tail the keywords `f` accepts. Both are empty if `f` accepts
        /// no keywords.
        ProcedureKeywords = value("procedure-keywords", 1),
        /// `(make-winder before after)`: constructs a dynamic winder object with `before` and `after`
        /// thunks for stack unwinding and rewinding in `dynamic-wind`.
        MakeWinder = value("make-winder", 2, DISCARD | TRUTHY),
        /// `(default-continuation-prompt-tag)`: returns the default continuation prompt tag for
        /// delimited continuations.
        DefaultPromptTag = value("default-continuation-prompt-tag", 0, FOLD | DISCARD | TRUTHY),
        /// `(make-continuation-prompt-tag [name])`: allocates a fresh unique continuation prompt tag,
        /// optionally annotated with symbol `name`.
        MakePromptTag = value("make-continuation-prompt-tag", ragwort_vm_core::frame::between(0, 1), TRUTHY),
        /// `(make-error message irritant ...)`: constructs a [`Condition`](crate::objects::Condition) of kind [`Fault::Error`](crate::Fault::Error)
        /// containing `message` and optional `irritants`, raised by standard `error`.
        MakeError = value("make-error", ragwort_vm_core::frame::at_least(1), TRUTHY),
        /// `(make-coroutine f)`: constructs a new suspended coroutine initialized to invoke procedure
        /// `f` upon its first resumption via `co/resume`.
        MakeCoroutine = value("make-coroutine", 1, TRUTHY),
        /// `(coroutine-state co)`: returns an integer encoding the execution state of coroutine `co`
        /// (0: pending, 1: running, 2: dead, 3: failed, 4: closing).
        CoroutineState = value("coroutine-state", 1, TRUTHY),
        /// `(error-object-message c)`: returns the error message string from condition `c`, or a
        /// descriptive textual representation of the fault kind for VM-generated faults.
        ErrorObjectMessage = value("error-object-message", 1, TRUTHY),
        /// `(error-object-irritants c)`: returns the list of irritant objects associated with condition `c`.
        ErrorObjectIrritants = value("error-object-irritants", 1, TRUTHY),
        /// `(error-object-kind c)`: returns the fault kind symbol corresponding to condition `c` from
        /// [`Fault::KINDS`](crate::Fault::KINDS).
        ErrorObjectKind = value("error-object-kind", 1, TRUTHY),
        /// `(error-object-traceback c)`: returns the calls in progress when condition `c` was first raised, innermost first, as a list of `(name file line)` entries. `name` is the procedure's symbol or `#f`. `file` and `line` give the position of the call or operation that was in progress in the procedure, or of the procedure's definition if its code records no positions. They are `#f` when unknown.
        ErrorObjectTraceback = value("error-object-traceback", 1),
        /// `(error-object-who c)`: returns the name of the built-in operation or host function that raised condition `c` as a symbol, or `#f` if no such operation raised `c`.
        ErrorObjectWho = value("error-object-who", 1),
        /// `(mark-value key default)`: retrieves the value of the closest continuation mark associated
        /// with `key` in the running task's continuation, or returns `default` if no such mark exists.
        MarkValue = value("mark-value", 2, DISCARD | DYNAMIC),
        /// `(frame-mark key default)`: retrieves the value of the closest continuation mark for `key`
        /// within the current delimited prompt frame, or returns `default` if none is found prior to the
        /// prompt.
        FrameMark = value("frame-mark", 2, DISCARD | DYNAMIC),
        /// `(frame-marks key default tag)`: returns a list containing the nearest continuation mark for
        /// `key` in each delimited prompt segment (innermost segment first), substituting `default` for
        /// segments lacking a mark, delimited by prompt `tag` (or traversing the entire continuation if
        /// `tag` is `#f`).
        FrameMarks = value("frame-marks", 3, DYNAMIC),
        /// `(co/running)`: returns the currently executing coroutine object, or in a standalone task,
        /// returns the task itself.
        Running = value("co/running", 0, DISCARD | TRUTHY | DYNAMIC),
        /// `(set-winders! winders)`: replaces the active dynamic winders of the current task with
        /// `winders` (which must be `'()` or a list of winder objects).
        SetWinders = value("set-winders!", 1, DYNAMIC),
    }
}

/// Runs operation `op` of the group.
#[inline(always)]
fn run<'gc>(op: ControlGroup, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
    match op {
        ControlGroup::CoroutineState | ControlGroup::MakeCoroutine | ControlGroup::MakePromptTag | ControlGroup::ProcedureKeywords => run_control(op, cx.mc, operands, &mut *cx.fuel),
        ControlGroup::ErrorObjectIrritants | ControlGroup::ErrorObjectKind | ControlGroup::ErrorObjectMessage | ControlGroup::ErrorObjectTraceback | ControlGroup::ErrorObjectWho | ControlGroup::MakeError => run_condition(op, cx.mc, operands, &mut *cx.fuel),
        ControlGroup::FrameMarks | ControlGroup::SetWinders => run_dynamic(op, cx.mc, cx.task.ok_or(Fault::Malformed)?, operands, &mut *cx.fuel),
        ControlGroup::MarkValue | ControlGroup::FrameMark | ControlGroup::Running | ControlGroup::MakeWinder | ControlGroup::DefaultPromptTag => run_root(op, cx.mc, cx.task, operands, &mut *cx.fuel),
    }
}

/// Evaluates less common dynamic intrinsics that inspect or mutate the running `task`'s
/// state.
#[inline(always)]
fn run_dynamic<'gc>(op: ControlGroup, mc: &Mutation<'gc>, task: Gc<'gc, Task>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    if op == ControlGroup::FrameMarks {
        let tag = if operands.get(2).is_false() {
            None
        } else {
            Some(prompts::tag_of(mc, operands.get(2))?)
        };
        return Ok(made(mc, fuel, prompts::part_marks(mc, task, operands.get(0), operands.get(1), tag)?));
    }
    let winders = operands.get(0);
    if winders != Value::NULL && !Pair::of(winders).is_some_and(|cell| cell.head(mc).downcast::<objects::Winder>(mc).is_some()) {
        return Err(Fault::WrongType);
    }
    task.set_winders(mc, winders);
    Ok(Value::VOID)
}

/// Evaluates a prompt tag, multiple-value, keyword procedure, continuation or coroutine intrinsic on
/// `operands`.
#[inline(always)]
fn run_control<'gc>(op: ControlGroup, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    Ok(match op {
        ControlGroup::MakePromptTag => match operands.count() {
            0 => made(mc, fuel, Value::object(mc, Tag::new(mc, Value::VOID)?)),
            1 => made(mc, fuel, Value::object(mc, Tag::new(mc, operands.get(0))?)),
            _ => return Err(Fault::Arity),
        },
        ControlGroup::ProcedureKeywords => {
            let procedure = operands.get(0);
            if !is_procedure(mc, procedure) {
                return Err(Fault::WrongType);
            }
            let (required, keywords) = match procedure.downcast::<objects::KeywordProcedure>(mc) {
                Some(keyed) => (keyed.required(mc), keyed.keywords(mc)),
                None => (Value::NULL, Value::NULL),
            };
            made(mc, fuel, Pairs::new(mc).cons(required, keywords)?.value(mc))
        }
        ControlGroup::MakeCoroutine => {
            let body = operands.get(0);
            if !is_procedure(mc, body) {
                return Err(Fault::WrongType);
            }
            made(mc, fuel, Value::object(mc, coroutine::new(mc, body)?))
        }
        ControlGroup::CoroutineState => {
            let co = coroutine::of(mc, operands.get(0)).ok_or(Fault::WrongType)?;
            Value::fixnum(i64::from(coroutine::status(mc, co))).expect("states are fixnums")
        }
        _ => return Err(Fault::Malformed),
    })
}

/// Evaluates an error-object intrinsic on `operands`.
#[inline(always)]
fn run_condition<'gc>(op: ControlGroup, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    Ok(match op {
        ControlGroup::MakeError if operands.count() == 0 => return Err(Fault::Arity),
        ControlGroup::MakeError => {
            let pairs = Pairs::new(mc);
            let mut irritants = Value::NULL;
            for i in (1..operands.count()).rev() {
                irritants = pairs.cons(operands.get(i), irritants)?.value(mc);
            }
            made(mc, fuel, Value::object(mc, Condition::new(mc, mc.frozen(Failure { fault: Fault::Error, operation: None })?, operands.get(0), irritants, Value::FALSE)?))
        }
        ControlGroup::ErrorObjectMessage => {
            let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
            match condition.message(mc) {
                Value::VOID => {
                    let words = condition.failure(mc).ok_or(Fault::Malformed)?.fault.describe().to_string();
                    made(mc, fuel, string::from_str(&Strings::new(mc), &words)?.value())
                }
                message => message,
            }
        }
        ControlGroup::ErrorObjectIrritants => crate::report::irritants(mc, operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?),
        ControlGroup::ErrorObjectWho => {
            let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
            made(mc, fuel, crate::report::who(mc, condition)?)
        }
        ControlGroup::ErrorObjectTraceback => {
            let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
            made(mc, fuel, crate::report::traceback(mc, condition)?)
        }
        ControlGroup::ErrorObjectKind => {
            let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
            let name = Fault::KINDS[condition.failure(mc).ok_or(Fault::Malformed)?.fault.kind()];
            made(mc, fuel, Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), name)?.value(mc))
        }
        _ => return Err(Fault::Malformed),
    })
}

/// Runs the operations of the group that have no function of their own.
#[inline(always)]
fn run_root<'gc>(op: ControlGroup, mc: &Mutation<'gc>, task: Option<Gc<'gc, Task>>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
    Ok(match op {
        ControlGroup::MarkValue => prompts::mark(mc, task.ok_or(Fault::Malformed)?, operands.get(0), operands.get(1))?,
        ControlGroup::FrameMark => prompts::frame_mark(mc, task.ok_or(Fault::Malformed)?, operands.get(0), operands.get(1))?,
        ControlGroup::Running => Value::object(mc, task.ok_or(Fault::Malformed)?),
        ControlGroup::MakeWinder => made(mc, fuel, Value::object(mc, objects::Winder::new(mc, operands.get(0), operands.get(1))?)),
        ControlGroup::DefaultPromptTag => prompts::default_tag(),
        _ => return Err(Fault::Malformed),
    })
}
