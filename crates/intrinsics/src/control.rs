//! Intrinsics for the running task's dynamic state, prompt tags, multiple values, procedures,
//! coroutines and error objects.

use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbols;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::report::{Failure, Reports};
use crate::Fault;
use crate::prompts::Delimited;
use crate::objects::{self, Condition, ConditionFields, KeywordProcedureFields, Tag, Task, TaskFields};
use crate::coroutine::Coroutine;

use super::{CoreIntrinsic, Operands, Procedures};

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
                if plain != Value::FALSE && !Procedures(mc).is_procedure(plain) || !Procedures(mc).is_procedure(core) {
                    return Err(Fault::WrongType);
                }
                fuel.made(mc, Value::object(mc, objects::KeywordProcedure::new(mc, plain, core, operands.get(2), operands.get(3))?))
            }
            CoreIntrinsic::IsContinuation => Value::boolean(operands.get(0).downcast::<objects::Continuation>(mc).is_some()),
            CoreIntrinsic::IsCoroutine => Value::boolean(Coroutine::task_of(mc, operands.get(0)).is_some()),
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
                fuel.made(mc, Value::object(mc, Condition::new(mc, mc.frozen(Failure { fault: Fault::Syntax, operation: None })?, operands.get(0), irritants, Value::FALSE)?))
            }
            _ => unreachable!("{self:?} isn't an error-object procedure"),
        })
    }
}

ragwort_vm_core::group! {
    /// The operations of the group `control`.
    pub enum ControlGroup in "control" number 8 calls ControlGroup::dispatch {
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
        MakePromptTag = value("make-continuation-prompt-tag", ragwort_vm_core::frame::Shape::between(0, 1), TRUTHY),
        /// `(make-error message irritant ...)`: constructs a [`Condition`](crate::objects::Condition) of kind [`Fault::Error`](crate::Fault::Error)
        /// containing `message` and optional `irritants`, raised by standard `error`.
        MakeError = value("make-error", ragwort_vm_core::frame::Shape::at_least(1), TRUTHY),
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

impl ControlGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match self {
            ControlGroup::CoroutineState | ControlGroup::MakeCoroutine | ControlGroup::MakePromptTag | ControlGroup::ProcedureKeywords => self.run_control(cx.mc, operands, &mut *cx.fuel),
            ControlGroup::ErrorObjectIrritants | ControlGroup::ErrorObjectKind | ControlGroup::ErrorObjectMessage | ControlGroup::ErrorObjectTraceback | ControlGroup::ErrorObjectWho | ControlGroup::MakeError => self.run_condition(cx.mc, operands, &mut *cx.fuel),
            ControlGroup::FrameMarks | ControlGroup::SetWinders => self.run_dynamic(cx.mc, cx.task.ok_or(Fault::Malformed)?, operands, &mut *cx.fuel),
            ControlGroup::MarkValue | ControlGroup::FrameMark | ControlGroup::Running | ControlGroup::MakeWinder | ControlGroup::DefaultPromptTag => self.run_root(cx.mc, cx.task, operands, &mut *cx.fuel),
        }
    }

    /// Evaluates less common dynamic intrinsics that inspect or mutate the running `task`'s
    /// state.
    #[inline(always)]
    fn run_dynamic<'gc>(self, mc: &Mutation<'gc>, task: Gc<'gc, Task>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        if self == ControlGroup::FrameMarks {
            let tag = if operands.get(2).is_false() {
                None
            } else {
                Some(Delimited(mc).tag_of(operands.get(2))?)
            };
            return Ok(fuel.made(mc, Delimited(mc).part_marks(task, operands.get(0), operands.get(1), tag)?));
        }
        let winders = operands.get(0);
        Self::check_winders(mc, task, winders, fuel)?;
        task.set_winders(mc, winders);
        Ok(Value::VOID)
    }

    /// Checks that `winders` is a proper list of winders, so that it can replace the winders of `task`. The VM stops the run
    /// with [`Fault::Malformed`] if it finds anything else there.
    ///
    /// The lists that `dynamic-wind` sets need no walk: one more winder on the task's list, or the rest of that list. Any other
    /// list costs one unit of fuel for each pair that is walked.
    fn check_winders<'gc>(mc: &Mutation<'gc>, task: Gc<'gc, Task>, winders: Value<'gc>, fuel: &mut Fuel) -> Result<(), Fault> {
        let current = task.winders(mc);
        if winders == Value::NULL || winders == current {
            return Ok(());
        }
        if let Some(cell) = Pair::of(winders)
            && cell.tail(mc) == current
        {
            if cell.head(mc).downcast::<objects::Winder>(mc).is_none() {
                return Err(Fault::WrongType);
            }
            return Ok(());
        }
        // A tail of the task's list was checked when it was set.
        let mut rest = current;
        let mut first = true;
        while let Some(cell) = Pair::of(rest) {
            rest = cell.tail(mc);
            if rest == winders {
                return Ok(());
            }
            if !first {
                fuel.spend(1)?;
            }
            first = false;
        }
        let mut rest = winders;
        while let Some(cell) = Pair::of(rest) {
            fuel.spend(1)?;
            if cell.head(mc).downcast::<objects::Winder>(mc).is_none() {
                return Err(Fault::WrongType);
            }
            rest = cell.tail(mc);
        }
        if rest != Value::NULL {
            return Err(Fault::WrongType);
        }
        Ok(())
    }

    /// Evaluates a prompt tag, multiple-value, keyword procedure, continuation or coroutine intrinsic on
    /// `operands`.
    #[inline(always)]
    fn run_control<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            ControlGroup::MakePromptTag => match operands.count() {
                0 => fuel.made(mc, Value::object(mc, Tag::new(mc, Value::VOID)?)),
                1 => fuel.made(mc, Value::object(mc, Tag::new(mc, operands.get(0))?)),
                _ => return Err(Fault::Arity),
            },
            ControlGroup::ProcedureKeywords => {
                let procedure = operands.get(0);
                if !Procedures(mc).is_procedure(procedure) {
                    return Err(Fault::WrongType);
                }
                let (required, keywords) = match procedure.downcast::<objects::KeywordProcedure>(mc) {
                    Some(keyed) => (keyed.required(mc), keyed.keywords(mc)),
                    None => (Value::NULL, Value::NULL),
                };
                fuel.made(mc, Pairs::new(mc).cons(required, keywords)?.value(mc))
            }
            ControlGroup::MakeCoroutine => {
                let body = operands.get(0);
                if !Procedures(mc).is_procedure(body) {
                    return Err(Fault::WrongType);
                }
                fuel.made(mc, Value::object(mc, Coroutine::pending(mc, body)?))
            }
            ControlGroup::CoroutineState => {
                let co = Coroutine::task_of(mc, operands.get(0)).ok_or(Fault::WrongType)?;
                Value::fixnum(i64::from(Coroutine(co).status(mc))).expect("states are fixnums")
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Evaluates an error-object intrinsic on `operands`.
    #[inline(always)]
    fn run_condition<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            ControlGroup::MakeError if operands.count() == 0 => return Err(Fault::Arity),
            ControlGroup::MakeError => {
                let pairs = Pairs::new(mc);
                let mut irritants = Value::NULL;
                for i in (1..operands.count()).rev() {
                    irritants = pairs.cons(operands.get(i), irritants)?.value(mc);
                }
                fuel.made(mc, Value::object(mc, Condition::new(mc, mc.frozen(Failure { fault: Fault::Error, operation: None })?, operands.get(0), irritants, Value::FALSE)?))
            }
            ControlGroup::ErrorObjectMessage => {
                let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
                match condition.message(mc) {
                    Value::VOID => {
                        let words = condition.failure(mc).ok_or(Fault::Malformed)?.fault.describe().to_string();
                        fuel.made(mc, string::from_str(&Strings::new(mc), &words)?.value())
                    }
                    message => message,
                }
            }
            ControlGroup::ErrorObjectIrritants => Reports(mc).irritants(operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?),
            ControlGroup::ErrorObjectWho => {
                let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
                fuel.made(mc, Reports(mc).who(condition)?)
            }
            ControlGroup::ErrorObjectTraceback => {
                let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
                fuel.made(mc, Reports(mc).traceback(condition)?)
            }
            ControlGroup::ErrorObjectKind => {
                let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
                let name = Fault::KINDS[condition.failure(mc).ok_or(Fault::Malformed)?.fault.kind()];
                fuel.made(mc, Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), name)?.value(mc))
            }
            _ => return Err(Fault::Malformed),
        })
    }

    /// Runs the operations of the group that have no function of their own.
    #[inline(always)]
    fn run_root<'gc>(self, mc: &Mutation<'gc>, task: Option<Gc<'gc, Task>>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            ControlGroup::MarkValue => Delimited(mc).mark(task.ok_or(Fault::Malformed)?, operands.get(0), operands.get(1))?,
            ControlGroup::FrameMark => Delimited(mc).frame_mark(task.ok_or(Fault::Malformed)?, operands.get(0), operands.get(1))?,
            ControlGroup::Running => Value::object(mc, task.ok_or(Fault::Malformed)?),
            ControlGroup::MakeWinder => fuel.made(mc, Value::object(mc, objects::Winder::new(mc, operands.get(0), operands.get(1))?)),
            ControlGroup::DefaultPromptTag => Delimited::default_tag(),
            _ => return Err(Fault::Malformed),
        })
    }
}
