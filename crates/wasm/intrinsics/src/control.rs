//! Intrinsics for the running task's dynamic state, prompt tags, multiple values, procedures,
//! coroutines and error objects.

use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbols;
use ragwort_vm_core::HostContext;

use crate::op::Fuel;
use crate::report::{Failure, Reports, VmCode};
use crate::Fault;
use crate::prompts::Delimited;
use crate::objects::{self, Condition, ConditionFields, KeywordProcedureFields, Tag, Task, TaskFields};
use crate::coroutine::Coroutine;

use ragwort_vm_core::CoreIntrinsic;
use ragwort_vm_core::kind::Kind;

use super::{Operands, Procedures, facts};

impl ControlGroup {
    /// Evaluates a prompt tag, multiple-value, keyword procedure, continuation or coroutine intrinsic on
    /// `operands`.
    #[inline(never)]
    pub(super) fn control<'gc>(self, mc: &Mutation<'gc>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            ControlGroup::Values if operands.count() == 1 => operands.get(0),
            ControlGroup::Values => return Err(Fault::ValueCount),
            // The compiler never emits a call of it.
            ControlGroup::Taken => return Err(Fault::Malformed),
            ControlGroup::MakeKeywordProcedure => {
                let (plain, core) = (operands.get(0), operands.get(1));
                if plain != Value::FALSE && !Procedures(mc).is_procedure(plain) || !Procedures(mc).is_procedure(core) {
                    return Err(Fault::WrongType);
                }
                fuel.made(mc, Value::object(mc, objects::KeywordProcedure::new(mc, plain, core, operands.get(2), operands.get(3))?))
            }
            ControlGroup::IsContinuation => Value::boolean(operands.get(0).downcast::<objects::Continuation>(mc).is_some()),
            ControlGroup::IsCoroutine => Value::boolean(Coroutine::task_of(mc, operands.get(0)).is_some()),
            ControlGroup::IsProcedure => Value::boolean(Procedures(mc).is_procedure(operands.get(0))),
            ControlGroup::IsErrorObject => Value::boolean(operands.get(0).downcast::<Condition>(mc).is_some()),
            _ => return Err(Fault::Malformed),
        })
    }
}

/// The operations of the group `control`.
#[derive(ragwort_vm_core::Group)]
#[group(name = "control", number = 8, calls = ControlGroup::dispatch)]
pub enum ControlGroup {
    /// `(procedure-keywords f)`: returns a pair of two sorted lists. Its head lists the keywords
    /// procedure `f` requires and its tail the keywords `f` accepts. Both are empty if `f` accepts
    /// no keywords.
    #[op("procedure-keywords", 1)] ProcedureKeywords,
    /// `(make-winder before after)`: constructs a dynamic winder object with `before` and `after`
    /// thunks for stack unwinding and rewinding in `dynamic-wind`.
    #[op("make-winder", 2, DISCARD | TRUTHY)] MakeWinder,
    /// `(default-continuation-prompt-tag)`: returns the default continuation prompt tag for
    /// delimited continuations.
    #[op("default-continuation-prompt-tag", 0, FOLD | DISCARD | TRUTHY)] DefaultPromptTag,
    /// `(make-continuation-prompt-tag [name])`: allocates a fresh unique continuation prompt tag,
    /// optionally annotated with symbol `name`.
    #[op("make-continuation-prompt-tag", ragwort_vm_core::frame::Shape::between(0, 1), TRUTHY)] MakePromptTag,
    /// `(make-error message irritant ...)`: constructs a [`Condition`](crate::objects::Condition) of kind [`Fault::Error`](crate::Fault::Error)
    /// containing `message` and optional `irritants`, raised by standard `error`.
    #[op("make-error", ragwort_vm_core::frame::Shape::at_least(1), TRUTHY)] MakeError,
    /// `(make-coroutine f)`: constructs a new suspended coroutine initialized to invoke procedure
    /// `f` upon its first resumption via `co/resume`.
    #[op("make-coroutine", 1, TRUTHY)] MakeCoroutine,
    /// `(coroutine-state co)`: returns an integer encoding the execution state of coroutine `co`
    /// (0: pending, 1: running, 2: dead, 3: failed, 4: closing).
    #[op("coroutine-state", 1, TRUTHY)] CoroutineState,
    /// `(error-object-message c)`: returns the error message string from condition `c`, or a
    /// descriptive textual representation of the fault kind for VM-generated faults.
    #[op("error-object-message", 1, TRUTHY)] ErrorObjectMessage,
    /// `(error-object-irritants c)`: returns the list of irritant objects associated with condition `c`.
    #[op("error-object-irritants", 1, TRUTHY)] ErrorObjectIrritants,
    /// `(error-object-kind c)`: returns the fault kind symbol corresponding to condition `c` from
    /// [`Fault::KINDS`](crate::Fault::KINDS).
    #[op("error-object-kind", 1, TRUTHY)] ErrorObjectKind,
    /// `(error-object-traceback c)`: returns the calls in progress when condition `c` was first raised, innermost first, as a list of `(name file line)` entries. `name` is the procedure's symbol or `#f`. `file` and `line` give the position of the call or operation that was in progress in the procedure, or of the procedure's definition if its code records no positions. They are `#f` when unknown.
    #[op("error-object-traceback", 1)] ErrorObjectTraceback,
    /// `(error-object-who c)`: returns the name of the built-in operation or host function that raised condition `c` as a symbol, or `#f` if no such operation raised `c`.
    #[op("error-object-who", 1)] ErrorObjectWho,
    /// `(mark-value key default)`: retrieves the value of the closest continuation mark associated
    /// with `key` in the running task's continuation, or returns `default` if no such mark exists.
    #[op("mark-value", 2, DISCARD | DYNAMIC)] MarkValue,
    /// `(frame-mark key default)`: retrieves the value of the closest continuation mark for `key`
    /// within the current delimited prompt frame, or returns `default` if none is found prior to the
    /// prompt.
    #[op("frame-mark", 2, DISCARD | DYNAMIC)] FrameMark,
    /// `(frame-marks key default tag)`: returns a list containing the nearest continuation mark for
    /// `key` in each delimited prompt segment (innermost segment first), substituting `default` for
    /// segments lacking a mark, delimited by prompt `tag` (or traversing the entire continuation if
    /// `tag` is `#f`).
    #[op("frame-marks", 3, DYNAMIC)] FrameMarks,
    /// `(co/running)`: returns the currently executing coroutine object, or in a standalone task,
    /// returns the task itself.
    #[op("co/running", 0, DISCARD | TRUTHY | DYNAMIC)] Running,
    /// `(set-winders! winders)`: replaces the active dynamic winders of the current task with
    /// `winders` (which must be `'()` or a list of winder objects).
    #[op("set-winders!", 1, DYNAMIC)] SetWinders,
    /// `(keyword-procedure plain core keywords required)`: constructs a keyword-accepting procedure
    /// wrapper from a plain procedure, core implementation, list of accepted keywords, and list of
    /// required keywords; see `ragwort_vm::keyword`. Flagged as [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only):
    /// the core takes the internal "unsupplied" value for an omitted keyword, which code must not see.
    #[op("keyword-procedure", 4, COMPILER_ONLY)] MakeKeywordProcedure,
    /// `(values x)`: returns `x`; fails with [`Fault::ValueCount`](crate::Fault::ValueCount) for any other argument count because intrinsics return a single value. Tail-position `values` compiles to [`Op::ReturnValues`](ragwort_vm_core::Op::ReturnValues) instead.
    #[op("values", -1, DISCARD)] Values,
    /// `(taken take index)`: the value at `index` of the values that the request `take` took. See `Request::Take`. It is
    /// [compiler-only](ragwort_vm_core::IntrinsicOp::is_compiler_only), and it never runs: the compiler reads the value from where the
    /// call left it.
    #[op("taken", 2, DISCARD | COMPILER_ONLY)] Taken,
    /// `(procedure? x)`: returns `#t` if `x` is callable (a closure, continuation, or keyword
    /// procedure), and `#f` otherwise.
    #[op("procedure?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Procedure))] IsProcedure,
    /// `(continuation? x)`: returns `#t` if `x` is a continuation object ([`objects::Continuation`](crate::objects::Continuation)),
    /// whether delimited/composable or undelimited, and `#f` otherwise.
    #[op("continuation?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::inside(Kind::Procedure, CoreIntrinsic::IsProcedure))] IsContinuation,
    /// `(coroutine? x)`: returns `#t` if `x` is a coroutine object, and `#f` otherwise.
    #[op("coroutine?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Coroutine))] IsCoroutine,
    /// `(error-object? x)`: returns `#t` if `x` is an error condition object ([`Condition`](crate::objects::Condition)),
    /// whether created by `make-error` or VM faults, and `#f` otherwise.
    #[op("error-object?", 1, FOLD | DISCARD | PREDICATE, returns = facts::BOOLEAN, test = facts::kind(Kind::Error))] IsErrorObject,
    /// `(winders)`: returns the list of active dynamic winders for the current task delimited by
    /// the nearest continuation prompt, ordered innermost first.
    #[op("winders", 0, DISCARD | DYNAMIC)] Winders,
}

impl ControlGroup {
    /// Runs this operation.
    #[inline(always)]
    fn dispatch<'gc>(self, cx: &mut HostContext<'_, 'gc>, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        match self {
            ControlGroup::CoroutineState | ControlGroup::MakeCoroutine | ControlGroup::MakePromptTag | ControlGroup::ProcedureKeywords => self.run_control(cx.mc, operands, &mut *cx.fuel),
            ControlGroup::ErrorObjectIrritants | ControlGroup::ErrorObjectKind | ControlGroup::ErrorObjectMessage | ControlGroup::ErrorObjectTraceback | ControlGroup::ErrorObjectWho | ControlGroup::MakeError => self.run_condition(cx.mc, operands, &mut *cx.fuel),
            ControlGroup::FrameMarks | ControlGroup::SetWinders => self.run_dynamic(cx.mc, cx.task.ok_or(Fault::Malformed)?, operands, &mut *cx.fuel),
            ControlGroup::MarkValue | ControlGroup::FrameMark | ControlGroup::Running | ControlGroup::MakeWinder | ControlGroup::DefaultPromptTag | ControlGroup::Winders => self.run_root(cx.mc, cx.task, operands, &mut *cx.fuel),
            ControlGroup::Values | ControlGroup::Taken | ControlGroup::MakeKeywordProcedure | ControlGroup::IsContinuation | ControlGroup::IsCoroutine | ControlGroup::IsProcedure | ControlGroup::IsErrorObject => self.control(cx.mc, operands, &mut *cx.fuel),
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
            ControlGroup::ErrorObjectIrritants => Reports(mc, VmCode).irritants(operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?),
            ControlGroup::ErrorObjectWho => {
                let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
                fuel.made(mc, Reports(mc, VmCode).who(condition)?)
            }
            ControlGroup::ErrorObjectTraceback => {
                let condition = operands.get(0).downcast::<Condition>(mc).ok_or(Fault::WrongType)?;
                fuel.made(mc, Reports(mc, VmCode).traceback(condition)?)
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
            ControlGroup::Winders => task.ok_or(Fault::Malformed)?.winders(mc),
            ControlGroup::MakeWinder => fuel.made(mc, Value::object(mc, objects::Winder::new(mc, operands.get(0), operands.get(1))?)),
            ControlGroup::DefaultPromptTag => Delimited::default_tag(),
            _ => return Err(Fault::Malformed),
        })
    }
}
