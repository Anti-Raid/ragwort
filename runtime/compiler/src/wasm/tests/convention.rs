//! Runs hand-assembled modules that use the convention in wasmtime, against the runtime asset.

use super::*;
use ragwort_common_types::gc::Value;
use ragwort_common_types::layout::ObjectLayout;
use ragwort_wasm_layout::objects::WasmMark;
use ragwort_wasm_layout::{
    ARITY_REST, ContinuationKind, ERR_OUT_OF_WORK, INDEX_MASK, INDEX_SHIFT, ROOTS_BASE, ROOTS_LEN, STATUS_PAUSED, STATUS_RAISED, Support,
    WASM_COROUTINE, WASM_COROUTINE_STATE, WINDOW_BASE, WINDOW_COUNT, WINDOW_DELIMITER, WINDOW_FRAME, WINDOW_MARKS, WINDOW_PAUSE_AT, WINDOW_SP, WINDOW_WINDERS,
};
use wasm_encoder::{CodeSection, ExportKind, ExportSection, Function, FunctionSection, Module};
use wasmtime::{Config, Engine, Global, Instance, Linker, Memory, Mutability, Ref, Store, Table, Val};


/// The table base of the test module. The runtime's own functions sit below it.
const TESTS_BASE: u32 = 4096;

/// The key of the continuation marks that the tests set.
const KEY: i64 = 2 * 31;

fn fix(n: i64) -> i64 {
    n * 2
}

fn bits(value: Value<'_>) -> i64 {
    value.to_bits() as i64
}

/// What a function of the test module is: a procedure of some arguments after `this`, or a resume function.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Call(usize),
    Resume,
}

/// The functions of the test module, in table order from [`TESTS_BASE`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fun {
    Plain,
    Deep,
    DeepAfter,
    Hold,
    HoldAfter,
    HoldPaused,
    GenBody,
    GenAfter,
    Drive,
    DriveAfter,
    RingBody,
    RingDown,
    RingYield,
    RingDrive,
    RingDriveAfter,
    Multi,
    MultiAfter,
    Once,
    OnceAfter,
    Escape,
    EscInner,
    EscAfter,
    MarkLoop,
    MarkLoopPaused,
    MarkOuter,
    MarkOuterAfter,
    MarkCc,
    MarkCcAfter,
    MarkCoBody,
    MarkCoAfter,
    MarkCoDrive,
    MarkCoDrive1,
    MarkCoDrive2,
    Guarded,
    Middle,
    Thrower,
    OuterAfter,
    OuterHandler,
    InnerAfter,
    InnerHandler,
    GuardCo,
    RaiseBody,
    WindEsc,
    WindEscAfter,
    WindRe,
    WindReAfter,
    Before1,
    Before2,
    After2,
    After1,
    Producer,
    One,
    Receive,
    CollectOne,
    ReceiveAfter,
    ReadOne,
    ReadOneAfter,
    CrossBody,
    CrossBodyAfter,
    CrossMain,
    CrossMainAfter,
    CrossB,
    CrossDriveB,
    CrossDriveB1,
    CrossDriveB2,
    Fatal,
    CcLoopStart,
    CcLoopAfter,
    CcLoopNest,
    KCall,
    RestList,
    Rest2,
    Spill8,
    ApplyIt,
    CallSeven,
    CallThree,
    CapDeep,
    CapLeaf,
    Promote,
    PromoteInner,
    PromoteEsc,
    OnceDeep,
    ThrowK,
    ResumeIt,
}

impl Fun {
    const ALL: [Fun; 84] = [
        Fun::Plain,
        Fun::Deep,
        Fun::DeepAfter,
        Fun::Hold,
        Fun::HoldAfter,
        Fun::HoldPaused,
        Fun::GenBody,
        Fun::GenAfter,
        Fun::Drive,
        Fun::DriveAfter,
        Fun::RingBody,
        Fun::RingDown,
        Fun::RingYield,
        Fun::RingDrive,
        Fun::RingDriveAfter,
        Fun::Multi,
        Fun::MultiAfter,
        Fun::Once,
        Fun::OnceAfter,
        Fun::Escape,
        Fun::EscInner,
        Fun::EscAfter,
        Fun::MarkLoop,
        Fun::MarkLoopPaused,
        Fun::MarkOuter,
        Fun::MarkOuterAfter,
        Fun::MarkCc,
        Fun::MarkCcAfter,
        Fun::MarkCoBody,
        Fun::MarkCoAfter,
        Fun::MarkCoDrive,
        Fun::MarkCoDrive1,
        Fun::MarkCoDrive2,
        Fun::Guarded,
        Fun::Middle,
        Fun::Thrower,
        Fun::OuterAfter,
        Fun::OuterHandler,
        Fun::InnerAfter,
        Fun::InnerHandler,
        Fun::GuardCo,
        Fun::RaiseBody,
        Fun::WindEsc,
        Fun::WindEscAfter,
        Fun::WindRe,
        Fun::WindReAfter,
        Fun::Before1,
        Fun::Before2,
        Fun::After2,
        Fun::After1,
        Fun::Producer,
        Fun::One,
        Fun::Receive,
        Fun::CollectOne,
        Fun::ReceiveAfter,
        Fun::ReadOne,
        Fun::ReadOneAfter,
        Fun::CrossBody,
        Fun::CrossBodyAfter,
        Fun::CrossMain,
        Fun::CrossMainAfter,
        Fun::CrossB,
        Fun::CrossDriveB,
        Fun::CrossDriveB1,
        Fun::CrossDriveB2,
        Fun::Fatal,
        Fun::CcLoopStart,
        Fun::CcLoopAfter,
        Fun::CcLoopNest,
        Fun::KCall,
        Fun::RestList,
        Fun::Rest2,
        Fun::Spill8,
        Fun::ApplyIt,
        Fun::CallSeven,
        Fun::CallThree,
        Fun::CapDeep,
        Fun::CapLeaf,
        Fun::Promote,
        Fun::PromoteInner,
        Fun::PromoteEsc,
        Fun::OnceDeep,
        Fun::ThrowK,
        Fun::ResumeIt,
    ];

    fn shape(self) -> Shape {
        match self {
            Fun::Multi
            | Fun::Escape
            | Fun::MarkCc
            | Fun::Before1
            | Fun::Before2
            | Fun::After2
            | Fun::After1
            | Fun::Producer
            | Fun::One
            | Fun::Receive
            | Fun::CollectOne
            | Fun::ReadOne
            | Fun::Fatal
            | Fun::Promote
            | Fun::OnceDeep
            | Fun::ThrowK => Shape::Call(0),
            Fun::Deep
            | Fun::Hold
            | Fun::GenBody
            | Fun::RingBody
            | Fun::RingDown
            | Fun::Once
            | Fun::EscInner
            | Fun::MarkLoop
            | Fun::MarkOuter
            | Fun::MarkCoBody
            | Fun::MarkCoDrive
            | Fun::Guarded
            | Fun::Middle
            | Fun::Thrower
            | Fun::GuardCo
            | Fun::RaiseBody
            | Fun::WindEsc
            | Fun::WindRe
            | Fun::CrossBody
            | Fun::CrossMain
            | Fun::CcLoopStart
            | Fun::CrossB
            | Fun::KCall
            | Fun::RestList
            | Fun::CallSeven
            | Fun::CallThree
            | Fun::CapLeaf
            | Fun::PromoteInner
            | Fun::ResumeIt => Shape::Call(1),
            Fun::Drive | Fun::RingDrive | Fun::CcLoopNest | Fun::CrossDriveB | Fun::ApplyIt | Fun::CapDeep => Shape::Call(2),
            Fun::Rest2 => Shape::Call(3),
            Fun::Spill8 => Shape::Call(6),
            _ => Shape::Resume,
        }
    }

    fn position(self) -> u32 {
        Fun::ALL.iter().position(|fun| *fun == self).expect("a function of the module") as u32
    }

    /// The function's index in the funcref table.
    fn table_index(self) -> u32 {
        TESTS_BASE + self.position()
    }

    fn params(self) -> u32 {
        match self.shape() {
            Shape::Call(count) => count as u32 + 1,
            Shape::Resume => 2,
        }
    }
}

/// The module's own globals after the convention's.
#[derive(Clone, Copy)]
enum Slot {
    /// A continuation that a test keeps.
    K,
    Times,
    Sum,
    /// The digits of the thunks that ran, in order.
    Log,
    /// The depth that the ring's coroutines go down to.
    Depth,
    /// The winders that a test entered.
    Winders,
    /// The kind of continuation that the coroutine of the cross-coroutine tests captures, as a fixnum.
    Kind,
}

impl Slot {
    const COUNT: u32 = 7;

    fn global(self) -> u32 {
        Convention::DECLARED_GLOBALS + self as u32
    }
}

/// The locals of a test function.
#[derive(Clone, Copy)]
struct Locals {
    /// First parameter: `this`, or the record of a resume function.
    first: u32,
    /// Second parameter: the first argument, or the value of a resume function.
    second: u32,
    third: u32,
    x0: u32,
    x1: u32,
    x2: u32,
    /// An `i32`.
    t0: u32,
}

/// Emits the test module's functions.
struct Emitter {
    convention: Convention,
    locals: Locals,
    /// The function index of the imported `gc_cons`.
    cons: u32,
}

impl Emitter {
    fn new(base: Convention, fun: Fun) -> Emitter {
        let params = fun.params();
        let locals = Locals { first: 0, second: 1, third: 2, x0: params, x1: params + 1, x2: params + 2, t0: params + 4 };
        Emitter { convention: base.with_scratch(params + 5), locals, cons: Convention::IMPORTED_FUNCTIONS }
    }

    fn function_index(fun: Fun) -> u32 {
        Convention::IMPORTED_FUNCTIONS + 1 + fun.position()
    }

    fn push(&self, code: &mut InstructionSink<'_>, resume: Fun, values: &[u32]) {
        self.convention.push_record(code, Record::call(resume.position()), values);
    }

    fn ret(&self, code: &mut InstructionSink<'_>, value: u32) {
        self.convention.return_value(code, value);
    }

    /// Calls `callee` with `this` and `arguments` as a tail call.
    fn tail(&self, code: &mut InstructionSink<'_>, callee: Fun, arguments: &[u32]) {
        code.local_get(self.locals.first);
        for argument in arguments {
            code.local_get(*argument);
        }
        code.return_call(Emitter::function_index(callee));
    }

    /// Reads value slot `index` of the resume function's record into `into`.
    fn slot(&self, code: &mut InstructionSink<'_>, index: u32, into: u32) {
        self.convention.record_value(code, self.locals.first, RECORD_HEADER_SLOTS + index);
        code.local_set(into);
    }

    fn lower(&self, code: &mut InstructionSink<'_>) {
        self.convention.lower_sp(code, self.locals.first);
    }

    /// Sets mark [`KEY`] to `value`; a failure returns `ERROR_SENTINEL`.
    fn set_mark(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.i64_const(KEY).local_get(value);
        self.convention.call_runtime(code, Control::SetMark);
        code.i32_const(0).i32_lt_s().if_(BlockType::Empty).i64_const(SENTINEL).return_().end();
    }

    /// Pushes the value of mark [`KEY`], or `#f`.
    fn mark_value(&self, code: &mut InstructionSink<'_>) {
        code.i64_const(KEY).i64_const(bits(Value::FALSE));
        self.convention.call_runtime(code, Control::MarkValue);
    }

    fn capture(&self, code: &mut InstructionSink<'_>, kind: ContinuationKind, into: u32) {
        code.i32_const(kind as i32);
        self.convention.call_runtime(code, Control::Capture);
        code.local_set(into);
        self.convention.raise_on_error(code, into);
    }

    fn window(&self, code: &mut InstructionSink<'_>) {
        code.global_get(self.convention.paths.window);
    }

    fn memarg(&self, offset: u32) -> MemArg {
        MemArg { offset: u64::from(offset), align: 3, target: MemArgTarget::Memory(0), ordering: None }
    }

    /// Calls `gc_cons` with the two values on the stack.
    fn cons(&self, code: &mut InstructionSink<'_>) {
        code.call(self.cons);
    }

    fn emit(&self, fun: Fun, code: &mut InstructionSink<'_>) {
        let convention = &self.convention;
        let Locals { second, third, x0, x1, x2, t0, .. } = self.locals;
        let void = bits(Value::VOID);
        match fun {
            Fun::Plain | Fun::InnerAfter | Fun::OuterAfter | Fun::WindEscAfter | Fun::CrossDriveB2 => {
                self.lower(code);
                self.ret(code, second);
            }
            Fun::Deep => {
                code.local_get(second).i64_eqz().if_(BlockType::Empty);
                self.ret(code, second);
                code.end();
                self.push(code, Fun::DeepAfter, &[second]);
                code.local_get(second).i64_const(fix(1)).i64_sub().local_set(second);
                self.tail(code, Fun::Deep, &[second]);
            }
            Fun::DeepAfter => {
                self.lower(code);
                code.local_get(second).i64_const(fix(1)).i64_add().local_set(second);
                self.ret(code, second);
            }
            Fun::Hold => {
                code.local_get(second).i64_eqz().if_(BlockType::Empty);
                // Always pauses: no slice is this large.
                convention.charge(code, 1 << 62, Fun::HoldPaused.position(), &[], &[], None);
                code.end();
                code.local_get(second).local_get(second);
                self.cons(code);
                code.local_set(x0);
                // Garbage around the kept pair leaves its page sparse, so a major collection moves the pair.
                for _ in 0..30 {
                    code.local_get(second).local_get(second);
                    self.cons(code);
                    code.drop();
                }
                self.push(code, Fun::HoldAfter, &[x0, second]);
                code.local_get(second).i64_const(fix(1)).i64_sub().local_set(second);
                self.tail(code, Fun::Hold, &[second]);
            }
            Fun::HoldAfter => {
                self.slot(code, 0, x0);
                self.slot(code, 1, x1);
                self.lower(code);
                convention.paths.car(code, x0);
                code.local_get(x1).i64_eq().if_(BlockType::Empty);
                code.local_get(second).i64_const(fix(1)).i64_add().local_set(second);
                code.end();
                self.ret(code, second);
            }
            Fun::HoldPaused => {
                self.lower(code);
                code.i64_const(fix(0)).local_set(x0);
                self.ret(code, x0);
            }
            Fun::GenBody => {
                code.i64_const(fix(0)).local_set(x0);
                self.push(code, Fun::GenAfter, &[x0]);
                code.local_get(x0);
                convention.control_call(code, Control::CoroutineSuspend);
            }
            Fun::GenAfter => {
                self.slot(code, 0, x0);
                self.lower(code);
                code.local_get(x0).i64_const(fix(1)).i64_add().local_set(x0);
                self.push(code, Fun::GenAfter, &[x0]);
                code.local_get(x0);
                convention.control_call(code, Control::CoroutineSuspend);
            }
            Fun::Drive => {
                code.i64_const(fix(0)).local_set(x0);
                self.push(code, Fun::DriveAfter, &[second, third, x0]);
                code.local_get(second).i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::DriveAfter => {
                self.slot(code, 0, x0);
                self.slot(code, 1, x1);
                self.slot(code, 2, x2);
                self.lower(code);
                code.local_get(x2).local_get(second).i64_add().local_set(x2);
                code.local_get(x1).i64_const(fix(1)).i64_sub().local_tee(x1).i64_eqz().if_(BlockType::Empty);
                self.ret(code, x2);
                code.end();
                self.push(code, Fun::DriveAfter, &[x0, x1, x2]);
                code.local_get(x0).i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::RingBody => {
                code.global_get(Slot::Depth.global()).local_set(x0);
                self.tail(code, Fun::RingDown, &[x0]);
            }
            Fun::RingDown => {
                code.local_get(second).i64_eqz().if_(BlockType::Empty);
                self.push(code, Fun::RingYield, &[]);
                code.i64_const(void);
                convention.control_call(code, Control::CoroutineSuspend);
                code.end();
                self.push(code, Fun::Plain, &[]);
                code.local_get(second).i64_const(fix(1)).i64_sub().local_set(second);
                self.tail(code, Fun::RingDown, &[second]);
            }
            Fun::RingYield => {
                self.lower(code);
                self.push(code, Fun::RingYield, &[]);
                code.i64_const(void);
                convention.control_call(code, Control::CoroutineSuspend);
            }
            Fun::RingDrive => {
                code.i64_const(fix(0)).local_set(x0);
                self.push(code, Fun::RingDriveAfter, &[second, third, x0]);
                code.i32_const(0).local_set(t0);
                convention.paths.vector_item(code, second, t0);
                code.i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::RingDriveAfter => {
                self.slot(code, 0, x0);
                self.slot(code, 1, x1);
                self.slot(code, 2, x2);
                self.lower(code);
                code.local_get(x2).i64_const(fix(1)).i64_add().local_tee(x2).i64_const(fix(64)).i64_eq().if_(BlockType::Empty);
                code.i64_const(fix(0)).local_set(x2);
                code.local_get(x1).i64_const(fix(1)).i64_sub().local_tee(x1).i64_eqz().if_(BlockType::Empty);
                self.ret(code, second);
                code.end();
                code.end();
                self.push(code, Fun::RingDriveAfter, &[x0, x1, x2]);
                code.local_get(x2).i64_const(1).i64_shr_u().i32_wrap_i64().local_set(t0);
                convention.paths.vector_item(code, x0, t0);
                code.i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::Multi => {
                code.i64_const(fix(100)).local_set(x1);
                self.push(code, Fun::MultiAfter, &[x1]);
                self.capture(code, ContinuationKind::Full, x0);
                code.local_get(x0).global_set(Slot::K.global());
                code.i64_const(0).global_set(Slot::Times.global());
                code.i64_const(0).global_set(Slot::Sum.global());
                self.ret(code, x0);
            }
            Fun::MultiAfter => {
                self.slot(code, 0, x0);
                self.lower(code);
                code.local_get(second).global_get(Slot::K.global()).i64_ne().if_(BlockType::Empty);
                code.global_get(Slot::Sum.global()).local_get(second).i64_add().global_set(Slot::Sum.global());
                code.local_get(x0).i64_const(fix(100)).i64_ne().if_(BlockType::Empty);
                code.global_get(Slot::Sum.global()).i64_const(fix(1000)).i64_add().global_set(Slot::Sum.global());
                code.end();
                code.end();
                code.global_get(Slot::Times.global()).i64_const(1).i64_add().global_set(Slot::Times.global());
                code.global_get(Slot::Times.global()).i64_const(3).i64_le_s().if_(BlockType::Empty);
                code.global_get(Slot::K.global()).global_get(Slot::Times.global()).i64_const(1).i64_shl();
                convention.control_call(code, Control::Throw);
                code.end();
                code.global_get(Slot::Sum.global()).local_set(x1);
                self.ret(code, x1);
            }
            Fun::Once => {
                self.push(code, Fun::OnceAfter, &[]);
                code.local_get(second).i64_const(1).i64_shr_u().i32_wrap_i64();
                convention.call_runtime(code, Control::Capture);
                code.local_set(x0);
                convention.raise_on_error(code, x0);
                code.local_get(x0).global_set(Slot::K.global());
                // The procedure returns the continuation: into the escape record, which uses it up.
                self.ret(code, x0);
            }
            Fun::OnceAfter => {
                self.lower(code);
                code.global_get(Slot::K.global()).i64_const(fix(5));
                convention.control_call(code, Control::Throw);
            }
            Fun::Escape => {
                code.i64_const(fix(7)).local_set(x1);
                self.push(code, Fun::EscAfter, &[x1]);
                self.capture(code, ContinuationKind::Escape, x0);
                self.push(code, Fun::Plain, &[]);
                self.tail(code, Fun::EscInner, &[x0]);
            }
            Fun::EscInner => {
                self.push(code, Fun::Plain, &[]);
                code.local_get(second).i64_const(fix(42));
                convention.control_call(code, Control::Throw);
            }
            Fun::EscAfter | Fun::InnerHandler | Fun::OuterHandler => {
                self.slot(code, 0, x0);
                self.lower(code);
                code.local_get(x0).local_get(second);
                self.cons(code);
                code.local_set(x1);
                self.ret(code, x1);
            }
            Fun::MarkLoop => {
                convention.charge(code, 16, Fun::MarkLoopPaused.position(), &[second], &[], None);
                self.set_mark(code, second);
                code.local_get(second).i64_eqz().if_(BlockType::Empty);
                self.window(code);
                code.i64_load(self.memarg(WINDOW_MARKS)).local_set(x0);
                self.ret(code, x0);
                code.end();
                code.local_get(second).i64_const(fix(1)).i64_sub().local_set(second);
                self.tail(code, Fun::MarkLoop, &[second]);
            }
            Fun::MarkLoopPaused => {
                self.slot(code, 0, x0);
                self.lower(code);
                code.i64_const(bits(Value::FALSE)).local_get(x0).return_call(Emitter::function_index(Fun::MarkLoop));
            }
            Fun::MarkOuter => {
                code.i64_const(fix(99)).local_set(x0);
                self.set_mark(code, x0);
                self.push(code, Fun::MarkOuterAfter, &[]);
                self.tail(code, Fun::MarkLoop, &[second]);
            }
            Fun::MarkOuterAfter | Fun::MarkCoDrive2 => {
                if fun == Fun::MarkCoDrive2 {
                    self.slot(code, 0, x0);
                    self.lower(code);
                    code.local_get(x0).local_get(second);
                } else {
                    self.lower(code);
                    code.local_get(second);
                    self.mark_value(code);
                }
                self.cons(code);
                code.local_set(x1);
                self.ret(code, x1);
            }
            Fun::MarkCc => {
                code.i64_const(fix(1)).local_set(x1);
                self.set_mark(code, x1);
                self.push(code, Fun::MarkCcAfter, &[]);
                self.capture(code, ContinuationKind::Full, x0);
                code.local_get(x0).global_set(Slot::K.global());
                self.ret(code, x0);
            }
            Fun::MarkCcAfter => {
                self.lower(code);
                code.local_get(second).global_get(Slot::K.global()).i64_eq().if_(BlockType::Empty);
                code.i64_const(fix(2)).local_set(x1);
                self.set_mark(code, x1);
                code.global_get(Slot::K.global()).i64_const(fix(0));
                convention.control_call(code, Control::Throw);
                code.end();
                self.mark_value(code);
                code.local_set(x0);
                self.ret(code, x0);
            }
            Fun::MarkCoBody => {
                code.i64_const(fix(5)).local_set(x1);
                self.set_mark(code, x1);
                self.push(code, Fun::MarkCoAfter, &[]);
                code.i64_const(void);
                convention.control_call(code, Control::CoroutineSuspend);
            }
            Fun::MarkCoAfter => {
                self.lower(code);
                self.mark_value(code);
                code.local_set(x0);
                self.ret(code, x0);
            }
            Fun::MarkCoDrive => {
                code.i64_const(fix(7)).local_set(x1);
                self.set_mark(code, x1);
                self.push(code, Fun::MarkCoDrive1, &[second]);
                code.local_get(second).i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::MarkCoDrive1 => {
                self.slot(code, 0, x0);
                self.lower(code);
                self.mark_value(code);
                code.local_set(x1);
                self.push(code, Fun::MarkCoDrive2, &[x1]);
                code.local_get(x0).i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::Guarded => {
                code.i64_const(fix(1)).local_set(x0);
                self.push(code, Fun::OuterAfter, &[x0]);
                self.tail(code, Fun::Middle, &[second]);
            }
            Fun::Middle => {
                code.i64_const(fix(2)).local_set(x0);
                self.push(code, Fun::InnerAfter, &[x0]);
                self.push(code, Fun::Plain, &[]);
                self.tail(code, Fun::Thrower, &[second]);
            }
            Fun::Thrower => {
                code.local_get(second).i64_eqz().if_(BlockType::Empty);
                code.i64_const(fix(77));
                convention.control_call(code, Control::Raise);
                code.end();
                code.local_get(second).i64_const(fix(1)).i64_eq().if_(BlockType::Empty);
                // A fast path that finds no pair fails as its export does, and the failure is raised.
                convention.paths.car(code, second);
                code.local_set(x0);
                convention.raise_on_error(code, x0);
                self.ret(code, x0);
                code.end();
                code.i64_const(bits(Value::VALUES)).local_set(x0);
                convention.one_value(code, x0);
                self.ret(code, x0);
            }
            Fun::GuardCo => {
                code.i64_const(fix(3)).local_set(x0);
                self.push(code, Fun::InnerAfter, &[x0]);
                code.local_get(second).i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::RaiseBody => {
                code.i64_const(fix(5));
                convention.control_call(code, Control::Raise);
            }
            Fun::WindEsc => {
                self.push(code, Fun::WindEscAfter, &[]);
                self.capture(code, ContinuationKind::Escape, x0);
                // As if inside two `dynamic-wind`s.
                self.window(code);
                code.local_get(second).i64_store(self.memarg(WINDOW_WINDERS));
                self.push(code, Fun::Plain, &[]);
                code.local_get(x0).i64_const(fix(9));
                convention.control_call(code, Control::Throw);
            }
            Fun::WindRe => {
                code.local_get(second).global_set(Slot::Winders.global());
                self.window(code);
                code.local_get(second).i64_store(self.memarg(WINDOW_WINDERS));
                self.push(code, Fun::WindReAfter, &[]);
                self.capture(code, ContinuationKind::Full, x0);
                code.local_get(x0).global_set(Slot::K.global());
                code.i64_const(0).global_set(Slot::Times.global());
                code.i64_const(0).global_set(Slot::Sum.global());
                self.ret(code, x0);
            }
            Fun::WindReAfter => {
                self.lower(code);
                code.local_get(second).global_get(Slot::K.global()).i64_ne().if_(BlockType::Empty);
                // A throw into the continuation ran the `before`s back in.
                self.window(code);
                code.i64_load(self.memarg(WINDOW_WINDERS)).global_get(Slot::Winders.global()).i64_eq().if_(BlockType::Empty);
                code.global_get(Slot::Sum.global()).i64_const(1).i64_add().global_set(Slot::Sum.global());
                code.end();
                code.end();
                // Leaves the `dynamic-wind`s as if their `after`s ran.
                self.window(code);
                code.i64_const(bits(Value::NULL)).i64_store(self.memarg(WINDOW_WINDERS));
                code.global_get(Slot::Times.global()).i64_const(1).i64_add().global_set(Slot::Times.global());
                code.global_get(Slot::Times.global()).i64_const(2).i64_le_s().if_(BlockType::Empty);
                code.global_get(Slot::K.global()).global_get(Slot::Times.global()).i64_const(1).i64_shl();
                convention.control_call(code, Control::Throw);
                code.end();
                code.global_get(Slot::Sum.global()).i64_const(1).i64_shl().local_set(x0);
                self.ret(code, x0);
            }
            Fun::Before1 | Fun::Before2 | Fun::After2 | Fun::After1 => {
                let digit = match fun {
                    Fun::Before1 => 1,
                    Fun::Before2 => 2,
                    Fun::After2 => 3,
                    _ => 4,
                };
                code.global_get(Slot::Log.global()).i64_const(10).i64_mul().i64_const(digit).i64_add().global_set(Slot::Log.global());
                code.i64_const(void).local_set(x0);
                self.ret(code, x0);
            }
            Fun::Producer => {
                code.i64_const(fix(1)).local_set(x0).i64_const(fix(2)).local_set(x1).i64_const(fix(3)).local_set(x2);
                convention.push_values(code, &[x0, x1, x2], x0);
                convention.raise_on_error(code, x0);
                self.ret(code, x0);
            }
            Fun::One => {
                code.i64_const(fix(4)).local_set(x0);
                self.ret(code, x0);
            }
            Fun::Receive | Fun::CollectOne => {
                self.push(code, Fun::ReceiveAfter, &[]);
                let callee = if fun == Fun::Receive {
                    Fun::Producer
                } else {
                    Fun::One
                };
                self.tail(code, callee, &[]);
            }
            Fun::ReceiveAfter => {
                code.local_get(second);
                convention.call_runtime(code, Control::ValuesList);
                code.local_set(x0);
                convention.raise_on_error(code, x0);
                self.lower(code);
                self.ret(code, x0);
            }
            Fun::ReadOne => {
                self.push(code, Fun::ReadOneAfter, &[]);
                self.tail(code, Fun::Producer, &[]);
            }
            Fun::ReadOneAfter => {
                self.lower(code);
                convention.one_value(code, second);
                self.ret(code, second);
            }
            Fun::CrossBody => {
                self.push(code, Fun::CrossBodyAfter, &[]);
                code.global_get(Slot::Kind.global()).i64_const(1).i64_shr_u().i32_wrap_i64();
                convention.call_runtime(code, Control::Capture);
                code.local_set(x0);
                convention.raise_on_error(code, x0);
                // `(call/cc (lambda (k) (co/yield k)))`
                code.local_get(x0);
                convention.control_call(code, Control::CoroutineSuspend);
            }
            Fun::CrossBodyAfter => {
                self.lower(code);
                code.i64_const(fix(100)).local_get(second);
                self.cons(code);
                code.local_set(x0);
                self.ret(code, x0);
            }
            Fun::CrossMain => {
                self.push(code, Fun::CrossMainAfter, &[]);
                code.local_get(second).i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::CrossMainAfter => {
                self.lower(code);
                code.local_get(second).i64_const(fix(8));
                convention.control_call(code, Control::Throw);
            }
            Fun::CrossB => {
                code.global_get(Slot::K.global()).i64_const(fix(9));
                convention.control_call(code, Control::Throw);
            }
            Fun::CrossDriveB => {
                self.push(code, Fun::CrossDriveB1, &[third]);
                code.local_get(second).i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::CrossDriveB1 => {
                self.slot(code, 0, x0);
                self.lower(code);
                code.local_get(second).global_set(Slot::K.global());
                self.push(code, Fun::CrossDriveB2, &[]);
                code.local_get(x0).i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
            Fun::CcLoopStart => {
                self.push(code, Fun::CcLoopAfter, &[]);
                self.capture(code, ContinuationKind::Full, x0);
                code.local_get(x0).local_get(second);
                convention.control_call(code, Control::Throw);
            }
            Fun::CcLoopAfter => {
                // `(let loop ([n n]) (unless (zero? n) (loop (call/cc (lambda (k) (k (- n 1)))))))`
                self.lower(code);
                code.local_get(second).i64_eqz().if_(BlockType::Empty);
                self.ret(code, second);
                code.end();
                code.local_get(second).i64_const(fix(1)).i64_sub().local_set(second);
                self.push(code, Fun::CcLoopAfter, &[]);
                self.capture(code, ContinuationKind::Full, x0);
                code.local_get(x0).local_get(second);
                convention.control_call(code, Control::Throw);
            }
            Fun::CcLoopNest => {
                code.local_get(third).i64_eqz().if_(BlockType::Empty);
                self.tail(code, Fun::CcLoopStart, &[second]);
                code.end();
                self.push(code, Fun::Plain, &[]);
                code.local_get(third).i64_const(fix(1)).i64_sub().local_set(third);
                self.tail(code, Fun::CcLoopNest, &[second, third]);
            }
            Fun::Fatal => {
                self.push(code, Fun::Plain, &[]);
                convention.raise_fault(code, ragwort_common_core::Fault::OutOfFuel);
            }
            Fun::KCall => {
                // `(receive all (call/cc (lambda (k) (k ...))) all)` with `n` arguments.
                self.push(code, Fun::ReceiveAfter, &[]);
                self.capture(code, ContinuationKind::Full, x0);
                code.local_get(second).i64_eqz().if_(BlockType::Empty);
                convention.call_procedure(code, x0, &[], None);
                code.end();
                code.local_get(second).i64_const(fix(1)).i64_eq().if_(BlockType::Empty);
                code.i64_const(fix(5)).local_set(x1);
                convention.call_procedure(code, x0, &[x1], None);
                code.end();
                code.i64_const(fix(1)).local_set(x1);
                code.i64_const(fix(2)).local_set(x2);
                convention.call_procedure(code, x0, &[x1, x2], None);
            }
            Fun::RestList => self.ret(code, second),
            Fun::Rest2 => {
                code.local_get(third).local_get(3);
                self.cons(code);
                code.local_set(x0).local_get(second).local_get(x0);
                self.cons(code);
                code.local_set(x0);
                self.ret(code, x0);
            }
            Fun::Spill8 => {
                // The first five arguments, then the list of the other three.
                code.local_get(6).local_set(x0);
                for parameter in (1..=5).rev() {
                    code.local_get(parameter).local_get(x0);
                    self.cons(code);
                    code.local_set(x0);
                }
                self.ret(code, x0);
            }
            Fun::ApplyIt => {
                code.local_get(second).local_get(third);
                convention.control_call(code, Control::Apply);
            }
            Fun::CallSeven | Fun::CallThree => {
                code.i64_const(fix(1)).local_set(x0);
                code.i64_const(fix(2)).local_set(x1);
                code.i64_const(fix(3)).local_set(x2);
                if fun == Fun::CallSeven {
                    convention.call_procedure(code, second, &[x0, x1, x0, x1, x0, x1, x2], None);
                } else {
                    convention.call_procedure(code, second, &[x0, x1, x2], None);
                }
            }
            Fun::CapDeep => {
                code.local_get(second).i64_eqz().if_(BlockType::Empty);
                self.tail(code, Fun::CapLeaf, &[third]);
                code.end();
                self.push(code, Fun::DeepAfter, &[]);
                code.local_get(second).i64_const(fix(1)).i64_sub().local_set(second);
                self.tail(code, Fun::CapDeep, &[second, third]);
            }
            Fun::CapLeaf => {
                self.push(code, Fun::Plain, &[]);
                code.local_get(second).i64_const(1).i64_shr_u().i32_wrap_i64();
                convention.call_runtime(code, Control::Capture);
                code.local_set(x0);
                convention.raise_on_error(code, x0);
                code.i64_const(fix(0)).local_set(x1);
                self.ret(code, x1);
            }
            Fun::Promote => {
                // `(call/ec (lambda (e) (cons 7 (call/cc (lambda (k) (e 1))))))`, after which the caller throws 5 to `k`.
                self.push(code, Fun::PromoteEsc, &[]);
                self.capture(code, ContinuationKind::Escape, x0);
                self.tail(code, Fun::PromoteInner, &[x0]);
            }
            Fun::PromoteInner => {
                code.i64_const(fix(7)).local_set(x1);
                self.push(code, Fun::EscAfter, &[x1]);
                self.capture(code, ContinuationKind::Full, x0);
                code.local_get(x0).global_set(Slot::K.global());
                code.local_get(second).i64_const(fix(1));
                convention.control_call(code, Control::Throw);
            }
            Fun::PromoteEsc => {
                self.lower(code);
                code.local_get(second).i64_const(fix(1)).i64_eq().if_(BlockType::Empty);
                code.global_get(Slot::K.global()).i64_const(fix(5));
                convention.control_call(code, Control::Throw);
                code.end();
                self.ret(code, second);
            }
            Fun::OnceDeep => {
                // `(cons 7 (call/cc (lambda (k) (+ 0 (+ 0 (k 5))))))`
                code.i64_const(fix(7)).local_set(x1);
                self.push(code, Fun::EscAfter, &[x1]);
                self.capture(code, ContinuationKind::Full, x0);
                code.local_get(x0).global_set(Slot::K.global());
                self.push(code, Fun::Plain, &[]);
                self.push(code, Fun::Plain, &[]);
                code.local_get(x0).i64_const(fix(5));
                convention.control_call(code, Control::Throw);
            }
            Fun::ThrowK => {
                code.global_get(Slot::K.global()).i64_const(fix(9));
                convention.control_call(code, Control::Throw);
            }
            Fun::ResumeIt => {
                self.push(code, Fun::Plain, &[]);
                code.local_get(second).i64_const(void);
                convention.control_call(code, Control::CoroutineResume);
            }
        }
    }
}

/// Builds the test module: it imports what [`Convention::declare`] declares and `gc_cons`, and exports `init`, which
/// loads the runtime's addresses, registers the guards, and returns whether the stamps match.
fn test_module() -> Vec<u8> {
    let mut types = TypeSection::new();
    let mut imports = ImportSection::new();
    let mut globals = GlobalSection::new();
    let base = Convention::declare(&mut types, &mut imports, &mut globals);
    types.ty().function([ValType::I64, ValType::I64], [ValType::I64]);
    imports.import(RUNTIME_MODULE, "gc_cons", EntityType::Function(Convention::DECLARED_TYPES));
    for _ in 0..Slot::COUNT {
        globals.global(GlobalType { val_type: ValType::I64, mutable: true, shared: false }, &ConstExpr::i64_const(0));
    }
    let init_type = Convention::DECLARED_TYPES + 1;
    types.ty().function([], [ValType::I32]);

    let mut declared = FunctionSection::new();
    let mut code = CodeSection::new();
    let mut table = Vec::new();
    for fun in Fun::ALL {
        let ty = match fun.shape() {
            Shape::Call(count) => base.types.calls[count],
            Shape::Resume => base.types.resume,
        };
        declared.function(ty);
        let mut locals = vec![(4, ValType::I64), (1, ValType::I32)];
        locals.extend(Scratch::LOCALS);
        let mut function = Function::new(locals);
        Emitter::new(base, fun).emit(fun, &mut function.instructions());
        function.instructions().end();
        code.function(&function);
        table.push(Emitter::function_index(fun));
    }
    let init_index = Emitter::function_index(Fun::Plain) + Fun::ALL.len() as u32;
    declared.function(init_type);
    let convention = base.with_scratch(0);
    let mut init = Function::new(Scratch::LOCALS);
    {
        let mut sink = init.instructions();
        convention.load(&mut sink);
        for (after, handler) in [(Fun::OuterAfter, Fun::OuterHandler), (Fun::InnerAfter, Fun::InnerHandler)] {
            convention.table_index(&mut sink, after.position());
            convention.table_index(&mut sink, handler.position());
            sink.i32_const(0);
            convention.call_runtime(&mut sink, Control::AddGuard);
            sink.drop();
        }
        convention.paths.stamp_matches(&mut sink);
        sink.end();
    }
    code.function(&init);

    let mut exports = ExportSection::new();
    exports.export("init", ExportKind::Func, init_index);
    exports.export("log", ExportKind::Global, Slot::Log.global());
    exports.export("depth", ExportKind::Global, Slot::Depth.global());
    exports.export("kind", ExportKind::Global, Slot::Kind.global());
    let mut elements = wasm_encoder::ElementSection::new();
    elements.active(Some(base.table), &ConstExpr::global_get(base.table_base), wasm_encoder::Elements::Functions(table.into()));
    let mut module = Module::new();
    module.section(&types).section(&imports).section(&declared).section(&globals).section(&exports).section(&elements).section(&code);
    module.finish()
}

/// The runtime and the test module, linked in one store.
struct Linked {
    store: Store<()>,
    runtime: Instance,
    tests: Instance,
    table: Table,
    memory: Memory,
    error_word: usize,
    window: usize,
}

/// Work given to each slice.
const SLICE: u64 = 1 << 20;

/// The whole allowance of a test: about four times what the most costly one spends, so a run that loops through the
/// runtime fails soon.
const ALLOWANCE: u64 = 1 << 26;

/// The Wasm instructions that a test may run, counted as wasmtime fuel: about seven times what the most costly one runs,
/// so a test that loops forever, in compiled code or in the runtime, fails in seconds instead of hanging.
const FUEL: u64 = 1 << 33;

impl Linked {
    /// A store that counts the instructions it runs.
    fn new() -> Self {
        Linked::with_fuel(Some(FUEL))
    }

    /// A store that runs without counting, for benchmarks.
    fn unmetered() -> Self {
        Linked::with_fuel(None)
    }

    fn with_fuel(fuel: Option<u64>) -> Self {
        let mut config = Config::new();
        config.wasm_tail_call(true);
        config.consume_fuel(fuel.is_some());
        let engine = Engine::new(&config).expect("an engine");
        let runtime_module = wasmtime::Module::new(&engine, crate::wasm::runtime_asset()).expect("the runtime compiles");
        let test_module = wasmtime::Module::new(&engine, test_module()).expect("the test module is valid");
        let mut store = Store::new(&engine, ());
        if let Some(fuel) = fuel {
            store.set_fuel(fuel).expect("fuel");
        }
        let mut linker = Linker::new(&engine);
        linker.allow_shadowing(true);
        // These tests run no compiled code from inside the runtime.
        linker.func_wrap("ragwort", "host_link", |_program: i64, _module: i64| -> i32 { -1 }).expect("the import");
        linker.func_wrap("ragwort", "host_call", |_index: i32, _base: i32, _count: i32| -> i32 { -1 }).expect("the import");
        let runtime = linker.instantiate(&mut store, &runtime_module).expect("the runtime instantiates");
        linker.instance(&mut store, RUNTIME_MODULE, runtime).expect("the runtime links");
        let table = runtime.get_table(&mut store, RUNTIME_TABLE).expect("the runtime's table");
        let own = table.size(&store);
        assert!(own <= u64::from(TESTS_BASE));
        table.grow(&mut store, u64::from(TESTS_BASE) + 128 - own, Ref::Func(None)).expect("the table grows");
        linker.define(&store, TABLE_MODULE, "table", table).expect("the table");
        let base_type = wasmtime::GlobalType::new(wasmtime::ValType::I32, Mutability::Const);
        let tests_base = Global::new(&mut store, base_type, Val::I32(TESTS_BASE as i32)).expect("a global");
        linker.define(&store, TABLE_MODULE, "table_base", tests_base).expect("the base");
        let tests = linker.instantiate(&mut store, &test_module).expect("the test module links");
        let memory = runtime.get_memory(&mut store, "memory").expect("the runtime's memory");
        let mut linked = Linked { store, runtime, tests, table, memory, error_word: 0, window: 0 };
        assert_eq!(linked.runtime_call("gch_init", &[Val::I32(256 << 20), Val::I32(8), Val::I64(1)]), 0);
        linked.error_word = linked.runtime_call("gc_last_error_addr", &[]) as usize;
        assert_eq!(linked.module_call(Which::Tests, "init", &[]), 1, "the test module's stamp matches");
        linked.window = linked.runtime_call("gc_stack_window", &[]) as usize;
        assert_eq!(linked.runtime_call("gch_set_work", &[Val::I64(ALLOWANCE as i64)]), 0);
        linked.next_slice();
        linked
    }

    /// Lets compiled code run one more slice before it pauses.
    fn next_slice(&mut self) {
        let left = self.runtime_call("gch_work_left", &[]) as u64;
        self.set_pause(left.saturating_sub(SLICE));
    }

    /// Makes compiled code pause at a charge that would leave less than `at` units of work.
    fn set_pause(&mut self, at: u64) {
        self.memory.write(&mut self.store, self.window + WINDOW_PAUSE_AT as usize, &at.to_le_bytes()).expect("the window");
    }

    /// Calls the support function `which` with two values, as the runtime does.
    fn support_call(&mut self, which: Support, a: i64, b: i64) -> i64 {
        let slot = self.runtime_call("gcc_support_slot", &[Val::I32(which as i32)]) as u64;
        let slot = self.table.get(&mut self.store, slot).expect("a slot");
        let entry = slot.unwrap_func().expect("a function").typed::<(i64, i64), i64>(&self.store).expect("an entry");
        entry.call(&mut self.store, (a, b)).unwrap_or_else(|error| panic!("{which:?}: {error:?}"))
    }

    /// Enters `fun` with `arguments`, and returns how it ended or paused.
    fn enter(&mut self, fun: Fun, arguments: &[i64]) -> i64 {
        let index = Val::I32(fun.table_index() as i32);
        let procedure = self.runtime_call("gcc_make_closure", &[index, Val::I32(arguments.len() as i32), Val::I32(0)]);
        let resume = self.runtime_call("gcc_support_slot", &[Val::I32(Support::ReturnToHost as i32)]) as u32;
        let before = Entered {
            frame: self.window_u32(WINDOW_FRAME),
            marks: self.window_u64(WINDOW_MARKS) as u64,
            winders: self.window_u64(WINDOW_WINDERS) as u64,
            delimiter: self.window_u32(WINDOW_DELIMITER),
        };
        let mut top = self.window_u32(WINDOW_SP);
        let at = top - self.window_u32(WINDOW_BASE);
        let mut words = before.record(resume).to_vec();
        words.push(procedure as u64);
        for argument in arguments {
            words.push(*argument as u64);
        }
        for word in words {
            self.memory.write(&mut self.store, top as usize, &word.to_le_bytes()).expect("the segment");
            top += 8;
        }
        for (offset, value) in [(WINDOW_SP, top), (WINDOW_FRAME, at), (WINDOW_DELIMITER, at)] {
            self.memory.write(&mut self.store, self.window + offset as usize, &value.to_le_bytes()).expect("the window");
        }
        for (offset, value) in [(WINDOW_MARKS, bits(Value::NULL)), (WINDOW_WINDERS, bits(Value::NULL)), (WINDOW_COUNT, arguments.len() as i64)] {
            self.memory.write(&mut self.store, self.window + offset as usize, &value.to_le_bytes()).expect("the window");
        }
        self.support_call(Support::EnterCall, procedure, bits(Value::VALUES))
    }

    fn instance(&self, which: Which) -> Instance {
        match which {
            Which::Runtime => self.runtime,
            Which::Tests => self.tests,
        }
    }

    /// Calls export `name` of module `which`, and returns its one result as an `i64`.
    fn module_call(&mut self, which: Which, name: &str, params: &[Val]) -> i64 {
        let function = self.instance(which).get_func(&mut self.store, name).unwrap_or_else(|| panic!("export {name}"));
        let mut results = [Val::I64(0)];
        let count = function.ty(&self.store).results().len();
        function.call(&mut self.store, params, &mut results[..count]).unwrap_or_else(|error| panic!("{name}: {error:?}"));
        if count == 0 {
            return 0;
        }
        match results[0] {
            Val::I32(number) => i64::from(number),
            Val::I64(number) => number,
            _ => panic!("{name} returned no number"),
        }
    }

    /// Makes a vector of `len` times `#f`.
    fn empty_vector(&mut self, len: i64) -> i64 {
        let sp_address = self.runtime_call("gc_stack_window", &[]) as usize + WINDOW_SP as usize;
        let sp = self.read_u32(sp_address);
        for (address, word) in (sp as usize..).step_by(8).zip([fix(len), bits(Value::FALSE)]) {
            self.memory.write(&mut self.store, address, &word.to_le_bytes()).expect("the segment");
        }
        self.memory.write(&mut self.store, sp_address, &(sp + 16).to_le_bytes()).expect("the window");
        self.runtime_call("gci_make-vector", &[Val::I32(2)])
    }

    fn runtime_call(&mut self, name: &str, params: &[Val]) -> i64 {
        self.module_call(Which::Runtime, name, params)
    }

    /// Stores `value` in root slot `index`, as a host does.
    fn set_root(&mut self, index: usize, value: i64) {
        let window = self.runtime_call("gc_root_window", &[]) as usize;
        assert!(index < self.read_u32(window + ROOTS_LEN as usize) as usize, "root {index}");
        let address = self.read_u32(window + ROOTS_BASE as usize) as usize + index * 8;
        self.memory.write(&mut self.store, address, &value.to_le_bytes()).expect("the root slot");
    }

    /// Enters `fun` with `arguments`, and drives the run through its pauses. Returns the result.
    fn run(&mut self, fun: Fun, arguments: &[i64]) -> i64 {
        let result = self.enter(fun, arguments);
        self.drive(result)
    }

    /// Continues a run while it pauses: collects, and gives a new slice. Returns the result.
    fn drive(&mut self, result: i64) -> i64 {
        let mut result = result;
        while result == SENTINEL && self.status() == STATUS_PAUSED {
            self.boundary();
            result = self.support_call(Support::ContinueRun, 0, 0);
        }
        result
    }

    /// Runs a major collection that moves what it can, and starts a new slice.
    fn boundary(&mut self) {
        assert_eq!(self.runtime_call("gch_collect_evacuating", &[]), 0);
        self.next_slice();
    }

    fn status(&self) -> i32 {
        let mut word = [0; 4];
        self.memory.read(&self.store, self.error_word, &mut word).expect("the last-error word");
        i32::from_le_bytes(word)
    }

    fn read_u32(&self, address: usize) -> u32 {
        let mut word = [0; 4];
        self.memory.read(&self.store, address, &mut word).expect("a word");
        u32::from_le_bytes(word)
    }

    fn read_u64(&self, address: usize) -> u64 {
        let mut word = [0; 8];
        self.memory.read(&self.store, address, &mut word).expect("a word");
        u64::from_le_bytes(word)
    }

    /// Returns the window's `u32` field at `offset`.
    fn window_u32(&self, offset: u32) -> u32 {
        self.read_u32(self.window + offset as usize)
    }

    fn window_u64(&self, offset: u32) -> i64 {
        self.read_u64(self.window + offset as usize) as i64
    }

    /// Returns the state of a coroutine, from the word of its state field.
    fn coroutine_state(&mut self, coroutine: i64) -> i64 {
        self.field(coroutine, WASM_COROUTINE, WASM_COROUTINE_STATE)
    }

    /// Returns field `field` of `object`, which has the layout `layout`.
    fn field(&mut self, object: i64, layout: ObjectLayout, field: usize) -> i64 {
        let base = self.runtime_call("gc_heap_base", &[]) as u32 as usize;
        let header = base + ((object as u64 >> INDEX_SHIFT & INDEX_MASK) * 8) as usize;
        self.read_u64(header + layout.field_offset(field) as usize) as i64
    }

    /// Returns the keys and values of the chain `marks`, innermost first.
    fn marks(&mut self, marks: i64) -> Vec<(i64, i64)> {
        let layout = ObjectLayout::of::<WasmMark>();
        let mut found = Vec::new();
        let mut at = marks;
        while at != bits(Value::NULL) {
            found.push((self.field(at, layout, WasmMark::KEY.index()), self.field(at, layout, WasmMark::VALUE.index())));
            at = self.field(at, layout, WasmMark::NEXT.index());
        }
        found
    }

    fn car(&mut self, pair: i64) -> i64 {
        self.runtime_call("gcc_car", &[Val::I64(pair)])
    }

    fn cdr(&mut self, pair: i64) -> i64 {
        self.runtime_call("gcc_cdr", &[Val::I64(pair)])
    }

    /// Returns the items of list `list`.
    fn list(&mut self, list: i64) -> Vec<i64> {
        let mut items = Vec::new();
        let mut at = list;
        while at != bits(Value::NULL) {
            items.push(self.car(at));
            at = self.cdr(at);
        }
        items
    }

    /// Returns the kind of error object `error`, as its name in `Fault::KINDS`.
    fn error_kind(&mut self, error: i64) -> &'static str {
        let kind = self.runtime_call("gch_error_kind", &[Val::I64(error)]);
        ragwort_common_core::Fault::KINDS[kind as usize]
    }

    /// Asserts that the last run raised with no guard, and returns the kind of the error object it raised.
    fn raised_kind(&mut self, result: i64) -> &'static str {
        assert_eq!((result, self.status()), (SENTINEL, STATUS_RAISED));
        let raised = self.window_u64(WINDOW_VALUE);
        self.error_kind(raised)
    }

    /// Makes a closure of the test module's function `fun`, of `arity` arguments.
    fn closure(&mut self, fun: Fun, arity: u32) -> i64 {
        self.runtime_call("gcc_make_closure", &[Val::I32(fun.table_index() as i32), Val::I32(arity as i32), Val::I32(0)])
    }

    /// Makes a coroutine whose body is the test module's function `fun`.
    fn coroutine(&mut self, fun: Fun) -> i64 {
        let body = self.closure(fun, 1);
        self.runtime_call("gc_make_coroutine", &[Val::I64(body), Val::I32(0)])
    }

    fn global(&mut self, name: &str) -> Global {
        self.tests.get_global(&mut self.store, name).unwrap_or_else(|| panic!("global {name}"))
    }

    fn log(&mut self) -> i64 {
        let log = self.global("log");
        log.get(&mut self.store).unwrap_i64()
    }

    /// Returns the slots in use on the running segment.
    fn sp(&self) -> u32 {
        (self.window_u32(WINDOW_SP) - self.window_u32(WINDOW_BASE)) / 8
    }

    /// Makes a list of `items`.
    fn make_list(&mut self, items: &[i64]) -> i64 {
        let mut list = bits(Value::NULL);
        for item in items.iter().rev() {
            list = self.runtime_call("gc_cons", &[Val::I64(*item), Val::I64(list)]);
        }
        list
    }

    fn work_left(&mut self) -> u64 {
        self.runtime_call("gch_work_left", &[]) as u64
    }
}

/// A module of a [`Linked`] store.
#[derive(Clone, Copy)]
enum Which {
    Runtime,
    Tests,
}

#[test]
fn the_control_imports_are_runtime_exports() {
    let exports: Vec<&str> = ragwort_wasm_gc::EXPORTS.iter().flat_map(|group| group.iter().map(|signature| signature.name)).collect();
    for control in Control::ALL {
        assert!(exports.contains(&control.name()), "{} is no export of the runtime", control.name());
    }
}

#[test]
fn a_million_deep_continuation_calls_leave_the_wasm_stack_flat() {
    let mut linked = Linked::new();
    let start = linked.sp();
    let depth = 1_000_000;
    assert_eq!(linked.run(Fun::Deep, &[fix(depth)]), fix(depth));
    assert_eq!(linked.sp(), start);
}

#[test]
fn records_keep_their_values_through_a_collection_that_moves_them() {
    let mut linked = Linked::new();
    let depth = 200;
    let result = linked.enter(Fun::Hold, &[fix(depth)]);
    assert_eq!((result, linked.status()), (SENTINEL, STATUS_PAUSED));
    // The pause record is on top; below it, the deepest record holds a pair made in this step.
    let base = linked.window_u32(WINDOW_BASE) as usize;
    let paused = linked.window_u32(WINDOW_FRAME) as usize;
    let parent = (linked.read_u64(base + paused) & ragwort_wasm_layout::RECORD_PARENT_MASK) as usize;
    let before = linked.read_u64(base + parent + 8 * RECORD_HEADER_SLOTS as usize);
    linked.boundary();
    let base = linked.window_u32(WINDOW_BASE) as usize;
    let after = linked.read_u64(base + parent + 8 * RECORD_HEADER_SLOTS as usize);
    assert_ne!(before, after, "the collection moved the pair");
    let result = linked.support_call(Support::ContinueRun, 0, 0);
    assert_eq!(linked.drive(result), fix(depth));
}

#[test]
fn a_generator_yields_into_its_driver() {
    let mut linked = Linked::new();
    let co = linked.coroutine(Fun::GenBody);
    let count = 100;
    // The generator yields 0, 1, 2, ...
    assert_eq!(linked.run(Fun::Drive, &[co, fix(count)]), fix(count * (count - 1) / 2));
    assert_eq!(linked.run(Fun::Drive, &[co, fix(1)]), fix(count));
}

/// Returns the fuel that driving 64 coroutines at depth `depth` round a ring for `rounds` rounds burns, after a first
/// round that starts them.
fn ring_fuel(depth: i64, rounds: i64) -> u64 {
    let mut linked = Linked::new();
    let global = linked.global("depth");
    global.set(&mut linked.store, Val::I64(fix(depth))).expect("the depth");
    let vector = linked.empty_vector(64);
    linked.set_root(0, vector);
    for index in 0..64 {
        let co = linked.coroutine(Fun::RingBody);
        assert_eq!(linked.runtime_call("gch_vector_set", &[Val::I64(vector), Val::I32(index), Val::I64(co)]), 0);
    }
    assert_eq!(linked.run(Fun::RingDrive, &[vector, fix(1)]), bits(Value::VOID));
    let before = linked.store.get_fuel().expect("fuel");
    assert_eq!(linked.run(Fun::RingDrive, &[vector, fix(rounds)]), bits(Value::VOID));
    before - linked.store.get_fuel().expect("fuel")
}

#[test]
fn a_switch_costs_the_same_at_any_depth() {
    // The start of a run does not count, only ten more rounds.
    let shallow = ring_fuel(1, 20) - ring_fuel(1, 10);
    let deep = ring_fuel(50, 20) - ring_fuel(50, 10);
    assert_eq!(shallow, deep, "switches at depth 1 and 50 burn the same fuel");
}

#[test]
fn a_multi_shot_continuation_is_reentered_three_times() {
    let mut linked = Linked::new();
    // Each reentry adds the value it was thrown, and finds the record's value again.
    assert_eq!(linked.run(Fun::Multi, &[]), fix(1 + 2 + 3));
}

#[test]
fn escape_continuations_are_refused_after_they_return() {
    let mut linked = Linked::new();
    let result = linked.run(Fun::Once, &[fix(ContinuationKind::Escape as i64)]);
    assert_eq!(linked.raised_kind(result), "continuation-used");
    // An escape inside its extent lands in the record below `call/ec`.
    let pair = linked.run(Fun::Escape, &[]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(7), fix(42)));
}

#[test]
fn a_tail_loop_of_marks_runs_in_constant_space_and_its_marks_end_with_the_call() {
    let mut linked = Linked::new();
    let start = linked.sp();
    let count = 1_000_000;
    let pair = linked.run(Fun::MarkOuter, &[fix(count)]);
    assert_ne!(pair, SENTINEL, "status {}", linked.status());
    let inner = linked.car(pair);
    let marks = linked.marks(inner);
    // One mark of the loop's frame, one of its caller's.
    assert_eq!(marks, [(KEY, fix(0)), (KEY, fix(99))]);
    // After the call returned, its mark is gone.
    assert_eq!(linked.cdr(pair), fix(99));
    assert_eq!(linked.sp(), start);
}

#[test]
fn a_reentered_continuation_brings_back_its_marks() {
    let mut linked = Linked::new();
    assert_eq!(linked.run(Fun::MarkCc, &[]), fix(1));
}

#[test]
fn each_coroutine_keeps_its_own_marks() {
    let mut linked = Linked::new();
    let co = linked.coroutine(Fun::MarkCoBody);
    let pair = linked.run(Fun::MarkCoDrive, &[co]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(7), fix(5)));
}

#[test]
fn a_raise_lands_in_the_nearest_guard_across_continuation_calls() {
    let mut linked = Linked::new();
    let pair = linked.run(Fun::Guarded, &[fix(0)]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(2), fix(77)));
    // A fast path's failure is raised as an error object.
    let pair = linked.run(Fun::Guarded, &[fix(1)]);
    assert_eq!(linked.car(pair), fix(2));
    let error = linked.cdr(pair);
    assert_eq!(linked.error_kind(error), "wrong-type");
    // A raise with no guard in a coroutine ends it and goes on in its resumer.
    let co = linked.coroutine(Fun::RaiseBody);
    let pair = linked.run(Fun::GuardCo, &[co]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(3), fix(5)));
    assert_eq!(linked.coroutine_state(co), 4);
}

/// Makes the two winders of the tests: `outer` with thunks 1 and 4, and `inner` inside it with thunks 2 and 3.
fn winders(linked: &mut Linked) -> i64 {
    let (before1, after1) = (linked.closure(Fun::Before1, 0), linked.closure(Fun::After1, 0));
    let outer = linked.runtime_call("gcc_make_winder", &[Val::I64(before1), Val::I64(after1), Val::I64(bits(Value::NULL))]);
    let (before2, after2) = (linked.closure(Fun::Before2, 0), linked.closure(Fun::After2, 0));
    let inner = linked.runtime_call("gcc_make_winder", &[Val::I64(before2), Val::I64(after2), Val::I64(outer)]);
    linked.set_root(1, inner);
    inner
}

#[test]
fn an_escape_runs_the_afters_of_both_winders_innermost_first() {
    let mut linked = Linked::new();
    let inner = winders(&mut linked);
    assert_eq!(linked.run(Fun::WindEsc, &[inner]), fix(9));
    assert_eq!(linked.log(), 34);
    assert_eq!(linked.window_u64(WINDOW_WINDERS), bits(Value::NULL));
}

#[test]
fn reentering_a_continuation_twice_runs_the_befores_each_time() {
    let mut linked = Linked::new();
    let inner = winders(&mut linked);
    // Both reentries found the winders back in place.
    assert_eq!(linked.run(Fun::WindRe, &[inner]), fix(2));
    assert_eq!(linked.log(), 1212);
}

#[test]
fn several_values_reach_receive_and_collect_and_a_one_value_place_refuses_them() {
    let mut linked = Linked::new();
    let list = linked.run(Fun::Receive, &[]);
    assert_eq!(linked.list(list), vec![fix(1), fix(2), fix(3)]);
    let list = linked.run(Fun::CollectOne, &[]);
    assert_eq!(linked.list(list), vec![fix(4)]);
    let result = linked.run(Fun::ReadOne, &[]);
    assert_eq!(linked.raised_kind(result), "value-count");
    let result = linked.run(Fun::Guarded, &[fix(2)]);
    let error = linked.cdr(result);
    assert_eq!(linked.error_kind(error), "value-count");
}

#[test]
fn a_continuation_from_another_coroutine_replaces_the_running_stack_up_to_its_base() {
    let mut linked = Linked::new();
    // Thrown in the main program: the copied records return into the run's entry record.
    let a = linked.coroutine(Fun::CrossBody);
    let pair = linked.run(Fun::CrossMain, &[a]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(100), fix(8)));
    assert_eq!(linked.coroutine_state(a), 2, "the coroutine it came from stays suspended");
    // It goes on in its own records.
    let pair = linked.run(Fun::ResumeIt, &[a]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(100), bits(Value::VOID)));
    assert_eq!(linked.coroutine_state(a), 3);
    // Thrown in another coroutine: the copied records return into its start record, which finishes it.
    let a = linked.coroutine(Fun::CrossBody);
    let b = linked.coroutine(Fun::CrossB);
    let pair = linked.run(Fun::CrossDriveB, &[a, b]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(100), fix(9)));
    assert_eq!(linked.coroutine_state(a), 2);
    assert_eq!(linked.coroutine_state(b), 3);
}

#[test]
fn a_fatal_fault_ends_the_run() {
    let mut linked = Linked::new();
    let result = linked.run(Fun::Fatal, &[]);
    assert_eq!((result, linked.status()), (SENTINEL, ERR_OUT_OF_WORK));
}

/// Runs `CONVENTION_BENCH="<case> <rounds>"` once, for instruction counts by two-run difference. Cases: `gen` (a generator
/// round trip), `ring1` and `ring50` (64 coroutines in turn, each yielding at depth 1 or 50), `cc0` and `cc50` (a
/// `call/cc` capture and throw under 0 or 50 records).
#[test]
#[ignore = "a benchmark, run by hand"]
fn convention_bench() {
    let Ok(spec) = std::env::var("CONVENTION_BENCH") else {
        return;
    };
    let mut words = spec.split_whitespace();
    let case = words.next().expect("a case");
    let rounds: i64 = words.next().expect("a round count").parse().expect("a number");
    let mut linked = Linked::unmetered();
    // Pause only when the allowance runs out.
    linked.set_pause(0);
    let started = std::time::Instant::now();
    if case == "gen" {
        let co = linked.coroutine(Fun::GenBody);
        linked.run(Fun::Drive, &[co, fix(rounds)]);
    } else if let Some(depth) = case.strip_prefix("cc") {
        let depth: i64 = depth.parse().expect("a depth");
        assert_eq!(linked.run(Fun::CcLoopNest, &[fix(rounds), fix(depth)]), 0);
    } else {
        let depth = if case == "ring50" {
            50
        } else {
            1
        };
        let global = linked.global("depth");
        global.set(&mut linked.store, Val::I64(fix(depth))).expect("the depth");
        let vector = linked.empty_vector(64);
        linked.set_root(0, vector);
        for index in 0..64 {
            let co = linked.coroutine(Fun::RingBody);
            assert_eq!(linked.runtime_call("gch_vector_set", &[Val::I64(vector), Val::I32(index), Val::I64(co)]), 0);
        }
        linked.run(Fun::RingDrive, &[vector, fix(rounds / 64)]);
    }
    eprintln!("{case} {rounds}: {:?}", started.elapsed());
}

#[test]
fn a_continuation_called_with_several_or_no_arguments_returns_them_as_values() {
    let mut linked = Linked::new();
    let list = linked.run(Fun::KCall, &[fix(2)]);
    assert_eq!(linked.list(list), vec![fix(1), fix(2)]);
    let list = linked.run(Fun::KCall, &[fix(0)]);
    assert_eq!(linked.list(list), Vec::<i64>::new());
    let list = linked.run(Fun::KCall, &[fix(1)]);
    assert_eq!(linked.list(list), vec![fix(5)]);
}

/// Returns the fixnums from 1 to `count`.
fn counting(count: i64) -> Vec<i64> {
    let mut items = Vec::new();
    for number in 1..=count {
        items.push(fix(number));
    }
    items
}

#[test]
fn apply_passes_any_number_of_arguments() {
    let mut linked = Linked::new();
    let rest = linked.closure(Fun::RestList, ARITY_REST);
    let mut costs = Vec::new();
    for count in [0, 6, 7, 100, 10_000] {
        let items = counting(count);
        let list = linked.make_list(&items);
        let before = linked.work_left();
        let result = linked.run(Fun::ApplyIt, &[rest, list]);
        costs.push(before - linked.work_left());
        assert_eq!(linked.list(result), items, "{count} arguments");
    }
    // The list knows its length, so nothing walks the arguments, and a long list costs no more work than an empty one.
    assert_eq!(costs, vec![costs[0]; costs.len()]);
    // A closure of eight parameters takes the last three as a list.
    let spill = linked.closure(Fun::Spill8, 8);
    let items = counting(8);
    let list = linked.make_list(&items);
    let result = linked.run(Fun::ApplyIt, &[spill, list]);
    assert_eq!(linked.list(result), items);
    let rest2 = linked.closure(Fun::Rest2, 2 | ARITY_REST);
    for count in [2, 3, 9] {
        let items = counting(count);
        let list = linked.make_list(&items);
        let result = linked.run(Fun::ApplyIt, &[rest2, list]);
        assert_eq!(linked.list(result), items);
    }
    // Too few or too many arguments raise `arity`.
    let list = linked.make_list(&counting(1));
    let result = linked.run(Fun::ApplyIt, &[rest2, list]);
    assert_eq!(linked.raised_kind(result), "arity");
    let list = linked.make_list(&counting(7));
    let result = linked.run(Fun::ApplyIt, &[spill, list]);
    assert_eq!(linked.raised_kind(result), "arity");
    // An argument list that is not a proper list raises `improper-list`, as on the VM: a dotted list, and a last argument
    // that is no list at all.
    let dotted = linked.runtime_call("gc_cons", &[Val::I64(fix(1)), Val::I64(fix(2))]);
    for list in [dotted, fix(5)] {
        for procedure in [rest, rest2, spill] {
            let result = linked.run(Fun::ApplyIt, &[procedure, list]);
            assert_eq!(linked.raised_kind(result), "improper-list");
        }
    }
    // A call site with more than `PARAMS_MAX` arguments, or one whose callee has a rest list, goes through `Apply`.
    let result = linked.run(Fun::CallSeven, &[rest]);
    assert_eq!(linked.list(result), vec![fix(1), fix(2), fix(1), fix(2), fix(1), fix(2), fix(3)]);
    let result = linked.run(Fun::CallThree, &[rest2]);
    assert_eq!(linked.list(result), counting(3));
}

/// Returns the work that capturing a continuation of `kind` at depth `depth` costs, with the run around it.
fn capture_work(linked: &mut Linked, depth: i64, kind: ContinuationKind) -> u64 {
    let before = linked.work_left();
    assert_eq!(linked.run(Fun::CapDeep, &[fix(depth), fix(kind as i64)]), fix(depth));
    before - linked.work_left()
}

#[test]
fn an_escape_capture_costs_the_same_at_any_depth() {
    let mut linked = Linked::new();
    // Grows the main segment first, so the runs below never grow it.
    assert_eq!(linked.run(Fun::Deep, &[fix(5000)]), fix(5000));
    let shallow = capture_work(&mut linked, 1, ContinuationKind::Escape);
    let deep = capture_work(&mut linked, 2000, ContinuationKind::Escape);
    assert_eq!(shallow, deep);
}

#[test]
fn a_continuation_thrown_from_above_lands_any_number_of_times() {
    let mut linked = Linked::new();
    let start = linked.sp();
    let pair = linked.run(Fun::OnceDeep, &[]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(7), fix(5)));
    assert_eq!(linked.sp(), start);
    for _ in 0..2 {
        let pair = linked.run(Fun::ThrowK, &[]);
        assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(7), fix(9)));
        assert_eq!(linked.sp(), start);
    }
}

#[test]
fn a_continuation_survives_an_escape_that_cuts_its_records() {
    let mut linked = Linked::new();
    let pair = linked.run(Fun::Promote, &[]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(7), fix(5)));
    let pair = linked.run(Fun::ThrowK, &[]);
    assert_eq!((linked.car(pair), linked.cdr(pair)), (fix(7), fix(9)));
}
