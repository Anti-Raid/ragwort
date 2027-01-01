//! The calling convention of compiled code. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
//!
//! Compiled code keeps the continuation in records on the running segment, not on the Wasm stack. Every call that may
//! switch, capture or pause is a continuation call: the caller writes a record of its live values at `sp` and makes a tail
//! call, and the callee returns by a tail call into the resume function that the record names. So the Wasm stack never
//! grows with the depth of the program, and a switch, a capture or a pause is a plain return to the host or a tail call.
//!
//! [`Convention`] emits the parts of that protocol, and `support` emits the module of support functions that every
//! runtime instantiates once.

use ragwort_common_core::Fault;
use ragwort_common_types::gc::Value;
use ragwort_wasm_inline::{CaseLocals, FastPaths, Import};
use ragwort_wasm_layout::{
    ARITY_OPTIONAL_SHIFT, ARITY_REQUIRED_MASK, ARITY_REST, WASM_CASE_CLOSURE, WASM_CASE_CLOSURE_BASE, WASM_CLAUSES,
    INTERPRET_CALLS,
    ERROR_SENTINEL, PARAMS_MAX, RECORD_HEADER_SLOTS, RECORD_LINK, RECORD_MARKED, RECORD_MARKS, RECORD_PARENT_MASK,
    RECORD_RESUME_SHIFT, RECORD_SIZE, RECORD_TAIL, RecordKind, STATUS_PAUSED, WASM_CLOSURE, WASM_CLOSURE_ARITY, WASM_CLOSURE_FUNC, WINDOW_BASE,
    WINDOW_COUNT, WINDOW_END, WINDOW_FRAME, WINDOW_MARKS, WINDOW_PAUSE_AT, WINDOW_SP, WINDOW_VALUE,
};
use wasm_encoder::{
    BlockType, ConstExpr, EntityType, Function, GlobalSection, GlobalType, ImportSection, InstructionSink, MemArg, MemArgTarget, MemoryType,
    RefType, TableType, TypeSection, ValType,
};

pub(crate) mod codegen;
pub use codegen::ProgramValue;
mod support;
pub use support::SupportModule;

// The settings of the passes, for the callers of `codegen::compile_form`.
pub use crate::passes::{CompilerOptions, Cp0Passes, Passes};

/// Reads the runtime that the tests run: the shipped asset, or the one that `RAGWORT_TEST_RUNTIME` names, such as the stress
/// build that `scripts/build-wasm-gc.sh --stress` writes.
#[cfg(test)]
pub(crate) fn runtime_asset() -> Vec<u8> {
    let shipped = concat!(env!("CARGO_MANIFEST_DIR"), "/../../assets/ragwort_wasm_gc.wasm");
    let path = match std::env::var_os("RAGWORT_TEST_RUNTIME") {
        Some(path) => std::path::PathBuf::from(path),
        None => std::path::PathBuf::from(shipped),
    };
    std::fs::read(&path).unwrap_or_else(|error| panic!("the runtime asset {}: {error}", path.display()))
}

/// What the window holds before a run: the values that an entry record keeps.
#[cfg(test)]
pub(crate) struct Entered {
    pub frame: u32,
    pub marks: u64,
    pub winders: u64,
    pub delimiter: u32,
}

#[cfg(test)]
impl Entered {
    /// Returns the entry record that the runtime writes below a procedure and its arguments. A return into it calls the function in slot
    /// `resume`.
    pub(crate) fn record(&self, resume: u32) -> [u64; ragwort_wasm_layout::ENTRY_RECORD_SLOTS as usize] {
        let link = u64::from(self.frame) | RECORD_MARKED | u64::from(resume) << RECORD_RESUME_SHIFT;
        let size = RecordKind::Entry.size_word(ragwort_wasm_layout::ENTRY_RECORD_SLOTS);
        [link, size, self.marks, self.winders, u64::from(self.delimiter)]
    }
}

#[cfg(test)]
#[path = "tests/convention.rs"]
mod tests;

/// The result of a call that failed. See `docs/wasm-abi/values-and-errors.md`, section 2.
const SENTINEL: i64 = ERROR_SENTINEL as i64;

/// Bytes of one slot.
const SLOT: u32 = 8;

/// The number of call types: one for each count of arguments from `0` to `PARAMS_MAX`.
pub const CALLS: usize = PARAMS_MAX as usize + 1;

/// The last-error word of a native function that returns `ERROR_SENTINEL` to raise the value at the window's `value`. Any
/// other word is a status that its caller passes to `gcc_raise_fault`. No runtime status is `i32::MAX`.
pub const NATIVE_RAISE: i32 = i32::MAX;

/// The module that compiled code imports the runtime's exports and memory from.
pub const RUNTIME_MODULE: &str = "gc";

/// The module that compiled code imports the shared funcref table and its own table base from.
pub const TABLE_MODULE: &str = "env";

/// The runtime's export of its function table, which compiled code goes into.
pub const RUNTIME_TABLE: &str = "__indirect_function_table";

/// A runtime export that the convention calls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Control {
    AddGuard,
    Capture,
    Throw,
    Raise,
    RaiseAgain,
    RaiseFault,
    Jump,
    EscapeDone,
    Underflow,
    SetMark,
    MarkValue,
    ValuesList,
    CallTarget,
    ApplyTarget,
    Apply,
    Cons,
    CoroutineResume,
    CoroutineYieldTo,
    CoroutineResumeError,
    CoroutineClose,
    CoroutineFinally,
    CoroutineHostResume,
    CoroutineHostResumeError,
    CoroutineHostYield,
    CoroutineSuspend,
    CoroutineFinish,
    StackSpread,
    HostSpread,
    WorkAddr,
    Interpret,
    CallBytecode,
}

impl Control {
    pub const COUNT: usize = 31;

    pub const ALL: [Control; Control::COUNT] = [
        Control::AddGuard,
        Control::Capture,
        Control::Throw,
        Control::Raise,
        Control::RaiseAgain,
        Control::RaiseFault,
        Control::Jump,
        Control::EscapeDone,
        Control::Underflow,
        Control::SetMark,
        Control::MarkValue,
        Control::ValuesList,
        Control::CallTarget,
        Control::ApplyTarget,
        Control::Apply,
        Control::Cons,
        Control::CoroutineResume,
        Control::CoroutineYieldTo,
        Control::CoroutineResumeError,
        Control::CoroutineClose,
        Control::CoroutineFinally,
        Control::CoroutineHostResume,
        Control::CoroutineHostResumeError,
        Control::CoroutineHostYield,
        Control::CoroutineSuspend,
        Control::CoroutineFinish,
        Control::StackSpread,
        Control::HostSpread,
        Control::WorkAddr,
        Control::Interpret,
        Control::CallBytecode,
    ];

    /// Returns the name of the runtime export.
    pub fn name(self) -> &'static str {
        match self {
            Control::AddGuard => "gcc_add_guard",
            Control::Capture => "gcc_capture",
            Control::Throw => "gcc_throw",
            Control::Raise => "gcc_raise",
            Control::RaiseAgain => "gcc_raise_again",
            Control::RaiseFault => "gcc_raise_fault",
            Control::Jump => "gcc_jump",
            Control::EscapeDone => "gcc_escape_done",
            Control::Underflow => "gcc_underflow",
            Control::SetMark => "gcc_set_mark",
            Control::MarkValue => "gcc_mark_value",
            Control::ValuesList => "gcc_values_list",
            Control::CallTarget => "gcc_call_target",
            Control::ApplyTarget => "gcc_apply_target",
            Control::Apply => "gcc_apply",
            Control::Cons => "gc_cons",
            Control::CoroutineResume => "gcc_coroutine_resume",
            Control::CoroutineYieldTo => "gcc_coroutine_yield_to",
            Control::CoroutineResumeError => "gcc_coroutine_resume_error",
            Control::CoroutineClose => "gcc_coroutine_close",
            Control::CoroutineFinally => "gcc_coroutine_finally",
            Control::CoroutineHostResume => "gcc_coroutine_host_resume",
            Control::CoroutineHostResumeError => "gcc_coroutine_host_resume_error",
            Control::CoroutineHostYield => "gcc_coroutine_host_yield",
            Control::CoroutineSuspend => "gcc_coroutine_suspend",
            Control::CoroutineFinish => "gcc_coroutine_finish",
            Control::StackSpread => "gcc_stack_spread",
            Control::HostSpread => "gcc_host_spread",
            Control::WorkAddr => "gc_work_addr",
            Control::Interpret => "gcc_interpret",
            Control::CallBytecode => "gcc_call_bytecode",
        }
    }

    fn params(self) -> &'static [ValType] {
        match self {
            Control::Capture
            | Control::RaiseFault
            | Control::Underflow
            | Control::StackSpread
            | Control::CoroutineHostYield => &[ValType::I32],
            Control::HostSpread => &[ValType::I32, ValType::I32],
            Control::AddGuard => &[ValType::I32, ValType::I32, ValType::I32],
            Control::Throw
            | Control::RaiseAgain
            | Control::SetMark
            | Control::MarkValue
            | Control::ApplyTarget
            | Control::Apply
            | Control::Cons
            | Control::CoroutineResume
            | Control::CoroutineYieldTo
            | Control::CoroutineResumeError
            | Control::CoroutineClose
            | Control::CoroutineFinally
            | Control::CoroutineHostResume
            | Control::CoroutineHostResumeError => &[ValType::I64, ValType::I64],
            Control::Raise
            | Control::Jump
            | Control::ValuesList
            | Control::EscapeDone
            | Control::CoroutineSuspend
            | Control::CoroutineFinish => &[ValType::I64],
            Control::CallTarget => &[ValType::I64, ValType::I32],
            Control::WorkAddr => &[],
            Control::Interpret => &[ValType::I32, ValType::I64],
            // The closure, how many parameters the function has and whether the last one is a list, then the arguments.
            Control::CallBytecode => &[
                ValType::I64, ValType::I32, ValType::I32,
                ValType::I64, ValType::I64, ValType::I64, ValType::I64, ValType::I64, ValType::I64,
            ],
        }
    }

    fn results(self) -> &'static [ValType] {
        match self {
            Control::Capture | Control::MarkValue | Control::ValuesList | Control::ApplyTarget | Control::Cons => &[ValType::I64],
            _ => &[ValType::I32],
        }
    }

    /// Declares every control import as a function of `module`, each with a type of its own starting at `first_type`.
    /// Returns their function indices, in [`Control::ALL`] order, given that `first_function` is the next function index.
    pub fn declare(types: &mut TypeSection, imports: &mut ImportSection, module: &str, first_type: u32, first_function: u32) -> [u32; Control::COUNT] {
        let mut indices = [0; Control::COUNT];
        for (position, control) in (0..).zip(Control::ALL) {
            types.ty().function(control.params().iter().copied(), control.results().iter().copied());
            imports.import(module, control.name(), EntityType::Function(first_type + position));
            indices[position as usize] = first_function + position;
        }
        indices
    }
}

/// The function types of the convention.
#[derive(Clone, Copy, Debug)]
pub struct Types {
    /// A resume function: `(record: i32, value: i64) -> i64`.
    pub resume: u32,
    /// Entry `n` is the type of a procedure of `n` arguments: `(this: i64, arguments: i64 × n) -> i64`.
    pub calls: [u32; CALLS],
}

impl Types {
    /// The number of types that [`Types::declare`] declares.
    pub const COUNT: u32 = 1 + CALLS as u32;

    /// Declares the types, the first at index `first`.
    pub fn declare(types: &mut TypeSection, first: u32) -> Types {
        types.ty().function([ValType::I32, ValType::I64], [ValType::I64]);
        let mut calls = [0; CALLS];
        for (count, index) in calls.iter_mut().enumerate() {
            types.ty().function(vec![ValType::I64; count + 1], [ValType::I64]);
            *index = first + 1 + count as u32;
        }
        Types { resume: first, calls }
    }
}

/// The locals that the emitters of [`Convention`] overwrite. A function declares [`Scratch::LOCALS`] after its own and
/// passes the index of the first to [`Convention::with_scratch`].
#[derive(Clone, Copy, Debug)]
pub struct Scratch {
    /// An `i32`: an address.
    pub address: u32,
    /// An `i32`: a record's offset, or a funcref-table index.
    pub record: u32,
    /// An `i32` for the fast paths.
    pub paths: u32,
    /// An `i64`: a record's link word.
    pub link: u32,
    /// An `i64`: the value that a return delivers.
    pub value: u32,
    /// An `i64` for the fast paths.
    pub result: u32,
}

impl Scratch {
    /// The scratch locals, three `i32`s then three `i64`s.
    pub const LOCALS: [(u32, ValType); 2] = [(3, ValType::I32), (3, ValType::I64)];

    /// How many there are.
    pub const COUNT: u32 = Scratch::LOCALS[0].0 + Scratch::LOCALS[1].0;

    /// Returns the scratch locals that start at local `first`.
    pub fn at(first: u32) -> Scratch {
        Scratch { address: first, record: first + 1, paths: first + 2, link: first + 3, value: first + 4, result: first + 5 }
    }
}

/// The resume function of a record, as an index into the funcref table from the module's table base.
#[derive(Clone, Copy, Debug)]
pub enum ResumeIndex {
    /// The index itself.
    Known(u32),
    /// The index is in this `i64` local.
    Local(u32),
}

/// A record to write: the function that a return into it calls, what it is, and whether it saves the marks.
#[derive(Clone, Copy, Debug)]
pub struct Record {
    pub resume: ResumeIndex,
    pub kind: RecordKind,
    /// True if a return into it restores the marks that are current when it is written.
    pub marked: bool,
}

impl Record {
    /// A call record that returns into function `resume` of the module.
    pub fn call(resume: u32) -> Record {
        Record { resume: ResumeIndex::Known(resume), kind: RecordKind::Call, marked: false }
    }
}

/// Emits the convention for one module. Values are `i64` locals.
#[derive(Clone, Copy)]
pub struct Convention {
    /// The fast paths of the module. Their `window` and `last_error` globals are the convention's too.
    pub paths: FastPaths,
    /// Function index of each control import, in [`Control::ALL`] order.
    pub control: [u32; Control::COUNT],
    pub types: Types,
    /// Index of the shared funcref table.
    pub table: u32,
    /// Global that holds the module's table base: the funcref-table index of its first function.
    pub table_base: u32,
    /// Global that holds `gc_work_addr()`, the address of the work left.
    pub work: u32,
    pub scratch: Scratch,
    /// True while emitting a native function, which a plain Wasm `call` runs: it returns its value, never pauses, and
    /// leaves a raise to its caller with `ERROR_SENTINEL` (see [`NATIVE_RAISE`]). Only code that makes no continuation
    /// call is native.
    pub native: bool,
}

/// The globals of a module after [`Convention::declare`]: the imported table base, then the addresses that
/// [`Convention::load`] stores.
const GLOBALS: u32 = 9;

impl Convention {
    /// Imported functions after [`Convention::declare`]: the module's own functions start here.
    pub const IMPORTED_FUNCTIONS: u32 = (Import::COUNT + Control::COUNT) as u32;
    /// Types after [`Convention::declare`]: the module's own types start here.
    pub const DECLARED_TYPES: u32 = Convention::IMPORTED_FUNCTIONS + Types::COUNT;
    /// Globals after [`Convention::declare`]: the module's own globals start here.
    pub const DECLARED_GLOBALS: u32 = GLOBALS;

    /// Declares what a module of compiled code imports and the globals that [`Convention::load`] fills, into empty
    /// sections: the runtime's memory and exports from [`RUNTIME_MODULE`], and the shared table and the module's table
    /// base from [`TABLE_MODULE`]. The scratch locals start at local `0` until [`Convention::with_scratch`].
    pub fn declare(types: &mut TypeSection, imports: &mut ImportSection, globals: &mut GlobalSection) -> Convention {
        imports.import(TABLE_MODULE, "table", Convention::TABLE);
        imports.import(TABLE_MODULE, "table_base", Convention::TABLE_BASE);
        Convention::declare_runtime(types, imports, globals)
    }

    /// Declares the same for the support functions, which become a part of the runtime. The table is the runtime's own, and the table base
    /// is 0, so an index from the base is a slot.
    pub fn declare_merged(types: &mut TypeSection, imports: &mut ImportSection, globals: &mut GlobalSection) -> Convention {
        imports.import(RUNTIME_MODULE, RUNTIME_TABLE, Convention::TABLE);
        globals.global(Convention::TABLE_BASE, &ConstExpr::i32_const(0));
        Convention::declare_runtime(types, imports, globals)
    }

    const TABLE: TableType = TableType { element_type: RefType::FUNCREF, table64: false, minimum: 0, maximum: None, shared: false };
    const TABLE_BASE: GlobalType = GlobalType { val_type: ValType::I32, mutable: false, shared: false };

    /// Declares what both kinds of module take from the runtime.
    fn declare_runtime(types: &mut TypeSection, imports: &mut ImportSection, globals: &mut GlobalSection) -> Convention {
        imports.import(RUNTIME_MODULE, "memory", MemoryType { minimum: 0, maximum: None, memory64: false, shared: false, page_size_log2: None });
        let functions = Import::declare(types, imports, RUNTIME_MODULE, 0, 0);
        let control = Control::declare(types, imports, RUNTIME_MODULE, Import::COUNT as u32, Import::COUNT as u32);
        let convention_types = Types::declare(types, Convention::IMPORTED_FUNCTIONS);
        for _ in 1..GLOBALS {
            globals.global(GlobalType { val_type: ValType::I32, mutable: true, shared: false }, &ConstExpr::i32_const(0));
        }
        let scratch = Scratch::at(0);
        let paths = FastPaths {
            memory: 0,
            heap_base: 1,
            records_base: 2,
            marking: 3,
            alloc_window: 4,
            window: 5,
            last_error: 6,
            hint_epoch: 7,
            scratch: scratch.paths,
            result: scratch.result,
            imports: functions,
        };
        Convention { paths, control, types: convention_types, table: 0, table_base: 0, work: 8, scratch, native: false }
    }

    /// Returns the convention for a function whose scratch locals start at local `first`.
    pub fn with_scratch(self, first: u32) -> Convention {
        let scratch = Scratch::at(first);
        Convention { scratch, paths: FastPaths { scratch: scratch.paths, result: scratch.result, ..self.paths }, ..self }
    }

    fn function(&self, control: Control) -> u32 {
        self.control[control as usize]
    }

    fn memarg(&self, offset: u32, align: u32) -> MemArg {
        MemArg { offset: u64::from(offset), align, target: MemArgTarget::Memory(self.paths.memory), ordering: None }
    }

    /// Stores the runtime's addresses in the module's globals. A module runs it after `gch_init` and `gch_reset`, before
    /// its first call.
    pub fn load(&self, code: &mut InstructionSink<'_>) {
        self.paths.load_bases(code);
        code.call(self.function(Control::WorkAddr)).global_set(self.work);
    }

    /// Pushes the `u32` field of the window at `offset`.
    fn window_u32(&self, code: &mut InstructionSink<'_>, offset: u32) {
        code.global_get(self.paths.window).i32_load(self.memarg(offset, 2));
    }

    /// Sets [`RECORD_TAIL`] on the top record: a call in tail position is about to replace the running frame, so a traceback
    /// shows a gap above that record. A native function has no record above it, and notes the gap only if its callee raises.
    pub fn mark_tail(&self, code: &mut InstructionSink<'_>) {
        if self.native {
            return;
        }
        let record = self.scratch.record;
        self.window_u32(code, WINDOW_BASE);
        self.window_u32(code, WINDOW_FRAME);
        code.i32_add().local_tee(record).local_get(record).i64_load(self.memarg(RECORD_LINK, 3));
        code.i64_const(RECORD_TAIL as i64).i64_or().i64_store(self.memarg(RECORD_LINK, 3));
    }

    /// Makes the record at offset `record`, an `i32` local, the top record again after its callee returned into it. No tail call is above it any more.
    pub fn reopen_record(&self, code: &mut InstructionSink<'_>, record: u32) {
        let address = self.scratch.address;
        code.global_get(self.paths.window).local_get(record).i32_store(self.memarg(WINDOW_FRAME, 2));
        self.window_u32(code, WINDOW_BASE);
        code.local_get(record).i32_add().local_tee(address).local_get(address).i64_load(self.memarg(RECORD_LINK, 3));
        code.i64_const(!(RECORD_TAIL as i64)).i64_and().i64_store(self.memarg(RECORD_LINK, 3));
    }

    /// Pushes the funcref-table index of the module's function `offset`.
    pub fn table_index(&self, code: &mut InstructionSink<'_>, offset: u32) {
        code.global_get(self.table_base).i32_const(offset as i32).i32_add();
    }

    /// Writes `record` at `sp` with `values` after its header, makes it the top record, and raises `sp` past it. Grows
    /// the segment first when the record would pass `end`; if that fails, returns `ERROR_SENTINEL` from the function.
    pub fn push_record(&self, code: &mut InstructionSink<'_>, record: Record, values: &[u32]) {
        let slots = RECORD_HEADER_SLOTS + values.len() as u32;
        let address = self.scratch.address;
        self.window_u32(code, WINDOW_SP);
        code.i32_const((slots * SLOT) as i32).i32_add();
        self.window_u32(code, WINDOW_END);
        code.i32_gt_u().if_(BlockType::Empty);
        code.i32_const(slots as i32).call(self.paths.imports[Import::StackGrow as usize]).i32_const(0).i32_lt_s();
        code.if_(BlockType::Empty).i64_const(SENTINEL).return_().end();
        code.end();
        self.window_u32(code, WINDOW_SP);
        code.local_set(address);
        // The link word: the parent and the marked flag low, the resume function high. It is even, so a collection reads
        // it as a fixnum.
        code.local_get(address);
        self.window_u32(code, WINDOW_FRAME);
        code.i64_extend_i32_u();
        if record.marked {
            code.i64_const(RECORD_MARKED as i64).i64_or();
        }
        match record.resume {
            ResumeIndex::Known(resume) => self.table_index(code, resume),
            ResumeIndex::Local(resume) => {
                code.global_get(self.table_base).local_get(resume).i32_wrap_i64().i32_add();
            }
        }
        code.i64_extend_i32_u().i64_const(i64::from(RECORD_RESUME_SHIFT)).i64_shl().i64_or();
        code.i64_store(self.memarg(RECORD_LINK, 3));
        code.local_get(address).i64_const(record.kind.size_word(slots) as i64).i64_store(self.memarg(RECORD_SIZE, 3));
        if record.marked {
            code.local_get(address).global_get(self.paths.window).i64_load(self.memarg(WINDOW_MARKS, 3));
            code.i64_store(self.memarg(RECORD_MARKS, 3));
        } else {
            // Collections read the slot, so it gets the fixnum 0 in place of a stale value that would keep an object.
            code.local_get(address).i64_const(0).i64_store(self.memarg(RECORD_MARKS, 3));
        }
        for (position, value) in (RECORD_HEADER_SLOTS..).zip(values) {
            code.local_get(address).local_get(*value).i64_store(self.memarg(position * SLOT, 3));
        }
        code.global_get(self.paths.window).local_get(address);
        self.window_u32(code, WINDOW_BASE);
        code.i32_sub().i32_store(self.memarg(WINDOW_FRAME, 2));
        code.global_get(self.paths.window).local_get(address).i32_const((slots * SLOT) as i32).i32_add();
        code.i32_store(self.memarg(WINDOW_SP, 2));
    }

    /// Returns `value` into the top record: makes its parent the top record, restores the marks it saved, and calls its
    /// resume function with the record's offset and `value` as a tail call. The resume function lowers `sp` to the record.
    pub fn return_value(&self, code: &mut InstructionSink<'_>, value: u32) {
        if self.native {
            code.local_get(value).return_();
            return;
        }
        let Scratch { record, link, .. } = self.scratch;
        self.window_u32(code, WINDOW_FRAME);
        code.local_set(record);
        self.window_u32(code, WINDOW_BASE);
        code.local_get(record).i32_add().i64_load(self.memarg(RECORD_LINK, 3)).local_set(link);
        code.global_get(self.paths.window).local_get(link).i32_wrap_i64().i32_const(RECORD_PARENT_MASK as i32).i32_and();
        code.i32_store(self.memarg(WINDOW_FRAME, 2));
        code.local_get(link).i64_const(RECORD_MARKED as i64).i64_and().i64_const(0).i64_ne().if_(BlockType::Empty);
        code.global_get(self.paths.window);
        self.window_u32(code, WINDOW_BASE);
        code.local_get(record).i32_add().i64_load(self.memarg(RECORD_MARKS, 3));
        code.i64_store(self.memarg(WINDOW_MARKS, 3));
        code.end();
        code.local_get(record).local_get(value);
        code.local_get(link).i64_const(i64::from(RECORD_RESUME_SHIFT)).i64_shr_u().i32_wrap_i64();
        code.return_call_indirect(self.table, self.types.resume);
    }

    /// Returns the window's `value` into the top record. See [`Convention::return_value`].
    pub fn return_window_value(&self, code: &mut InstructionSink<'_>) {
        code.global_get(self.paths.window).i64_load(self.memarg(WINDOW_VALUE, 3)).local_set(self.scratch.value);
        self.return_value(code, self.scratch.value);
    }

    /// Finishes a control call whose `i32` result is on the stack: a negative status returns `ERROR_SENTINEL` from the
    /// function, and an offset returns the window's `value` into the record that the call made the top record.
    pub fn control_result(&self, code: &mut InstructionSink<'_>) {
        code.i32_const(0).i32_lt_s().if_(BlockType::Empty).i64_const(SENTINEL).return_().end();
        self.return_window_value(code);
    }

    /// Calls control export `control` with the operands on the stack, then finishes it with
    /// [`Convention::control_result`].
    pub fn control_call(&self, code: &mut InstructionSink<'_>, control: Control) {
        if self.native {
            self.native_raise(code, control);
            return;
        }
        code.call(self.function(control));
        self.control_result(code);
    }

    /// Leaves a raise of a native function to its caller: `Raise` stores its value at the window's `value` and sets the
    /// last-error word to [`NATIVE_RAISE`], and `RaiseFault` sets it to its status. Then the function returns
    /// `ERROR_SENTINEL`. A native function makes no other control call.
    fn native_raise(&self, code: &mut InstructionSink<'_>, control: Control) {
        match control {
            Control::Raise => {
                let value = self.scratch.value;
                code.local_set(value).global_get(self.paths.window).local_get(value).i64_store(self.memarg(WINDOW_VALUE, 3));
                code.global_get(self.paths.last_error).i32_const(NATIVE_RAISE).i32_store(self.memarg(0, 2));
            }
            Control::RaiseFault => {
                let status = self.scratch.address;
                code.local_set(status).global_get(self.paths.last_error).local_get(status).i32_store(self.memarg(0, 2));
            }
            _ => {
                code.unreachable();
                return;
            }
        }
        code.i64_const(SENTINEL).return_();
    }

    /// Calls control export `control` with the operands on the stack, for its result.
    pub fn call_runtime(&self, code: &mut InstructionSink<'_>, control: Control) {
        code.call(self.function(control));
    }

    /// Pushes value slot `slot` of the record at offset `record`, an `i32` local.
    pub fn record_value(&self, code: &mut InstructionSink<'_>, record: u32, slot: u32) {
        self.window_u32(code, WINDOW_BASE);
        code.local_get(record).i32_add().i64_load(self.memarg(slot * SLOT, 3));
    }

    /// Lowers `sp` to the record at offset `record`, an `i32` local. A resume function does it once it has read the
    /// record, and before it writes a record or makes a control call. Until then the collector keeps the record's values.
    pub fn lower_sp(&self, code: &mut InstructionSink<'_>, record: u32) {
        code.global_get(self.paths.window);
        self.window_u32(code, WINDOW_BASE);
        code.local_get(record).i32_add().i32_store(self.memarg(WINDOW_SP, 2));
    }

    /// Calls procedure `procedure` with `arguments` as a tail call: a closure through the funcref table, a continuation
    /// by a throw. Anything else, or a closure of another arity, raises. A call of more than `PARAMS_MAX` arguments, or
    /// one that the callee takes partly as a list, goes through the support module's `Apply`.
    ///
    /// `shared` is the module's [`Convention::call_helper`] for this many arguments. With it, the code here only calls a closure
    /// of exactly this arity, and the helper does the rest.
    pub fn call_procedure(&self, code: &mut InstructionSink<'_>, procedure: u32, arguments: &[u32], shared: Option<u32>) {
        let target = self.scratch.record;
        let count = arguments.len();
        if count <= PARAMS_MAX as usize {
            // A closure whose arity word is `count` takes exactly `count` arguments as parameters, so it is called with no
            // call into the runtime. Any other procedure asks `gcc_call_target`.
            self.paths.is_object(code, procedure, WASM_CLOSURE);
            code.if_(BlockType::Empty);
            self.paths.object_field(code, procedure, WASM_CLOSURE, WASM_CLOSURE_ARITY);
            code.i64_const(count as i64).i64_eq().if_(BlockType::Empty);
            self.paths.object_field(code, procedure, WASM_CLOSURE, WASM_CLOSURE_FUNC);
            code.i32_wrap_i64().local_set(target);
            code.local_get(procedure);
            for argument in arguments {
                code.local_get(*argument);
            }
            code.local_get(target).return_call_indirect(self.table, self.types.calls[count]);
            code.end();
            code.end();
        }
        if let Some(shared) = shared {
            code.local_get(procedure);
            for argument in arguments {
                code.local_get(*argument);
            }
            code.return_call(shared);
            return;
        }
        self.call_other(code, procedure, arguments);
    }

    /// Returns the function that makes the calls of [`Convention::call_procedure`] with `arguments` arguments that are no call of a
    /// closure of that arity. Its parameters are the procedure and the arguments. It finds the clause of most `case-lambda` procedures itself, and calls most
    /// procedures with optional or rest parameters without the runtime.
    pub fn call_helper(&self, arguments: u32) -> Function {
        let arity = arguments + 1;
        let convention = self.with_scratch(arity + 2);
        let locals: Vec<u32> = (1..=arguments).collect();
        let [addresses, values] = Scratch::LOCALS;
        let mut function = Function::new([(2, ValType::I64), addresses, values]);
        let mut code = function.instructions();
        if arguments <= PARAMS_MAX {
            let Scratch { address: item, record: slot, link: clauses, value: entry, .. } = convention.scratch;
            convention.paths.case_target(&mut code, 0, arguments, CaseLocals { slot, item, clauses, entry });
            code.local_get(slot).if_(BlockType::Empty);
            for local in 0..=arguments {
                code.local_get(local);
            }
            code.local_get(slot).return_call_indirect(convention.table, convention.types.calls[arguments as usize]).end();
            // The function and the arity of a clause that the search left, or of a plain closure.
            code.local_get(entry).local_tee(arity).i64_eqz().if_(BlockType::Empty);
            convention.paths.is_object(&mut code, 0, WASM_CLOSURE);
            code.if_(BlockType::Empty);
            convention.paths.object_field(&mut code, 0, WASM_CLOSURE, WASM_CLOSURE_ARITY);
            code.local_set(arity);
            convention.paths.object_field(&mut code, 0, WASM_CLOSURE, WASM_CLOSURE_FUNC);
            code.i32_wrap_i64().local_set(slot).end();
            code.else_();
            convention.paths.object_field(&mut code, 0, WASM_CASE_CLOSURE, WASM_CASE_CLOSURE_BASE);
            code.local_get(item).i64_load(convention.memarg(WASM_CLAUSES.items_offset(), 3)).i64_add().i32_wrap_i64().local_set(slot).end();
            convention.call_with_optional(&mut code, &locals, arity);
            convention.call_with_rest(&mut code, &locals, arity);
        }
        convention.call_other(&mut code, 0, &locals);
        code.unreachable().end();
        function
    }

    /// Calls the procedure in local 0 with `arguments`, if the arity word in local `arity` says that it has optional parameters, no rest list and takes the
    /// arguments as Wasm parameters. `scratch.record` is the table slot of its function.
    fn call_with_optional(&self, code: &mut InstructionSink<'_>, arguments: &[u32], arity: u32) {
        let (target, positional) = (self.scratch.record, self.scratch.address);
        let count = arguments.len() as u32;
        code.local_get(arity).i64_const(i64::from(ARITY_REQUIRED_MASK)).i64_gt_u();
        code.local_get(arity).i64_const(i64::from(ARITY_REQUIRED_MASK)).i64_and().i64_const(i64::from(count)).i64_le_u().i32_and().if_(BlockType::Empty);
        code.local_get(arity).i64_const(i64::from(ARITY_REQUIRED_MASK)).i64_and();
        // With a rest list, `ARITY_REST` makes this larger than any count below.
        code.local_get(arity).i64_const(i64::from(ARITY_OPTIONAL_SHIFT)).i64_shr_u().i64_add().i32_wrap_i64().local_set(positional);
        for taken in count..=PARAMS_MAX {
            code.local_get(positional).i32_const(taken as i32).i32_eq().if_(BlockType::Empty);
            code.local_get(0);
            for argument in arguments {
                code.local_get(*argument);
            }
            for _ in count..taken {
                code.i64_const(Value::UNSUPPLIED.to_bits() as i64);
            }
            code.local_get(target).return_call_indirect(self.table, self.types.calls[taken as usize]).end();
        }
        code.end();
    }

    /// Calls the procedure in local 0 with `arguments`, if the arity word in local `arity` says that it has required parameters and a rest list, and takes the
    /// arguments. The local after `arity` is free. `scratch.record` is the table slot of its function.
    fn call_with_rest(&self, code: &mut InstructionSink<'_>, arguments: &[u32], arity: u32) {
        let Scratch { address: item, record: target, value: list, .. } = self.scratch;
        let (head, count) = (arity + 1, arguments.len() as u32);
        // The list takes one of the parameters.
        let most = count.min(PARAMS_MAX - 1);
        code.local_get(arity).i64_const(i64::from(ARITY_REST)).i64_sub().local_tee(arity).i64_const(i64::from(most)).i64_le_u().if_(BlockType::Empty);
        code.i64_const(Value::NULL.to_bits() as i64).local_set(list);
        if count > 0 {
            // The values of the list are read from the stack, where a collection finds them.
            let mut kept = Vec::with_capacity(arguments.len() + 1);
            kept.push(0);
            kept.extend_from_slice(arguments);
            self.paths.keep(code, &kept);
            self.window_u32(code, WINDOW_SP);
            code.local_set(item);
            code.block(BlockType::Empty).loop_(BlockType::Empty);
            // The stack holds `count` arguments below `sp` at first, and `item` is above those that are left.
            self.window_u32(code, WINDOW_SP);
            code.local_get(item).i32_sub().i32_const(3).i32_shr_u().i64_extend_i32_u().local_get(arity).i64_add().i64_const(i64::from(count)).i64_ge_u().br_if(1);
            code.local_get(item).i32_const(SLOT as i32).i32_sub().local_tee(item).i64_load(self.memarg(0, 3)).local_set(head);
            self.paths.cons(code, head, list, &[], None);
            code.local_set(list);
            self.raise_on_error(code, list);
            code.br(0).end().end();
            code.local_get(list);
            self.paths.release(code, &kept);
            code.local_set(list);
            self.raise_on_error(code, list);
        }
        for required in 0..=most {
            code.local_get(arity).i64_const(i64::from(required)).i64_eq().if_(BlockType::Empty);
            code.local_get(0);
            for argument in &arguments[..required as usize] {
                code.local_get(*argument);
            }
            code.local_get(list).local_get(target).return_call_indirect(self.table, self.types.calls[required as usize + 1]).end();
        }
        code.end();
    }

    /// The part of [`Convention::call_procedure`] after its call of a closure whose arity is the number of arguments.
    fn call_other(&self, code: &mut InstructionSink<'_>, procedure: u32, arguments: &[u32]) {
        let target = self.scratch.record;
        let count = arguments.len();
        if count <= PARAMS_MAX as usize {
            code.local_get(procedure).i32_const(count as i32).call(self.function(Control::CallTarget)).local_tee(target);
            code.i32_const(0).i32_ge_s().if_(BlockType::Empty);
            code.local_get(procedure);
            for argument in arguments {
                code.local_get(*argument);
            }
            code.local_get(target).return_call_indirect(self.table, self.types.calls[count]);
            code.end();
            // A continuation called with one argument.
            if let Some(argument) = arguments.first() {
                code.local_get(target).i32_const(-1).i32_eq().if_(BlockType::Empty);
                code.local_get(procedure).local_get(*argument);
                self.control_call(code, Control::Throw);
                code.end();
            }
            code.local_get(target).i32_const(-2).i32_eq().if_(BlockType::Empty);
            code.i32_const(-1);
            self.control_call(code, Control::RaiseFault);
            code.end();
        }
        self.apply(code, procedure, arguments);
    }

    /// Calls procedure `procedure` with `arguments` through the support module's `Apply`, which takes them as a list.
    pub fn apply(&self, code: &mut InstructionSink<'_>, procedure: u32, arguments: &[u32]) {
        let list = self.scratch.value;
        // A cons may collect, and the procedure and the arguments not yet in the list are only in locals.
        let mut kept = Vec::with_capacity(arguments.len() + 1);
        kept.push(procedure);
        kept.extend_from_slice(arguments);
        self.paths.keep(code, &kept);
        code.i64_const(Value::NULL.to_bits() as i64).local_set(list);
        for argument in arguments.iter().rev() {
            code.local_get(*argument).local_get(list).call(self.function(Control::Cons)).local_set(list);
            self.raise_on_error(code, list);
        }
        code.local_get(list);
        self.paths.release(code, &kept);
        code.local_set(list);
        self.raise_on_error(code, list);
        code.local_get(procedure).local_get(list);
        self.control_call(code, Control::Apply);
    }

    /// Raises an error object for fault `fault`, one that needs no detail.
    pub fn raise_fault(&self, code: &mut InstructionSink<'_>, fault: Fault) {
        code.i32_const(-(fault.kind() as i32 + 2));
        self.control_call(code, Control::RaiseFault);
    }

    /// Raises the fault of a runtime call that returned `ERROR_SENTINEL` in `value`, if it did. A fault that no guard may
    /// catch returns `ERROR_SENTINEL` from the function instead.
    pub fn raise_on_error(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(SENTINEL).i64_eq().if_(BlockType::Empty);
        self.paths.last_error(code);
        self.control_call(code, Control::RaiseFault);
        code.end();
    }

    /// Raises `value-count` if `value` stands for several values, where one is read.
    #[cfg(test)]
    pub fn one_value(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(Value::VALUES.to_bits() as i64).i64_eq().if_(BlockType::Empty);
        self.raise_fault(code, Fault::ValueCount);
        code.end();
    }

    /// Pushes the values in locals `values` onto the stack, where they go with a returned `VALUES`, and leaves `VALUES` in local
    /// `into`. If the segment has no room and cannot grow, leaves `ERROR_SENTINEL`, with its error.
    pub fn push_values(&self, code: &mut InstructionSink<'_>, values: &[u32], into: u32) {
        code.block(BlockType::Empty);
        self.paths.push(code, values);
        code.global_get(self.paths.window).i64_const(values.len() as i64).i64_store(self.memarg(WINDOW_COUNT, 3));
        code.i64_const(Value::VALUES.to_bits() as i64).local_set(self.paths.result).end();
        code.local_get(self.paths.result).local_set(into);
    }

    /// Like [`Convention::push_values`], but the last of `values` is a list whose items take its place. A single value is left in
    /// `into` as itself. An improper list leaves `ERROR_SENTINEL`, with its error.
    pub fn spread_values(&self, code: &mut InstructionSink<'_>, values: &[u32], into: u32) {
        let Scratch { address, record: count, .. } = self.scratch;
        code.block(BlockType::Empty);
        self.paths.push(code, values);
        code.i64_const(SENTINEL).local_set(self.paths.result);
        code.i32_const(values.len() as i32).call(self.function(Control::StackSpread)).local_tee(count);
        code.i32_const(0).i32_lt_s().br_if(0);
        code.local_get(count).i32_const(1).i32_eq().if_(BlockType::Empty);
        self.window_u32(code, WINDOW_SP);
        code.i32_const(SLOT as i32).i32_sub().local_set(address);
        code.local_get(address).i64_load(self.memarg(0, 3)).local_set(self.paths.result);
        code.global_get(self.paths.window).local_get(address).i32_store(self.memarg(WINDOW_SP, 2));
        code.else_();
        code.global_get(self.paths.window).local_get(count).i64_extend_i32_u().i64_store(self.memarg(WINDOW_COUNT, 3));
        code.i64_const(Value::VALUES.to_bits() as i64).local_set(self.paths.result);
        code.end().end();
        code.local_get(self.paths.result).local_set(into);
    }

    /// Pushes whether local `value` is `VALUES`, which stands for the values on top of the stack.
    pub fn is_values(&self, code: &mut InstructionSink<'_>, value: u32) {
        code.local_get(value).i64_const(Value::VALUES.to_bits() as i64).i64_eq();
    }

    /// Pushes the number of values that go with a returned `VALUES`, as an `i64`.
    pub fn value_count(&self, code: &mut InstructionSink<'_>) {
        code.global_get(self.paths.window).i64_load(self.memarg(WINDOW_COUNT, 3));
    }

    /// Lowers `sp` past the values that go with a returned `VALUES`. They stay readable above it until something is pushed or a
    /// runtime call is made.
    pub fn pop_values(&self, code: &mut InstructionSink<'_>) {
        code.global_get(self.paths.window);
        self.first_value(code);
        code.i32_store(self.memarg(WINDOW_SP, 2));
    }

    /// Pushes the address of the first of the values that go with a returned `VALUES`.
    fn first_value(&self, code: &mut InstructionSink<'_>) {
        self.window_u32(code, WINDOW_SP);
        self.value_count(code);
        code.i32_wrap_i64().i32_const(SLOT.trailing_zeros() as i32).i32_shl().i32_sub();
    }

    /// Lowers `sp` to the record at offset `record`, as [`Convention::lower_sp`] does, for a resume function that returns
    /// `value` on: with `VALUES`, the values move down onto the record's place.
    pub fn lower_sp_below(&self, code: &mut InstructionSink<'_>, record: u32, value: u32) {
        let Scratch { address: to, record: from, .. } = self.scratch;
        self.is_values(code, value);
        code.if_(BlockType::Empty);
        self.first_value(code);
        code.local_set(from);
        self.window_u32(code, WINDOW_SP);
        code.local_set(self.scratch.paths);
        self.window_u32(code, WINDOW_BASE);
        code.local_get(record).i32_add().local_set(to);
        self.move_slots(code);
        code.global_get(self.paths.window).local_get(to).i32_store(self.memarg(WINDOW_SP, 2));
        code.else_();
        self.lower_sp(code, record);
        code.end();
    }

    /// Charges one unit of work for each of the values that go with `value`, if it is `VALUES`. When that would leave less than the
    /// window's `pause_at`, it charges nothing and leaves the block `depth` labels out.
    pub fn pay_for_values(&self, code: &mut InstructionSink<'_>, value: u32, depth: u32) {
        let left = self.scratch.link;
        self.is_values(code, value);
        code.if_(BlockType::Empty);
        code.global_get(self.work).i64_load(self.memarg(0, 3)).local_tee(left);
        code.global_get(self.paths.window).i64_load(self.memarg(WINDOW_PAUSE_AT, 3));
        self.value_count(code);
        code.i64_add().i64_lt_u().br_if(depth + 1);
        code.global_get(self.work).local_get(left);
        self.value_count(code);
        code.i64_sub().i64_store(self.memarg(0, 3));
        code.end();
    }

    /// Returns the values of the `i64` locals `own` and then what was returned as `value`, for a resume function. All of them go in place
    /// of the record at offset `record`, which has room for `own` and one more value in its header.
    pub fn pass_on(&self, code: &mut InstructionSink<'_>, record: u32, own: &[u32], value: u32) {
        let Scratch { address: to, record: from, paths: end, .. } = self.scratch;
        let window = self.paths.window;
        self.window_u32(code, WINDOW_BASE);
        code.local_get(record).i32_add().local_set(to);
        for (position, &local) in own.iter().enumerate() {
            code.local_get(to).local_get(local).i64_store(self.memarg(position as u32 * SLOT, 3));
        }
        code.local_get(to).i32_const((own.len() as u32 * SLOT) as i32).i32_add().local_set(to);
        self.is_values(code, value);
        code.if_(BlockType::Empty);
        self.first_value(code);
        code.local_set(from);
        self.window_u32(code, WINDOW_SP);
        code.local_set(end);
        self.move_slots(code);
        code.global_get(window);
        self.value_count(code);
        code.i64_const(own.len() as i64).i64_add().i64_store(self.memarg(WINDOW_COUNT, 3));
        code.else_();
        code.local_get(to).local_get(value).i64_store(self.memarg(0, 3));
        code.local_get(to).i32_const(SLOT as i32).i32_add().local_set(to);
        code.global_get(window).i64_const(own.len() as i64 + 1).i64_store(self.memarg(WINDOW_COUNT, 3));
        code.end();
        code.global_get(window).local_get(to).i32_store(self.memarg(WINDOW_SP, 2));
        code.i64_const(Value::VALUES.to_bits() as i64).local_set(value);
        self.return_value(code, value);
    }

    /// Moves the values that go with a returned `VALUES` down over the `kept` slots that were below them. The caller has lowered
    /// `sp` by `kept` slots already, so it is where the moved values end.
    pub fn close_gap(&self, code: &mut InstructionSink<'_>, kept: u32) {
        if kept == 0 {
            return;
        }
        let Scratch { address: to, record: from, .. } = self.scratch;
        let gap = (kept * SLOT) as i32;
        self.first_value(code);
        code.local_tee(to).i32_const(gap).i32_add().local_set(from);
        self.window_u32(code, WINDOW_SP);
        code.i32_const(gap).i32_add().local_set(self.scratch.paths);
        self.move_slots(code);
    }

    /// Copies the slots from the address in the scratch local `record` up to the one in `paths` to the address in `address`,
    /// which is lower. Leaves `address` past the last copy.
    fn move_slots(&self, code: &mut InstructionSink<'_>) {
        let Scratch { address: to, record: from, paths: end, .. } = self.scratch;
        code.block(BlockType::Empty).loop_(BlockType::Empty);
        code.local_get(from).local_get(end).i32_ge_u().br_if(1);
        code.local_get(to).local_get(from).i64_load(self.memarg(0, 3)).i64_store(self.memarg(0, 3));
        code.local_get(to).i32_const(SLOT as i32).i32_add().local_set(to);
        code.local_get(from).i32_const(SLOT as i32).i32_add().local_set(from);
        code.br(0).end().end();
    }

    /// Calls `procedure` as a tail call with the values that were returned as `value`, as `receive` does. The values are on top of
    /// the stack, and the `below` slots under them are dropped with them; `procedure` may be in one of those.
    ///
    /// A closure of exactly that many parameters gets them from the stack. Any other procedure gets them in a list, through the
    /// support module's `Apply`.
    pub fn call_with_values(&self, code: &mut InstructionSink<'_>, procedure: u32, value: u32, below: u32) {
        self.is_values(code, value);
        code.if_(BlockType::Empty);
        self.call_with_pushed(code, procedure, below);
        code.end();
        self.drop_slots(code, (below * SLOT) as i32);
        self.call_procedure(code, procedure, &[value], None);
    }

    /// The part of [`Convention::call_with_values`] for values on top of the stack, with their number in `Window.count`.
    fn call_with_pushed(&self, code: &mut InstructionSink<'_>, procedure: u32, below: u32) {
        let Scratch { address, record: target, value: list, .. } = self.scratch;
        let below = (below * SLOT) as i32;
        self.paths.is_object(code, procedure, WASM_CLOSURE);
        code.if_(BlockType::Empty);
        self.paths.object_field(code, procedure, WASM_CLOSURE, WASM_CLOSURE_ARITY);
        self.value_count(code);
        code.i64_eq();
        // Past `PARAMS_MAX` parameters, the last one is a list.
        self.value_count(code);
        code.i64_const(i64::from(PARAMS_MAX)).i64_le_u().i32_and().if_(BlockType::Empty);
        self.paths.object_field(code, procedure, WASM_CLOSURE, WASM_CLOSURE_FUNC);
        code.i32_wrap_i64().local_set(target);
        self.first_value(code);
        code.local_set(address);
        code.global_get(self.paths.window).local_get(address).i32_const(below).i32_sub().i32_store(self.memarg(WINDOW_SP, 2));
        for _ in 0..=PARAMS_MAX {
            code.block(BlockType::Empty);
        }
        self.value_count(code);
        code.i32_wrap_i64().br_table(0..PARAMS_MAX, PARAMS_MAX);
        for count in 0..=PARAMS_MAX {
            code.end();
            code.local_get(procedure);
            for position in 0..count {
                code.local_get(address).i64_load(self.memarg(position * SLOT, 3));
            }
            code.local_get(target).return_call_indirect(self.table, self.types.calls[count as usize]);
        }
        code.end().end();
        code.i64_const(Value::VALUES.to_bits() as i64).call(self.function(Control::ValuesList)).local_set(list);
        self.raise_on_error(code, list);
        self.drop_slots(code, below);
        code.local_get(procedure).local_get(list);
        self.control_call(code, Control::Apply);
    }

    /// Finishes a call of `gcc_interpret` or `gcc_call_bytecode`, whose result is on the stack: calls the procedure that the bytecode function
    /// calls, or goes on as [`Convention::control_result`] does. Overwrites the `i64` local `procedure`.
    pub fn interpreted(&self, code: &mut InstructionSink<'_>, procedure: u32) {
        let result = self.scratch.record;
        code.local_tee(result).i32_const(INTERPRET_CALLS).i32_eq().if_(BlockType::Empty);
        code.global_get(self.paths.window).i64_load(self.memarg(WINDOW_VALUE, 3)).local_set(procedure);
        self.call_with_pushed(code, procedure, RECORD_HEADER_SLOTS + 1);
        code.end();
        code.local_get(result);
        self.control_result(code);
    }

    /// Makes the call that a host call asked for with `HOST_TAIL_CALL`, as a tail call: through `shared`, the module's
    /// [`Convention::host_call_helper`], or in place without one.
    pub fn host_requested_call(&self, code: &mut InstructionSink<'_>, procedure: u32, shared: Option<u32>) {
        if let Some(shared) = shared {
            code.local_get(procedure).return_call(shared);
            return;
        }
        self.call_with_pushed(code, procedure, 1);
    }

    /// Returns the function that calls its parameter, a procedure, for a host call that answered `HOST_TAIL_CALL`. The arguments are on
    /// top of the stack, with their number in `Window.count`, and the procedure is in the slot below them.
    pub fn host_call_helper(&self) -> Function {
        let convention = self.with_scratch(1);
        let mut function = Function::new(Scratch::LOCALS);
        let mut code = function.instructions();
        convention.call_with_pushed(&mut code, 0, 1);
        code.unreachable().end();
        function
    }

    /// Lowers `sp` by `bytes`.
    fn drop_slots(&self, code: &mut InstructionSink<'_>, bytes: i32) {
        if bytes == 0 {
            return;
        }
        code.global_get(self.paths.window);
        self.window_u32(code, WINDOW_SP);
        code.i32_const(bytes).i32_sub().i32_store(self.memarg(WINDOW_SP, 2));
    }

    /// Charges `amount` units of work. When that would leave less than the window's `pause_at`, writes a record that
    /// returns into function `resume` with `live`, and pauses: returns `ERROR_SENTINEL` with `STATUS_PAUSED` in the
    /// last-error word. The runtime does the collector's work, lowers `pause_at`, and calls [`Support::ContinueRun`](ragwort_wasm_layout::Support::ContinueRun),
    /// which returns `#<void>` into the record.
    ///
    /// A native function cannot pause: it takes what is left, down to `0`, so its caller's next charge pauses. Its work
    /// is bounded, as it has no loop and the calls below it are limited.
    ///
    /// `lazy` has the locals of the live flonums whose word may be missing, each with its `f64` local. See [`ragwort_wasm_inline::FastPaths::settle_flonum`].
    /// `shared` is the module's [`Convention::pause_helper`] for this many live values, which writes the record and pauses.
    pub fn charge(&self, code: &mut InstructionSink<'_>, amount: u64, resume: u32, live: &[u32], lazy: &[(u32, u32)], shared: Option<u32>) {
        if self.begin_charge(code, amount, lazy) {
            self.end_charge(code, amount, resume, live, shared);
        }
    }

    /// Begins [`Convention::charge`], up to the code that runs only before a pause. That code can go on until [`Convention::end_charge`] and set the
    /// locals of the live values. Returns whether the function can pause. If not, the charge is complete.
    pub fn begin_charge(&self, code: &mut InstructionSink<'_>, amount: u64, lazy: &[(u32, u32)]) -> bool {
        let link = self.scratch.link;
        if self.native {
            code.global_get(self.work);
            code.global_get(self.work).i64_load(self.memarg(0, 3)).local_tee(link);
            code.i64_const(amount as i64).i64_sub().i64_const(0);
            code.local_get(link).i64_const(amount as i64).i64_ge_u().select();
            code.i64_store(self.memarg(0, 3));
            return false;
        }
        code.global_get(self.work).i64_load(self.memarg(0, 3)).local_tee(link);
        code.global_get(self.paths.window).i64_load(self.memarg(WINDOW_PAUSE_AT, 3)).i64_const(amount as i64).i64_add();
        code.i64_lt_u();
        code.if_(BlockType::Empty);
        for &(word, float) in lazy {
            self.paths.settle_flonum(code, word, float);
        }
        true
    }

    /// Ends what [`Convention::begin_charge`] began, with a pause that keeps `live`.
    pub fn end_charge(&self, code: &mut InstructionSink<'_>, amount: u64, resume: u32, live: &[u32], shared: Option<u32>) {
        let link = self.scratch.link;
        if let Some(shared) = shared {
            for value in live {
                code.local_get(*value);
            }
            code.i64_const(i64::from(resume)).return_call(shared);
        } else {
            self.pause(code, Record::call(resume), live);
        }
        code.end();
        code.global_get(self.work).local_get(link).i64_const(amount as i64).i64_sub().i64_store(self.memarg(0, 3));
    }

    /// Writes `record` with `live` and pauses.
    fn pause(&self, code: &mut InstructionSink<'_>, record: Record, live: &[u32]) {
        self.push_record(code, record, live);
        code.global_get(self.paths.last_error).i32_const(STATUS_PAUSED).i32_store(self.memarg(0, 2));
        code.i64_const(SENTINEL).return_();
    }

    /// Returns the function that pauses with `live` live values. Its parameters are those values, then the resume function as an
    /// index from the module's table base.
    pub fn pause_helper(&self, live: u32) -> Function {
        let convention = self.with_scratch(live + 1);
        let locals: Vec<u32> = (0..live).collect();
        let mut function = Function::new(Scratch::LOCALS);
        let mut code = function.instructions();
        convention.pause(&mut code, Record { resume: ResumeIndex::Local(live), ..Record::call(0) }, &locals);
        code.end();
        function
    }
}
