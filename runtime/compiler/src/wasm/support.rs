//! The support functions: the resume functions that the runtime writes into records, and the functions that the runtime enters
//! compiled code through. They are generated because Rust cannot write their tail calls. `scripts/build-wasm-gc.sh` merges the
//! module of them into the runtime.
//!
//! A record holds the table slot of its resume function. The runtime takes the addresses of these functions, so its linker gives each
//! of them a slot, and `gcc_support_slot` tells it to the functions here that write records.

use ragwort_common_types::gc::Value;
use ragwort_wasm_inline::Import;
use ragwort_wasm_layout::{
    APPLY_ARGUMENTS, APPLY_PROCEDURE, ENTRY_DELIMITER, ENTRY_WINDERS, ERROR_SENTINEL, ESCAPE_CONTINUATION, FORM_DELIMITER, FORM_REST,
    FORM_WINDERS, RECORD_LINK,
    RECORD_RESUME_SHIFT, RecordKind,
    START_BODY, STATUS_HOST_YIELDED, STATUS_RAISED, STATUS_YIELDED, Support, WIND_JUMP, WIND_WINDERS, WINDOW_DELIMITER, WINDOW_FRAME, WINDOW_VALUE,
    WINDOW_WINDERS,
};
use wasm_encoder::{
    BlockType, CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, GlobalSection, HeapType, ImportSection, InstructionSink,
    MemArg, MemArgTarget, Module, TypeSection, ValType,
};

use crate::wasm::{CALLS, Control, Convention, RUNTIME_MODULE, Record, ResumeIndex, Scratch};

/// The result of a call that failed.
const SENTINEL: i64 = ERROR_SENTINEL as i64;

/// The names of the two functions that change the function table, which have no slot in it.
const TABLE_GROW: &str = "support_table_grow";
const TABLE_COPY: &str = "support_table_copy";

/// Locals of a support function after its two parameters and the scratch locals.
const LOCALS: [(u32, ValType); 2] = [(4, ValType::I64), (2, ValType::I32)];

/// The bit of a result of `gcc_apply_target` that says the callee's last parameter takes the other arguments as a list.
const APPLY_LISTED: i64 = 1 << 40;

/// Shift of the count of arguments that a callee takes as parameters, in a result of `gcc_apply_target`.
const APPLY_POSITIONAL_SHIFT: i64 = 32;

/// A support function's own locals.
#[derive(Clone, Copy)]
struct Own {
    /// The record's offset, the first parameter.
    record: u32,
    /// The returned value, the second parameter.
    value: u32,
    first: u32,
    second: u32,
    /// A result of `gcc_apply_target`.
    packed: u32,
    /// The table slot of a resume function, for a record.
    slot: u32,
    target: u32,
    count: u32,
}

impl Own {
    /// The scratch locals start after the parameters.
    const SCRATCH: u32 = 2;

    fn new() -> Own {
        let after = Own::SCRATCH + Scratch::COUNT;
        Own { record: 0, value: 1, first: after, second: after + 1, packed: after + 2, slot: after + 3, target: after + 4, count: after + 5 }
    }
}

/// Emits the module of the support functions.
pub struct SupportModule {
    convention: Convention,
}

impl SupportModule {
    /// The function index of `gcc_support_slot`, which only this module imports.
    const SLOT_OF: u32 = Convention::IMPORTED_FUNCTIONS;

    /// Returns the bytes of the module. It exports each function under [`Support::name`].
    pub fn bytes() -> Vec<u8> {
        let mut types = TypeSection::new();
        let mut imports = ImportSection::new();
        let mut globals = GlobalSection::new();
        let convention = Convention::declare_merged(&mut types, &mut imports, &mut globals);
        let support = SupportModule { convention: convention.with_scratch(Own::SCRATCH) };
        let slot_type = Convention::DECLARED_TYPES;
        types.ty().function([ValType::I32], [ValType::I32]);
        imports.import(RUNTIME_MODULE, "gcc_support_slot", EntityType::Function(slot_type));
        let entry_type = slot_type + 1;
        types.ty().function([ValType::I64, ValType::I64], [ValType::I64]);

        let mut declared = FunctionSection::new();
        let mut code = CodeSection::new();
        let mut exports = ExportSection::new();
        for (position, which) in (0..).zip(Support::ALL) {
            if let Some((params, rest)) = which.shape() {
                declared.function(convention.types.calls[params as usize]);
                code.function(&Self::call_bytecode(convention, params, rest));
                exports.export(&which.name(), ExportKind::Func, Self::SLOT_OF + 1 + position);
                continue;
            }
            let mut locals = Scratch::LOCALS.to_vec();
            locals.extend(LOCALS);
            let mut function = Function::new(locals);
            if which == Support::RunForms {
                declared.function(convention.types.calls[0]);
                support.run_forms(&mut function.instructions());
            } else {
                if Support::ENTRIES.contains(&which) {
                    declared.function(entry_type);
                    support.load(&mut function.instructions());
                } else {
                    declared.function(convention.types.resume);
                }
                support.emit(which, &mut function.instructions());
            }
            function.instructions().end();
            code.function(&function);
            exports.export(&which.name(), ExportKind::Func, Self::SLOT_OF + 1 + position);
        }

        let first = Self::SLOT_OF + 1 + Support::ALL.len() as u32;
        types.ty().function([ValType::I32], [ValType::I32]);
        declared.function(entry_type + 1);
        code.function(&Self::table_grow(convention.table));
        exports.export(TABLE_GROW, ExportKind::Func, first);
        types.ty().function([ValType::I32, ValType::I32], []);
        declared.function(entry_type + 2);
        code.function(&Self::table_copy(convention.table));
        exports.export(TABLE_COPY, ExportKind::Func, first + 1);

        let mut module = Module::new();
        module.section(&types).section(&imports).section(&declared).section(&globals).section(&exports).section(&code);
        module.finish()
    }

    /// Returns the function that grows the function table by its parameter. It returns the size before, or -1 if the table cannot grow.
    fn table_grow(table: u32) -> Function {
        let mut function = Function::new([]);
        function.instructions().ref_null(HeapType::FUNC).local_get(0).table_grow(table).end();
        function
    }

    /// Returns the function that puts the function of the slot in its second parameter into the slot in its first one too.
    fn table_copy(table: u32) -> Function {
        let mut function = Function::new([]);
        function.instructions().local_get(0).local_get(1).table_get(table).table_set(table).end();
        function
    }

    /// Returns the function for [`Support::call`] with `params` and `rest`. Compiled code calls it through the table slot of a bytecode function.
    fn call_bytecode(convention: Convention, params: u32, rest: bool) -> Function {
        let convention = convention.with_scratch(1 + params);
        let procedure = 1 + params + Scratch::COUNT;
        let mut locals = Scratch::LOCALS.to_vec();
        locals.push((1, ValType::I64));
        let mut function = Function::new(locals);
        let mut code = function.instructions();
        code.local_get(0).i32_const(params as i32).i32_const(i32::from(rest));
        for param in 1..CALLS as u32 {
            if param <= params {
                code.local_get(param);
            } else {
                code.i64_const(0);
            }
        }
        convention.call_runtime(&mut code, Control::CallBytecode);
        convention.interpreted(&mut code, procedure);
        code.end();
        function
    }

    /// Stores the addresses that the support functions use in their globals.
    ///
    /// Code runs only below an entry, so this is before every use of an address. `gch_init` may have moved the heap since the last entry,
    /// and an instance that got its memory from another one has no addresses yet. An entry runs it each time, so it leaves out the
    /// addresses of [`Convention::load`] that no support function uses.
    fn load(&self, code: &mut InstructionSink<'_>) {
        let paths = &self.convention.paths;
        for (import, global) in [(Import::HeapBase, paths.heap_base), (Import::StackWindow, paths.window), (Import::LastErrorAddr, paths.last_error)] {
            code.call(paths.imports[import as usize]).global_set(global);
        }
    }

    /// Stores the table slot of `which` in the `i64` local `slot`.
    fn slot_of(&self, code: &mut InstructionSink<'_>, which: Support, slot: u32) {
        code.i32_const(which as i32).call(Self::SLOT_OF).i64_extend_i32_u().local_set(slot);
    }

    fn memarg(&self, offset: u32) -> MemArg {
        MemArg { offset: u64::from(offset), align: 3, target: MemArgTarget::Memory(self.convention.paths.memory), ordering: None }
    }

    /// The memory argument of a `u32` at `offset`.
    fn word(&self, offset: u32) -> MemArg {
        MemArg { align: 2, ..self.memarg(offset) }
    }

    /// Pushes the window's address.
    fn window(&self, code: &mut InstructionSink<'_>) {
        code.global_get(self.convention.paths.window);
    }

    /// Restores the winders and the delimiter saved in the entry record at offset `record`.
    fn restore_entry(&self, code: &mut InstructionSink<'_>, record: u32) {
        self.window(code);
        self.convention.record_value(code, record, ENTRY_WINDERS);
        code.i64_store(self.memarg(WINDOW_WINDERS));
        self.restore_delimiter(code, record, ENTRY_DELIMITER);
    }

    /// Sets the window's delimiter to the one saved in slot `slot` of the record at offset `record`.
    fn restore_delimiter(&self, code: &mut InstructionSink<'_>, record: u32, slot: u32) {
        self.window(code);
        self.convention.record_value(code, record, slot);
        code.i32_wrap_i64().i32_store(self.word(WINDOW_DELIMITER));
    }

    /// Writes a delimiter record that holds the locals `values`, then the offset of the delimiter below it, and makes it the
    /// window's delimiter.
    fn push_delimiter(&self, code: &mut InstructionSink<'_>, convention: Convention, record: Record, values: &[u32]) {
        let below = convention.scratch.result;
        self.window(code);
        code.i64_load32_u(self.word(WINDOW_DELIMITER)).local_set(below);
        let mut held = values.to_vec();
        held.push(below);
        convention.push_record(code, record, &held);
        self.window(code);
        self.window(code);
        code.i32_load(self.word(WINDOW_FRAME)).i32_store(self.word(WINDOW_DELIMITER));
    }

    /// Lowers `sp` to the entry record for a return to the host. With `VALUES`, the values start at `sp`, where the host reads
    /// them before its next call into the runtime.
    fn leave_values(&self, code: &mut InstructionSink<'_>, own: Own) {
        self.convention.lower_sp_below(code, own.record, own.value);
        self.convention.lower_sp(code, own.record);
    }

    fn emit(&self, which: Support, code: &mut InstructionSink<'_>) {
        let convention = &self.convention;
        let own = Own::new();
        match which {
            // The parameters of an entry are its two values. The runtime has written the entry record.
            Support::EnterResume => {
                code.local_get(0).local_get(1);
                convention.control_call(code, Control::CoroutineHostResume);
            }
            Support::EnterRaiseIn => {
                code.local_get(0).local_get(1);
                convention.control_call(code, Control::CoroutineHostResumeError);
            }
            Support::EnterClose => {
                code.local_get(0).local_get(1);
                convention.control_call(code, Control::CoroutineClose);
            }
            // The procedure is below its arguments on the stack too, which keeps it until the call.
            Support::EnterCall => convention.call_with_pushed(code, 0, 1),
            Support::ContinueRun => convention.return_window_value(code),
            Support::ReturnToHost => {
                self.restore_entry(code, own.record);
                self.leave_values(code, own);
                code.local_get(own.value);
            }
            Support::RaiseToHost => {
                self.restore_entry(code, own.record);
                convention.lower_sp(code, own.record);
                self.window(code);
                code.local_get(own.value).i64_store(self.memarg(WINDOW_VALUE));
                code.global_get(convention.paths.last_error).i32_const(STATUS_RAISED);
                code.i32_store(MemArg { align: 2, ..self.memarg(0) });
                code.i64_const(SENTINEL);
            }
            Support::Start => {
                // The record stays as the coroutine's bottom record. The body's return finishes the coroutine.
                let address = convention.scratch.address;
                convention.record_value(code, own.record, START_BODY);
                code.local_set(own.first);
                self.window(code);
                code.i32_load(MemArg { align: 2, ..self.memarg(ragwort_wasm_layout::WINDOW_BASE) });
                code.local_get(own.record).i32_add().local_tee(address);
                code.local_get(address).i64_load(self.memarg(RECORD_LINK)).i64_const(i64::from(u32::MAX)).i64_and();
                self.slot_of(code, Support::Finish, own.slot);
                code.local_get(own.slot).i64_const(i64::from(RECORD_RESUME_SHIFT)).i64_shl().i64_or();
                code.i64_store(self.memarg(RECORD_LINK));
                self.window(code);
                code.local_get(own.record).i32_store(MemArg { align: 2, ..self.memarg(WINDOW_FRAME) });
                convention.call_with_values(code, own.first, own.value, 0);
            }
            Support::Finish => {
                code.local_get(own.value);
                convention.control_call(code, Control::CoroutineFinish);
            }
            Support::EscapeExit => {
                convention.record_value(code, own.record, ESCAPE_CONTINUATION);
                code.local_set(own.first);
                convention.lower_sp_below(code, own.record, own.value);
                code.local_get(own.first);
                convention.call_runtime(code, Control::EscapeDone);
                code.i32_const(0).i32_lt_s().if_(BlockType::Empty).i64_const(SENTINEL).return_().end();
                convention.return_value(code, own.value);
            }
            Support::Wind => {
                convention.record_value(code, own.record, WIND_JUMP);
                code.local_set(own.first);
                convention.record_value(code, own.record, WIND_WINDERS);
                code.local_set(own.second);
                convention.lower_sp(code, own.record);
                self.window(code);
                code.local_get(own.second).i64_store(self.memarg(WINDOW_WINDERS));
                code.local_get(own.first);
                convention.control_call(code, Control::Jump);
            }
            Support::Apply => self.apply(code, own),
            Support::YieldToHost => {
                self.restore_entry(code, own.record);
                self.leave_values(code, own);
                self.window(code);
                code.local_get(own.value).i64_store(self.memarg(WINDOW_VALUE));
                code.global_get(convention.paths.last_error).i32_const(STATUS_YIELDED);
                code.i32_store(MemArg { align: 2, ..self.memarg(0) });
                code.i64_const(SENTINEL);
            }
            Support::HostYieldToHost => {
                self.restore_entry(code, own.record);
                self.leave_values(code, own);
                self.window(code);
                code.local_get(own.value).i64_store(self.memarg(WINDOW_VALUE));
                code.global_get(convention.paths.last_error).i32_const(STATUS_HOST_YIELDED);
                code.i32_store(MemArg { align: 2, ..self.memarg(0) });
                code.i64_const(SENTINEL);
            }
            Support::NextForm => self.next_form(code, own),
            Support::Underflow => {
                code.local_get(own.record);
                convention.call_runtime(code, Control::Underflow);
                code.i32_const(0).i32_lt_s().if_(BlockType::Empty).i64_const(SENTINEL).return_().end();
                convention.return_value(code, own.value);
            }
            Support::Interpret => {
                code.local_get(own.record).local_get(own.value);
                convention.call_runtime(code, Control::Interpret);
                convention.interpreted(code, own.first);
            }
            // `SupportModule::bytes` emits the others with functions of their own, since they are no resume functions.
            _ => {
                code.unreachable();
            }
        }
    }

    /// Runs the forms of a load. Its one parameter is the closure, whose upvalue is the list of the forms.
    fn run_forms(&self, code: &mut InstructionSink<'_>) {
        let convention = self.convention.with_scratch(1);
        let forms = 1 + Scratch::COUNT;
        let winders = forms + 1;
        let slot = winders + 1;
        convention.paths.closure_item(code, 0, 0);
        code.local_set(forms);
        self.window(code);
        code.i64_load(self.memarg(WINDOW_WINDERS)).local_set(winders);
        self.push_form(code, convention, [forms, winders], slot);
        // The value of a load with no forms.
        code.i64_const(Value::VOID.to_bits() as i64).local_set(forms);
        convention.return_value(code, forms);
    }

    /// Goes on after a form returned: calls the next one above a form record of its own, or returns the last form's value.
    fn next_form(&self, code: &mut InstructionSink<'_>, own: Own) {
        let convention = &self.convention;
        let (forms, winders, form) = (own.first, own.second, own.packed);
        convention.record_value(code, own.record, FORM_REST);
        code.local_set(forms);
        convention.record_value(code, own.record, FORM_WINDERS);
        code.local_set(winders);
        self.window(code);
        code.local_get(winders).i64_store(self.memarg(WINDOW_WINDERS));
        self.restore_delimiter(code, own.record, FORM_DELIMITER);
        code.local_get(forms).i64_const(Value::NULL.to_bits() as i64).i64_eq().if_(BlockType::Empty);
        convention.lower_sp_below(code, own.record, own.value);
        convention.return_value(code, own.value);
        code.end();
        convention.paths.car(code, forms);
        code.local_set(form);
        convention.paths.cdr(code, forms);
        code.local_set(forms);
        convention.lower_sp(code, own.record);
        self.push_form(code, *convention, [forms, winders], own.slot);
        convention.call_procedure(code, form, &[], None);
    }

    /// Writes a form record that holds the locals `held`: the forms still to run, and the winders. Uses the `i64` local `slot`.
    fn push_form(&self, code: &mut InstructionSink<'_>, convention: Convention, held: [u32; 2], slot: u32) {
        self.slot_of(code, Support::NextForm, slot);
        let record = Record { resume: ResumeIndex::Local(slot), kind: RecordKind::Form, marked: true };
        self.push_delimiter(code, convention, record, &held);
    }

    /// Calls the procedure of an apply record with its list of arguments: a closure with as many as it takes as
    /// parameters, and the rest as a list when its last parameter takes them; a continuation by a throw of the arguments
    /// as its values.
    fn apply(&self, code: &mut InstructionSink<'_>, own: Own) {
        let convention = &self.convention;
        let paths = &convention.paths;
        let null = Value::NULL.to_bits() as i64;
        let unsupplied = Value::UNSUPPLIED.to_bits() as i64;
        convention.record_value(code, own.record, APPLY_PROCEDURE);
        code.local_set(own.first);
        convention.record_value(code, own.record, APPLY_ARGUMENTS);
        code.local_set(own.second);
        convention.lower_sp(code, own.record);
        code.loop_(BlockType::Empty);
        code.local_get(own.first).local_get(own.second);
        convention.call_runtime(code, Control::ApplyTarget);
        code.local_tee(own.packed).i64_const(0).i64_lt_s().if_(BlockType::Empty);
        code.local_get(own.packed).i64_const(-1).i64_eq().if_(BlockType::Empty);
        // A continuation receives one argument as its value, and any other count as that many values.
        convention.spread_values(code, &[own.second], own.value);
        convention.raise_on_error(code, own.value);
        code.local_get(own.first).local_get(own.value);
        convention.control_call(code, Control::Throw);
        code.end();
        code.i32_const(-1);
        convention.control_call(code, Control::RaiseFault);
        code.end();
        code.end();
        code.local_get(own.packed).i32_wrap_i64().local_set(own.target);
        code.local_get(own.packed).i64_const(APPLY_POSITIONAL_SHIFT).i64_shr_u().i64_const(0xff).i64_and().i32_wrap_i64();
        code.local_get(own.packed).i64_const(APPLY_LISTED).i64_and().i64_const(0).i64_ne().i32_add().local_set(own.count);
        for _ in 0..CALLS {
            code.block(BlockType::Empty);
        }
        code.local_get(own.count).br_table(0..CALLS as u32, CALLS as u32 - 1);
        for count in 0..CALLS {
            code.end();
            code.local_get(own.first);
            if count > 0 {
                for _ in 0..count - 1 {
                    code.local_get(own.second).i64_const(null).i64_eq();
                    code.if_(BlockType::Result(ValType::I64));
                    code.i64_const(unsupplied);
                    code.else_();
                    paths.car(code, own.second);
                    paths.cdr(code, own.second);
                    code.local_set(own.second);
                    code.end();
                }
                // The last parameter takes the others as a list, or the last positional argument (`UNSUPPLIED` if omitted).
                code.local_get(own.packed).i64_const(APPLY_LISTED).i64_and().i64_const(0).i64_ne();
                code.if_(BlockType::Result(ValType::I64));
                code.local_get(own.second);
                code.else_();
                code.local_get(own.second).i64_const(null).i64_eq();
                code.if_(BlockType::Result(ValType::I64));
                code.i64_const(unsupplied);
                code.else_();
                paths.car(code, own.second);
                code.end();
                code.end();
            }
            code.local_get(own.target).return_call_indirect(convention.table, convention.types.calls[count]);
        }
    }
}
