//! The support module: the resume functions that the runtime writes into records, the entry exports that a host calls to
//! run compiled code, and `continue_run`. A host instantiates it once for each runtime, before any compiled module, and
//! calls its `init`. See `docs/wasm-abi/coroutines-records-and-calls.md`, section 4.15.
//!
//! Its functions sit in the shared funcref table from its table base, in [`Support`] order. `init` tells the runtime that
//! base with `gc_set_support`.

use std::borrow::Cow;

use ragwort_common_types::gc::Value;
use ragwort_wasm_layout::{
    APPLY_ARGUMENTS, APPLY_PROCEDURE, ENTRY_DELIMITER, ENTRY_WINDERS, ERROR_SENTINEL, ESCAPE_CONTINUATION, FORM_DELIMITER, FORM_REST,
    FORM_WINDERS, RECORD_LINK,
    RECORD_RESUME_SHIFT, RecordKind,
    START_BODY, STATUS_HOST_YIELDED, STATUS_RAISED, STATUS_YIELDED, Support, WIND_JUMP, WIND_WINDERS, WINDOW_DELIMITER, WINDOW_FRAME, WINDOW_MARKS, WINDOW_VALUE,
    WINDOW_WINDERS,
};
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, ElementSection, Elements, ExportKind, ExportSection, Function, FunctionSection, GlobalSection,
    ImportSection, InstructionSink, MemArg, MemArgTarget, Module, TypeSection, ValType,
};

use crate::wasm::{CALLS, Control, Convention, Record, ResumeIndex, Scratch};

/// The result of a call that failed.
const SENTINEL: i64 = ERROR_SENTINEL as i64;

/// The funcref-table slots that the support module fills from its table base.
pub const SUPPORT_FUNCTIONS: u32 = Support::ALL.len() as u32;

/// The name of the export that enters compiled code with `count` arguments.
pub fn enter_name(count: usize) -> String {
    format!("enter_{count}")
}

/// Locals of a support function after its two parameters and the scratch locals.
const LOCALS: [(u32, ValType); 2] = [(3, ValType::I64), (2, ValType::I32)];

/// The bit of a result of `gc_apply_target` that says the callee's last parameter takes the other arguments as a list.
const APPLY_LISTED: i64 = 1 << 40;

/// Shift of the count of arguments that a callee takes as parameters, in a result of `gc_apply_target`.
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
    /// A result of `gc_apply_target`.
    packed: u32,
    target: u32,
    count: u32,
}

impl Own {
    /// The scratch locals start after the parameters.
    const SCRATCH: u32 = 2;

    fn new() -> Own {
        let after = Own::SCRATCH + Scratch::COUNT;
        Own { record: 0, value: 1, first: after, second: after + 1, packed: after + 2, target: after + 3, count: after + 4 }
    }
}

/// Emits the support module.
pub struct SupportModule {
    convention: Convention,
}

impl SupportModule {
    /// Returns the bytes of the support module.
    pub fn bytes() -> Vec<u8> {
        let mut types = TypeSection::new();
        let mut imports = ImportSection::new();
        let mut globals = GlobalSection::new();
        let convention = Convention::declare(&mut types, &mut imports, &mut globals);
        let support = SupportModule { convention: convention.with_scratch(Own::SCRATCH) };
        let first_type = Convention::DECLARED_TYPES;
        let first_function = Convention::IMPORTED_FUNCTIONS;
        // init, continue_run, then one entry for each count of arguments.
        types.ty().function([], [ValType::I32]);
        types.ty().function([], [ValType::I64]);
        for count in 0..CALLS {
            let mut params = vec![ValType::I32];
            params.extend(vec![ValType::I64; count + 1]);
            types.ty().function(params, [ValType::I64]);
        }
        // enter_resume(co, val, values_list), enter_raise_in(co, err), enter_close(co, renew), enter_apply(procedure, arguments).
        let ty_enter_resume = first_type + 2 + CALLS as u32;
        types.ty().function([ValType::I64, ValType::I64, ValType::I64], [ValType::I64]);
        let ty_enter_raise_in = ty_enter_resume + 1;
        types.ty().function([ValType::I64, ValType::I64], [ValType::I64]);

        let mut declared = FunctionSection::new();
        let mut code = CodeSection::new();
        let mut exports = ExportSection::new();
        let mut table = Vec::new();
        for (position, which) in (0..).zip(Support::ALL) {
            let mut locals = Scratch::LOCALS.to_vec();
            locals.extend(LOCALS);
            let mut function = Function::new(locals);
            if which == Support::RunForms {
                declared.function(convention.types.calls[0]);
                support.run_forms(&mut function.instructions());
            } else {
                declared.function(convention.types.resume);
                support.emit(which, &mut function.instructions());
            }
            function.instructions().end();
            code.function(&function);
            table.push(first_function + position);
        }
        let after = first_function + SUPPORT_FUNCTIONS;

        declared.function(first_type);
        let mut init = Function::new(Scratch::LOCALS);
        support.init(&mut init.instructions());
        init.instructions().end();
        code.function(&init);
        exports.export("init", ExportKind::Func, after);

        declared.function(first_type + 1);
        let mut continue_run = Function::new(Scratch::LOCALS);
        convention.with_scratch(0).return_window_value(&mut continue_run.instructions());
        continue_run.instructions().end();
        code.function(&continue_run);
        exports.export("continue_run", ExportKind::Func, after + 1);

        for count in 0..CALLS {
            declared.function(first_type + 2 + count as u32);
            let mut enter = Function::new(Scratch::LOCALS);
            support.enter(&mut enter.instructions(), count);
            enter.instructions().end();
            code.function(&enter);
            exports.export(&enter_name(count), ExportKind::Func, after + 2 + count as u32);
        }

        let next = after + 2 + CALLS as u32;
        declared.function(ty_enter_resume);
        let mut enter_resume = Function::new(Scratch::LOCALS);
        support.enter_resume(&mut enter_resume.instructions());
        enter_resume.instructions().end();
        code.function(&enter_resume);
        exports.export("enter_resume", ExportKind::Func, next);

        declared.function(ty_enter_raise_in);
        let mut enter_raise_in = Function::new(Scratch::LOCALS);
        support.enter_raise_in(&mut enter_raise_in.instructions());
        enter_raise_in.instructions().end();
        code.function(&enter_raise_in);
        exports.export("enter_raise_in", ExportKind::Func, next + 1);

        declared.function(ty_enter_raise_in);
        let mut enter_close = Function::new(Scratch::LOCALS);
        support.enter_close(&mut enter_close.instructions());
        enter_close.instructions().end();
        code.function(&enter_close);
        exports.export("enter_close", ExportKind::Func, next + 2);

        declared.function(ty_enter_raise_in);
        let mut enter_apply = Function::new(Scratch::LOCALS);
        support.enter_apply(&mut enter_apply.instructions());
        enter_apply.instructions().end();
        code.function(&enter_apply);
        exports.export("enter_apply", ExportKind::Func, next + 3);

        let mut elements = ElementSection::new();
        elements.active(Some(convention.table), &ConstExpr::global_get(convention.table_base), Elements::Functions(Cow::Owned(table)));
        let mut module = Module::new();
        module.section(&types).section(&imports).section(&declared).section(&globals).section(&exports).section(&elements).section(&code);
        module.finish()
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
                convention.table_index(code, Support::Finish as u32);
                code.i64_extend_i32_u().i64_const(i64::from(RECORD_RESUME_SHIFT)).i64_shl().i64_or();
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
            // `SupportModule::bytes` emits it with `run_forms`, as it is no resume function.
            Support::RunForms => {
                code.unreachable();
            }
        }
    }

    /// Runs the forms of a load. Its one parameter is the closure, whose upvalue is the list of the forms.
    fn run_forms(&self, code: &mut InstructionSink<'_>) {
        let convention = self.convention.with_scratch(1);
        let forms = 1 + Scratch::COUNT;
        let winders = forms + 1;
        convention.paths.closure_item(code, 0, 0);
        code.local_set(forms);
        self.window(code);
        code.i64_load(self.memarg(WINDOW_WINDERS)).local_set(winders);
        self.push_form(code, convention, forms, winders);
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
        self.push_form(code, *convention, forms, winders);
        convention.call_procedure(code, form, &[], None);
    }

    /// Writes a form record that holds the locals `forms`, the forms still to run, and `winders`.
    fn push_form(&self, code: &mut InstructionSink<'_>, convention: Convention, forms: u32, winders: u32) {
        let record = Record { resume: ResumeIndex::Known(Support::NextForm as u32), kind: RecordKind::Form, marked: true };
        self.push_delimiter(code, convention, record, &[forms, winders]);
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

    /// Loads the runtime's addresses, tells the runtime the table base, and returns whether the layout stamps match.
    fn init(&self, code: &mut InstructionSink<'_>) {
        let convention = self.convention.with_scratch(0);
        convention.load(code);
        code.global_get(convention.table_base);
        convention.call_runtime(code, Control::SetSupport);
        code.drop();
        convention.paths.stamp_matches(code);
    }

    /// Enters compiled code: `enter_n(function, this, arguments...)` calls funcref-table entry `function` with `this` and
    /// `n` arguments on top of a new entry record, and returns what it returns: a value, or `ERROR_SENTINEL` with the
    /// status in the last-error word.
    fn enter(&self, code: &mut InstructionSink<'_>, count: usize) {
        let convention = self.convention.with_scratch(count as u32 + 2);
        let winders = convention.scratch.value;
        self.window(code);
        code.i64_load(self.memarg(WINDOW_WINDERS)).local_set(winders);
        let record = Record { resume: ResumeIndex::Known(Support::ReturnToHost as u32), kind: RecordKind::Entry, marked: true };
        self.push_delimiter(code, convention, record, &[winders]);
        // The entered code starts with no marks and no winders of its own.
        let empty = Value::NULL.to_bits() as i64;
        self.window(code);
        code.i64_const(empty).i64_store(self.memarg(WINDOW_MARKS));
        self.window(code);
        code.i64_const(empty).i64_store(self.memarg(WINDOW_WINDERS));
        for argument in 1..=count as u32 + 1 {
            code.local_get(argument);
        }
        code.local_get(0).return_call_indirect(convention.table, convention.types.calls[count]);
    }

    /// Pushes an entry record saving the current winders and clears marks and winders for a host-entered run.
    fn push_entry(&self, code: &mut InstructionSink<'_>, convention: Convention, kind: RecordKind) {
        let winders = convention.scratch.value;
        self.window(code);
        code.i64_load(self.memarg(WINDOW_WINDERS)).local_set(winders);
        let record = Record { resume: ResumeIndex::Known(Support::ReturnToHost as u32), kind, marked: true };
        self.push_delimiter(code, convention, record, &[winders]);
        let empty = Value::NULL.to_bits() as i64;
        self.window(code);
        code.i64_const(empty).i64_store(self.memarg(WINDOW_MARKS));
        self.window(code);
        code.i64_const(empty).i64_store(self.memarg(WINDOW_WINDERS));
    }

    /// Enters coroutine `co` from the host: `enter_resume(co, val, values_list) -> i64`.
    fn enter_resume(&self, code: &mut InstructionSink<'_>) {
        let convention = self.convention.with_scratch(3);
        self.push_entry(code, convention, RecordKind::HostEntry);
        convention.is_values(code, 1);
        code.if_(BlockType::Empty);
        convention.spread_values(code, &[2], 1);
        code.local_get(1).i64_const(SENTINEL).i64_eq().if_(BlockType::Empty).i64_const(SENTINEL).return_().end();
        code.end();
        code.local_get(0).local_get(1);
        convention.control_call(code, Control::CoroutineHostResume);
    }

    /// Enters coroutine `co` from the host by raising `err`: `enter_raise_in(co, err) -> i64`.
    fn enter_raise_in(&self, code: &mut InstructionSink<'_>) {
        let convention = self.convention.with_scratch(2);
        self.push_entry(code, convention, RecordKind::HostEntry);
        code.local_get(0).local_get(1);
        convention.control_call(code, Control::CoroutineHostResumeError);
    }

    /// Closes coroutine `co` from the host, or resets it to procedure `renew` unless that is `#f`: `enter_close(co, renew) -> i64`.
    fn enter_close(&self, code: &mut InstructionSink<'_>) {
        let convention = self.convention.with_scratch(2);
        self.push_entry(code, convention, RecordKind::Entry);
        code.local_get(0).local_get(1);
        convention.control_call(code, Control::CoroutineClose);
    }

    /// Calls `procedure` from the host with the items of the list `arguments`: `enter_apply(procedure, arguments) -> i64`.
    fn enter_apply(&self, code: &mut InstructionSink<'_>) {
        let convention = self.convention.with_scratch(2);
        self.push_entry(code, convention, RecordKind::Entry);
        code.local_get(0).local_get(1);
        convention.control_call(code, Control::Apply);
    }
}
