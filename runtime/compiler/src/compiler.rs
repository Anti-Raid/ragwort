//! [`Compiler`] compiles the forms of a load into program values, and runs the code that must run while a load compiles.

use std::cell::RefCell;

use ragwort_common_core::Fault;
use ragwort_common_core::host::HostDef;
use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::syntax::SyntaxItems;
use ragwort_wasm_layout::objects::{LiteCode, WasmCaseClosure, WasmClosure, WasmContinuation};

use crate::front::{CompileError, Compiled, Lowered, ir, module};
use crate::lite::{HotForm, LiteCompiler};
use crate::passes::{CompilerOptions, Pipeline};
use crate::wasm::codegen::{Builder, ProgramValue, code_cell, compile_form, fill_code_cell};
use ragwort_wasm_layout::lite::{LiteBody, LiteSlots};

/// The most bytes of code that the open module of a load holds outside the arena. Past them, the module is finished and the
/// next form starts a new one, so a large load keeps a bounded part of its code outside the arena and the rest in the arena.
const OPEN_MODULE_BYTES: usize = 256 << 10;

/// How a call of a procedure ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Called<'gc> {
    Returned(Value<'gc>),
    Raised(Value<'gc>),
}

/// What the compiler asks of the runtime that it is part of.
pub trait RuntimeAccess {
    /// Calls `procedure`, a closure or a program value whose module is finished, with `args`, and runs it to completion. Takes
    /// what it used from `fuel`. `items` makes the items of the unopened syntax objects in `args`, if there are any.
    fn run<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>], fuel: &mut u64, items: Option<&mut dyn SyntaxItems<'gc>>) -> Result<Called<'gc>, Fault>;

    /// Returns the program vector of the form that made `procedure`, or `None` if it has none. The constants of the inline
    /// template of `procedure` are items of it, where `compile_form` put them after the form's own constants.
    fn program_of<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Value<'gc>>;

    /// Returns `count` slots of the function table that follow each other, for the clauses of bytecode functions. Returns `None` if the table cannot
    /// grow.
    fn take_slots(&self, count: u32) -> Option<LiteSlots>;

    /// Makes calls through the slots of `body` run it. `body` must stay where it is until its slots are dropped with it.
    fn publish(&self, body: &LiteBody);
}

/// The compiler of a load, with the back end that makes and runs its code.
// A load makes one, so the size of the larger variant does not matter.
#[allow(clippy::large_enum_variant)]
pub enum Compiler<'r> {
    Wasm(WasmCompiler<'r>),
    Lite(LiteCompiler<'r>),
}

impl Compiler<'_> {
    /// Returns the options that the load compiles with.
    pub(crate) fn options(&self) -> CompilerOptions {
        match self {
            Compiler::Wasm(compiler) => compiler.options,
            Compiler::Lite(compiler) => compiler.options,
        }
    }

    /// Compiles `form` with lowering metadata `names` and optional module context `unit`.
    pub(crate) fn compile<'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        form: Lowered<'id, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError> {
        match self {
            Compiler::Wasm(compiler) => compiler.compile(mc, form, names, unit),
            Compiler::Lite(compiler) => compiler.compile(mc, form, names, unit),
        }
    }

    /// Runs `procedure` with `args` to completion: a macro transformer, or the thunk of a form that this compiler compiled. Takes
    /// what it used from `fuel`.
    pub fn run<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>], fuel: &mut u64, items: Option<&mut dyn SyntaxItems<'gc>>) -> Result<Called<'gc>, Fault> {
        match self {
            Compiler::Wasm(compiler) => compiler.run(mc, procedure, args, fuel, items),
            Compiler::Lite(compiler) => compiler.run(mc, procedure, args, fuel, items),
        }
    }

    /// Returns whether `value` is a procedure that the expander may call as a macro transformer.
    pub fn is_transformer<'gc>(&self, mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
        WasmCompiler::is_transformer(mc, value)
    }

    /// Returns whether this is the lite tier.
    pub fn is_lite(&self) -> bool {
        matches!(self, Compiler::Lite(_))
    }

    /// Makes the code of every form that this compiler compiled ready to run.
    pub fn finish(&self, mc: &Mutation<'_>) -> Result<(), CompileError> {
        match self {
            Compiler::Wasm(compiler) => compiler.finish(mc),
            Compiler::Lite(_) => Ok(()),
        }
    }

    /// Refunds what the compiler still has charged, for a load that ends without finishing.
    pub fn release(&self, mc: &Mutation<'_>) {
        match self {
            Compiler::Wasm(compiler) => compiler.release(mc),
            Compiler::Lite(_) => {}
        }
    }
}

/// Compiles forms into live [`ProgramValue`]s in the runtime's own arena, and runs compile-time expressions and macro
/// transformers through the runtime.
///
/// The forms that it compiles go into one module, the **open module**, until code must run, the module grows past 256 KiB
/// of code or it has no room for a form's imports: then the module is finished and the next form starts a new one. So the runtime forms of a load share
/// a few modules, while compile-time code, which runs as soon as it is compiled, finishes the module it is in. See
/// `docs/wasm-abi/compiled-programs-and-loading.md`, section 4.20.
pub struct WasmCompiler<'r> {
    runtime: &'r dyn RuntimeAccess,
    open: RefCell<OpenModule>,
    options: CompilerOptions,
}

impl<'r> WasmCompiler<'r> {
    /// Returns a compiler with no open module, which compiles with `options`.
    pub fn new(runtime: &'r dyn RuntimeAccess, options: CompilerOptions) -> Self {
        WasmCompiler { runtime, open: RefCell::new(OpenModule { builder: Builder::new(), cell: None, charged: 0 }), options }
    }

    /// Compiles `form` with lowering metadata `names` and optional module context `unit`, as the next form of the open module.
    fn compile<'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        form: Lowered<'id, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError> {
        let mut open = self.open.borrow_mut();
        let pipeline = Pipeline { runtime: self.runtime, options: self.options };
        let compiled = compile_form(mc, pipeline, form, names, unit, Some(&mut *open))?;
        open.charge(mc)?;
        if open.builder.code_bytes() >= OPEN_MODULE_BYTES {
            open.finish(mc)?;
        }
        Ok(compiled)
    }

    /// Compiles `functions`, which run as bytecode and belong to one module, as the next form of the open module. See [`HotForm::functions`].
    pub fn compile_running<'gc>(
        &self,
        mc: &Mutation<'gc>,
        functions: &[Gc<'gc, LiteCode>],
        hosts: &'static [&'static [HostDef]],
    ) -> Result<HotForm<'gc>, CompileError> {
        let mut open = self.open.borrow_mut();
        let form = HotForm::compile(mc, Pipeline { runtime: self.runtime, options: self.options }, functions, hosts, &mut open)?;
        open.charge(mc)?;
        Ok(form)
    }

    /// Runs `procedure` with `args` to completion: a macro transformer, or the thunk of a form that this compiler compiled, whose
    /// module it finishes first. Takes what it used from `fuel`.
    fn run<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>], fuel: &mut u64, items: Option<&mut dyn SyntaxItems<'gc>>) -> Result<Called<'gc>, Fault> {
        if ProgramValue::of(mc, procedure).is_some_and(|program| program.bytes(mc).is_none()) {
            self.finish(mc).map_err(|_| Fault::OutOfMemory)?;
        }
        self.runtime.run(mc, procedure, args, fuel, items)
    }

    /// Returns whether `value` is a procedure that the expander may call as a macro transformer.
    fn is_transformer<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
        value.downcast::<WasmClosure>(mc).is_some()
            || value.downcast::<WasmCaseClosure>(mc).is_some()
            || value.downcast::<WasmContinuation>(mc).is_some()
    }

    /// Finishes the open module, if it has forms, so every program value that this compiler made has its bytes.
    pub fn finish(&self, mc: &Mutation<'_>) -> Result<(), CompileError> {
        self.open.borrow_mut().finish(mc)
    }

    /// Refunds what the open module still has charged, for a load that ends without finishing it.
    pub fn release(&self, mc: &Mutation<'_>) {
        self.open.borrow_mut().refund(mc);
    }
}

/// The module that the forms compiled since the last one was finished share.
pub struct OpenModule {
    pub(crate) builder: Builder,
    /// The bits of the code cell that the forms' program values hold, or `None` before the first form. Raw bits are safe here
    /// because the runtime compiles in a mutation where nothing collects, and finishes the module before that mutation ends.
    cell: Option<u64>,
    /// The bytes of the builder charged against the arena's outside limit, refunded once the module is written into the arena.
    charged: usize,
}

impl OpenModule {
    /// Charges what the builder holds beyond what is charged already.
    fn charge(&mut self, mc: &Mutation<'_>) -> Result<(), CompileError> {
        let held = self.builder.held_bytes();
        if held > self.charged {
            mc.charge_outside(held - self.charged).map_err(|_| CompileError::OutOfMemory)?;
            self.charged = held;
        }
        Ok(())
    }

    /// Refunds the whole charge.
    fn refund(&mut self, mc: &Mutation<'_>) {
        mc.refund_outside(self.charged);
        self.charged = 0;
    }

    /// Returns the code cell ([`code_cell`]) that the program values of the module's forms hold, making one for its first form.
    pub(crate) fn cell<'gc>(&mut self, mc: &Mutation<'gc>) -> Result<Value<'gc>, CompileError> {
        if let Some(bits) = self.cell {
            return Ok(Value::from_bits(bits));
        }
        let cell = code_cell(mc)?;
        self.cell = Some(cell.to_bits());
        Ok(cell)
    }

    /// Writes the module and puts it into its code cell, then starts a new one. Does nothing without a form.
    pub(crate) fn finish(&mut self, mc: &Mutation<'_>) -> Result<(), CompileError> {
        let Some(cell) = self.cell.take() else { return Ok(()) };
        let builder = std::mem::take(&mut self.builder);
        let linked = builder.finish();
        // The bytes move into the arena, which charges them as it allocates.
        self.refund(mc);
        fill_code_cell(mc, Value::from_bits(cell), &linked.bytes, linked.table_size)
    }
}

/// The access to no runtime, for tests that only compile: it runs nothing and finds no procedure's constants.
#[cfg(test)]
pub(crate) struct NoRuntime;

#[cfg(test)]
impl RuntimeAccess for NoRuntime {
    fn run<'gc>(&self, _mc: &Mutation<'gc>, _procedure: Value<'gc>, _args: &[Value<'gc>], _fuel: &mut u64, _items: Option<&mut dyn SyntaxItems<'gc>>) -> Result<Called<'gc>, Fault> {
        Err(Fault::NotPending)
    }

    fn program_of<'gc>(&self, _mc: &Mutation<'gc>, _procedure: Value<'gc>) -> Option<Value<'gc>> {
        None
    }

    fn take_slots(&self, count: u32) -> Option<LiteSlots> {
        let _nothing_runs = count;
        Some(LiteSlots::NONE)
    }

    fn publish(&self, _body: &LiteBody) {}
}
