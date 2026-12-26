//! The back end of the lite tier: a small bytecode that is ready to run as soon as it is written. See [`op`] for the operations. The
//! runtime has the loop that runs them.

mod emit;
pub mod op;
mod sites;

use ragwort_common_core::module::Modules;
use ragwort_common_core::objects::{Module, ModuleFields};
use ragwort_common_core::packed::{I24, Packed};
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::vector::Vectors;
use ragwort_wasm_layout::lite::{LiteBody, LiteClause};
use ragwort_wasm_layout::objects::{LiteClosure, LiteClosureFields, LiteCode, LiteCodeFields};

use crate::compiler::{Called, RuntimeAccess};
use crate::front::{CompileError, Compiled, Lowered, Made, MachineOp, Request, ir, module};
use crate::passes::{CompilerOptions, Pipeline, Prim};
use emit::{Constant, Function, ToLite};
use op::{Op, WANT_ALL, WANT_NONE};
use sites::SiteTable;

/// Compiles forms into [`LiteClosure`]s, which need no linking.
pub struct LiteCompiler<'r> {
    runtime: &'r dyn RuntimeAccess,
    pub(crate) options: CompilerOptions,
}

impl<'r> LiteCompiler<'r> {
    pub fn new(runtime: &'r dyn RuntimeAccess, options: CompilerOptions) -> Self {
        LiteCompiler { runtime, options }
    }

    /// Returns whether the tier has the primitive `prim`. A call of another one raises an error.
    pub(crate) fn supports(prim: Prim) -> bool {
        match prim {
            Prim::Request(request) => matches!(
                request,
                Request::Raise
                    | Request::RaiseAgain
                    | Request::Apply
                    | Request::Collect
                    | Request::Receive
                    | Request::Take
                    | Request::Resume
                    | Request::ResumeError
                    | Request::Yield
                    | Request::Close
                    | Request::Reset
                    | Request::Finally
                    | Request::DebugInfo
                    | Request::DebugTraceback
            ),
            Prim::Machine(op) => matches!(
                op,
                MachineOp::CaughtTrace
                    | MachineOp::ErrorObjectIrritants
                    | MachineOp::ErrorObjectTraceback
                    | MachineOp::ErrorObjectWho
                    | MachineOp::MakeCoroutine
                    | MachineOp::CoroutineState
                    | MachineOp::Running
                    | MachineOp::Winders
                    | MachineOp::SetWinders
                    | MachineOp::MakeWinder
            ),
            Prim::Host { .. } | Prim::Intrinsic(_) | Prim::Slot(..) | Prim::Values | Prim::Taken => true,
        }
    }

    pub(crate) fn compile<'id, 'gc>(
        &self,
        mc: &Mutation<'gc>,
        form: Lowered<'id, 'gc>,
        names: &mut ir::Origins<'gc>,
        unit: Option<&module::Unit<'_, 'gc>>,
    ) -> Result<Compiled<'gc>, CompileError> {
        let pipeline = Pipeline { runtime: self.runtime, options: self.options };
        let (emitted, snapshots) = pipeline.lower(mc, ToLite, form, names, unit)?;
        let module = match unit.and_then(module::Unit::module) {
            Some(module) => module,
            None => Self::no_module(mc).map_err(|_| CompileError::OutOfMemory)?,
        };
        // Compile-time code runs before the variables of its module exist. The loop relies on every slot being there.
        if emitted.slots > ModuleFields::items(module, mc).len() {
            return Err(CompileError::InvalidIrFound("a module variable in code that has no module"));
        }
        // The constants of all templates of the form are in one vector, which each function of the form holds.
        let mut constants = Vec::new();
        let mut templates = Vec::with_capacity(snapshots.len());
        for snapshot in snapshots {
            let mut inline = snapshot.inline;
            let mut pool = Vec::with_capacity(snapshot.constants.len());
            for constant in snapshot.constants {
                pool.push(u32::try_from(constants.len()).map_err(|_| CompileError::TooLarge)?);
                constants.push(constant);
            }
            if !pool.is_empty() {
                inline.pool = pool.into();
            }
            templates.push(Made { slot: snapshot.slot, inline, whole: snapshot.whole });
        }
        let thunk = Self::link(mc, module, &constants, emitted.functions, names)?;
        Ok(Compiled { thunk, templates })
    }

    /// Returns a module without variables, for code that belongs to none.
    fn no_module<'gc>(mc: &Mutation<'gc>) -> Result<Gc<'gc, Module>, ragwort_common_types::Error> {
        let name = Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), "<compile>")?;
        Ok(Modules(mc).make(name, &[])?)
    }

    /// Puts the functions of a form into the arena, and returns a closure of the first one.
    fn link<'gc>(
        mc: &Mutation<'gc>,
        module: Gc<'gc, Module>,
        templates: &[Value<'gc>],
        functions: Vec<Function<'gc>>,
        origins: &ir::Origins<'gc>,
    ) -> Result<Value<'gc>, CompileError> {
        let vectors = Vectors::new(mc);
        let templates = if templates.is_empty() {
            Value::FALSE
        } else {
            vectors.immutable_from_slice(templates).map_err(|_| CompileError::OutOfMemory)?.value(mc)
        };
        let mut codes: Vec<Option<Value<'gc>>> = vec![None; functions.len()];
        let mut first = None;
        // A function comes before the ones inside it, whose code it refers to, so the last one is made first.
        for (number, mut function) in functions.into_iter().enumerate().rev() {
            let mut sites = SiteTable::new(origins, function.lambda);
            function.body.sites = Some(sites.finish(mc, function.constants.len(), &function.sites)?);
            for value in sites.values {
                function.constants.push(Constant::Value(value));
            }
            let bytes = function.body.bytes();
            Pipeline::admit_bytes(mc, bytes, bytes)?;
            let body = mc.frozen_owning(function.body, bytes).map_err(|_| CompileError::OutOfMemory)?;
            let code = LiteCode::new(mc, Some(module), templates, body, function.constants.len(), Value::NULL).map_err(|_| CompileError::OutOfMemory)?;
            for (index, constant) in function.constants.into_iter().enumerate() {
                let value = match constant {
                    Constant::Value(value) => value,
                    Constant::Keys(keys) => vectors.immutable_from_slice(&keys).map_err(|_| CompileError::OutOfMemory)?.value(mc),
                    Constant::Code(inner) => codes.get(inner).copied().flatten().ok_or(CompileError::InvalidIrFound("a function that comes after its closure"))?,
                };
                code.items(mc).set(mc, index, value);
            }
            codes[number] = Some(Value::object(mc, code));
            first = Some(code);
        }
        let code = first.ok_or(CompileError::InvalidIrFound("a form without a function"))?;
        let closure = LiteClosure::new(mc, Some(code), 0, Value::NULL).map_err(|_| CompileError::OutOfMemory)?;
        Ok(Value::object(mc, closure))
    }

    pub(crate) fn run<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>], fuel: &mut u64) -> Result<Called<'gc>, ragwort_common_core::Fault> {
        self.runtime.run(mc, procedure, args, fuel)
    }

    pub(crate) fn is_transformer<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> bool {
        value.downcast::<LiteClosure>(mc).is_some()
    }

    /// Returns the procedure that calls each of `forms`, a list of procedures without parameters, and returns what the last one does.
    pub fn forms_procedure<'gc>(mc: &Mutation<'gc>, module: Gc<'gc, Module>, forms: Value<'gc>) -> Result<Value<'gc>, OutOfMemory> {
        // Register 0 holds the forms that are left, 1 the ones after the first of them, and 2 the called one. Register 3 is for its link.
        let mut ops = vec![Op::Constant { to: 0, index: 0 }.pack()];
        if forms == Value::NULL {
            ops = vec![Op::Constant { to: 0, index: 1 }.pack(), Op::Return { from: 0 }.pack()];
        } else {
            let back = I24::new(-7).ok_or_else(|| mc.out_of_memory())?;
            for op in [
                Op::Cdr { to: 1, from: 0 },
                Op::IsNull { to: 2, from: 1 },
                Op::JumpIfTrue { test: 2, offset: 4 },
                Op::Car { to: 2, from: 0 },
                Op::Call { base: 2, count: 0, want: WANT_NONE },
                Op::Move { to: 0, from: 1 },
                Op::Loop { offset: back },
                Op::Car { to: 2, from: 0 },
                // Not a tail call, which a traceback would show.
                Op::Call { base: 2, count: 0, want: WANT_ALL },
                Op::ReturnTop { base: 2 },
            ] {
                ops.push(op.pack());
            }
        }
        let clause = LiteClause { required: 0, optional: 0, rest: false, entry: 0 };
        let body = LiteBody { ops: ops.into(), clauses: [clause].into(), guards: [].into(), registers: 4, upvalues: 0, exact: 0, cells: [].into(), sites: None };
        let bytes = body.bytes();
        let code = LiteCode::new(mc, Some(module), Value::FALSE, mc.frozen_owning(body, bytes)?, 2, Value::VOID)?;
        code.items(mc).set(mc, 0, forms);
        Ok(Value::object(mc, LiteClosure::new(mc, Some(code), 0, Value::NULL)?))
    }

    /// Returns the constants of the inline templates of the form that made `procedure`, if it is of this tier.
    pub fn templates_of<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Value<'gc>> {
        Some(procedure.downcast::<LiteClosure>(mc)?.code(mc)?.templates(mc))
    }
}
