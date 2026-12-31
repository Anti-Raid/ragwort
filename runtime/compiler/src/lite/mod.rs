//! The back end of the lite tier: a small bytecode that is ready to run as soon as it is written. See [`op`] for the operations. The
//! runtime has the loop that runs them.

mod chunk;
mod emit;
mod handover;
mod hot;
mod lift;
pub mod op;
mod sites;

use std::cell::RefCell;

use ragwort_common_core::module::Modules;
use ragwort_common_core::objects::{Module, ModuleFields};
use ragwort_common_core::packed::Packed;
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxItems;
use ragwort_common_types::vector::Vectors;
use ragwort_wasm_layout::lite::LiteBody;
use ragwort_wasm_layout::objects::{
    LiteCode, LiteCodeFields, WasmCaseClosure, WasmCaseClosureFields, WasmClauses, WasmClausesFields, WasmClosure, WasmClosureFields,
};

use crate::compiler::{Called, RuntimeAccess};
use crate::front::{CompileError, Compiled, Lowered, Made, ir, module};
use crate::passes::{CompilerOptions, Pipeline};
use chunk::OpenChunk;
use emit::{Constant, Function};
use op::Op;
pub(crate) use emit::ToLite;
pub use chunk::Chunk;
pub use handover::{Handovers, Held};
pub use hot::HotForm;
pub(crate) use lift::Lift;
use sites::SiteTable;

/// Compiles forms into closures of bytecode functions, which need no linking by the host.
pub struct LiteCompiler<'r> {
    runtime: &'r dyn RuntimeAccess,
    pub(crate) options: CompilerOptions,
    /// Whether functions can be compiled later. Without this, they are in no [`Chunk`].
    chunked: bool,
    chunk: RefCell<OpenChunk>,
}

impl<'r> LiteCompiler<'r> {
    pub fn new(runtime: &'r dyn RuntimeAccess, options: CompilerOptions, chunked: bool) -> Self {
        LiteCompiler { runtime, options, chunked, chunk: RefCell::default() }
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
        // Only code that runs while the program is compiled has no module.
        let chunked = self.chunked && unit.and_then(module::Unit::module).is_some();
        let thunk = self.link(mc, module, &constants, emitted.functions, names, chunked)?;
        Ok(Compiled { thunk, templates })
    }

    /// Returns a module without variables, for code that belongs to none.
    fn no_module<'gc>(mc: &Mutation<'gc>) -> Result<Gc<'gc, Module>, ragwort_common_types::Error> {
        let name = Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), "<compile>")?;
        Ok(Modules(mc).make(name, &[])?)
    }

    /// Puts the functions of a form into the arena, and returns a closure of the first one. With `chunked`, they are in a [`Chunk`].
    fn link<'gc>(
        &self,
        mc: &Mutation<'gc>,
        module: Gc<'gc, Module>,
        templates: &[Value<'gc>],
        mut functions: Vec<Function<'gc>>,
        origins: &ir::Origins<'gc>,
        chunked: bool,
    ) -> Result<Value<'gc>, CompileError> {
        let vectors = Vectors::new(mc);
        let templates = if templates.is_empty() {
            Value::FALSE
        } else {
            vectors.immutable_from_slice(templates).map_err(|_| CompileError::OutOfMemory)?.value(mc)
        };
        let mut clauses = 0;
        for function in &functions {
            // A function without clauses still has a slot, by which its closures are known.
            clauses += function.body.clauses.len().max(1);
        }
        // Those of the functions of one form follow each other.
        let mut slots = self.runtime.take_slots(u32::try_from(clauses).map_err(|_| CompileError::TooLarge)?).ok_or(CompileError::OutOfMemory)?;
        for function in &mut functions {
            function.body.slots = slots.split(function.body.clauses.len().max(1) as u32);
        }
        // The first function is the form's own code. It runs only once, so it is worth compiling only if it has a loop.
        let looping = functions.first().is_some_and(|form| form.body.ops.iter().any(|op| matches!(Op::unpack(*op), Some(Op::Loop { .. }))));
        let mut ops = 0;
        for (number, function) in functions.iter().enumerate() {
            if number > 0 || looping {
                ops += function.body.ops.len();
            }
        }
        let mut chunk = None;
        if ops > 0 && chunked {
            chunk = Some(self.chunk.borrow_mut().take(mc, ops)?);
        }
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
            let clauses = Self::clauses(mc, &function.body)?;
            let body = mc.frozen_owning(function.body, bytes).map_err(|_| CompileError::OutOfMemory)?;
            let own_chunk = chunk.filter(|_| number > 0 || looping).map_or(Value::FALSE, |chunk| chunk.value(mc));
            let code =
                LiteCode::new(mc, Some(module), templates, clauses, own_chunk, Value::FALSE, body, function.constants.len(), Value::NULL).map_err(|_| CompileError::OutOfMemory)?;
            if let Some(body) = code.body(mc) {
                self.runtime.publish(body);
            }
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
        if let Some(chunk) = chunk.filter(|_| looping) {
            chunk.add(mc, code)?;
        } else if let Some(chunk) = chunk {
            let constants = code.items(mc);
            for index in 0..constants.len() {
                if let Some(function) = constants.get(index).downcast::<LiteCode>(mc) {
                    chunk.add(mc, function)?;
                }
            }
        }
        Self::closure(mc, code).map_err(|_| CompileError::OutOfMemory)
    }

    /// Returns the clause table for the closures of a function with more than one clause.
    fn clauses<'gc>(mc: &Mutation<'gc>, body: &LiteBody) -> Result<Option<Gc<'gc, WasmClauses>>, CompileError> {
        if body.clauses.len() == 1 {
            return Ok(None);
        }
        let made = WasmClauses::new(mc, body.clauses.len(), 0).map_err(|_| CompileError::OutOfMemory)?;
        for (index, clause) in body.clauses.iter().enumerate() {
            made.items(mc).set(mc, index, index as u64 | u64::from(clause.arity()) << 32);
        }
        Ok(Some(made))
    }

    /// Makes a closure of the function `code`. Its upvalues are to be set before anything reads them.
    pub fn closure<'gc>(mc: &Mutation<'gc>, code: Gc<'gc, LiteCode>) -> Result<Value<'gc>, OutOfMemory> {
        let body = code.body(mc).ok_or_else(|| mc.out_of_memory())?;
        let upvalues = usize::from(body.upvalues);
        let (first, held) = (body.slots.first(), Value::object(mc, code));
        if let (None, [clause]) = (code.clauses(mc), &*body.clauses) {
            return Ok(Value::object(mc, WasmClosure::new(mc, first, clause.arity(), upvalues + 1, held)?));
        }
        Ok(Value::object(mc, WasmCaseClosure::new(mc, first, code.clauses(mc), upvalues + 1, held)?))
    }

    /// Returns the code of `procedure` if it is a closure of a bytecode function.
    pub fn code_of<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Gc<'gc, LiteCode>> {
        let last = if let Some(closure) = procedure.downcast::<WasmClosure>(mc) {
            let items = closure.items(mc);
            items.get(items.len().checked_sub(1)?)
        } else {
            let items = procedure.downcast::<WasmCaseClosure>(mc)?.items(mc);
            items.get(items.len().checked_sub(1)?)
        };
        // No program sees such a value, so it is no captured variable of compiled code.
        last.downcast::<LiteCode>(mc)
    }

    pub(crate) fn run<'gc>(&self, mc: &Mutation<'gc>, procedure: Value<'gc>, args: &[Value<'gc>], fuel: &mut u64, items: Option<&mut dyn SyntaxItems<'gc>>) -> Result<Called<'gc>, ragwort_common_core::Fault> {
        self.runtime.run(mc, procedure, args, fuel, items)
    }

    /// Returns the constants of the inline templates of the form that made `procedure`, if it is of this tier.
    pub fn templates_of<'gc>(mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Value<'gc>> {
        Some(Self::code_of(mc, procedure)?.templates(mc))
    }
}
