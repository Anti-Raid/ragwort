//! Macros that a program defines. A macro's name is bound to a
//! transformer. A transformer is a procedure that takes the syntax object of a macro use and returns the syntax
//! to expand in its place. The expander runs transformers during expansion, in a machine of their own. A macro step flips a fresh scope on the
//! transformer's input and on its output, as a step of a built-in macro does.
//!
//! A running transformer does not call back into the expander. Each identifier in its input carries a value that
//! identifies its binding, and its patterns and templates are VM values. If a transformer raises a syntax error
//! and does not catch it, the expander reports bad syntax at the form that the error names.

use std::collections::HashSet;
use std::fmt;

use ragwort_compiler::front::{CompileError, Core};
use ragwort_compiler::Called;
use ragwort_common_types::gc::{OutOfMemory, Value};
use ragwort_common_types::pair::Pair;
use ragwort_common_types::syntax::{Syntax, SyntaxSpan};
use ragwort_common_core::objects::{self, BoxFields, Condition, ConditionFields};
use ragwort_common_core::equal::PER_FUEL;
use ragwort_common_core::Fault;

use crate::expander::engine::{Binding, Engine};
use crate::expander::scope::Op;
use crate::expander::tree::Stx;
use crate::expander::{ExpandError, ExpandErrorKind};

/// The units of work that looking at one procedure that a macro calls counts as. See [`ragwort_common_types::gc::Mutation::spend_work`].
const CALLED_WORK: u64 = 8;

impl<'a, 'gc, K: Copy + PartialEq + fmt::Debug> Engine<'a, 'gc, K> {
    /// Returns the identifier that the `define-syntax` form `form` binds, and the expression for its transformer.
    pub fn syntax_definition(&mut self, form: Stx) -> Result<(Stx, Stx), ExpandError> {
        match *self.proper(form)?.as_slice() {
            [_, id, expr] if self.is_id(id) => Ok((id, expr)),
            _ => Err(self.error(ExpandErrorKind::BadSyntax, form)),
        }
    }

    /// Compiles and runs `core`, the expansion of the transformer expression `expr` of a macro that the form `at`
    /// defines. Stores the resulting transformer in `macros` and returns its index.
    pub fn made_transformer(&mut self, core: &Core<'gc>, expr: Stx, at: Stx) -> Result<u32, ExpandError> {
        let transformer = self.run_core(core, expr, at)?;
        if !self.module.compiler().is_transformer(self.mc, transformer) {
            return Err(self.error(ExpandErrorKind::Transformer, at));
        }
        let macro_index = u32::try_from(self.macros.len()).map_err(|_| self.error(ExpandErrorKind::Transformer, at))?;
        self.macros.push(transformer);
        self.macro_names.push(None);
        self.macro_refs.push(Vec::new());
        let keeps_nothing = self.keeps_nothing(core);
        self.macro_keeps_nothing.push(keeps_nothing);
        Ok(macro_index)
    }

    /// Returns whether `core`, the expansion of a transformer expression, is a procedure that keeps nothing of what it gets, and neither do the compile-time procedures that it calls.
    fn keeps_nothing(&self, core: &Core<'gc>) -> bool {
        // Code that runs during expansion reads no variables of the module.
        let Some(callees) = core.keeps_nothing(self.mc).filter(|callees| callees.slots.is_empty()) else { return false };
        let mut todo = callees.boxes;
        let mut seen = HashSet::new();
        while let Some(cell) = todo.pop() {
            if !seen.insert(cell.to_bits()) {
                continue;
            }
            let Some(called) = self.compile_keeps_nothing.get(&cell.to_bits()) else { return false };
            // Many macros can call many procedures.
            if self.mc.spend_work(CALLED_WORK * (called.len() as u64 + 1)).is_err() {
                return false;
            }
            todo.extend(called);
        }
        true
    }

    /// Compiles and runs `core`, the expansion of `expr`, which is code of the form `at` that runs during expansion. Returns its value.
    pub fn run_core(&mut self, core: &Core<'gc>, expr: Stx, at: Stx) -> Result<Value<'gc>, ExpandError> {
        let thunk = ragwort_compiler::front::compile(self.mc, None, core, self.module.compiler()).map_err(|error| match error {
            // The transformer refers to a variable of the surrounding code, which does not exist yet.
            CompileError::Unbound(_) => self.error(ExpandErrorKind::Phase, expr),
            CompileError::OutOfMemory => self.error(OutOfMemory, at),
            _ => self.error(ExpandErrorKind::Transformer, at),
        })?;
        self.run(thunk, &[], at)
    }

    /// Binds `id` to a new compile-time variable and returns its index. The variable holds void until
    /// [`Engine::set_compile_time`] gives it a value. So a definition can refer to itself and to the ones bound with it.
    ///
    /// The module keeps a variable that the code names, so the module's other files can use it and the module can export it. `form`
    /// is the index of the top-level form that defines it.
    pub fn compile_time_variable(&mut self, id: Stx, form: u32) -> Result<u32, ExpandError> {
        let cell = Value::object(self.mc, objects::Box::new(self.mc, Value::VOID)?);
        let index = self.kept_compile_time(cell, false, id)?;
        self.bind(id, Binding::CompileTime(index))?;
        if self.tree.scopes_of(id)? == self.top {
            let name = self.tree.symbol(id).expect("only identifiers are bound").value(self.mc);
            self.module.define_compile_time(name, form, cell).map_err(|error| self.module_error(error, id))?;
        }
        Ok(index)
    }

    /// Sets compile-time variable `index` to `value`, the value of `core`.
    pub fn set_compile_time(&mut self, index: u32, core: &Core<'gc>, value: Value<'gc>) {
        let cell = self.compile_vars[index as usize].downcast::<objects::Box>(self.mc).expect("a compile-time variable is a box");
        cell.set_value(self.mc, value);
        if let Some(callees) = core.keeps_nothing(self.mc).filter(|callees| callees.slots.is_empty()) {
            let cell = Value::object(self.mc, cell);
            self.compile_keeps_nothing.insert(cell.to_bits(), callees.boxes);
            // The other files of the module and other modules only learn whether it keeps nothing, not what it calls.
            if self.keeps_nothing(core) {
                self.module.set_compile_time_keeps_nothing(cell);
            }
        }
    }

    /// Returns the box of compile-time variable `index` as a constant, for the code of the reference `id`. Fails with
    /// `ForSyntax` if that code runs at run time.
    pub fn compile_time_box(&mut self, index: u32, id: Stx) -> Result<Core<'gc>, ExpandError> {
        if !self.compile_time {
            return Err(self.error(ExpandErrorKind::ForSyntax, id));
        }
        Ok(Core::Quote(self.compile_vars[index as usize]))
    }

    /// Returns the box of compile-time variable `index` for the code of an assignment to `id`. Fails as
    /// [`Engine::compile_time_box`] does, and with `Immutable` if another module defines the variable: only the module that
    /// defines a variable assigns it.
    pub fn compile_time_box_to_assign(&mut self, index: u32, id: Stx) -> Result<Core<'gc>, ExpandError> {
        let cell = self.compile_time_box(index, id)?;
        if self.compile_imported[index as usize] {
            return Err(self.error(ExpandErrorKind::Immutable, id));
        }
        self.module.assign_compile_time();
        Ok(cell)
    }

    /// Expands `stx`, a use of the macro with index `macro_index`, by one step.
    pub fn expand_macro(&mut self, macro_index: u32, stx: Stx) -> Result<Stx, ExpandError> {
        let intro = self.tree.scopes.fresh()?;
        let input = self.tree.with(stx, intro, Op::Flip)?;
        // The transformer may keep a part of its input for a later macro use, which could not make the items anymore.
        let on_demand = self.macro_keeps_nothing[macro_index as usize] && !self.module.assigns_compile_time();
        let input = if on_demand {
            self.wrap_outside(input)?
        } else {
            self.wrap(input)?
        };
        let output = self.run(self.macros[macro_index as usize], &[input], stx)?;
        let output = self.unwrap(output, stx)?;
        Ok(self.tree.with(output, intro, Op::Flip)?)
    }

    /// Calls `procedure` with `args` and runs it to completion, for the macro use or
    /// definition `at`.
    pub fn run(&mut self, procedure: Value<'gc>, args: &[Value<'gc>], at: Stx) -> Result<Value<'gc>, ExpandError> {
        let mc = self.mc;
        // The transformer also draws on the work allowance of the load, which the host sets. So it gets no more fuel than
        // the allowance can pay for.
        let allowed = self.fuel.min(mc.work_left() / PER_FUEL);
        let mut left = allowed;
        let compiler = self.module.compiler();
        let result = match compiler.run(mc, procedure, args, &mut left, Some(self)) {
            Ok(Called::Returned(value)) => Ok(value),
            Ok(Called::Raised(raised)) => Err(self.raised(raised, at)),
            Err(fault) => Err(self.failed(fault, at)),
        };
        let used = allowed.saturating_sub(left);
        self.fuel -= used;
        if mc.spend_work(used.saturating_mul(PER_FUEL)).is_err() {
            return Err(self.error(ExpandErrorKind::MacroOutOfFuel, at));
        }
        result
    }

    /// Returns the error of a transformer for `at` that stopped with `fault`.
    pub fn failed(&self, fault: Fault, at: Stx) -> ExpandError {
        match fault {
            Fault::OutOfMemory => self.error(OutOfMemory, at),
            Fault::OutOfFuel => self.error(ExpandErrorKind::MacroOutOfFuel, at),
            _ => self.error(ExpandErrorKind::Transformer, at),
        }
    }

    /// Returns the error for a transformer for `at` that raised `raised`. A syntax error becomes `BadSyntax` at
    /// the span of its last irritant, which is the innermost form that it names. Any other value becomes `Transformer` at `at`.
    pub fn raised(&self, raised: Value<'gc>, at: Stx) -> ExpandError {
        let mc = self.mc;
        let Some(condition) = raised.downcast::<Condition>(mc).filter(|condition| condition.failure(mc).is_some_and(|failure| failure.fault == Fault::Syntax)) else {
            return self.error(ExpandErrorKind::Transformer, at);
        };
        let (mut form, mut rest) = (Value::VOID, condition.irritants(mc));
        while let Some(pair) = Pair::of(rest) {
            (form, rest) = (pair.head(mc), pair.tail(mc));
        }
        self.error_at(ExpandErrorKind::BadSyntax, self.span_of(form, at))
    }

    /// Returns the source span of the syntax object `value`. Returns the span of `at`, the macro use, if `value` is not a syntax object
    /// or is syntax of another source, such as a list that a template of a library's macro made.
    pub fn span_of(&self, value: Value<'gc>, at: Stx) -> SyntaxSpan<'gc> {
        let here = self.tree.span(at);
        let found = Syntax::of(value).map(|syntax| syntax.span(self.mc));
        found.filter(|span| span.source().is_some() && span.source() == here.source()).unwrap_or(here)
    }
}
