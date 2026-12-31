//! The operations that expand expressions of the front end's language.
//!
//! The engine does not know how a language's expressions are expanded. A front end says so by implementing [`Host`]. Every host then
//! has the operations of [`Expand`].

use std::fmt;
use std::ops::DerefMut;
use std::rc::Rc;

use ragwort_compiler::front::steps::{self, Step};
use ragwort_compiler::front::{Core, Lambda, Property, Prim, Var};
use ragwort_common_types::gc::Value;
use ragwort_common_types::syntax::SyntaxSpan;
use ragwort_common_core::syntax_case::SyntaxCase;
use ragwort_compiler::front::Request;
use ragwort_common_intrinsics::Intrinsic;

use crate::expander::case::local;
use crate::expander::engine::{Binding, Engine};
use crate::expander::scope::Op;
use crate::expander::tree::{Stx, View};
use crate::expander::{ExpandError, ExpandErrorKind};

/// The next step of expanding an expression. See [`steps`]. Each call produces a [`Core`] form. `H` is the front end's expander.
pub type Ex<'a, 'gc, H> = Step<'a, H, Call<'a, 'gc, H>, Core<'gc>, ExpandError>;

/// A call that the step driver runs for the expander.
pub enum Call<'a, 'gc, H> {
    /// Expands the expression.
    Expr(Stx),
    /// Runs the function, which returns the next step.
    Run(Work<'a, 'gc, H>),
}

/// A deferred part of an expansion: a function that takes the expander and returns the next step.
pub type Work<'a, 'gc, H> = Box<dyn FnOnce(&mut H) -> Result<Ex<'a, 'gc, H>, ExpandError> + 'a>;

/// A front end's expander: a type that holds an [`Engine`] and expands the expressions of its language.
pub trait Host<'a, 'gc: 'a>: DerefMut<Target = Engine<'a, 'gc, Self::Keyword>> + Sized + 'a {
    /// The language's keywords.
    type Keyword: Copy + PartialEq + fmt::Debug;

    /// Returns the first step of expanding the expression `stx`: the finished core form, or a request to expand parts of `stx` first.
    fn expand(&mut self, stx: Stx) -> Result<Ex<'a, 'gc, Self>, ExpandError>;

    /// Returns the first step of expanding an assignment of the expression `value` to the variable that the identifier `id` names.
    fn assign(&mut self, id: Stx, value: Stx) -> Result<Ex<'a, 'gc, Self>, ExpandError>;
}

/// The units of work that expanding one expression counts as. See [`Mutation::spend_work`](ragwort_common_types::gc::Mutation::spend_work).
const EXPAND_WORK: u64 = 8192;

/// The operations of the engine that expand expressions. Every [`Host`] has them.
pub trait Expand<'a, 'gc: 'a>: Host<'a, 'gc> {
    /// Expands the expression `stx` to a core form. The step driver keeps the pending continuations on a heap-allocated
    /// stack. So the native stack does not grow with the nesting depth of `stx`.
    fn expand_now(&mut self, stx: Stx) -> Result<Core<'gc>, ExpandError> {
        steps::run(self, Call::Expr(stx), Self::step)
    }

    /// Runs one call for the step driver. An error with an empty span, such as an out-of-memory error, gets the span of
    /// the expression being expanded.
    fn step(&mut self, call: Call<'a, 'gc, Self>) -> Result<Ex<'a, 'gc, Self>, ExpandError> {
        match call {
            Call::Expr(stx) => {
                // Each expression that is expanded counts as work, so the limit of a load bounds what its macros produce.
                if self.mc.spend_work(EXPAND_WORK).is_err() {
                    return Err(self.placed(ragwort_common_types::Error::OutOfWork.into(), stx));
                }
                let first = self.expand(stx).map_err(|error| self.placed(error, stx))?;
                if !self.core_has_properties() {
                    return Ok(first);
                }
                let expanded = Call::Run(Box::new(move |_: &mut Self| Ok(first)));
                Ok(Step::then(expanded, move |this: &mut Self, core| Ok(Step::Done(this.with_place(stx, core)))))
            }
            Call::Run(run) => run(self),
        }
    }

    /// Returns `core`, the expansion of `stx`, in a property with the place of `stx`. A procedure has its place already. An expression that a macro use expands to keeps its place if that
    /// is inside the use. Else it is from the macro's definition, and gets the place of the use, which is where the program can be changed.
    fn with_place(&self, stx: Stx, mut core: Core<'gc>) -> Core<'gc> {
        let span = self.tree.span(stx);
        match &mut core {
            Core::Lambda(_) | Core::CaseLambda(_) | Core::OptionalLambda(_) => return core,
            Core::Property(property) => {
                if self.is_from_elsewhere(property.span, span) {
                    property.span = span;
                }
                return core;
            }
            _ => {}
        }
        Core::Property(Box::new(Property { span, property: None, value: core }))
    }

    /// Returns whether an expression with the span `own` is from the definition of the macro whose use has the span `used`, and not from the use.
    fn is_from_elsewhere(&self, own: SyntaxSpan<'gc>, used: SyntaxSpan<'gc>) -> bool {
        let inside = own.source() == used.source() && used.start() <= own.start() && own.end() <= used.end();
        used.source().is_some() && !inside
    }

    /// Returns `made`, the expansion of the macro use `used`, with the place of `used` if it is from the macro's definition. For the forms of a module or a body, which are expanded
    /// before [`Expand::step`] sees them.
    fn at_use(&mut self, made: Stx, used: Stx) -> Result<Stx, ExpandError> {
        let span = self.tree.span(used);
        if !self.core_has_properties() || !self.is_from_elsewhere(self.tree.span(made), span) {
            return Ok(made);
        }
        let properties = self.tree.properties(made)?;
        let placed = match self.tree.view(made)? {
            View::List(items, tail) => self.tree.list(&items, tail, span)?,
            View::Vector(items) => self.tree.vector(&items, span)?,
            View::Datum(value) => self.tree.datum(value, span)?,
            View::Id => {
                let (Some(symbol), scopes) = (self.tree.symbol(made), self.tree.scopes_of(made)?) else { return Ok(made) };
                self.tree.id(symbol, scopes, span)?
            }
        };
        Ok(match properties {
            Some(_) => self.tree.with_properties(placed, properties)?,
            None => placed,
        })
    }

    /// Returns `core`, the expansion of `stx`, with `property`, which is data.
    fn marked(&self, stx: Stx, property: Value<'gc>, core: Core<'gc>) -> Core<'gc> {
        Core::Property(Box::new(Property { span: self.tree.span(stx), property: Some(property), value: core }))
    }

    /// Returns a step that expands the expression `stx` and passes the core form to `then`.
    fn expr(stx: Stx, then: impl FnOnce(&mut Self, Core<'gc>) -> Result<Ex<'a, 'gc, Self>, ExpandError> + 'a) -> Result<Ex<'a, 'gc, Self>, ExpandError> {
        Ok(Step::then(Call::Expr(stx), then))
    }

    /// Returns a step that expands each of `stxs` in order and passes the core forms to `then`.
    fn exprs(stxs: Vec<Stx>, then: impl FnOnce(&mut Self, Vec<Core<'gc>>) -> Result<Ex<'a, 'gc, Self>, ExpandError> + 'a) -> Result<Ex<'a, 'gc, Self>, ExpandError> {
        steps::all(stxs.into_iter().map(Call::Expr).collect(), then)
    }

    /// Creates the transformer of `form`, a `define-syntax` at the top level. Returns the identifier that `form` binds, and the index of the transformer.
    fn define_syntax_now(&mut self, form: Stx) -> Result<(Stx, u32), ExpandError> {
        let (id, expr) = self.syntax_definition(form)?;
        // The syntax quoted from here on belongs to this transformer. See `Engine::macro_refs`.
        let outer = std::mem::take(&mut self.quoted);
        self.in_transformer = true;
        let outer_time = std::mem::replace(&mut self.compile_time, true);
        let outer_local = self.start_local();
        let core = self.expand_now(expr);
        self.end_local(outer_local);
        self.compile_time = outer_time;
        self.in_transformer = false;
        let refers_to = std::mem::replace(&mut self.quoted, outer);
        let macro_index = self.made_transformer(&core?, expr, form)?;
        self.macro_refs[macro_index as usize] = refers_to;
        Ok((id, macro_index))
    }

    /// Expands `expr` as code that runs during expansion, then compiles and runs it for the form `at`. Sets the compile-time variable `variable` to its value, if there is one. A
    /// `define-for-syntax` definition and an expression of `begin-for-syntax` run this way.
    fn run_now(&mut self, expr: Stx, at: Stx, variable: Option<u32>) -> Result<(), ExpandError> {
        let outer = std::mem::take(&mut self.quoted);
        let outer_time = std::mem::replace(&mut self.compile_time, true);
        let outer_transformer = std::mem::replace(&mut self.in_transformer, true);
        let outer_local = self.start_local();
        let core = self.expand_now(expr);
        self.end_local(outer_local);
        self.in_transformer = outer_transformer;
        self.compile_time = outer_time;
        let quoted = std::mem::replace(&mut self.quoted, outer);
        self.module.compile_refers(quoted);
        let core = core?;
        let value = self.run_core(&core, expr, at)?;
        if let Some(variable) = variable {
            self.set_compile_time(variable, &core, value);
        }
        Ok(())
    }

    /// Expands `expr`, the transformer expression of a macro that the form `at` defines. Then compiles and runs
    /// the expansion, stores the transformer, and passes its index to `then`.
    fn transformer(&mut self, expr: Stx, at: Stx, then: impl FnOnce(&mut Self, u32) -> Result<Ex<'a, 'gc, Self>, ExpandError> + 'a) -> Result<Ex<'a, 'gc, Self>, ExpandError> {
        let outer = std::mem::take(&mut self.quoted);
        let outer_time = std::mem::replace(&mut self.compile_time, true);
        let outer_local = self.start_local();
        Self::expr(expr, move |this, core| {
            this.end_local(outer_local);
            this.compile_time = outer_time;
            let macro_index = this.made_transformer(&core, expr, at)?;
            // A macro defined in a body is used only in that body, so its templates do not leave the module. Inside the transformer of a top-level
            // macro, they are counted with that transformer.
            let inner = std::mem::replace(&mut this.quoted, outer);
            if this.in_transformer {
                this.quoted.extend(inner);
            }
            then(this, macro_index)
        })
    }

    /// Expands `(syntax-case input (literal ...) clause ...)`. A clause is `(pattern output)` or `(pattern
    /// fender output)`. The clauses are tried in order. The pattern variables of a clause are bound in its fender and its output.
    fn syntax_case(&mut self, input: Stx, literals: Stx, clauses: Vec<Stx>) -> Result<Ex<'a, 'gc, Self>, ExpandError> {
        let literals = self.proper(literals)?;
        if let Some(&bad) = literals.iter().find(|&&id| !self.is_id(id)) {
            return Err(self.error(ExpandErrorKind::BadSyntax, bad));
        }
        let var = self.fresh();
        let (literals, clauses): (Rc<[Stx]>, Rc<[Stx]>) = (literals.into(), clauses.into());
        Self::expr(input, move |_, value| {
            Ok(Step::then(Call::Run(Box::new(move |this: &mut Self| this.clauses(var, literals, clauses, 0))), move |_: &mut Self, clauses| Ok(Step::Done(Core::Let(vec![(var, value)], Box::new(clauses))))))
        })
    }

    /// Expands the clauses from index `at` on. Each clause is tried if the clauses before it do not match. If no clause matches, the code raises a syntax error with the input.
    fn clauses(&mut self, input: Var, literals: Rc<[Stx]>, clauses: Rc<[Stx]>, at: usize) -> Result<Ex<'a, 'gc, Self>, ExpandError> {
        let Some(&clause) = clauses.get(at) else {
            let error = Core::Intrinsic(Prim::Intrinsic(Intrinsic::MakeSyntaxError), vec![Core::Quote(Value::VOID), local(input)], None);
            return Ok(Step::Done(Core::Intrinsic(Prim::Request(Request::Raise), vec![error], None)));
        };
        let (pattern, fender, output) = match *self.proper(clause)?.as_slice() {
            [pattern, output] => (pattern, None, output),
            [pattern, fender, output] => (pattern, Some(fender), output),
            _ => return Err(self.error(ExpandErrorKind::BadSyntax, clause)),
        };
        let (mut vars, mut items) = (Vec::new(), Vec::new());
        let mut shape = self.pattern(pattern, &literals, &mut vars, &mut items)?;
        shape.vars = u32::try_from(vars.len()).expect("fewer than 2^32 variables");
        let pattern = Core::Quote(SyntaxCase(self.mc).pattern(shape, &items)?);
        let asked = Core::Intrinsic(Prim::Intrinsic(Intrinsic::SyntaxMatch), vec![pattern, local(input)], None);
        let scope = self.binding_scope()?;
        let ids = vars.iter().map(|&(id, _)| self.tree.with(id, scope, Op::Add)).collect::<Result<Vec<_>, _>>()?;
        self.distinct(&ids)?;
        let matched = self.fresh();
        let mut binds = Vec::with_capacity(ids.len());
        for (slot, (&id, &(_, depth))) in ids.iter().zip(&vars).enumerate() {
            let var = self.fresh();
            self.bind(id, Binding::Pattern { var, depth })?;
            let at = Core::Quote(Value::fixnum(slot as i64).expect("a fixnum"));
            binds.push((var, Core::Intrinsic(Prim::Intrinsic(Intrinsic::VectorRef), vec![local(matched), at], None)));
        }
        let output = self.tree.with(output, scope, Op::Add)?;
        let fender = fender.map(|fender| self.tree.with(fender, scope, Op::Add)).transpose()?;
        Ok(Step::then(Call::Run(Box::new(move |this: &mut Self| this.clauses(input, literals, clauses, at + 1))), move |_, next| {
            Self::expr(output, move |this, output| {
                let Some(fender) = fender else {
                    let body = Core::Let(binds, Box::new(output));
                    return Ok(Step::Done(Core::Let(vec![(matched, asked)], Box::new(Core::If(Box::new(local(matched)), Box::new(body), Box::new(next))))));
                };
                // The remaining clauses are tried if the fender fails or the pattern does not match. So their code goes into a thunk that both cases call.
                let retry = this.fresh();
                let thunk = Core::Lambda(Lambda { id: this.lambda_id(), params: Vec::new(), optional: 0, rest: None, body: Box::new(next), name: None, at: None });
                Self::expr(fender, move |_, fender| {
                    fn again<'gc>(retry: Var) -> Core<'gc> {
                        Core::App(Box::new(local(retry)), Vec::new(), None)
                    }
                    let body = Core::If(Box::new(fender), Box::new(output), Box::new(again(retry)));
                    let body = Core::Let(binds, Box::new(body));
                    let tried = Core::If(Box::new(local(matched)), Box::new(body), Box::new(again(retry)));
                    Ok(Step::Done(Core::Let(vec![(retry, thunk)], Box::new(Core::Let(vec![(matched, asked)], Box::new(tried))))))
                })
            })
        }))
    }
}

impl<'a, 'gc: 'a, H: Host<'a, 'gc>> Expand<'a, 'gc> for H {}
