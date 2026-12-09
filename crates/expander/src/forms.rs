//! The core forms, which the expander of every language can expand.
//!
//! A language maps its keywords to core forms, such as Scheme's `rg/intr` to [`CoreForm::Intrinsic`]. The parts of a core form are
//! expressions of the language that the form is in.
//!
//! Each core form also has an internal name, such as `intrinsic`. A program cannot refer to a core form by that name. Only an identifier
//! that the expander makes with [`crate::engine::Engine::core_form_id`] refers to it.

use ragwort_front::steps::Step;
use ragwort_front::{Arg, CaseLambda, Core, Formal, Guard, Lambda, OptionalLambda, Prim, Var, keyword};
use ragwort_types::gc::Value;
use ragwort_vm_core::CoreIntrinsic;
use ragwort_types::symbol::Keyword;

use crate::engine::Binding;
use crate::expand::{Call, Ex, Expand, Host};
use crate::scope::{Op, Scope};
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

ragwort_types::named! {
    /// A core form. Each has an internal name, which [`Engine::core_form_id`](crate::engine::Engine::core_form_id) gives an identifier.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum CoreForm {
        Quote = "quote",
        If = "if",
        Let = "let",
        LetStar = "let*",
        Letrec = "letrec",
        Set = "set!",
        Lambda = "lambda",
        App = "app",
        /// `(rg/intr name arg ...)`: calls the intrinsic `name`, such as `car`. A request or a
        /// [compiler-only](ragwort_vm_core::CoreIntrinsic::is_compiler_only) intrinsic is unknown to it.
        Intrinsic = "intrinsic",
        /// `(rg/intr/apply name arg ... list)`: as `rg/intr`, with the elements of `list` as the last arguments.
        ApplyIntrinsic = "apply-intrinsic",
        /// `(rg/req name arg ...)`: makes the request `name`, such as `apply` or `call/cc`. An intrinsic is unknown to it.
        Request = "request",
        /// `(rg/req/apply name arg ... list)`: as `rg/req`, with the elements of `list` as the last arguments.
        ApplyRequest = "apply-request",
        /// A table of keys and values, which the reader writes for `{key value ...}`.
        Table = "table",
        /// A string joined from parts, which the reader writes for `#~"text {part}"`.
        Interpolate = "interpolate",
        /// `(rg/dot object name ...)`: reads a field of a table or a struct, and then a field of that, and so on. The reader writes it
        /// for `object.name`. See [`dot`].
        Dot = "dot",
        Loop = "loop",
        Block = "block",
        Break = "break",
        Continue = "continue",
        /// `(receive (var ...) producer body ...)`: binds each `var` to one of the values of `producer`. Unlike a lambda, its body
        /// can `break` and `continue`.
        Receive = "receive",
        Guard = "guard",
        Switch = "switch",
        /// A guard that records no traceback.
        GuardQuiet = "guard/no-traceback",
        Begin = "begin",
        CaseLambda = "case-lambda",
        Define = "define",
        DefineSyntax = "define-syntax",
        Struct = "struct",
        Enum = "enum",
        Require = "require",
        Provide = "provide",
        SyntaxCase = "syntax-case",
        Syntax = "syntax",
        SyntaxRules = "syntax-rules",
        /// `...` in a pattern or a template.
        Ellipsis = "...",
        /// `_` in a pattern.
        Underscore = "_",
    }
}

impl CoreForm {
    /// Returns the index of the form in [`CoreForm::ALL`].
    pub fn index(self) -> usize {
        Self::ALL.iter().position(|&form| form == self).expect("every form is in ALL")
    }
}

/// The expansion of the core forms. Every [`Host`] has it.
pub trait Forms<'a, 'gc: 'a>: Host<'a, 'gc> {
    /// Returns the first step of expanding `stx`, a use of the core form `form` as an expression. `items` are the items of `stx`,
    /// and `tail` is its tail if it is an improper list.
    fn core_form(&mut self, form: CoreForm, stx: Stx, items: Vec<Stx>, tail: Option<Stx>) -> Result<Ex<'a, 'gc, Self>, ExpandError> {
        if tail.is_some() {
            return Err(self.error(ExpandErrorKind::BadSyntax, stx));
        }
        match (form, &items[1..]) {
            (CoreForm::Quote, &[datum]) => Ok(Step::Done(Core::Quote(self.strip(datum)?))),
            (CoreForm::If, &[test, then, other]) => Self::exprs(vec![test, then, other], |_, parts| {
                let [test, then, other] = <[Core<'gc>; 3]>::try_from(parts).expect("three parts");
                Ok(Step::Done(Core::If(Box::new(test), Box::new(then), Box::new(other))))
            }),
            (CoreForm::Let | CoreForm::Letrec, &[binds, ref body @ ..]) => binding(self, form == CoreForm::Letrec, stx, binds, body.to_vec()),
            (CoreForm::LetStar, &[binds, ref body @ ..]) => sequential(self, stx, binds, body.to_vec()),
            (CoreForm::Set, &[name, value]) => {
                if let Some((object, names)) = dot_target(self, name)? {
                    return set_dot(self, stx, object, names, value);
                }
                if !self.is_id(name) {
                    return Err(self.error(ExpandErrorKind::BadSyntax, name));
                }
                self.assign(name, value)
            }
            (CoreForm::Dot, &[object, ref names @ ..]) => dot(self, stx, object, names.to_vec()),
            (CoreForm::Define | CoreForm::DefineSyntax | CoreForm::Struct | CoreForm::Enum | CoreForm::Require | CoreForm::Provide, _) => Err(self.error(ExpandErrorKind::Definition, stx)),
            (CoreForm::Lambda, &[formals, ref body @ ..]) => lambda(self, stx, formals, body.to_vec()),
            (CoreForm::App, &[callee, ref args @ ..]) if args.iter().any(|&arg| self.tree.keyword(arg).is_some()) => keyword_call(self, stx, callee, args.to_vec()),
            (CoreForm::App, &[callee, ref args @ ..]) => {
                let args = args.to_vec();
                Self::expr(callee, move |_, callee| Self::exprs(args, move |this, args| Ok(Step::Done(Core::App(Box::new(callee), args, this.position(stx))))))
            }
            (CoreForm::Intrinsic, &[name, ref args @ ..]) => intrinsic(self, stx, name, args.to_vec(), false, Primitives::Intrinsics),
            (CoreForm::Request, &[name, ref args @ ..]) => intrinsic(self, stx, name, args.to_vec(), false, Primitives::Requests),
            // `(table (key value ...))` makes a table of the keys and values, each of which is an expression. The reader writes `rg/table` for `{key value ...}`.
            (CoreForm::Table, &[entries]) => {
                let entries = self.proper(entries)?;
                if entries.len() % 2 != 0 {
                    return Err(self.error(ExpandErrorKind::BadSyntax, stx));
                }
                Self::exprs(entries, move |this, entries| Ok(Step::Done(Core::Intrinsic(Prim::Core(ragwort_vm_core::CoreIntrinsic::MakeTableOf), entries, this.position(stx)))))
            }
            // `(interpolate (part ...))` joins the parts into a string. Each part is an expression. The printer of the module's language writes
            // a part that is not a string. The reader writes it for `#~"text {part}"`.
            (CoreForm::Interpolate, &[parts]) => {
                let parts = self.proper(parts)?;
                let mc = self.mc;
                let printer = self.module.printer(mc)?;
                Self::exprs(parts, move |this, parts| {
                    let operands = std::iter::once(Core::Quote(printer)).chain(parts).collect();
                    Ok(Step::Done(Core::Intrinsic(Prim::Core(ragwort_vm_core::CoreIntrinsic::StringInterpolate), operands, this.position(stx))))
                })
            }
            (CoreForm::ApplyIntrinsic, &[name, ref args @ ..]) if !args.is_empty() => intrinsic(self, stx, name, args.to_vec(), true, Primitives::Intrinsics),
            (CoreForm::ApplyRequest, &[name, ref args @ ..]) if !args.is_empty() => intrinsic(self, stx, name, args.to_vec(), true, Primitives::Requests),
            // `(loop name ((var init) ...) body ...)` runs its body again and again. Each `var` starts bound to its `init`. `(break name)` leaves
            // the loop of that name. `(continue name value ...)` starts its next round with one value for each variable, and `(continue name)`
            // or the end of the body starts it with their current values.
            (CoreForm::Loop, &[name, binds, ref body @ ..]) if !body.is_empty() => looping(self, name, binds, body.to_vec()),
            // `(block name body ...)` evaluates its body once. `(break name value)` leaves the block of that name with the value.
            (CoreForm::Block, &[name, ref body @ ..]) if !body.is_empty() => {
                if !self.is_id(name) {
                    return Err(self.error(ExpandErrorKind::BadSyntax, name));
                }
                let label = self.fresh();
                let scope = self.tree.scopes.fresh()?;
                let name = self.tree.with(name, scope, Op::Add)?;
                self.bind_label(name, label)?;
                let body = self.scoped(body, scope)?;
                sequence(self, body, Wrap::Block(label))
            }
            (CoreForm::Receive, &[formals, producer, ref body @ ..]) if !body.is_empty() => receive(self, formals, producer, body.to_vec()),
            (CoreForm::Break, &[name, ref value @ ..]) if value.len() <= 1 => {
                let label = self.jump_label(name)?;
                let span = self.tree.span(stx);
                match *value {
                    [value] => Self::expr(value, move |_, value| Ok(Step::Done(Core::Break(label, Box::new(value), span)))),
                    _ => Ok(Step::Done(Core::Break(label, Box::new(Core::Quote(Value::VOID)), span))),
                }
            }
            (CoreForm::Continue, &[name, ref values @ ..]) => {
                let label = self.jump_label(name)?;
                let span = self.tree.span(stx);
                Self::exprs(values.to_vec(), move |_, values| Ok(Step::Done(Core::Continue(label, values, span))))
            }
            // `(guard name body handler)` evaluates `body`. If `body` raises a value, the guard evaluates `handler` instead, with `name` bound to the value.
            // `(guard/no-traceback name body handler)` does not record a traceback for a value it catches.
            (CoreForm::Guard | CoreForm::GuardQuiet, &[name, body, handler]) => {
                if !self.is_id(name) {
                    return Err(self.error(ExpandErrorKind::BadSyntax, name));
                }
                let scope = self.tree.scopes.fresh()?;
                let name = self.tree.with(name, scope, Op::Add)?;
                let [handler] = <[Stx; 1]>::try_from(self.scoped(&[handler], scope)?).expect("one handler");
                let traced = form == CoreForm::Guard;
                Self::expr(body, move |this, body| {
                    let var = this.local(name)?;
                    Self::expr(handler, move |_, handler| Ok(Step::Done(Core::Guard(Box::new(Guard { var, body, handler, traced })))))
                })
            }
            // `(switch index arm ... #:else default)` evaluates `index`. If it is the fixnum `k`, and there are more than `k` arms, the
            // switch evaluates arm `k`. Otherwise it evaluates `default`, which is `#<void>` if left out. It is a `Core::Switch`, which the
            // compiler always turns into a jump by a table.
            (CoreForm::Switch, &[index, ref rest @ ..]) => {
                let (arms, default) = match *rest {
                    [ref arms @ .., key, default] if is_else(self, key) => (arms.to_vec(), Some(default)),
                    _ => (rest.to_vec(), None),
                };
                if arms.is_empty() {
                    return Err(self.error(ExpandErrorKind::BadSyntax, stx));
                }
                if let Some(&bad) = arms.iter().find(|&&arm| self.tree.keyword(arm).is_some()) {
                    return Err(self.error(ExpandErrorKind::BadSyntax, bad));
                }
                let count = arms.len();
                let mut parts = vec![index];
                parts.extend(arms);
                parts.extend(default);
                Self::exprs(parts, move |_, mut parts| {
                    let given = parts.len() > count + 1;
                    let other = if given {
                        parts.pop().expect("a default")
                    } else {
                        Core::Quote(Value::VOID)
                    };
                    let arms = parts.split_off(1);
                    let index = parts.pop().expect("an index");
                    Ok(Step::Done(Core::Switch(Box::new(index), arms, Box::new(other))))
                })
            }
            (CoreForm::Begin, &[_, ..]) => sequence(self, items[1..].to_vec(), Wrap::None),
            (CoreForm::SyntaxCase, &[input, literals, ref clauses @ ..]) => self.syntax_case(input, literals, clauses.to_vec()),
            (CoreForm::Syntax, &[template]) => Ok(Step::Done(self.syntax(template)?)),
            (CoreForm::CaseLambda, clauses) => {
                let lambda = self.core_form_id(CoreForm::Lambda, stx)?;
                self.case_lambda(stx, clauses.to_vec(), lambda)
            }
            (CoreForm::SyntaxRules, &[literals, ref rules @ ..]) => Ok(Step::Tail(Call::Expr(syntax_rules(self, stx, literals, rules)?))),
            _ => Err(self.error(ExpandErrorKind::BadSyntax, stx)),
        }
    }

    /// Returns the first step of expanding the `case-lambda` form `stx`, whose clauses are `clauses`. A clause is `(formals body ...)`. It is expanded
    /// as the language's lambda with those formals and that body: `lambda` is the identifier of the language's lambda form.
    ///
    /// The result is a [`Core::CaseLambda`]. A clause whose formals have a default or a keyword is an error. A `case-lambda` without clauses
    /// is a procedure that refuses every call.
    fn case_lambda(&mut self, stx: Stx, clauses: Vec<Stx>, lambda: Stx) -> Result<Ex<'a, 'gc, Self>, ExpandError> {
        let mut lambdas = Vec::with_capacity(clauses.len());
        for &clause in &clauses {
            let parts = self.proper(clause)?;
            if parts.len() < 2 {
                return Err(self.error(ExpandErrorKind::BadSyntax, clause));
            }
            let span = self.tree.span(clause);
            lambdas.push(self.tree.list(&[&[lambda], parts.as_slice()].concat(), None, span)?);
        }
        Self::exprs(lambdas, move |this, mut expanded| {
            let mut plain = Vec::with_capacity(expanded.len());
            for (index, clause) in expanded.iter_mut().enumerate() {
                // A core form cannot be taken apart by value, so the lambda is swapped out of it.
                let empty = Lambda { id: 0, optional: 0, params: Vec::new(), rest: None, body: Box::new(Core::Quote(Value::VOID)), name: None, at: None };
                match clause {
                    Core::Lambda(found) if found.optional == 0 => plain.push(std::mem::replace(found, empty)),
                    _ => return Err(this.error(ExpandErrorKind::BadSyntax, clauses[index])),
                }
            }
            Ok(Step::Done(Core::CaseLambda(CaseLambda { id: this.lambda_id(), clauses: plain, name: None, at: this.position(stx) })))
        })
    }
}

impl<'a, 'gc: 'a, H: Host<'a, 'gc>> Forms<'a, 'gc> for H {}

/// What goes around the expression of a body.
enum Wrap<'gc> {
    None,
    /// A loop with its label and variables.
    Loop(Var, Vec<(Var, Core<'gc>)>),
    /// A `receive` of its variables and producer.
    Receive(Vec<Var>, Core<'gc>),
    Block(Var),
    /// A `let` of the bindings, or a `letrec` if the flag is set.
    Let(Vec<(Var, Core<'gc>)>, bool),
    /// Nested `let`s of one binding each, outermost first.
    Lets(Vec<(Var, Core<'gc>)>),
    /// A lambda with `params` positional parameters. `vars` holds them, followed by the rest parameter if there is one.
    Lambda { stx: Stx, vars: Vec<Var>, params: usize },
    OptionalLambda { stx: Stx, params: Vec<Formal<'gc>>, rest: Option<Var> },
}

/// Expands `stxs`, the expressions of a body, in order. Combines them into one expression, which has the value of the last, and puts `wrap` around it.
fn sequence<'a, 'gc: 'a, H: Host<'a, 'gc>>(_: &mut H, stxs: Vec<Stx>, wrap: Wrap<'gc>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    H::exprs(stxs, move |this, mut cores| {
        let last = cores.pop().expect("bodies aren't empty");
        // A single `let` binds the values of all the expressions before the last to unused variables, however many there are. The last expression is the `let`'s body.
        let body = if cores.is_empty() {
            last
        } else {
            let mut binds = Vec::with_capacity(cores.len());
            for core in cores {
                binds.push((this.fresh(), core));
            }
            Core::Let(binds, Box::new(last))
        };
        Ok(Step::Done(match wrap {
            Wrap::None => body,
            Wrap::Loop(label, binds) => Core::Loop(label, binds, Box::new(body)),
            Wrap::Receive(vars, producer) => Core::Receive(vars, Box::new(producer), Box::new(body)),
            Wrap::Block(label) => Core::Block(label, Box::new(body)),
            Wrap::Let(binds, true) => Core::Letrec(binds, Box::new(body)),
            Wrap::Let(binds, false) => Core::Let(binds, Box::new(body)),
            Wrap::Lets(mut lets) => {
                let mut core = body;
                while let Some(bind) = lets.pop() {
                    core = Core::Let(vec![bind], Box::new(core));
                }
                core
            }
            Wrap::Lambda { stx, mut vars, params } => {
                let rest = if vars.len() > params {
                    vars.pop()
                } else {
                    None
                };
                let id = this.lambda_id();
                Core::Lambda(Lambda { id, params: vars, optional: 0, rest, body: Box::new(body), name: None, at: this.position(stx) })
            }
            Wrap::OptionalLambda { stx, params, rest } => {
                let id = this.lambda_id();
                Core::OptionalLambda(OptionalLambda { id, params, rest, body: Box::new(body), name: None, at: this.position(stx) })
            }
        }))
    })
}

/// Allocates a local variable for each of `ids` and binds the identifier to it.
/// Returns whether `stx` is the keyword `#:else`.
fn is_else<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &H, stx: Stx) -> bool {
    let Some(keyword) = this.tree.keyword(stx) else { return false };
    let mc = this.mc;
    ragwort_types::string::chars(&ragwort_types::string::Strings::new(mc), keyword.symbol(mc).name(mc)).eq("else".chars())
}

fn locals<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, ids: &[Stx]) -> Result<Vec<Var>, ExpandError> {
    let mut vars = Vec::with_capacity(ids.len());
    for &id in ids {
        vars.push(this.local(id)?);
    }
    Ok(vars)
}

/// Expands a `let`, or a `letrec` if `recursive` is true.
fn binding<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, recursive: bool, stx: Stx, binds: Stx, body: Vec<Stx>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    if body.is_empty() {
        return Err(this.error(ExpandErrorKind::BadSyntax, stx));
    }
    let scope = this.tree.scopes.fresh()?;
    let (mut ids, mut inits) = (Vec::new(), Vec::new());
    for bind in this.proper(binds)? {
        let bind = this.proper(bind)?;
        let &[name, init] = bind.as_slice() else { return Err(this.error(ExpandErrorKind::BadSyntax, binds)) };
        if !this.is_id(name) {
            return Err(this.error(ExpandErrorKind::BadSyntax, name));
        }
        ids.push(this.tree.with(name, scope, Op::Add)?);
        inits.push(init);
    }
    this.distinct(&ids)?;
    let body = this.scoped(&body, scope)?;
    // The names of a `letrec` are in scope in its inits. The names of a `let` are in scope only in its body.
    if recursive {
        let vars = locals(this, &ids)?;
        let inits = this.scoped(&inits, scope)?;
        return H::exprs(inits, move |this, inits| sequence(this, body, Wrap::Let(vars.into_iter().zip(inits).collect(), true)));
    }
    H::exprs(inits, move |this, inits| {
        let vars = locals(this, &ids)?;
        sequence(this, body, Wrap::Let(vars.into_iter().zip(inits).collect(), false))
    })
}

/// Expands `(loop name ((var init) ...) body ...)`. The label and the variables share one scope, which the inits are outside.
fn looping<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, name: Stx, binds: Stx, body: Vec<Stx>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    if !this.is_id(name) {
        return Err(this.error(ExpandErrorKind::BadSyntax, name));
    }
    let label = this.fresh();
    let scope = this.tree.scopes.fresh()?;
    let name = this.tree.with(name, scope, Op::Add)?;
    this.bind_label(name, label)?;
    let (mut ids, mut inits) = (Vec::new(), Vec::new());
    for bind in this.proper(binds)? {
        let bind = this.proper(bind)?;
        let &[var, init] = bind.as_slice() else { return Err(this.error(ExpandErrorKind::BadSyntax, binds)) };
        if !this.is_id(var) {
            return Err(this.error(ExpandErrorKind::BadSyntax, var));
        }
        ids.push(this.tree.with(var, scope, Op::Add)?);
        inits.push(init);
    }
    this.distinct(&ids)?;
    let body = this.scoped(&body, scope)?;
    H::exprs(inits, move |this, inits| {
        let vars = locals(this, &ids)?;
        sequence(this, body, Wrap::Loop(label, vars.into_iter().zip(inits).collect()))
    })
}

/// Expands `(receive (var ...) producer body ...)`. The variables get a plain scope, not a lambda scope, so jumps in the body reach
/// the loops around it. The producer is outside that scope.
fn receive<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, formals: Stx, producer: Stx, body: Vec<Stx>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    let scope = this.tree.scopes.fresh()?;
    let mut ids = Vec::new();
    for var in this.proper(formals)? {
        if !this.is_id(var) {
            return Err(this.error(ExpandErrorKind::BadSyntax, var));
        }
        ids.push(this.tree.with(var, scope, Op::Add)?);
    }
    if ids.len() > MAX_RECEIVED {
        return Err(this.error(ExpandErrorKind::BadSyntax, formals));
    }
    this.distinct(&ids)?;
    let body = this.scoped(&body, scope)?;
    H::expr(producer, move |this, producer| {
        let vars = locals(this, &ids)?;
        sequence(this, body, Wrap::Receive(vars, producer))
    })
}

/// The most variables a `receive` binds. The VM takes up to this many values in registers.
pub const MAX_RECEIVED: usize = 8;

/// The state of expanding a `let*`. `left` holds the bindings that are not expanded yet. `scopes` holds the scope of each name bound so far, and `lets` holds the variable and the expanded init of each.
struct Sequential<'gc> {
    binds: Stx,
    left: std::vec::IntoIter<Stx>,
    scopes: Vec<Scope>,
    lets: Vec<(Var, Core<'gc>)>,
    body: Vec<Stx>,
}

/// Expands a `let*` to nested `let`s of one binding each, so each init can refer to the names bound before it.
fn sequential<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, stx: Stx, binds: Stx, body: Vec<Stx>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    if body.is_empty() {
        return Err(this.error(ExpandErrorKind::BadSyntax, stx));
    }
    let left = this.proper(binds)?.into_iter();
    sequential_from(this, Sequential { binds, left, scopes: Vec::new(), lets: Vec::new(), body })
}

fn sequential_from<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, mut sequential: Sequential<'gc>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    let Some(bind) = sequential.left.next() else {
        let mut body = sequential.body;
        for &scope in &sequential.scopes {
            body = this.scoped(&body, scope)?;
        }
        return sequence(this, body, Wrap::Lets(sequential.lets));
    };
    let bind = this.proper(bind)?;
    let &[name, init] = bind.as_slice() else { return Err(this.error(ExpandErrorKind::BadSyntax, sequential.binds)) };
    if !this.is_id(name) {
        return Err(this.error(ExpandErrorKind::BadSyntax, name));
    }
    let (mut name, mut init) = (name, init);
    for &scope in &sequential.scopes {
        name = this.tree.with(name, scope, Op::Add)?;
        init = this.tree.with(init, scope, Op::Add)?;
    }
    let scope = this.tree.scopes.fresh()?;
    let name = this.tree.with(name, scope, Op::Add)?;
    H::expr(init, move |this, init| {
        let var = this.local(name)?;
        sequential.scopes.push(scope);
        sequential.lets.push((var, init));
        sequential_from(this, sequential)
    })
}

/// The parsed formals of a `lambda`. `params`, `names` and `defaults` are parallel: entry `i`
/// describes parameter `i`, its name, and its default if it has one. `rest` is the rest parameter.
struct Formals<'gc> {
    params: Vec<keyword::Param<'gc>>,
    names: Vec<Stx>,
    defaults: Vec<Option<Stx>>,
    rest: Option<Stx>,
}

/// Parses `formals`, the parameter list of a `lambda`, which has the syntax of Racket's `lambda`. A parameter is a name or
/// `[name default]`, and a keyword may precede either. A rest parameter may follow a dot. If `formals` is a single name, that name is the rest parameter.
fn formals<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, formals: Stx) -> Result<Formals<'gc>, ExpandError> {
    let mut parsed = Formals { params: Vec::new(), names: Vec::new(), defaults: Vec::new(), rest: None };
    let items = match this.tree.view(formals)? {
        View::Id => {
            parsed.rest = Some(formals);
            return Ok(parsed);
        }
        View::List(items, tail) => {
            if let Some(tail) = tail {
                if !this.is_id(tail) {
                    return Err(this.error(ExpandErrorKind::BadSyntax, tail));
                }
                parsed.rest = Some(tail);
            }
            items
        }
        _ => return Err(this.error(ExpandErrorKind::BadSyntax, formals)),
    };
    let mut items = items.into_iter();
    while let Some(item) = items.next() {
        let keyword = this.tree.keyword(item);
        let at = if keyword.is_some() {
            items.next().ok_or_else(|| this.error(ExpandErrorKind::BadSyntax, item))?
        } else {
            item
        };
        let (name, default) = match this.tree.view(at)? {
            View::Id => (at, None),
            View::List(parts, None) => match *parts.as_slice() {
                // The reader turns `'a` into `(quote a)`, which is not a parameter named `quote`.
                [name, _] if this.is_id(name) && matches!(this.resolve(name)?, Binding::Core(_)) => return Err(this.error(ExpandErrorKind::BadSyntax, at)),
                [name, default] if this.is_id(name) => (name, Some(default)),
                [name, _] => return Err(this.error(ExpandErrorKind::BadSyntax, name)),
                _ => return Err(this.error(ExpandErrorKind::BadSyntax, at)),
            },
            _ => return Err(this.error(ExpandErrorKind::BadSyntax, at)),
        };
        if keyword.is_some() && parsed.params.iter().any(|param| param.keyword == keyword) {
            return Err(this.error(ExpandErrorKind::Duplicate, item));
        }
        // As in Racket, a required positional parameter can't follow an optional one.
        if keyword.is_none() && default.is_none() && parsed.params.iter().any(|param| param.keyword.is_none() && param.optional) {
            return Err(this.error(ExpandErrorKind::BadSyntax, at));
        }
        parsed.params.push(keyword::Param { keyword, optional: default.is_some() });
        parsed.names.push(name);
        parsed.defaults.push(default);
    }
    Ok(parsed)
}

/// Expands a `lambda`.
fn lambda<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, stx: Stx, written: Stx, body: Vec<Stx>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    if body.is_empty() {
        return Err(this.error(ExpandErrorKind::BadSyntax, stx));
    }
    let scope = this.lambda_scope()?;
    let written = this.tree.with(written, scope, Op::Add)?;
    let parsed = formals(this, written)?;
    let mut ids = parsed.names.clone();
    ids.extend(parsed.rest);
    this.distinct(&ids)?;
    let body = this.scoped(&body, scope)?;
    if parsed.params.iter().any(|param| param.keyword.is_some() || param.optional) {
        let params = Vec::with_capacity(parsed.names.len());
        return defaults(this, Optional { stx, formals: parsed, body, params, next: 0 });
    }
    let params = parsed.names.len();
    let vars = locals(this, &ids)?;
    sequence(this, body, Wrap::Lambda { stx, vars, params })
}

/// The state of expanding a `lambda` that has optional or keyword parameters. `params` holds the parameters bound so far, and `next` is the index of the next parameter to bind.
struct Optional<'gc> {
    stx: Stx,
    formals: Formals<'gc>,
    body: Vec<Stx>,
    params: Vec<Formal<'gc>>,
    next: usize,
}

/// Binds the remaining parameters of an optional lambda, then expands the body. A default is expanded before its parameter is bound, so it can refer only to earlier parameters.
fn defaults<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, mut optional: Optional<'gc>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    while let Some(&name) = optional.formals.names.get(optional.next) {
        let (keyword, default) = (optional.formals.params[optional.next].keyword, optional.formals.defaults[optional.next]);
        optional.next += 1;
        let Some(default) = default else {
            let var = this.local(name)?;
            optional.params.push(Formal { var, keyword, default: None });
            continue;
        };
        return H::expr(default, move |this, default| {
            let var = this.local(name)?;
            optional.params.push(Formal { var, keyword, default: Some(default) });
            defaults(this, optional)
        });
    }
    let rest = match optional.formals.rest {
        Some(name) => Some(this.local(name)?),
        None => None,
    };
    sequence(this, optional.body, Wrap::OptionalLambda { stx: optional.stx, params: optional.params, rest })
}

/// Expands an `app` of `callee` that has keyword arguments in `args` into a [`Core::KeywordApp`].
fn keyword_call<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, stx: Stx, callee: Stx, args: Vec<Stx>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    let (mut kinds, mut values): (Vec<Option<Keyword<'gc>>>, Vec<Stx>) = (Vec::new(), Vec::new());
    let mut items = args.into_iter();
    while let Some(arg) = items.next() {
        let Some(keyword) = this.tree.keyword(arg) else {
            kinds.push(None);
            values.push(arg);
            continue;
        };
        let value = items.next().ok_or_else(|| this.error(ExpandErrorKind::BadSyntax, arg))?;
        if kinds.contains(&Some(keyword)) {
            return Err(this.error(ExpandErrorKind::Duplicate, arg));
        }
        kinds.push(Some(keyword));
        values.push(value);
    }
    H::expr(callee, move |_, callee| {
        H::exprs(values, move |this, values| {
            let args = kinds.into_iter().zip(values).map(|(keyword, value)| Arg { keyword, value }).collect();
            Ok(Step::Done(Core::KeywordApp(Box::new(callee), args, this.position(stx))))
        })
    })
}

/// Expands an `intrinsic`, or an `apply-intrinsic` if `spread` is true. The argument count of
/// an `apply-intrinsic` is known only at run time, so it is not checked here.
/// Returns the object and the names of `target`, if it is a use of `dot`: the target of `(set! (dot object name ...) value)`.
fn dot_target<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, target: Stx) -> Result<Option<(Stx, Vec<Stx>)>, ExpandError> {
    let Some(head) = this.tree.first(target)? else { return Ok(None) };
    if !this.is_id(head) || this.resolve(head)? != Binding::Core(CoreForm::Dot) {
        return Ok(None);
    }
    dot_parts(this, target).map(Some)
}

/// Returns the object and the names of `target`, a use of `dot` or of a name for it.
pub fn dot_parts<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, target: Stx) -> Result<(Stx, Vec<Stx>), ExpandError> {
    let parts = this.proper(target)?;
    let Some((&object, names)) = parts[1..].split_first() else { return Err(this.error(ExpandErrorKind::BadSyntax, target)) };
    Ok((object, names.to_vec()))
}

/// Returns the field names of a use of `dot`, as symbols. Each must be an identifier, and there must be at least one.
fn field_names<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, stx: Stx, names: &[Stx]) -> Result<Vec<Value<'gc>>, ExpandError> {
    if names.is_empty() {
        return Err(this.error(ExpandErrorKind::BadSyntax, stx));
    }
    let mut symbols = Vec::with_capacity(names.len());
    for &name in names {
        let Some(symbol) = this.tree.symbol(name).filter(|_| this.is_id(name)) else { return Err(this.error(ExpandErrorKind::BadSyntax, name)) };
        symbols.push(symbol.value(this.mc));
    }
    Ok(symbols)
}

/// Returns the reads of `fields` one after another, starting from `object`. Each read passes the module's `owner` token.
fn reads<'gc>(object: Core<'gc>, fields: &[Value<'gc>], owner: Value<'gc>, position: Option<ragwort_front::Position<'gc>>) -> Core<'gc> {
    let mut read = object;
    for &field in fields {
        read = Core::Intrinsic(Prim::Core(ragwort_vm_core::CoreIntrinsic::DotRef), vec![read, Core::Quote(field), Core::Quote(owner)], position);
    }
    read
}

/// Expands `(dot object name ...)`, a use `stx` of the form. The names are field names, not variables:
///
/// - On a table, a name is a symbol key. A key that the table does not have reads as `#nil`.
/// - On a struct, a name is a field. A private field is read only in the module that declares it. A struct without the field raises
///   a `no-field` error.
///
/// `(dot user profile name)` reads `profile` of `user`, and then `name` of that.
pub fn dot<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, stx: Stx, object: Stx, names: Vec<Stx>) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    let fields = field_names(this, stx, &names)?;
    let mc = this.mc;
    let owner = this.module.owner(mc)?;
    H::expr(object, move |this, object| Ok(Step::Done(reads(object, &fields, owner, this.position(stx)))))
}

/// Expands `(set! (dot object name ...) value)`, the use `stx`: sets the last field to `value`. A table gets the key if it has none.
/// A struct's field must be mutable.
pub fn set_dot<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, stx: Stx, object: Stx, names: Vec<Stx>, value: Stx) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    let mut fields = field_names(this, stx, &names)?;
    let last = fields.pop().expect("a dot has a name");
    let mc = this.mc;
    let owner = this.module.owner(mc)?;
    H::exprs(vec![object, value], move |this, parts| {
        let [object, value] = <[Core<'gc>; 2]>::try_from(parts).expect("two parts");
        let position = this.position(stx);
        let target = reads(object, &fields, owner, position);
        Ok(Step::Done(Core::Intrinsic(Prim::Core(CoreIntrinsic::DotSet), vec![target, Core::Quote(last), Core::Quote(owner), value], position)))
    })
}

/// The primitives that a form can name.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Primitives {
    /// Intrinsics, for `rg/intr`.
    Intrinsics,
    /// Requests, for `rg/req`.
    Requests,
}

impl Primitives {
    /// Returns whether a form can name `prim`.
    fn names(self, prim: Prim) -> bool {
        matches!((self, prim), (Primitives::Intrinsics, Prim::Core(_) | Prim::Intrinsic(_)) | (Primitives::Requests, Prim::Request(_)))
    }

    /// Returns the error for a name that a form cannot name.
    fn unknown(self) -> ExpandErrorKind {
        match self {
            Primitives::Requests => ExpandErrorKind::UnknownRequest,
            Primitives::Intrinsics => ExpandErrorKind::UnknownIntrinsic,
        }
    }
}

/// Expands a call of the primitive `name`, for `rg/intr` and `rg/req` and the forms that apply them. `kinds` says what the form can name.
fn intrinsic<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, stx: Stx, name: Stx, args: Vec<Stx>, spread: bool, kinds: Primitives) -> Result<Ex<'a, 'gc, H>, ExpandError> {
    if !this.is_id(name) {
        return Err(this.error(ExpandErrorKind::BadSyntax, name));
    }
    let found = match this.primitive(name)? {
        Some(prim) => Some(prim),
        None => group_intrinsic(this, name)?,
    };
    let Some(prim) = found.filter(|&prim| kinds.names(prim)) else { return Err(this.error(kinds.unknown(), name)) };
    // A compiler-only intrinsic is unknown to every source. A form that needs one builds its call itself.
    let hidden = match prim {
        Prim::Core(found) => found.is_compiler_only(),
        Prim::Intrinsic(found) => found.def().is_compiler_only(),
        // Only the compiler makes this request. See `Request::Take`.
        Prim::Request(found) => found == ragwort_vm_core::Request::Take,
        _ => false,
    };
    if hidden {
        return Err(this.error(kinds.unknown(), name));
    }
    // A reply intrinsic's arguments are laid out like a call's, so they cannot be spread.
    if spread && let Prim::Intrinsic(intrinsic) = prim
        && intrinsic.def().calls()
    {
        return Err(this.error(ExpandErrorKind::BadSyntax, stx));
    }
    if spread {
        return H::exprs(args, move |this, args| Ok(Step::Done(Core::ApplyIntrinsic(prim, args, this.position(stx)))));
    }
    if let Some(expected) = prim.expected_arity()
        && !expected.takes(args.len())
    {
        return Err(this.error(ExpandErrorKind::Arity { expected, got: args.len() as u32 }, stx));
    }
    H::exprs(args, move |this, args| Ok(Step::Done(Core::Intrinsic(prim, args, this.position(stx)))))
}

/// Returns the intrinsic named by identifier `name` among the groups the module's code names. See [`ragwort_front::Callable`].
fn group_intrinsic<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, name: Stx) -> Result<Option<Prim>, ExpandError> {
    let text = this.text(name).expect("an identifier");
    match this.module.callable().find(&text) {
        Ok(found) => Ok(found.map(Prim::Intrinsic)),
        Err(group) => Err(this.error(ExpandErrorKind::MissingGroup { group }, name)),
    }
}

/// Rewrites `(syntax-rules (literal ...) ((keyword . pattern) template) ...)`, the form `stx`, to
/// `(lambda (x) (syntax-case x (literal ...) ((_ . pattern) (syntax template)) ...))` of core forms. The keyword of a rule is not matched.
fn syntax_rules<'a, 'gc: 'a, H: Host<'a, 'gc>>(this: &mut H, stx: Stx, literals: Stx, rules: &[Stx]) -> Result<Stx, ExpandError> {
    let span = this.tree.span(stx);
    let input = this.core_id("x", stx)?;
    let mut clauses = Vec::with_capacity(rules.len());
    for &rule in rules {
        let &[pattern, template] = this.proper(rule)?.as_slice() else { return Err(this.error(ExpandErrorKind::BadSyntax, rule)) };
        let View::List(items, tail) = this.tree.view(pattern)? else { return Err(this.error(ExpandErrorKind::BadSyntax, pattern)) };
        if items.is_empty() {
            return Err(this.error(ExpandErrorKind::BadSyntax, pattern));
        }
        let any = this.core_form_id(CoreForm::Underscore, pattern)?;
        let pattern_span = this.tree.span(pattern);
        let pattern = this.tree.list(&[&[any], &items[1..]].concat(), tail, pattern_span)?;
        let quote = this.core_form_id(CoreForm::Syntax, rule)?;
        let rule_span = this.tree.span(rule);
        let template = this.tree.list(&[quote, template], None, rule_span)?;
        clauses.push(this.tree.list(&[pattern, template], None, rule_span)?);
    }
    let case = this.core_form_id(CoreForm::SyntaxCase, stx)?;
    let case = this.tree.list(&[&[case, input, literals], clauses.as_slice()].concat(), None, span)?;
    let formals = this.tree.list(&[input], None, span)?;
    let lambda = this.core_form_id(CoreForm::Lambda, stx)?;
    Ok(this.tree.list(&[lambda, formals, case], None, span)?)
}
