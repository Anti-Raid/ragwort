//! Built-in R7RS derived expression macros.
//!
//! Each macro rewrites a form into simpler syntax in one step for further expansion. Introduced
//! identifiers resolve to base bindings (unshadowable by macro input), and per-step scope flips
//! keep macro temporaries hygienic.

use std::collections::HashSet;

use ragwort_compiler::front::Core;
use ragwort_compiler::front::steps::{self, Step};
use ragwort_common_types::gc::Value;

use crate::expander::Expand;
use crate::expander::forms::CoreForm;

use crate::expand::{Aux, Binding, Ex, Expander, Keyword, Macro};
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

/// Tagged form inside a quasiquote template.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tag {
    Unquote,
    UnquoteSplicing,
    Quasiquote,
}

/// The bindings of a `with-syntax` in which each pattern is only a name.
pub(crate) struct PatternNames {
    names: Vec<Stx>,
    values: Vec<Stx>,
}

/// Trampoline step for [`Expander::quasi`] (see [`steps`]).
type Quasi<'a, 'gc> = Step<'a, Expander<'a, 'gc>, (Stx, usize), Option<Stx>, ExpandError>;

/// Accumulator for building a quasiquoted list or vector at nesting `depth`; `any` tracks whether any item is non-constant.
struct Built {
    template: Stx,
    depth: usize,
    /// Whether the template is a vector. A vector has no tail.
    vector: bool,
    items: Vec<Stx>,
    tail: Option<Stx>,
    built: Vec<Part>,
    any: bool,
}

/// Lowered representation of one item in a quasiquoted list or vector.
#[derive(Clone, Copy)]
enum Part {
    /// Constant item, quoted directly.
    Constant,
    /// Runtime expression constructing the item.
    Built(Stx),
    /// Operand of `unquote-splicing`, spliced via `append`.
    Spliced(Stx),
}

/// Mapping from Scheme procedure names used by built-in macros to their underlying intrinsic or request names.
const PRIMITIVES: [(&str, &str); 27] = [
    ("eq?", "eq?"),
    ("equal?", "equal?"),
    ("eqv?", "eqv?"),
    ("cons", "cons"),
    ("car", "car"),
    ("cdr", "cdr"),
    ("pair?", "pair?"),
    ("null?", "null?"),
    ("list?", "list?"),
    ("append", "append"),
    ("reverse", "reverse"),
    ("member", "member"),
    ("vector", "vector"),
    ("vector?", "vector?"),
    ("list->vector", "list->vector"),
    ("vector-ref", "vector-ref"),
    ("vector-length", "vector-length"),
    ("table-of-type?", "table-of-type?"),
    ("variant-index", "variant-index"),
    ("table-ref", "table-ref"),
    ("make-typed-table", "make-typed-table"),
    ("wrong-type", "wrong-type"),
    ("void", "void"),
    ("raise", "raise"),
    ("call-with-mark", "with-mark"),
    ("call/cc", "call/cc"),
    ("call/ec", "call/ec"),
];

impl<'a, 'gc> Expander<'a, 'gc> {
    pub(crate) fn derived(&mut self, kind: Macro, stx: Stx) -> Result<Stx, ExpandError> {
        let items = self.proper(stx)?;
        let args = &items[1..];
        match (kind, args) {
            (Macro::LetStar, &[binds, ref body @ ..]) if !body.is_empty() => {
                let binds = self.proper(binds)?;
                match binds.split_first() {
                    None => {
                        let none = self.list(&[], stx)?;
                        self.build(stx, "let", &[&[none], body])
                    }
                    Some((&first, rest)) => {
                        let rest = self.list(rest, stx)?;
                        let inner = self.build(stx, "let*", &[&[rest], body])?;
                        let first = self.list(&[first], stx)?;
                        self.build(stx, "let", &[&[first, inner]])
                    }
                }
            }
            (Macro::LetValues | Macro::LetStarValues, &[binds, ref body @ ..]) if !body.is_empty() => self.let_values(stx, kind == Macro::LetStarValues, binds, body),
            (Macro::DefineValues, &[formals, init]) => self.define_values(stx, formals, init),
            (Macro::And, []) => self.value(Value::TRUE, stx),
            (Macro::And | Macro::Or, &[expr]) => Ok(expr),
            // Preserve the first false value (`#f`, `#nil`, or `#none`) in a temporary, matching `or`.
            (Macro::And, &[expr, ref rest @ ..]) => {
                let temp = self.introduce("t", stx)?;
                let rest = self.build(stx, "and", &[rest])?;
                let test = self.build(stx, "if", &[&[temp, rest, temp]])?;
                self.with_temp(stx, temp, expr, test)
            }
            (Macro::Or, []) => self.value(Value::FALSE, stx),
            (Macro::Or, &[expr, ref rest @ ..]) => {
                let temp = self.introduce("t", stx)?;
                let rest = self.build(stx, "or", &[rest])?;
                let test = self.build(stx, "if", &[&[temp, temp, rest]])?;
                self.with_temp(stx, temp, expr, test)
            }
            (Macro::When, &[test, ref body @ ..]) if !body.is_empty() => {
                let body = self.build(stx, "begin", &[body])?;
                self.build(stx, "if", &[&[test, body]])
            }
            (Macro::Unless, &[test, ref body @ ..]) if !body.is_empty() => {
                let body = self.build(stx, "begin", &[body])?;
                let void = self.value(Value::VOID, stx)?;
                self.build(stx, "if", &[&[test, void, body]])
            }
            (Macro::Cond, clauses) => self.cond(stx, clauses),
            (Macro::Case, &[key, ref clauses @ ..]) => self.case(stx, key, clauses),
            (Macro::Do, &[specs, end, ref commands @ ..]) => self.do_loop(stx, specs, end, commands),
            (Macro::Guard, &[spec, ref body @ ..]) if !body.is_empty() => self.guard(stx, spec, body),
            (Macro::SyntaxRules, &[literals, ref rules @ ..]) if !self.is_id(literals) => self.syntax_rules(stx, literals, rules),
            // Custom ellipsis before the literals list is not yet supported.
            (Macro::SyntaxRules, &[ellipsis, ..]) => Err(self.error(ExpandErrorKind::Unsupported, ellipsis)),
            // Expands to `(define-syntax name (syntax-rules () ((name part ...) template)))`. The name in the rule is not matched.
            (Macro::DefineSyntaxRule, &[pattern, template]) => {
                let name = match self.engine.tree.view(pattern)? {
                    View::List(items, _) => items.first().copied().filter(|&name| self.is_id(name)),
                    _ => None,
                };
                let Some(name) = name else { return Err(self.error(ExpandErrorKind::BadSyntax, pattern)) };
                let (literals, rule) = (self.list(&[], stx)?, self.list(&[pattern, template], stx)?);
                let rules = self.build(stx, "syntax-rules", &[&[literals, rule]])?;
                self.build(stx, "define-syntax", &[&[name, rules]])
            }
            // Expands to `(syntax-case (list e ...) () ((pattern ...) (let () body ...)))`.
            (Macro::WithSyntax, &[binds, ref body @ ..]) if !body.is_empty() => {
                let (mut patterns, mut exprs) = (Vec::new(), Vec::new());
                for bind in self.proper(binds)? {
                    let &[pattern, expr] = self.proper(bind)?.as_slice() else { return Err(self.error(ExpandErrorKind::BadSyntax, bind)) };
                    patterns.push(pattern);
                    exprs.push(expr);
                }
                let (patterns, exprs) = (self.list(&patterns, stx)?, self.build(stx, "list", &[&exprs])?);
                let none = self.list(&[], stx)?;
                let body = self.build(stx, "let", &[&[none], body])?;
                let clause = self.list(&[patterns, body], stx)?;
                self.build(stx, "syntax-case", &[&[exprs, none, clause]])
            }
            // Expands to `(call-with-mark key value (lambda () body))`, keeping `body` in tail position.
            (Macro::WithMark, &[key, value, body]) => {
                let none = self.list(&[], stx)?;
                let thunk = self.build(stx, "lambda", &[&[none, body]])?;
                self.build(stx, "call-with-mark", &[&[key, value, thunk]])
            }
            // Expands `(let/cc k body ...)` to `(call/cc (lambda (k) body ...))` (likewise for `let/ec`).
            (Macro::LetCc | Macro::LetEc, &[name, ref body @ ..]) if !body.is_empty() && self.is_id(name) => {
                let formals = self.list(&[name], stx)?;
                let lambda = self.build(stx, "lambda", &[&[formals], body])?;
                let procedure = match kind {
                    Macro::LetEc => "call/ec",
                    _ => "call/cc",
                };
                self.build(stx, procedure, &[&[lambda]])
            }
            // Loop/block control forms lower directly to core forms so breaks/continues compile to jumps (breaking across a lambda is an error).
            (Macro::Block | Macro::Loop, &[name, ref body @ ..]) if !body.is_empty() => {
                let form = if kind == Macro::Loop {
                    CoreForm::Loop
                } else {
                    CoreForm::Block
                };
                let head = self.core_form_id(form, stx)?;
                self.list(&[&[head, name], body].concat(), stx)
            }
            (Macro::Break, &[_]) | (Macro::Break, &[_, _]) | (Macro::Continue, &[_, ..]) => {
                let form = if kind == Macro::Break {
                    CoreForm::Break
                } else {
                    CoreForm::Continue
                };
                let head = self.core_form_id(form, stx)?;
                self.list(&[&[head], args].concat(), stx)
            }
            (Macro::Receive, &[formals, producer, ref body @ ..]) if !body.is_empty() => self.receive(stx, formals, producer, body),
            // `rg/switch` lowers to a jump-table `switch`; `rg/guard` lowers to the core `guard` / `guard/no-traceback` form without re-raising.
            (Macro::RgSwitch, &[index, ref clauses @ ..]) => self.switch_form(stx, index, clauses),
            (Macro::RgGuard, &[var, body, handler]) => {
                let head = self.core_form_id(CoreForm::Guard, stx)?;
                self.list(&[head, var, body, handler], stx)
            }
            (Macro::RgGuard, &[var, option, body, handler]) if self.keyword_name(option).as_deref() == Some("no-traceback") => {
                let head = self.core_form_id(CoreForm::GuardQuiet, stx)?;
                self.list(&[head, var, body, handler], stx)
            }
            (Macro::Quasisyntax, &[template]) => self.quasisyntax(stx, template),
            (Macro::Quasiquote, &[template]) => match steps::run(self, (template, 0), Self::quasi)? {
                Some(built) => Ok(built),
                None => self.quoted(template, stx),
            },
            (Macro::CondExpand, clauses) => self.cond_expand(stx, clauses),
            (Macro::Features, []) => self.features(stx),
            (Macro::Match, &[expr, ref clauses @ ..]) => self.match_form(stx, expr, clauses),
            (Macro::StructCopy, &[name, expr, ref updates @ ..]) => self.struct_copy(stx, name, expr, updates),
            (Macro::NamedLet, &[name, binds, ref body @ ..]) => {
                let (vars, inits) = self.bindings_of(binds)?;
                let formals = self.list(&vars, stx)?;
                let lambda = self.build(stx, "lambda", &[&[formals], body])?;
                let bind = self.list(&[name, lambda], stx)?;
                let binds = self.list(&[bind], stx)?;
                let letrec = self.build(stx, "letrec", &[&[binds, name]])?;
                self.list(&[&[letrec], inits.as_slice()].concat(), stx)
            }
            _ => Err(self.error(ExpandErrorKind::BadSyntax, stx)),
        }
    }

    /// Builds a syntax form for `name` with the span of `at`, concatenating `parts`.
    /// Built-in [`PRIMITIVES`] lower directly to core forms so macros work without library imports.
    pub(crate) fn build(&mut self, at: Stx, name: &str, parts: &[&[Stx]]) -> Result<Stx, ExpandError> {
        let parts = parts.concat();
        match name {
            "list" => {
                let mut built = self.value(Value::NULL, at)?;
                for &part in parts.iter().rev() {
                    built = self.intrinsic(at, "cons", &[part, built])?;
                }
                Ok(built)
            }
            "error" => {
                let made = self.intrinsic(at, "make-error", &parts)?;
                self.intrinsic(at, "raise", &[made])
            }
            "call-with-values" => match *parts.as_slice() {
                [producer, consumer] => self.intrinsic(at, "receive", &[consumer, producer]),
                _ => Err(self.error(ExpandErrorKind::BadSyntax, at)),
            },
            _ => match PRIMITIVES.iter().find(|(procedure, _)| *procedure == name) {
                Some(&(_, primitive)) => self.intrinsic(at, primitive, &parts),
                None => {
                    let head = self.introduce(name, at)?;
                    self.list(&[&[head], parts.as_slice()].concat(), at)
                }
            },
        }
    }

    /// Builds an `(intrinsic name arg ...)` core form with the span of `at`.
    fn intrinsic(&mut self, at: Stx, name: &str, args: &[Stx]) -> Result<Stx, ExpandError> {
        let (form, name) = (self.core_form_id(CoreForm::Intrinsic, at)?, self.core_id(name, at)?);
        self.list(&[&[form, name], args].concat(), at)
    }

    pub(crate) fn list(&mut self, items: &[Stx], at: Stx) -> Result<Stx, ExpandError> {
        let span = self.engine.tree.span(at);
        Ok(self.engine.tree.list(items, None, span)?)
    }

    pub(crate) fn value(&mut self, value: Value<'gc>, at: Stx) -> Result<Stx, ExpandError> {
        let span = self.engine.tree.span(at);
        Ok(self.engine.tree.datum(value, span)?)
    }

    pub(crate) fn quoted(&mut self, datum: Stx, at: Stx) -> Result<Stx, ExpandError> {
        self.build(at, "quote", &[&[datum]])
    }

    /// Builds `(let ((temp value)) body)`.
    pub(crate) fn with_temp(&mut self, at: Stx, temp: Stx, value: Stx, body: Stx) -> Result<Stx, ExpandError> {
        let bind = self.list(&[temp, value], at)?;
        let binds = self.list(&[bind], at)?;
        self.build(at, "let", &[&[binds, body]])
    }

    /// Builds `(call-with-values (lambda () init) (lambda formals body ...))`.
    fn receiving(&mut self, at: Stx, formals: Stx, init: Stx, body: &[Stx]) -> Result<Stx, ExpandError> {
        // A fixed list of a few names uses the core `receive`, whose body can break and continue.
        if let View::List(vars, None) = self.engine.tree.view(formals)?
            && vars.len() <= crate::expander::forms::MAX_RECEIVED
        {
            return self.receive(at, formals, init, body);
        }
        let none = self.list(&[], at)?;
        let producer = self.build(at, "lambda", &[&[none, init]])?;
        let consumer = self.build(at, "lambda", &[&[formals], body])?;
        self.build(at, "call-with-values", &[&[producer, consumer]])
    }

    /// Builds the core `receive`. Its body goes in a `let` of no bindings, which allows definitions in it.
    fn receive(&mut self, at: Stx, formals: Stx, producer: Stx, body: &[Stx]) -> Result<Stx, ExpandError> {
        let none = self.list(&[], at)?;
        let body = self.build(at, "let", &[&[none], body])?;
        let head = self.core_form_id(CoreForm::Receive, at)?;
        self.list(&[head, formals, producer, body], at)
    }

    /// Replaces each formal in `formals` with a fresh temporary prefixed by `prefix` (preventing collisions across clauses), returning the rewritten formals and `(var, temp)` pairs.
    fn temporaries(&mut self, formals: Stx, prefix: usize) -> Result<(Stx, Vec<(Stx, Stx)>), ExpandError> {
        let (vars, tail) = match self.engine.tree.view(formals)? {
            View::Id => (Vec::new(), Some(formals)),
            View::List(vars, tail) => (vars, tail),
            _ => return Err(self.error(ExpandErrorKind::BadSyntax, formals)),
        };
        let mut pairs = Vec::with_capacity(vars.len() + 1);
        for (position, &var) in vars.iter().chain(&tail).enumerate() {
            if !self.is_id(var) {
                return Err(self.error(ExpandErrorKind::BadSyntax, var));
            }
            pairs.push((var, self.introduce(&format!("t{prefix}-{position}"), var)?));
        }
        let temps: Vec<Stx> = pairs.iter().map(|&(_, temp)| temp).collect();
        let span = self.engine.tree.span(formals);
        let shaped = match (tail, temps.split_last()) {
            (Some(_), Some((&last, []))) if vars.is_empty() => last,
            (Some(_), Some((&last, before))) => self.engine.tree.list(before, Some(last), span)?,
            _ => self.engine.tree.list(&temps, None, span)?,
        };
        Ok((shaped, pairs))
    }

    /// Expands `let-values` (parallel, binding via temporaries when multiple clauses exist) and `let*-values` (sequentially nested `call-with-values`).
    fn let_values(&mut self, stx: Stx, sequential: bool, binds: Stx, body: &[Stx]) -> Result<Stx, ExpandError> {
        let mut clauses = Vec::new();
        for bind in self.proper(binds)? {
            let &[formals, init] = self.proper(bind)?.as_slice() else { return Err(self.error(ExpandErrorKind::BadSyntax, bind)) };
            clauses.push((formals, init));
        }
        let none = self.list(&[], stx)?;
        match *clauses.as_slice() {
            [] => self.build(stx, "let", &[&[none], body]),
            [(formals, init)] => self.receiving(stx, formals, init, body),
            [(formals, init), ..] if sequential => {
                let mut rest = Vec::with_capacity(clauses.len() - 1);
                for &(formals, init) in &clauses[1..] {
                    rest.push(self.list(&[formals, init], stx)?);
                }
                let rest = self.list(&rest, stx)?;
                let inner = self.build(stx, "let*-values", &[&[rest], body])?;
                self.receiving(stx, formals, init, &[inner])
            }
            _ => {
                let (mut shaped, mut binds) = (Vec::with_capacity(clauses.len()), Vec::new());
                for (prefix, &(formals, _)) in clauses.iter().enumerate() {
                    let (formals, pairs) = self.temporaries(formals, prefix)?;
                    shaped.push(formals);
                    for (var, temp) in pairs {
                        binds.push(self.list(&[var, temp], stx)?);
                    }
                }
                let binds = self.list(&binds, stx)?;
                let mut inner = self.build(stx, "let", &[&[binds], body])?;
                for (&formals, &(_, init)) in shaped.iter().zip(&clauses).rev() {
                    inner = self.receiving(stx, formals, init, &[inner])?;
                }
                Ok(inner)
            }
        }
    }

    /// Expands `define-values` to `(begin (define var (void)) ... (call-with-values (lambda () init) (lambda temps (set! var temp) ... (void))))`.
    fn define_values(&mut self, stx: Stx, formals: Stx, init: Stx) -> Result<Stx, ExpandError> {
        let (shaped, pairs) = self.temporaries(formals, 0)?;
        let void = self.build(stx, "void", &[])?;
        let (mut forms, mut sets) = (Vec::with_capacity(pairs.len() + 1), Vec::with_capacity(pairs.len() + 1));
        for (var, temp) in pairs {
            forms.push(self.build(stx, "define", &[&[var, void]])?);
            sets.push(self.build(stx, "set!", &[&[var, temp]])?);
        }
        sets.push(void);
        forms.push(self.receiving(stx, shaped, init, &sets)?);
        self.build(stx, "begin", &[&forms])
    }

    /// Extracts `(vars, inits)` from a `((var init) ...)` binding list.
    fn bindings_of(&mut self, binds: Stx) -> Result<(Vec<Stx>, Vec<Stx>), ExpandError> {
        let mut vars = Vec::new();
        let mut inits = Vec::new();
        for bind in self.proper(binds)? {
            match *self.proper(bind)?.as_slice() {
                [var, init] if self.is_id(var) => {
                    vars.push(var);
                    inits.push(init);
                }
                _ => return Err(self.error(ExpandErrorKind::BadSyntax, bind)),
            }
        }
        Ok((vars, inits))
    }

    /// Expands `cond` one clause at a time into nested `if`/`or` forms.
    fn cond(&mut self, stx: Stx, clauses: &[Stx]) -> Result<Stx, ExpandError> {
        let Some((&clause, rest)) = clauses.split_first() else { return self.value(Value::VOID, stx) };
        let parts = self.proper(clause)?;
        let Some((&test, body)) = parts.split_first() else { return Err(self.error(ExpandErrorKind::BadSyntax, clause)) };
        if self.is_aux(test, Aux::Else)? {
            if !rest.is_empty() || body.is_empty() {
                return Err(self.error(ExpandErrorKind::BadSyntax, clause));
            }
            return self.build(clause, "begin", &[body]);
        }
        let more = self.build(stx, "cond", &[rest])?;
        match *body {
            [] => self.build(clause, "or", &[&[test, more]]),
            [arrow, receiver] if self.is_aux(arrow, Aux::Arrow)? => {
                let temp = self.introduce("t", clause)?;
                let call = self.list(&[receiver, temp], clause)?;
                let test_t = self.build(clause, "if", &[&[temp, call, more]])?;
                self.with_temp(clause, temp, test, test_t)
            }
            [first, ..] if self.is_aux(first, Aux::Arrow)? => Err(self.error(ExpandErrorKind::BadSyntax, clause)),
            _ => {
                let body = self.build(clause, "begin", &[body])?;
                self.build(clause, "if", &[&[test, body, more]])
            }
        }
    }

    /// Expands `syntax-rules` into `(lambda (x) (syntax-case x (literal ...) ((_ . pattern) (syntax template)) ...))`, ignoring each rule's leading keyword.
    fn syntax_rules(&mut self, stx: Stx, literals: Stx, rules: &[Stx]) -> Result<Stx, ExpandError> {
        let input = self.introduce("x", stx)?;
        let mut clauses = Vec::with_capacity(rules.len());
        for &rule in rules {
            let &[pattern, template] = self.proper(rule)?.as_slice() else { return Err(self.error(ExpandErrorKind::BadSyntax, rule)) };
            let View::List(items, tail) = self.engine.tree.view(pattern)? else { return Err(self.error(ExpandErrorKind::BadSyntax, pattern)) };
            if items.is_empty() {
                return Err(self.error(ExpandErrorKind::BadSyntax, pattern));
            }
            let any = self.introduce("_", pattern)?;
            let span = self.engine.tree.span(pattern);
            let pattern = self.engine.tree.list(&[&[any], &items[1..]].concat(), tail, span)?;
            let template = self.build(rule, "syntax", &[&[template]])?;
            clauses.push(self.list(&[pattern, template], rule)?);
        }
        let case = self.build(stx, "syntax-case", &[&[input, literals], &clauses])?;
        let formals = self.list(&[input], stx)?;
        self.build(stx, "lambda", &[&[formals, case]])
    }

    /// Expands `guard` to `(guard var (let () body ...) (cond clause ... (else (raise var))))`, appending a re-raising `else` if omitted.
    /// `#:no-traceback` selects `guard/no-traceback`. Without it, the `else` that is appended passes on the calls that led to the first
    /// raise, which a hidden variable of the handler holds.
    fn guard(&mut self, stx: Stx, spec: Stx, body: &[Stx]) -> Result<Stx, ExpandError> {
        let parts = self.proper(spec)?;
        let Some((&var, clauses)) = parts.split_first().filter(|(var, _)| self.is_id(**var)) else {
            return Err(self.error(ExpandErrorKind::BadSyntax, spec));
        };
        let quiet = clauses.first().is_some_and(|&option| self.keyword_name(option).as_deref() == Some("no-traceback"));
        let mut clauses = if quiet {
            clauses[1..].to_vec()
        } else {
            clauses.to_vec()
        };
        let has_else = match clauses.last() {
            Some(&last) => match self.proper(last)?.first() {
                Some(&head) => self.is_aux(head, Aux::Else)?,
                None => false,
            },
            None => false,
        };
        let mut trace = None;
        if !has_else {
            let otherwise = self.introduce("else", stx)?;
            let again = if quiet {
                self.build(stx, "raise", &[&[var]])?
            } else {
                let calls = self.introduce("calls", stx)?;
                trace = Some(calls);
                let raise = self.core_form_id(CoreForm::RaiseAgain, stx)?;
                self.list(&[raise, var, calls], stx)?
            };
            clauses.push(self.list(&[otherwise, again], stx)?);
        }
        let none = self.list(&[], stx)?;
        let body = self.build(stx, "let", &[&[none], body])?;
        let mut handler = self.build(stx, "cond", &[&clauses])?;
        if let Some(calls) = trace {
            let caught = self.core_form_id(CoreForm::CaughtTrace, stx)?;
            let caught = self.list(&[caught], stx)?;
            handler = self.with_temp(stx, calls, caught, handler)?;
        }
        let form = if quiet {
            CoreForm::GuardQuiet
        } else {
            CoreForm::Guard
        };
        let form = self.core_form_id(form, stx)?;
        self.list(&[form, var, body, handler], stx)
    }

    /// Expands `case` using `member` (`equal?` comparison, matching Racket), rewriting `=> f` clauses to `(f t)`.
    fn case(&mut self, stx: Stx, key: Stx, clauses: &[Stx]) -> Result<Stx, ExpandError> {
        let temp = self.introduce("t", stx)?;
        let kinds = self.names_kind(key)?;
        let mut tests = Vec::with_capacity(clauses.len());
        for &clause in clauses {
            let parts = self.proper(clause)?;
            let Some((&data, body)) = parts.split_first() else { return Err(self.error(ExpandErrorKind::BadSyntax, clause)) };
            let body = match *body {
                [] => return Err(self.error(ExpandErrorKind::BadSyntax, clause)),
                [arrow, receiver] if self.is_aux(arrow, Aux::Arrow)? => vec![self.list(&[receiver, temp], clause)?],
                _ => body.to_vec(),
            };
            let test = if self.is_aux(data, Aux::Else)? {
                data
            } else {
                let listed = self.proper(data)?;
                if kinds {
                    for datum in listed {
                        self.check_kind_name(datum);
                    }
                }
                let quoted = self.quoted(data, clause)?;
                self.build(clause, "member", &[&[temp, quoted]])?
            };
            tests.push(self.list(&[&[test], body.as_slice()].concat(), clause)?);
        }
        let cond = self.build(stx, "cond", &[&tests])?;
        self.with_temp(stx, temp, key, cond)
    }

    /// Expands `do` into a named `let` loop, passing variables without a step expression unchanged.
    fn do_loop(&mut self, stx: Stx, specs: Stx, end: Stx, commands: &[Stx]) -> Result<Stx, ExpandError> {
        let mut binds = Vec::new();
        let mut steps = Vec::new();
        for spec in self.proper(specs)? {
            match *self.proper(spec)?.as_slice() {
                [var, init] if self.is_id(var) => {
                    binds.push(self.list(&[var, init], spec)?);
                    steps.push(var);
                }
                [var, init, step] if self.is_id(var) => {
                    binds.push(self.list(&[var, init], spec)?);
                    steps.push(step);
                }
                _ => return Err(self.error(ExpandErrorKind::BadSyntax, spec)),
            }
        }
        let end = self.proper(end)?;
        let Some((&test, results)) = end.split_first() else { return Err(self.error(ExpandErrorKind::BadSyntax, stx)) };
        let name = self.introduce("loop", stx)?;
        let void = self.value(Value::VOID, stx)?;
        let done = self.build(stx, "begin", &[&[void], results])?;
        let again = self.list(&[&[name], steps.as_slice()].concat(), stx)?;
        let more = self.build(stx, "begin", &[commands, &[again]])?;
        let body = self.build(stx, "if", &[&[test, done, more]])?;
        let binds = self.list(&binds, stx)?;
        self.build(stx, "let", &[&[name, binds, body]])
    }

    /// Expands `(quasisyntax template)`: a `syntax` template with expressions in it. `(unsyntax e)` stands for the value of `e`, and
    /// `(unsyntax-splicing e)` for the elements of the list that `e` gives. The reader writes the three forms for `` #` ``, `#,` and
    /// `#,@`. Each expression gets a pattern variable of its own:
    ///
    /// ```text
    /// #`(define #,name (list #,@items))
    ///   =>   (with-syntax ((t0 name) ((t1 ...) items)) (syntax (define t0 (list t1 ...))))
    /// ```
    ///
    /// A note right before a `#,` goes on the variable, and so on what the expression gives, whether that is a name or a list.
    ///
    /// A `quasisyntax` inside the template starts a level of its own. An `unsyntax` in it belongs to that level and stays as it is.
    fn quasisyntax(&mut self, stx: Stx, template: Stx) -> Result<Stx, ExpandError> {
        enum Task {
            Visit(Stx, u32),
            Done(Stx),
            List { at: Stx, count: usize, dotted: bool },
            Vector { at: Stx, count: usize },
            /// Puts the last part made, a list of notes, on this identifier.
            Notes(Stx),
        }
        let ellipsis = self.introduce("...", stx)?;
        let mut binds = Vec::new();
        // The names of the variables that stand for the expressions.
        let mut holes = HashSet::new();
        let mut done: Vec<Stx> = Vec::new();
        let mut todo = vec![Task::Visit(template, 0)];
        while let Some(task) = todo.pop() {
            let (part, depth) = match task {
                Task::Visit(part, depth) => (part, depth),
                Task::Done(part) => {
                    done.push(part);
                    continue;
                }
                Task::List { at, count, dotted } => {
                    let mut items = done.split_off(done.len() - count);
                    let tail = if dotted {
                        items.pop()
                    } else {
                        None
                    };
                    if let &[_, note, form] = items.as_slice()
                        && self.is_hole(&holes, form)?
                        && self.noted_form(at)?.is_some()
                    {
                        done.push(self.engine.tree.with_note(form, note)?);
                        continue;
                    }
                    let span = self.engine.tree.span(at);
                    done.push(self.engine.tree.list(&items, tail, span)?);
                    continue;
                }
                Task::Notes(id) => {
                    let notes = done.pop();
                    done.push(self.engine.tree.with_notes(id, notes)?);
                    continue;
                }
                Task::Vector { at, count } => {
                    let items = done.split_off(done.len() - count);
                    let span = self.engine.tree.span(at);
                    done.push(self.engine.tree.vector(&items, span)?);
                    continue;
                }
            };
            let (items, tail, vector) = match self.engine.tree.view(part)? {
                View::Id => {
                    match self.engine.tree.notes(part)? {
                        Some(notes) => todo.extend([Task::Notes(part), Task::Visit(notes, depth)]),
                        None => done.push(part),
                    }
                    continue;
                }
                View::Datum(_) => {
                    done.push(part);
                    continue;
                }
                View::List(items, tail) => (items, tail, false),
                View::Vector(items) => (items, None, true),
            };
            // The whole of `part` is one of the three forms.
            let marked = if vector || tail.is_some() {
                None
            } else {
                self.syntax_tag(&items)?
            };
            match marked {
                Some((Tag::Unquote, operand)) if depth == 0 => {
                    let variable = self.introduce(&format!("unsyntax{}", binds.len()), stx)?;
                    binds.push(self.list(&[variable, operand], part)?);
                    holes.extend(self.engine.tree.symbol(variable).map(|name| name.value(self.engine.mc).to_bits()));
                    done.push(variable);
                    continue;
                }
                // The elements of a list go into a list, so this form is an element. `Task::Visit` of a list looks at its elements.
                Some((Tag::UnquoteSplicing, _)) if depth == 0 => return Err(self.error(ExpandErrorKind::BadSyntax, part)),
                Some((tag, operand)) => {
                    let inner = if tag == Tag::Quasiquote {
                        depth + 1
                    } else {
                        depth - 1
                    };
                    todo.push(Task::List { at: part, count: 2, dotted: false });
                    todo.push(Task::Visit(operand, inner));
                    todo.push(Task::Done(items[0]));
                    continue;
                }
                None => {}
            }
            let mut count = items.len();
            let mut parts = Vec::with_capacity(items.len() + 1);
            for &item in &items {
                let spliced = match self.engine.tree.view(item)? {
                    View::List(inner, None) if depth == 0 => self.syntax_tag(&inner)?.filter(|&(tag, _)| tag == Tag::UnquoteSplicing),
                    _ => None,
                };
                match spliced {
                    Some((_, operand)) => {
                        let variable = self.introduce(&format!("unsyntax{}", binds.len()), stx)?;
                        let pattern = self.list(&[variable, ellipsis], item)?;
                        binds.push(self.list(&[pattern, operand], item)?);
                        parts.push(Task::Done(variable));
                        parts.push(Task::Done(ellipsis));
                        count += 1;
                    }
                    None => parts.push(Task::Visit(item, depth)),
                }
            }
            if let Some(tail) = tail {
                parts.push(Task::Visit(tail, depth));
                count += 1;
            }
            let finish = if vector {
                Task::Vector { at: part, count }
            } else {
                Task::List { at: part, count, dotted: tail.is_some() }
            };
            todo.push(finish);
            todo.extend(parts.into_iter().rev());
        }
        let template = done.pop().expect("the template is built last");
        let quoted = self.build(stx, "syntax", &[&[template]])?;
        if binds.is_empty() {
            return Ok(quoted);
        }
        let binds = self.list(&binds, stx)?;
        self.build(stx, "with-syntax", &[&[binds, quoted]])
    }

    /// Returns the names and the values of `binds`, the bindings of a `with-syntax`, if each pattern in them is only a name.
    pub(crate) fn pattern_names(&mut self, binds: Stx) -> Result<Option<PatternNames>, ExpandError> {
        let (mut names, mut values) = (Vec::new(), Vec::new());
        for bind in self.proper(binds)? {
            let &[name, value] = self.proper(bind)?.as_slice() else { return Err(self.error(ExpandErrorKind::BadSyntax, bind)) };
            if !self.is_id(name) || self.engine.is_underscore(name)? || self.engine.is_ellipsis(name)? {
                return Ok(None);
            }
            names.push(name);
            values.push(value);
        }
        Ok(Some(PatternNames { names, values }))
    }

    /// Expands the `body` of the `with-syntax` form `stx`, where each name in `bound` is a pattern variable that stands for the value of its expression. There is nothing
    /// to match, so the code only binds the values. A `quasisyntax` becomes this.
    pub(crate) fn with_pattern_names(&mut self, stx: Stx, bound: PatternNames, body: Vec<Stx>) -> Result<Ex<'a, 'gc>, ExpandError> {
        let scope = self.engine.binding_scope()?;
        let ids = self.scoped(&bound.names, scope)?;
        self.distinct(&ids)?;
        Self::exprs(bound.values, move |this, values| {
            let mut binds = Vec::with_capacity(ids.len());
            for (id, value) in ids.into_iter().zip(values) {
                let var = this.fresh();
                this.bind(id, Binding::Pattern { var, depth: 0 })?;
                binds.push((var, value));
            }
            let body = this.scoped(&body, scope)?;
            Self::body_then(stx, body, move |_, body| Ok(Step::Done(Core::Let(binds, Box::new(body)))))
        })
    }

    /// Returns whether `stx` is one of the variables of [`Expander::quasisyntax`], whose names are `holes`.
    fn is_hole(&mut self, holes: &HashSet<u64>, stx: Stx) -> Result<bool, ExpandError> {
        let Some(name) = self.engine.tree.symbol(stx) else { return Ok(false) };
        Ok(holes.contains(&name.value(self.engine.mc).to_bits()) && self.engine.tree.scopes_of(stx)? == self.engine.base)
    }

    /// Recognizes `(unsyntax x)`, `(unsyntax-splicing x)` and `(quasisyntax x)`, as [`Expander::tag`] does the forms of
    /// `quasiquote`. The tags are the ones of those forms.
    fn syntax_tag(&mut self, items: &[Stx]) -> Result<Option<(Tag, Stx)>, ExpandError> {
        let &[head, operand] = items else { return Ok(None) };
        if !self.is_id(head) {
            return Ok(None);
        }
        Ok(match self.resolve(head)? {
            Binding::Keyword(Keyword::Aux(Aux::Unsyntax)) => Some((Tag::Unquote, operand)),
            Binding::Keyword(Keyword::Aux(Aux::UnsyntaxSplicing)) => Some((Tag::UnquoteSplicing, operand)),
            Binding::Keyword(Keyword::Macro(Macro::Quasisyntax)) => Some((Tag::Quasiquote, operand)),
            _ => None,
        })
    }

    /// Recognizes `(unquote x)`, `(unquote-splicing x)`, or `(quasiquote x)`.
    fn tag(&mut self, items: &[Stx]) -> Result<Option<(Tag, Stx)>, ExpandError> {
        let &[head, operand] = items else { return Ok(None) };
        if !self.is_id(head) {
            return Ok(None);
        }
        Ok(match self.resolve(head)? {
            Binding::Keyword(Keyword::Aux(Aux::Unquote)) => Some((Tag::Unquote, operand)),
            Binding::Keyword(Keyword::Aux(Aux::UnquoteSplicing)) => Some((Tag::UnquoteSplicing, operand)),
            Binding::Keyword(Keyword::Macro(Macro::Quasiquote)) => Some((Tag::Quasiquote, operand)),
            _ => None,
        })
    }

    /// Expands `(rg/switch index [body ...] ... [else body ...])` to `(switch index (begin body ...) ... #:else (begin body ...))`.
    fn switch_form(&mut self, stx: Stx, index: Stx, clauses: &[Stx]) -> Result<Stx, ExpandError> {
        let begin = self.core_form_id(CoreForm::Begin, stx)?;
        let mut arms = Vec::with_capacity(clauses.len());
        let mut default = None;
        for (position, &clause) in clauses.iter().enumerate() {
            let items = self.proper(clause)?;
            let otherwise = match items.first() {
                Some(&head) => self.is_aux(head, Aux::Else)?,
                None => false,
            };
            let body = if otherwise {
                &items[1..]
            } else {
                &items[..]
            };
            if body.is_empty() || otherwise && position + 1 != clauses.len() {
                return Err(self.error(ExpandErrorKind::BadSyntax, clause));
            }
            let mut sequence = vec![begin];
            sequence.extend_from_slice(body);
            let sequence = self.list(&sequence, clause)?;
            if otherwise {
                default = Some(sequence);
            } else {
                arms.push(sequence);
            }
        }
        if arms.is_empty() {
            return Err(self.error(ExpandErrorKind::BadSyntax, stx));
        }
        self.switch(stx, index, &arms, default)
    }

    /// Builds `(switch index arm ... [#:else default])`.
    pub(crate) fn switch(&mut self, at: Stx, index: Stx, arms: &[Stx], default: Option<Stx>) -> Result<Stx, ExpandError> {
        let mut parts = vec![self.core_form_id(CoreForm::Switch, at)?, index];
        parts.extend_from_slice(arms);
        if let Some(default) = default {
            let mc = self.engine.mc;
            let keyword = self.engine.symbols.keyword(mc, self.engine.symbol("else")?)?;
            let span = self.engine.tree.span(at);
            parts.extend([self.engine.tree.datum(keyword.value(mc), span)?, default]);
        }
        self.list(&parts, at)
    }

    /// Expands quasiquote `template` at nesting `depth`, returning `None` if entirely constant.
    fn quasi(&mut self, (template, depth): (Stx, usize)) -> Result<Quasi<'a, 'gc>, ExpandError> {
        match self.engine.tree.view(template)? {
            View::List(items, tail) => {
                if tail.is_none()
                    && let Some((tag, operand)) = self.tag(&items)?
                {
                    let depth = match (tag, depth) {
                        (Tag::Unquote, 0) => return Ok(Step::Done(Some(operand))),
                        (Tag::UnquoteSplicing, 0) => return Err(self.error(ExpandErrorKind::BadSyntax, template)),
                        (Tag::Unquote | Tag::UnquoteSplicing, depth) => depth - 1,
                        (Tag::Quasiquote, depth) => depth + 1,
                    };
                    let name = items[0];
                    return Ok(Step::then((operand, depth), move |this: &mut Self, built| {
                        let Some(built) = built else { return Ok(Step::Done(None)) };
                        let name = this.quoted(name, template)?;
                        Ok(Step::Done(Some(this.build(template, "list", &[&[name, built]])?)))
                    }));
                }
                // `(a . ,b)` reads as `(a unquote b)`.
                let (items, tail) = match items.len() {
                    3.. if tail.is_none() && self.tag(&items[items.len() - 2..])?.is_some() => {
                        let split = items.len() - 2;
                        (items[..split].to_vec(), Some(self.list(&items[split..], template)?))
                    }
                    _ => (items, tail),
                };
                let built = Vec::with_capacity(items.len());
                self.quasi_items(Built { template, depth, vector: false, items, tail, built, any: false })
            }
            View::Vector(items) => {
                let built = Vec::with_capacity(items.len());
                self.quasi_items(Built { template, depth, vector: true, items, tail: None, built, any: false })
            }
            _ => Ok(Step::Done(None)),
        }
    }

    /// Builds the remaining items of a quasiquoted list or vector, then the tail of a list.
    fn quasi_items(&mut self, mut list: Built) -> Result<Quasi<'a, 'gc>, ExpandError> {
        while let Some(&item) = list.items.get(list.built.len()) {
            let spliced = match self.engine.tree.view(item)? {
                View::List(parts, None) if list.depth == 0 => match self.tag(&parts)? {
                    Some((Tag::UnquoteSplicing, operand)) => Some(operand),
                    _ => None,
                },
                _ => None,
            };
            let Some(spliced) = spliced else {
                return Ok(Step::then((item, list.depth), move |this: &mut Self, part: Option<Stx>| {
                    list.any |= part.is_some();
                    list.built.push(part.map_or(Part::Constant, Part::Built));
                    this.quasi_items(list)
                }));
            };
            list.any = true;
            list.built.push(Part::Spliced(spliced));
        }
        match list.tail {
            Some(tail) => Ok(Step::then((tail, list.depth), move |this: &mut Self, rest: Option<Stx>| this.quasi_list(list, rest.ok_or(tail)))),
            None => {
                let empty = self.list(&[], list.template)?;
                self.quasi_list(list, Err(empty))
            }
        }
    }

    /// Finishes building a quasiquoted list or vector given `rest` (`Ok` for a runtime expression, `Err` for a constant tail).
    /// A vector with a spliced item is made from a list.
    fn quasi_list(&mut self, list: Built, rest: Result<Stx, Stx>) -> Result<Quasi<'a, 'gc>, ExpandError> {
        let Built { template, vector, items, built, any, .. } = list;
        if !any && rest.is_err() {
            return Ok(Step::Done(None));
        }
        if vector && !built.iter().any(|part| matches!(part, Part::Spliced(_))) {
            let mut elements = Vec::with_capacity(items.len());
            for (part, &item) in built.into_iter().zip(&items) {
                elements.push(match part {
                    Part::Built(built) | Part::Spliced(built) => built,
                    Part::Constant => self.quoted(item, item)?,
                });
            }
            return Ok(Step::Done(Some(self.build(template, "vector", &[&elements])?)));
        }
        let mut acc = match rest {
            Ok(built) => built,
            Err(constant) => self.quoted(constant, template)?,
        };
        for (part, &item) in built.into_iter().zip(&items).rev() {
            acc = match part {
                Part::Spliced(spliced) => self.build(template, "append", &[&[spliced, acc]])?,
                Part::Built(built) => self.build(template, "cons", &[&[built, acc]])?,
                Part::Constant => {
                    let head = self.quoted(item, item)?;
                    self.build(template, "cons", &[&[head, acc]])?
                }
            };
        }
        if vector {
            acc = self.build(template, "list->vector", &[&[acc]])?;
        }
        Ok(Step::Done(Some(acc)))
    }
}
