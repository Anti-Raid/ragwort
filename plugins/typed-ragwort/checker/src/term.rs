//! The code that the checker reads: a tree in which every name is resolved.
//!
//! A front end makes it. Each local variable has a number of its own, so shadowing is no concern of the checker. The tree is
//! stored flat, so dropping deeply nested code does not recurse.


/// A range of bytes in the source.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }
}

/// A local variable. Its number is unique in the module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VarId(pub u32);

/// A variable of the module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GlobalId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TermId(pub u32);

#[derive(Clone, Debug, PartialEq)]
pub struct TypeExpr {
    pub kind: TypeExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeExprKind {
    Named(String),
    Nullable(Box<TypeExpr>),
    Fn(SignatureExpr),
    CaseFn(Vec<SignatureExpr>),
    Values(Vec<TypeExpr>),
    Forall(Vec<String>, Box<TypeExpr>),
    Apply(String, Vec<TypeExpr>),
    /// The names and the types of the fields of a `Record`.
    Record(Vec<String>, Vec<TypeExpr>),
    /// The struct at this position in [`Module::types`], where the variants of an enum count as structs after it. A front end that resolves names itself writes this in place of a name.
    Struct(u32),
}

#[derive(Clone, Debug, PartialEq)]
pub struct SignatureExpr {
    pub params: Vec<TypeExpr>,
    pub optional: usize,
    pub rest: Option<Box<TypeExpr>>,
    pub ret: Box<TypeExpr>,
}

impl SignatureExpr {
    /// Returns all types in the signature.
    pub fn parts(&self) -> impl Iterator<Item = &TypeExpr> {
        self.params.iter().chain(self.rest.as_deref()).chain([&*self.ret])
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Literal {
    /// An integer of at most 63 bits.
    Int(i64),
    /// A larger integer: its decimal digits, in their shortest form.
    BigInt(String),
    Float(f64),
    /// A ratio or a complex number, as it is written.
    Number(String),
    Bool(bool),
    Char(char),
    String(String),
    Symbol(String),
    Keyword(String),
    Nil,
    None,
    Null,
    Void,
    /// An immutable vector constant.
    Vector,
    /// Quoted data that has no more precise type.
    Data,
}

impl Literal {
    /// Returns whether a test fails for the value.
    pub fn is_false(&self) -> bool {
        matches!(self, Literal::Bool(false) | Literal::Nil | Literal::None)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Binding {
    pub var: VarId,
    pub ty: Option<TypeExpr>,
    pub value: TermId,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub var: VarId,
    pub ty: Option<TypeExpr>,
    /// The value of an optional parameter that a call omits.
    pub default: Option<TermId>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Lambda {
    /// The names of the type variables of a generic procedure.
    pub type_vars: Vec<String>,
    /// Optional parameters come last.
    pub params: Vec<Param>,
    pub rest: Option<Param>,
    pub ret: Option<TypeExpr>,
    pub body: TermId,
}

impl Lambda {
    /// Returns whether no type is written on it, so that it takes its types from where it is used.
    pub fn is_bare(&self) -> bool {
        self.ret.is_none() && self.type_vars.is_empty() && self.params.iter().chain(&self.rest).all(|param| param.ty.is_none())
    }

    pub fn required(&self) -> usize {
        self.params.iter().filter(|param| param.default.is_none()).count()
    }
}

/// The numbers of arguments that one clause of a procedure takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    pub required: usize,
    /// The number of parameters without the one for the rest arguments.
    pub most: usize,
    pub has_rest: bool,
}

impl Range {
    pub fn of_lambda(lambda: &Lambda) -> Self {
        Self { required: lambda.required(), most: lambda.params.len(), has_rest: lambda.rest.is_some() }
    }

    pub fn of_signature(signature: &SignatureExpr) -> Self {
        Self { required: signature.params.len() - signature.optional, most: signature.params.len(), has_rest: signature.rest.is_some() }
    }

    /// Returns whether there is only one number of arguments.
    pub fn is_plain(&self) -> bool {
        self.required == self.most && !self.has_rest
    }
}

/// The clause that runs for a number of arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    /// For rest arguments, the number of arguments before them.
    pub count: usize,
    pub clause: usize,
    pub is_rest: bool,
}

/// Which clause of a procedure runs: the first one that takes the arguments. This is a rule of the language, which types, programs and their comparison share.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dispatch {
    /// In the order of their numbers of arguments, each of which occurs once.
    pub fixed: Vec<Route>,
    /// For all other numbers from its `count` on.
    pub rest: Option<Route>,
}

impl Dispatch {
    pub fn of(ranges: &[Range]) -> Self {
        let mut fixed: std::collections::BTreeMap<usize, usize> = std::collections::BTreeMap::new();
        let mut rest: Option<Route> = None;
        // Some clause takes each number of arguments from here on.
        let mut open = usize::MAX;
        for (clause, range) in ranges.iter().enumerate() {
            let end = if range.has_rest && rest.is_some() {
                open
            } else if range.has_rest {
                range.most
            } else {
                (range.most + 1).min(open)
            };
            for count in range.required..end {
                fixed.entry(count).or_insert(clause);
            }
            if range.has_rest {
                rest = rest.or(Some(Route { count: range.most, clause, is_rest: true }));
                open = open.min(range.required);
            }
        }
        let fixed = fixed.into_iter().map(|(count, clause)| Route { count, clause, is_rest: false }).collect();
        Self { fixed, rest }
    }

    pub fn routes(&self) -> impl Iterator<Item = Route> {
        self.fixed.iter().copied().chain(self.rest)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Pattern {
    Wildcard,
    /// A variant by its full name, with a variable for each field. `None` is `_`.
    Variant(String, Vec<Option<VarId>>),
    /// A symbol of a `#:symbols` enum.
    Symbol(String),
    /// The struct or variant whose test this variable holds. The pattern reads no fields. Only expanded modules have it, in place of a jump table.
    Test(GlobalId),
}

#[derive(Clone, Debug, PartialEq)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: TermId,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct HandleArm {
    pub effect: TermId,
    pub value: VarId,
    pub resume: VarId,
    pub body: TermId,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    Literal(Literal),
    /// A quoted list, with its tail if it is improper.
    Quoted(Vec<TermId>, Option<TermId>),
    Local(VarId),
    Global(GlobalId),
    /// A procedure of a library, by its name.
    Builtin(String),
    If { test: TermId, then: TermId, other: TermId },
    /// At least one term. The last one gives the value.
    Sequence(Vec<TermId>),
    /// The values are outside the scope of the variables.
    Let(Vec<Binding>, TermId),
    /// As by `letrec*`.
    Letrec(Vec<Binding>, TermId),
    /// A named `let`: `name` is a procedure that starts the next round.
    Loop { name: VarId, bindings: Vec<Binding>, body: TermId },
    Receive { vars: Vec<VarId>, values: TermId, body: TermId },
    /// Only as the value of a `letrec` binding: a later binding gives the variable its value with the one `set!` for it, as `define-values` does, and nothing reads it before.
    Unset,
    SetLocal(VarId, TermId),
    SetGlobal(GlobalId, TermId),
    Lambda(Lambda),
    CaseLambda(Vec<Lambda>),
    Call(TermId, Vec<TermId>),
    Guard { var: VarId, handler: TermId, body: TermId },
    Match { value: TermId, arms: Vec<MatchArm> },
    The(TypeExpr, TermId),
    Assert(TypeExpr, TermId),
    Inst(TermId, Vec<TypeExpr>),
    Handle { body: TermId, arms: Vec<HandleArm> },
}

#[derive(Clone, Debug)]
pub struct Variable {
    pub name: String,
    /// Whether a `set!` anywhere names it. Its type then holds for every value that it gets, and no test narrows it.
    pub assigned: bool,
    /// Whether a front end made the variable and no name of the program means it, as the `t` of `(let ((t a)) (if t t b))` for `(or a b)`, and of
    /// `(let ((t a)) (if t b t))` for `(and a b)`.
    pub hidden: bool,
}

#[derive(Clone, Debug)]
pub struct FieldDecl {
    pub name: String,
    pub ty: TypeExpr,
    pub mutable: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct VariantDecl {
    pub name: String,
    pub fields: Vec<FieldDecl>,
    /// The constructor, or the only table of a variant without fields. `#:symbols` enums have none.
    pub maker: Option<GlobalId>,
    pub predicate: Option<GlobalId>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TypeDecl {
    /// Another module defines the struct if `imported` is set. Its name then means nothing in this module.
    Struct { name: String, fields: Vec<FieldDecl>, maker: GlobalId, predicate: GlobalId, imported: bool, span: Span },
    Enum { name: String, symbols: bool, variants: Vec<VariantDecl>, predicate: GlobalId, imported: bool, span: Span },
}

/// A use of a variable of the module in untyped code.
#[derive(Clone, Copy, Debug)]
pub struct Use {
    pub global: GlobalId,
    pub span: Span,
    /// Whether it is the target of a `set!`.
    pub writes: bool,
}

/// The numbers of arguments that an untyped procedure takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arity {
    pub required: usize,
    pub optional: usize,
    pub rest: bool,
}

#[derive(Clone, Debug)]
pub enum Item {
    /// A `define:`. `ty` is its annotation, or that of a `declare` for it.
    Define { global: GlobalId, ty: Option<TypeExpr>, value: TermId, span: Span },
    /// A plain `define`. `arity` is that of a procedure.
    Untyped { global: GlobalId, arity: Option<Arity>, uses: Vec<Use>, span: Span },
    /// A top-level expression. It is typed code if it uses a definition that untyped code cannot use. `Err` tells why it cannot be.
    Expr { uses: Vec<Use>, term: Result<TermId, Problem>, span: Span },
    Host { global: GlobalId, arity: Option<usize>, span: Span },
    /// A variable of another module with typed code.
    Import { global: GlobalId, ty: TypeExpr, span: Span },
    /// A `declare` whose definition is missing.
    Missing { name: String, span: Span },
    Export { global: Result<GlobalId, String>, span: Span },
}

/// Something wrong with a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problem {
    pub message: String,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct Module {
    terms: Vec<(Term, Span)>,
    pub vars: Vec<Variable>,
    pub globals: Vec<Variable>,
    pub types: Vec<TypeDecl>,
    pub items: Vec<Item>,
}

/// The numbers of arguments of the variables that always hold one procedure: the definition or the binding has it, and no `set!` changes the variable.
#[derive(Clone, Debug, Default)]
pub struct Procedures {
    locals: std::collections::HashMap<VarId, Range>,
    globals: std::collections::HashMap<GlobalId, Range>,
}

impl Procedures {
    pub fn of(module: &Module) -> Self {
        let mut known = Self::default();
        for item in &module.items {
            if let Item::Define { global, value, .. } = item
                && let (false, Term::Lambda(lambda)) = (module.globals[global.0 as usize].assigned, module.term(*value))
            {
                known.globals.insert(*global, Range::of_lambda(lambda));
            }
        }
        for term in module.terms() {
            let (Term::Let(bindings, _) | Term::Letrec(bindings, _)) = term else { continue };
            for binding in bindings {
                if let (false, Term::Lambda(lambda)) = (module.vars[binding.var.0 as usize].assigned, module.term(binding.value)) {
                    known.locals.insert(binding.var, Range::of_lambda(lambda));
                }
            }
        }
        known
    }

    /// Returns the numbers of arguments that the value of a term takes, if the module shows them.
    pub fn range(&self, module: &Module, term: TermId) -> Option<Range> {
        match module.term(term) {
            Term::Lambda(lambda) => Some(Range::of_lambda(lambda)),
            Term::Local(var) => self.locals.get(var).copied(),
            Term::Global(global) => self.globals.get(global).copied(),
            _ => None,
        }
    }
}

impl Module {
    pub fn add(&mut self, term: Term, span: Span) -> TermId {
        let id = TermId(self.terms.len() as u32);
        self.terms.push((term, span));
        id
    }

    pub fn terms(&self) -> impl Iterator<Item = &Term> {
        self.terms.iter().map(|(term, _)| term)
    }

    pub fn term(&self, id: TermId) -> &Term {
        &self.terms[id.0 as usize].0
    }

    pub fn span(&self, id: TermId) -> Span {
        self.terms[id.0 as usize].1
    }

    pub fn local(&mut self, name: &str) -> VarId {
        let id = VarId(self.vars.len() as u32);
        self.vars.push(Variable { name: name.to_string(), assigned: false, hidden: false });
        id
    }

    pub fn global(&mut self, name: &str) -> GlobalId {
        let id = GlobalId(self.globals.len() as u32);
        self.globals.push(Variable { name: name.to_string(), assigned: false, hidden: false });
        id
    }
}
