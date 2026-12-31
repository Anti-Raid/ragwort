//! Turns the examples in `plugins/typed-ragwort/proofs/examples` into kernel terms, and checks them. See `Script.lean`, which has a function with the same name for
//! each method. The README there lists the forms.

use ragwort_typekernel::{Base, Context, Count, Kernel, Level, Lit, Mode, NumOp, NumRow, Order, Place, Prim, Refusal, Term, TermId};

use super::sexpr::Sexpr;

type Result<T> = std::result::Result<T, String>;

/// The names in scope, the innermost one last.
#[derive(Clone)]
struct Scope {
    names: Vec<String>,
    context: Context,
}

struct Param<'source> {
    name: &'source str,
    count: Count,
    ty: &'source Sexpr,
    smaller: bool,
}

/// How a function type ends.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ending {
    Ret(Mode),
    All,
}

pub struct Script {
    pub kernel: Kernel,
    scope: Scope,
    /// The name of the function that is being defined.
    current: String,
    /// The value of each definition, and the context where it was checked.
    pub definitions: Vec<(Context, TermId)>,
    /// The messages of all commands that were refused on purpose.
    pub refusals: Vec<String>,
}

impl<'source> Param<'source> {
    fn parse(source: &'source Sexpr) -> Result<Self> {
        let mut param = Self { name: "_", count: Count::Many, ty: source, smaller: false };
        if let Sexpr::List(_, items) = source
            && let [Sexpr::Word(name), ty, marks @ ..] = items.as_slice()
        {
            param.name = name;
            param.ty = ty;
            for mark in marks {
                match mark {
                    Sexpr::Word(mark) if mark == "#:erased" => param.count = Count::Erased,
                    Sexpr::Word(mark) if mark == "#:once" => param.count = Count::Once,
                    Sexpr::Word(mark) if mark == "#:smaller" => param.smaller = true,
                    _ => return Err(format!("unknown mark on the parameter `{name}`")),
                }
            }
        }
        Ok(param)
    }

    fn parse_all(sources: &'source [Sexpr]) -> Result<Vec<Self>> {
        let mut params = Vec::new();
        for source in sources {
            params.push(Self::parse(source)?);
        }
        Ok(params)
    }
}

impl Script {
    pub fn new() -> Self {
        Self { kernel: super::kernel(), scope: Scope { names: Vec::new(), context: Context::EMPTY }, current: String::new(), definitions: Vec::new(), refusals: Vec::new() }
    }

    /// Checks a whole text.
    pub fn run(&mut self, source: &str) -> Result<()> {
        for command in Sexpr::read_all(source)? {
            self.command(&command)?;
        }
        Ok(())
    }

    fn located<T>(line: usize, result: Result<T>) -> Result<T> {
        match result {
            Err(message) if !message.starts_with("line") => Err(format!("line {line}: {message}")),
            result => result,
        }
    }

    fn accept<T>(&self, result: std::result::Result<T, Refusal>) -> Result<T> {
        match result {
            Ok(value) => Ok(value),
            Err(refusal) => Err(refusal.message(&self.kernel.store)),
        }
    }

    fn add(&mut self, term: Term) -> Result<TermId> {
        let result = self.kernel.store.add(term);
        self.accept(result)
    }

    fn shift(&mut self, term: TermId) -> Result<TermId> {
        let result = self.kernel.store.shift(term, 1);
        self.accept(result)
    }

    fn inst(&mut self, term: TermId, value: TermId) -> Result<TermId> {
        let result = self.kernel.store.inst(term, value);
        self.accept(result)
    }

    fn call(&mut self, function: TermId, arguments: &[TermId]) -> Result<TermId> {
        let result = self.kernel.store.call(function, arguments);
        self.accept(result)
    }

    fn gives(&mut self, test: TermId, value: bool) -> Result<TermId> {
        let result = self.kernel.store.gives(test, value);
        self.accept(result)
    }

    fn exposed(&mut self, scope: &Scope, term: TermId) -> Result<TermId> {
        let result = self.kernel.exposed(scope.context, term);
        self.accept(result)
    }

    fn mode_of(&mut self, scope: &Scope, term: TermId) -> Result<Mode> {
        let result = self.kernel.infer(Place::Erased, scope.context, term);
        Ok(self.accept(result)?.mode)
    }

    /// Returns the type of a term, evaluated until its form is known.
    fn type_of(&mut self, scope: &Scope, term: TermId) -> Result<TermId> {
        let result = self.kernel.infer(Place::Erased, scope.context, term);
        let ty = self.accept(result)?.ty;
        self.exposed(scope, ty)
    }

    // Scopes

    fn param(&mut self, scope: &Scope, name: &str, count: Count, ty: TermId) -> Result<Scope> {
        let result = self.kernel.assume(scope.context, count, ty);
        let mut inside = Scope { names: scope.names.clone(), context: self.accept(result)? };
        inside.names.push(name.to_string());
        Ok(inside)
    }

    fn define(&mut self, scope: &Scope, name: &str, count: Count, value: TermId) -> Result<Scope> {
        let result = self.kernel.define(scope.context, count, value);
        let mut inside = Scope { names: scope.names.clone(), context: self.accept(result)? };
        inside.names.push(name.to_string());
        Ok(inside)
    }

    /// Returns the count of a definition. Types, functions that return types, and proofs do not exist at run time.
    fn count_of(&mut self, scope: &Scope, value: TermId) -> Result<Count> {
        let ty = self.type_of(scope, value)?;
        let level = self.kernel.sort_of(scope.context, ty);
        let mut end = ty;
        loop {
            match self.kernel.store.get(end) {
                Term::Pi(_, _, rest) => end = rest,
                Term::Ret(_, result) => end = result,
                _ => break,
            }
        }
        let is_type = matches!(self.kernel.store.get(end), Term::Sort(_));
        if is_type || matches!(self.accept(level)?, Level::Prop(_)) {
            Ok(Count::Erased)
        } else {
            Ok(Count::Many)
        }
    }

    // Terms

    fn constant(&mut self, name: &str) -> Result<Option<TermId>> {
        let term = match name {
            "Int" => Term::Base(Base::Int),
            "Bool" => Term::Base(Base::Bool),
            "String" => Term::Base(Base::String),
            "Any" => Term::Base(Base::Any),
            "Type" => Term::Sort(Level::Type(0)),
            "Prop" => Term::Sort(Level::Prop(0)),
            "False" => Term::False,
            "#t" => Term::Lit(Lit::Bool(true)),
            "#f" => Term::Lit(Lit::Bool(false)),
            "refl" => Term::Refl,
            "List" => Term::Data(0),
            "Pair" => Term::Data(1),
            "Nil" => Term::Ctor(0, 0),
            "Cons" => Term::Ctor(0, 1),
            "pair" => Term::Ctor(1, 0),
            "+" => Term::Prim(Prim::Arith(NumOp::Add, NumRow::Fixed)),
            "-" => Term::Prim(Prim::Arith(NumOp::Sub, NumRow::Fixed)),
            "*" => Term::Prim(Prim::Arith(NumOp::Mul, NumRow::Fixed)),
            "<" => Term::Prim(Prim::Arith(NumOp::Less, NumRow::Fixed)),
            "=?" => Term::Prim(Prim::Arith(NumOp::Equal, NumRow::Fixed)),
            "int?" => Term::Prim(Prim::Is(Base::Int)),
            "string?" => Term::Prim(Prim::Is(Base::String)),
            _ => return Ok(None),
        };
        Ok(Some(self.add(term)?))
    }

    fn constructor(name: &str) -> Option<(u32, u32)> {
        match name {
            "Nil" => Some((0, 0)),
            "Cons" => Some((0, 1)),
            "pair" => Some((1, 0)),
            _ => None,
        }
    }

    /// Splits `[h test]` into the name of the proof and the test.
    fn named(source: &Sexpr) -> (&str, &Sexpr) {
        if let Sexpr::List(_, items) = source
            && let [Sexpr::Word(name), inner] = items.as_slice()
            && name.starts_with('h')
        {
            return (name, inner);
        }
        ("_", source)
    }

    /// Turns text into a term. `expected` is its type, if it is known.
    fn term(&mut self, scope: &Scope, source: &Sexpr, expected: Option<TermId>) -> Result<TermId> {
        match source {
            Sexpr::Text(text) => {
                let result = self.kernel.store.text(text);
                self.accept(result)
            }
            Sexpr::Word(name) => {
                if let Some(index) = scope.names.iter().rev().position(|known| known == name) {
                    return self.add(Term::Var(index as u32));
                }
                if let Some(constant) = self.constant(name)? {
                    return Ok(constant);
                }
                match name.parse::<i64>().ok().and_then(Lit::int) {
                    Some(literal) => self.add(Term::Lit(literal)),
                    None => Err(format!("unknown name `{name}`")),
                }
            }
            Sexpr::List(line, items) => {
                let result = self.form(scope, items, expected);
                Self::located(*line, result)
            }
        }
    }

    fn form(&mut self, scope: &Scope, items: &[Sexpr], expected: Option<TermId>) -> Result<TermId> {
        let Some(Sexpr::Word(head)) = items.first() else {
            return self.application(scope, items);
        };
        match (head.as_str(), &items[1..]) {
            // Types
            ("=>", [Sexpr::List(_, params), result]) => self.function(scope, &Param::parse_all(params)?, result, Ending::Ret(Mode::Total)),
            ("->", [Sexpr::List(_, params), result]) => self.function(scope, &Param::parse_all(params)?, result, Ending::Ret(Mode::Prog)),
            ("forall", [Sexpr::List(_, params), result]) => self.function(scope, &Param::parse_all(params)?, result, Ending::All),
            ("Where", [param, test]) => {
                let param = Param::parse(param)?;
                let ty = self.term(scope, param.ty, None)?;
                let inside = self.param(scope, param.name, Count::Many, ty)?;
                let bool_type = self.add(Term::Base(Base::Bool))?;
                let test = self.term(&inside, test, Some(bool_type))?;
                self.add(Term::Such(ty, test))
            }
            ("=", [left, right]) => {
                let left = self.term(scope, left, None)?;
                let ty = self.type_of(scope, left)?;
                let right = self.term(scope, right, Some(ty))?;
                self.add(Term::Eq(ty, left, right))
            }
            ("=", [ty, left, right]) => {
                let ty = self.term(scope, ty, None)?;
                let left = self.term(scope, left, Some(ty))?;
                let right = self.term(scope, right, Some(ty))?;
                self.add(Term::Eq(ty, left, right))
            }
            // Programs
            ("list", [ty, elements @ ..]) => {
                let ty = self.term(scope, ty, None)?;
                let mut list = self.constructed(0, 0, ty, &[])?;
                for element in elements.iter().rev() {
                    let element = self.term(scope, element, Some(ty))?;
                    list = self.constructed(0, 1, ty, &[element, list])?;
                }
                Ok(list)
            }
            ("the", [ty, inner]) => {
                let ty = self.term(scope, ty, None)?;
                let inner = self.term(scope, inner, Some(ty))?;
                self.add(Term::The(ty, inner))
            }
            ("as", [ty, inner]) => {
                let ty = self.term(scope, ty, None)?;
                let inner = self.term(scope, inner, None)?;
                self.add(Term::Up(ty, inner))
            }
            ("as", [ty, inner, proof]) => {
                let ty = self.term(scope, ty, None)?;
                let exposed = self.exposed(scope, ty)?;
                if let Term::Such(value_type, test) = self.kernel.store.get(exposed) {
                    let inner = self.term(scope, inner, Some(value_type))?;
                    let test = self.inst(test, inner)?;
                    let statement = self.gives(test, true)?;
                    let proof = self.term(scope, proof, Some(statement))?;
                    return self.add(Term::Down(exposed, inner, proof));
                }
                let inner = self.term(scope, inner, None)?;
                let proof = self.term(scope, proof, None)?;
                self.add(Term::Down(ty, inner, proof))
            }
            ("first", [pair]) => {
                let pair = self.term(scope, pair, None)?;
                self.add(Term::Field(2, pair))
            }
            ("second", [pair]) => {
                let pair = self.term(scope, pair, None)?;
                self.add(Term::Field(3, pair))
            }
            ("lambda", [Sexpr::List(_, params), body]) => self.lambda(scope, &Param::parse_all(params)?, body, expected),
            ("let", [Sexpr::List(_, bindings), body]) => self.bindings(scope, bindings, body, expected),
            ("if", [test, first, second]) => self.conditional(scope, test, first, second, expected),
            ("match", [value, clauses @ ..]) => self.matching(scope, value, clauses, expected),
            // Proofs
            ("by", [inner]) => {
                let inner = self.term(scope, inner, None)?;
                self.add(Term::Proof(inner))
            }
            ("absurd", [ty, proof]) => {
                let ty = self.term(scope, ty, None)?;
                let falsum = self.add(Term::False)?;
                let proof = self.term(scope, proof, Some(falsum))?;
                self.add(Term::Absurd(ty, proof))
            }
            ("replace", [Sexpr::List(_, family), proof, inner]) => self.replace(scope, family, proof, inner),
            ("+" | "*", [first, second, third]) => {
                let inner = Sexpr::List(0, vec![items[0].clone(), first.clone(), second.clone()]);
                self.form(scope, &[items[0].clone(), inner, third.clone()], expected)
            }
            _ => self.application(scope, items),
        }
    }

    fn application(&mut self, scope: &Scope, items: &[Sexpr]) -> Result<TermId> {
        let Some((function, arguments)) = items.split_first() else {
            return Err("an empty list means nothing".to_string());
        };
        let function = self.term(scope, function, None)?;
        let ty = self.type_of(scope, function)?;
        let (arguments, mode) = self.arguments(scope, arguments, ty)?;
        self.add(Term::App(mode, function, arguments))
    }

    /// Returns a call of a constructor with one type argument.
    fn constructed(&mut self, data: u32, ctor: u32, ty: TermId, fields: &[TermId]) -> Result<TermId> {
        let mut arguments = self.kernel.store.done();
        for field in fields.iter().rev() {
            arguments = self.add(Term::Arg(Count::Many, *field, arguments))?;
        }
        arguments = self.add(Term::Arg(Count::Erased, ty, arguments))?;
        let function = self.add(Term::Ctor(data, ctor))?;
        self.add(Term::App(Mode::Total, function, arguments))
    }

    /// Uses a proof of `a = b` to turn an inner term of the type `B` for `a` into one for `b`.
    fn replace(&mut self, scope: &Scope, family: &[Sexpr], proof: &Sexpr, inner: &Sexpr) -> Result<TermId> {
        let [Sexpr::Word(name), ty] = family else {
            return Err("write `[name type]`".to_string());
        };
        let proof = self.term(scope, proof, None)?;
        let statement = self.type_of(scope, proof)?;
        let Term::Eq(index_type, source, target) = self.kernel.store.get(statement) else {
            return Err("`replace` needs a proof of an equation".to_string());
        };
        let inside = self.param(scope, name, Count::Many, index_type)?;
        let ty = self.term(&inside, ty, None)?;
        let body = self.add(Term::Body(Mode::Total, ty))?;
        let family = self.add(Term::Lam(Count::Many, index_type, body))?;
        let source = self.call(family, &[source])?;
        let inner = self.term(scope, inner, Some(source))?;
        let target = self.call(family, &[target])?;
        self.add(Term::Down(target, inner, proof))
    }

    fn function(&mut self, scope: &Scope, params: &[Param<'_>], result: &Sexpr, ending: Ending) -> Result<TermId> {
        let Some((param, rest)) = params.split_first() else {
            let result = self.term(scope, result, None)?;
            return self.end(ending, result);
        };
        let ty = self.term(scope, param.ty, None)?;
        let inside = self.param(scope, param.name, param.count, ty)?;
        let rest = self.function(&inside, rest, result, ending)?;
        self.add(Term::Pi(param.count, ty, rest))
    }

    fn end(&mut self, ending: Ending, result: TermId) -> Result<TermId> {
        match ending {
            Ending::Ret(mode) => self.add(Term::Ret(mode, result)),
            Ending::All => self.add(Term::All(result)),
        }
    }

    fn lambda(&mut self, scope: &Scope, params: &[Param<'_>], body: &Sexpr, expected: Option<TermId>) -> Result<TermId> {
        let expected = match expected {
            Some(ty) => {
                let ty = self.exposed(scope, ty)?;
                Some(self.kernel.store.get(ty))
            }
            None => None,
        };
        let Some((param, rest)) = params.split_first() else {
            let result = match expected {
                Some(Term::Ret(_, result) | Term::All(result)) => Some(result),
                _ => None,
            };
            let body = self.term(scope, body, result)?;
            let mode = self.mode_of(scope, body)?;
            return self.add(Term::Body(mode, body));
        };
        let ty = self.term(scope, param.ty, None)?;
        let rest_type = match expected {
            Some(Term::Pi(_, _, rest)) => Some(rest),
            _ => None,
        };
        let inside = self.param(scope, param.name, param.count, ty)?;
        let rest = self.lambda(&inside, rest, body, rest_type)?;
        self.add(Term::Lam(param.count, ty, rest))
    }

    fn bindings(&mut self, scope: &Scope, bindings: &[Sexpr], body: &Sexpr, expected: Option<TermId>) -> Result<TermId> {
        let Some((binding, rest)) = bindings.split_first() else {
            return self.term(scope, body, expected);
        };
        let Sexpr::List(_, binding) = binding else {
            return Err("write `[name value]` or `[name type value]`".to_string());
        };
        let (name, value) = match binding.as_slice() {
            [Sexpr::Word(name), value] => (name, self.term(scope, value, None)?),
            [Sexpr::Word(name), ty, value] => {
                let ty = self.term(scope, ty, None)?;
                let value = self.term(scope, value, Some(ty))?;
                (name, self.add(Term::The(ty, value))?)
            }
            _ => return Err("write `[name value]` or `[name type value]`".to_string()),
        };
        let count = self.count_of(scope, value)?;
        let ty = self.type_of(scope, value)?;
        // The use of the value is counted when the whole term is checked.
        let inside = self.known(scope, name, count, value)?;
        let expected = match expected {
            Some(ty) => Some(self.shift(ty)?),
            None => None,
        };
        let body = self.bindings(&inside, rest, body, expected)?;
        self.add(Term::Let(count, ty, value, body))
    }

    /// Adds a variable with a value while a term is read. Its uses are checked later, with the whole term.
    fn known(&mut self, scope: &Scope, name: &str, count: Count, value: TermId) -> Result<Scope> {
        let result = self.kernel.assume_known(scope.context, count, value);
        let mut inside = Scope { names: scope.names.clone(), context: self.accept(result)? };
        inside.names.push(name.to_string());
        Ok(inside)
    }

    fn conditional(&mut self, scope: &Scope, test: &Sexpr, first: &Sexpr, second: &Sexpr, expected: Option<TermId>) -> Result<TermId> {
        let (name, test) = Self::named(test);
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let test = self.term(scope, test, Some(bool_type))?;
        let yes = self.gives(test, true)?;
        let no = self.gives(test, false)?;
        let first_scope = self.param(scope, name, Count::Erased, yes)?;
        let second_scope = self.param(scope, name, Count::Erased, no)?;
        let below = match expected {
            Some(ty) => Some(self.shift(ty)?),
            None => None,
        };
        let first = self.term(&first_scope, first, below)?;
        let ty = match expected {
            Some(ty) => ty,
            None => {
                let ty = self.type_of(&first_scope, first)?;
                let lowered = self.kernel.store.lower(ty);
                self.accept(lowered)?.ok_or("this type mentions a variable that is out of scope")?
            }
        };
        let below = self.shift(ty)?;
        let second = self.term(&second_scope, second, Some(below))?;
        let term = self.add(Term::Ite(test, yes, first, no, second))?;
        self.add(Term::The(ty, term))
    }

    fn matching(&mut self, scope: &Scope, value: &Sexpr, clauses: &[Sexpr], expected: Option<TermId>) -> Result<TermId> {
        let (name, value) = Self::named(value);
        let Some(result) = expected else {
            return Err("write the type of this `match` with `the`".to_string());
        };
        let value = self.term(scope, value, None)?;
        let ty = self.type_of(scope, value)?;
        let Term::App(_, function, parameters) = self.kernel.store.get(ty) else {
            return Err("`match` needs a value of a data type".to_string());
        };
        let Term::Data(data) = self.kernel.store.get(function) else {
            return Err("`match` needs a value of a data type".to_string());
        };
        let ctors = if data == 0 {
            2
        } else {
            1
        };
        let mut arms = self.kernel.store.done();
        for ctor in (0..ctors).rev() {
            let arm_type = self.kernel.arm_type(Mode::Total, data, ctor, parameters, Some(value), result);
            let arm_type = self.accept(arm_type)?.ok_or("wrong type arguments")?;
            let arm = self.arm(scope, name, (data, ctor), clauses, arm_type)?;
            arms = self.add(Term::Case(arm, arms))?;
        }
        let mut count = 0;
        let mut rest = parameters;
        while let Term::Arg(_, _, next) = self.kernel.store.get(rest) {
            count += 1;
            rest = next;
        }
        let term = self.add(Term::Match(count, value, arms))?;
        self.add(Term::The(result, term))
    }

    fn arm(&mut self, scope: &Scope, proof: &str, ctor: (u32, u32), clauses: &[Sexpr], ty: TermId) -> Result<TermId> {
        for clause in clauses {
            if let Sexpr::List(_, clause) = clause
                && let [Sexpr::List(_, pattern), body] = clause.as_slice()
                && let [Sexpr::Word(name), fields @ ..] = pattern.as_slice()
                && Self::constructor(name) == Some(ctor)
            {
                return self.arm_body(scope, proof, fields, body, ty);
            }
        }
        Err("an arm is missing".to_string())
    }

    fn arm_body(&mut self, scope: &Scope, proof: &str, fields: &[Sexpr], body: &Sexpr, ty: TermId) -> Result<TermId> {
        let Term::Pi(count, domain, rest) = self.kernel.store.get(ty) else {
            return Err("this pattern has the wrong number of names".to_string());
        };
        match (fields.split_first(), count) {
            (Some((Sexpr::Word(field), fields)), Count::Many) => {
                let inside = self.param(scope, field, count, domain)?;
                let inner = self.arm_body(&inside, proof, fields, body, rest)?;
                self.add(Term::Lam(count, domain, inner))
            }
            (None, Count::Erased) => {
                let Term::Ret(_, result) = self.kernel.store.get(rest) else {
                    return Err("this pattern has the wrong number of names".to_string());
                };
                let inside = self.param(scope, proof, count, domain)?;
                let inner = self.term(&inside, body, Some(result))?;
                let inner = self.add(Term::Body(Mode::Total, inner))?;
                self.add(Term::Lam(count, domain, inner))
            }
            _ => Err("this pattern has the wrong number of names".to_string()),
        }
    }

    /// Returns the arguments of a call and its mode. `ty` is the type of the function.
    fn arguments(&mut self, scope: &Scope, arguments: &[Sexpr], ty: TermId) -> Result<(TermId, Mode)> {
        let ty = self.exposed(scope, ty)?;
        match (arguments.split_first(), self.kernel.store.get(ty)) {
            (None, Term::Ret(mode, _)) => Ok((self.kernel.store.done(), mode)),
            (None, Term::All(_)) => Ok((self.kernel.store.done(), Mode::Total)),
            (None, _) => Err("too few arguments".to_string()),
            (Some((argument, more)), Term::Pi(count, domain, rest)) => {
                let argument = self.term(scope, argument, Some(domain))?;
                let rest = self.inst(rest, argument)?;
                let (list, mut mode) = self.arguments(scope, more, rest)?;
                if count != Count::Erased {
                    mode = mode.join(self.mode_of(scope, argument)?);
                }
                Ok((self.add(Term::Arg(count, argument, list))?, mode))
            }
            _ => Err("too many arguments".to_string()),
        }
    }

    // Commands

    /// Returns a function that may call itself, if a parameter is marked with `#:smaller`.
    fn total(&mut self, params: &[Param<'_>], result: &Sexpr, body: &Sexpr, ending: Ending) -> Result<TermId> {
        let mut inside = self.scope.clone();
        let mut types = Vec::new();
        for param in params {
            let ty = self.term(&inside, param.ty, None)?;
            types.push((param.count, ty));
            inside = self.param(&inside, param.name, param.count, ty)?;
        }
        let result = self.term(&inside, result, None)?;
        let mut ty = self.end(ending, result)?;
        for (count, domain) in types.iter().rev() {
            ty = self.add(Term::Pi(*count, *domain, ty))?;
        }
        let smaller = params.iter().rev().position(|param| param.smaller);
        let mut function = match smaller {
            None => {
                let body = self.term(&inside, body, Some(result))?;
                self.add(Term::Body(Mode::Total, body))?
            }
            Some(index) => {
                let measure = self.add(Term::Var(index as u32))?;
                let measure_type = self.type_of(&inside, measure)?;
                let int = self.add(Term::Base(Base::Int))?;
                let order = if measure_type == int {
                    Order::Ints
                } else {
                    Order::Parts
                };
                let self_type = self.kernel.store.self_type(order, measure_type, measure, ty);
                let self_type = self.accept(self_type)?;
                let recursive = self.param(&inside, &self.current.clone(), Count::Many, self_type)?;
                let result = self.shift(result)?;
                let body = self.term(&recursive, body, Some(result))?;
                let body = self.add(Term::Body(Mode::Total, body))?;
                self.add(Term::Lam(Count::Many, self_type, body))?
            }
        };
        for (count, domain) in types.iter().rev() {
            function = self.add(Term::Lam(*count, *domain, function))?;
        }
        if smaller.is_some() {
            function = self.add(Term::Fix(params.len() as u32, function))?;
        }
        self.add(Term::The(ty, function))
    }

    fn add_definition(&mut self, name: &str, count: Count, value: TermId) -> Result<()> {
        let scope = self.scope.clone();
        self.scope = self.define(&scope, name, count, value)?;
        self.definitions.push((scope.context, value));
        Ok(())
    }

    fn command(&mut self, command: &Sexpr) -> Result<()> {
        let Sexpr::List(line, items) = command else {
            return Err("expected a definition or a test".to_string());
        };
        let result = self.run_command(items);
        Self::located(*line, result)
    }

    fn run_command(&mut self, items: &[Sexpr]) -> Result<()> {
        let scope = self.scope.clone();
        let Some(Sexpr::Word(head)) = items.first() else {
            return Err("unknown command".to_string());
        };
        match (head.as_str(), &items[1..]) {
            ("total:", [Sexpr::List(_, header), result, body]) => {
                let (name, params) = Self::header(header)?;
                self.current = name.to_string();
                let value = self.total(&params, result, body, Ending::Ret(Mode::Total))?;
                let count = self.count_of(&scope, value)?;
                self.add_definition(name, count, value)
            }
            ("theorem:", [Sexpr::Word(name), statement, proof]) => {
                let statement = self.term(&scope, statement, None)?;
                let proof = self.term(&scope, proof, Some(statement))?;
                let value = self.add(Term::The(statement, proof))?;
                self.add_definition(name, Count::Erased, value)
            }
            ("theorem:", [Sexpr::List(_, header), statement, proof]) => {
                let (name, params) = Self::header(header)?;
                self.current = name.to_string();
                // The function that a recursive proof calls is a parameter. It could not be used in the function itself if it was a statement.
                let ending = if params.iter().any(|param| param.smaller) {
                    Ending::Ret(Mode::Total)
                } else {
                    Ending::All
                };
                let value = self.total(&params, statement, proof, ending)?;
                self.add_definition(name, Count::Erased, value)
            }
            ("define:", [Sexpr::Word(name), ty, value]) => {
                let ty = self.term(&scope, ty, None)?;
                let value = self.term(&scope, value, Some(ty))?;
                let value = self.add(Term::The(ty, value))?;
                let count = self.count_of(&scope, value)?;
                self.add_definition(name, count, value)
            }
            ("define-type", [Sexpr::Word(name), ty]) => {
                let value = self.term(&scope, ty, None)?;
                self.add_definition(name, Count::Erased, value)
            }
            ("define-type", [Sexpr::List(_, header), ty]) => {
                let (name, params) = Self::header(header)?;
                let sort = Sexpr::Word("Type".to_string());
                let value = self.total(&params, &sort, ty, Ending::Ret(Mode::Total))?;
                self.add_definition(name, Count::Erased, value)
            }
            ("equal", [left, right]) => {
                if self.same(left, right)? {
                    Ok(())
                } else {
                    Err("these are not equal".to_string())
                }
            }
            ("not-equal", [left, right]) => {
                if self.same(left, right)? {
                    Err("these are equal".to_string())
                } else {
                    Ok(())
                }
            }
            // The kernel cannot run programs, so this evaluates the term as in a type.
            ("run", [term, expected]) => {
                let term = self.term(&scope, term, None)?;
                let typing = self.kernel.infer(Place::Runtime, scope.context, term);
                let typing = self.accept(typing)?;
                if !self.kernel.allowed(scope.context, &typing.uses) {
                    return Err("an erased definition is used at run time".to_string());
                }
                let expected = self.term(&scope, expected, None)?;
                let value = self.kernel.compute_value(scope.context, term);
                let value = self.accept(value)?;
                if value == expected {
                    Ok(())
                } else {
                    Err(format!("this gives {}", self.kernel.store.show(value)))
                }
            }
            ("refused", [inner]) => {
                let result = self.command(inner);
                self.scope = scope;
                match result {
                    Ok(()) => Err("this is accepted".to_string()),
                    Err(message) => {
                        self.refusals.push(message);
                        Ok(())
                    }
                }
            }
            _ => Err("unknown command".to_string()),
        }
    }

    fn header(header: &[Sexpr]) -> Result<(&str, Vec<Param<'_>>)> {
        match header.split_first() {
            Some((Sexpr::Word(name), params)) => Ok((name, Param::parse_all(params)?)),
            _ => Err("a definition needs a name".to_string()),
        }
    }

    /// Returns whether the kernel finds two terms equal. Both have to be accepted.
    fn same(&mut self, left: &Sexpr, right: &Sexpr) -> Result<bool> {
        let scope = self.scope.clone();
        let left = self.term(&scope, left, None)?;
        let typing = self.kernel.infer(Place::Erased, scope.context, left);
        let ty = self.accept(typing)?.ty;
        let right = self.term(&scope, right, Some(ty))?;
        let result = self.kernel.equal(scope.context, left, right, ty);
        self.accept(result)
    }
}
