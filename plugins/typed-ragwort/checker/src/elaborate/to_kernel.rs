//! Makes the kernel's terms from the typed program. Each variant of [`Expr`] becomes one form of the kernel.
//!
//! All types are closed so far, so they are the same below any number of variables.

use std::collections::HashMap;

use ragwort_typekernel::{Base, Context, Count, Ctor, Data, Level, Lit, Mode, Prim, Refusal, Term, TermId};

use crate::builtins::BuiltinId;
use crate::term::{GlobalId, VarId};

use super::code::{CodeId, Expr, ListTest};
use super::types::{GenericSignature, HostSignature, Shape, Structs, Variables};
use super::{Elaborator, Global};

/// The variables around a term, the outermost first. The kernel numbers a variable by its distance.
#[derive(Clone, Debug)]
pub(super) struct Scope {
    /// Where the variables of the module are.
    globals: Vec<Option<usize>>,
    /// Where the generic library procedures are, by their numbers of arguments.
    generics: HashMap<(BuiltinId, usize), usize>,
    /// Where each local variable was bound last.
    locals: Vec<usize>,
    /// The local variable at each place, or nothing for any other one.
    bound: Vec<Option<VarId>>,
}

impl Scope {
    fn index(&self, place: usize) -> u32 {
        (self.bound.len() - 1 - place) as u32
    }

    fn local(&self, var: VarId) -> Result<u32, Refusal> {
        let place = self.locals[var.0 as usize];
        if self.bound.get(place) != Some(&Some(var)) {
            return Err(Refusal::Rule("this variable is out of scope"));
        }
        Ok(self.index(place))
    }

    fn bind(&mut self, var: VarId) {
        self.locals[var.0 as usize] = self.bound.len();
        self.bound.push(Some(var));
    }

    /// Adds a variable that the program cannot name.
    fn skip(&mut self) {
        self.bound.push(None);
    }
}

struct Writer<'e, 'm> {
    elaborator: &'e mut Elaborator<'m>,
    scope: Scope,
    /// How deeply the current step is nested. That can be deeper than in the source: a sum of many numbers is a chain of sums of two.
    depth: u32,
}

impl Elaborator<'_> {
    /// Declares the structs of the module. They can contain each other.
    pub(super) fn declare_in_kernel(&mut self) -> Result<(), Refusal> {
        let mut group = Vec::with_capacity(self.structs.list.len());
        for number in 0..self.structs.list.len() as u32 {
            let made = self.structs.struct_type(&mut self.kernel.store, number)?;
            let declared = &self.structs.list[number as usize];
            let (mut fields, mut cells) = (Vec::new(), Vec::new());
            for field in &declared.fields {
                fields.push((Count::Many, field.ty));
                cells.push(field.mutable);
            }
            // Two structs with a mutable field are different ones, so making one is no total term.
            let mode = if cells.contains(&true) {
                Mode::Prog
            } else {
                Mode::Total
            };
            let store = &mut self.kernel.store;
            let ty = store.function_type(&fields, mode, made)?;
            let sort = store.sort(Level::Type(0))?;
            let kind = store.add(Term::Ret(Mode::Total, sort))?;
            group.push(Data { ty: kind, ctors: vec![Ctor { ty, cells }], positive: Vec::new(), safe: declared.safe, exact: Vec::new(), covariant: Vec::new() });
        }
        if !group.is_empty() {
            self.kernel.declare(group)?;
        }
        Ok(())
    }

    /// Declares the variables of the module in the kernel, and returns the context below them.
    pub(super) fn kernel_globals(&mut self) -> Result<(Context, Scope), Refusal> {
        let mut scope = Scope { globals: vec![None; self.globals.len()], generics: HashMap::new(), locals: vec![0; self.code.var_count()], bound: Vec::new() };
        let mut context = Context::EMPTY;
        for index in 0..self.globals.len() {
            if let Global::Variable(ty) = self.globals[index] {
                context = self.kernel.declare_variable(context, ty)?;
                scope.globals[index] = Some(scope.bound.len());
                scope.skip();
            }
        }
        // The program is right for any procedures of these types, and gets those of the library.
        for code in self.code.ids() {
            let Expr::Generic { id, args, .. } = self.code.expr(code) else { continue };
            let key = (*id, args.len());
            if scope.generics.contains_key(&key) {
                continue;
            }
            let ty = match GenericSignature::of(self.types, &self.builtins.get(*id).scheme, args.len()) {
                Some(signature) => signature.kernel_type(&mut self.kernel.store, self.types)?,
                None => None,
            };
            let Some(ty) = ty else { return Err(Refusal::Rule("a library procedure has no type")) };
            context = self.kernel.assume(context, Count::Many, ty)?;
            scope.generics.insert(key, scope.bound.len());
            scope.skip();
        }
        Ok((context, scope))
    }

    /// Returns the kernel term that runs an item, and then ends.
    pub(super) fn kernel_item(&mut self, scope: &Scope, code: CodeId) -> Result<TermId, Refusal> {
        let mut writer = Writer { elaborator: self, scope: scope.clone(), depth: 0 };
        let item = writer.term(code)?;
        let ty = writer.elaborator.code.ty(code);
        let end = writer.add(Term::Lit(Lit::Void))?;
        writer.add(Term::LetRun(Count::Many, false, ty, item, end))
    }
}

impl Writer<'_, '_> {
    fn add(&mut self, term: Term) -> Result<TermId, Refusal> {
        self.elaborator.kernel.store.add(term)
    }

    fn call(&mut self, function: TermId, args: &[TermId]) -> Result<TermId, Refusal> {
        let args = self.args(args)?;
        self.add(Term::App(Mode::Prog, function, args))
    }

    /// Returns the mode of a test of `value`. The kernel uses only total tests in proofs.
    fn mode(&self, value: CodeId) -> Mode {
        if self.elaborator.is_total(value) {
            Mode::Total
        } else {
            Mode::Prog
        }
    }

    fn is(&mut self, function: TermId, value: CodeId) -> Result<TermId, Refusal> {
        let mode = self.mode(value);
        let value = self.term(value)?;
        let args = self.args(&[value])?;
        self.add(Term::App(mode, function, args))
    }

    fn args(&mut self, args: &[TermId]) -> Result<TermId, Refusal> {
        let mut list = self.elaborator.kernel.store.done();
        for arg in args.iter().rev() {
            list = self.add(Term::Arg(Count::Many, *arg, list))?;
        }
        Ok(list)
    }

    fn terms(&mut self, codes: &[CodeId]) -> Result<Vec<TermId>, Refusal> {
        let mut terms = Vec::with_capacity(codes.len());
        for code in codes {
            terms.push(self.term(*code)?);
        }
        Ok(terms)
    }

    fn global(&mut self, global: GlobalId) -> Result<TermId, Refusal> {
        match self.scope.globals[global.0 as usize] {
            Some(level) => self.add(Term::Var(self.scope.index(level))),
            None => Err(Refusal::Rule("this variable of the module has no type")),
        }
    }

    fn term(&mut self, code: CodeId) -> Result<TermId, Refusal> {
        if self.depth == Elaborator::MAX_DEPTH {
            return Err(Refusal::Limit);
        }
        self.depth += 1;
        let result = self.term_inside(code);
        self.depth -= 1;
        result
    }

    fn term_inside(&mut self, code: CodeId) -> Result<TermId, Refusal> {
        let ty = self.elaborator.code.ty(code);
        match self.elaborator.code.expr(code).clone() {
            Expr::Literal(literal) => self.add(Term::Lit(literal)),
            Expr::Local(var) => self.add(Term::Var(self.scope.local(var)?)),
            Expr::Global(global) => self.global(global),
            Expr::If { test, proof, then, other } => {
                let test = self.term(test)?;
                // Each branch is below a variable for the proof of its statement.
                let store = &mut self.elaborator.kernel.store;
                let (yes, no) = if proof.is_some() {
                    (store.gives(test, true)?, store.gives(test, false)?)
                } else {
                    (store.nothing()?, store.nothing()?)
                };
                let depth = self.scope.bound.len();
                match proof {
                    Some(proof) => self.scope.bind(proof),
                    None => self.scope.skip(),
                }
                let (then, other) = (self.term(then)?, self.term(other)?);
                self.scope.bound.truncate(depth);
                let test = self.add(Term::Ite(test, yes, then, no, other))?;
                self.add(Term::The(ty, test))
            }
            Expr::Then { .. } => {
                // A long body is a long chain of these, so this goes through it without recursion.
                let (mut before, mut last) = (Vec::new(), code);
                while let Expr::Then { first, second } = *self.elaborator.code.expr(last) {
                    let ty = self.elaborator.code.ty(first);
                    before.push((ty, self.term(first)?));
                    self.scope.skip();
                    last = second;
                }
                let mut result = self.term(last)?;
                for (ty, first) in before.into_iter().rev() {
                    self.scope.bound.pop();
                    result = self.add(Term::LetRun(Count::Many, false, ty, first, result))?;
                }
                Ok(result)
            }
            Expr::Let { var, value, body } => {
                let value_type = self.elaborator.code.ty(value);
                // Proofs about the variable can then use what its value is.
                let is_known = self.elaborator.code.is_fixed(var) && self.elaborator.is_total(value);
                let value = self.term(value)?;
                let depth = self.scope.bound.len();
                self.scope.bind(var);
                let body = self.term(body)?;
                self.scope.bound.truncate(depth);
                if is_known {
                    self.add(Term::Let(Count::Many, value_type, value, body))
                } else {
                    self.add(Term::LetRun(Count::Many, self.elaborator.code.is_assigned(var), value_type, value, body))
                }
            }
            Expr::Letrec { bindings, body } => self.letrec(&bindings, body),
            Expr::SetLocal(var, value) => {
                let value = self.term(value)?;
                let variable = self.add(Term::Var(self.scope.local(var)?))?;
                self.add(Term::Assign(variable, value))
            }
            Expr::SetGlobal(global, value) => {
                let value = self.term(value)?;
                let variable = self.global(global)?;
                self.add(Term::Assign(variable, value))
            }
            Expr::Lambda { params, body } => self.lambda(&params, body),
            Expr::Call { callee, args } => {
                let callee = self.term(callee)?;
                let args = self.terms(&args)?;
                self.call(callee, &args)
            }
            Expr::CallAny { callee, args } => {
                let callee = self.term(callee)?;
                let args = self.terms(&args)?;
                let args = self.args(&args)?;
                self.add(Term::AppAny(callee, args))
            }
            Expr::Number { op, row, left, right } => {
                let args = self.terms(&[left, right])?;
                let function = self.add(Term::Prim(Prim::Arith(op, row)))?;
                self.call(function, &args)
            }
            Expr::Builtin { id, args } => {
                let number = self.host(id, &args, ty)?;
                let args = self.terms(&args)?;
                let function = self.add(Term::Prim(Prim::Host(number)))?;
                self.call(function, &args)
            }
            Expr::Make { kind, fields } => {
                let fields = self.terms(&fields)?;
                let function = self.add(Term::Ctor(Structs::data(kind), 0))?;
                self.call(function, &fields)
            }
            Expr::Field { value, index } => {
                let value = self.term(value)?;
                self.add(Term::Field(index, value))
            }
            Expr::SetField { value, index, new } => {
                let (value, new) = (self.term(value)?, self.term(new)?);
                self.add(Term::SetField(index, value, new))
            }
            Expr::Maker(kind) => {
                let maker = self.add(Term::Ctor(Structs::data(kind), 0))?;
                self.add(Term::Up(ty, maker))
            }
            Expr::IsStruct { kind, value, .. } => {
                let function = self.add(Term::IsData(Structs::data(kind)))?;
                self.is(function, value)
            }
            Expr::IsPair { list, value, .. } => {
                let data = if list {
                    Structs::LIST
                } else {
                    Structs::PAIR
                };
                let function = self.add(Term::IsData(data))?;
                self.is(function, value)
            }
            Expr::TestList { value, test } => {
                let item = self.item(value)?;
                let mode = self.mode(value);
                let value = self.term(value)?;
                self.list_test(value, item, test, mode)
            }
            Expr::Generic { id, types, args } => self.generic(id, &types, &args, ty),
            Expr::Items { items, tail } => {
                let Shape::List(item) = self.elaborator.shape(ty) else { return Err(Refusal::Rule("a list has another type")) };
                let items = self.terms(&items)?;
                let mut list = match tail {
                    Some(tail) => self.term(tail)?,
                    None => self.make(Structs::LIST, 0, Mode::Prog, &[item], &[])?,
                };
                for first in items.into_iter().rev() {
                    list = self.make(Structs::LIST, 1, Mode::Prog, &[item], &[first, list])?;
                }
                Ok(list)
            }
            Expr::Pair { first, rest } => {
                let Shape::Pair(first_type, rest_type) = self.elaborator.shape(ty) else { return Err(Refusal::Rule("a pair has another type")) };
                let parts = self.terms(&[first, rest])?;
                self.make(Structs::PAIR, 0, Mode::Prog, &[first_type, rest_type], &parts)
            }
            Expr::Half { value, rest } => self.half(value, rest, ty),
            Expr::NarrowList { value, proof, test } => self.narrow_list(value, proof, test, ty),
            Expr::Convert(value) => {
                let from = self.elaborator.code.ty(value);
                let value = self.term(value)?;
                self.convert(value, from, ty)
            }
            Expr::IsBase { base, value, .. } => {
                let function = self.add(Term::Prim(Prim::Is(base)))?;
                self.is(function, value)
            }
            Expr::IsNil { value } => {
                let (value_type, mode) = (self.elaborator.code.ty(value), self.mode(value));
                let value = self.term(value)?;
                let function = self.add(Term::Prim(Prim::IsNil))?;
                let args = self.args(&[value])?;
                let args = self.add(Term::Arg(Count::Erased, value_type, args))?;
                self.add(Term::App(mode, function, args))
            }
            Expr::Narrow { value, proof } => {
                let value = self.term(value)?;
                let proof = self.add(Term::Var(self.scope.local(proof)?))?;
                self.add(Term::Down(ty, value, proof))
            }
            Expr::Widen(value) => {
                let value = self.term(value)?;
                self.add(Term::Up(ty, value))
            }
        }
    }

    /// Declares all the variables, gives them their values in order, and runs the body.
    fn letrec(&mut self, bindings: &[(VarId, CodeId)], body: CodeId) -> Result<TermId, Refusal> {
        let depth = self.scope.bound.len();
        for (var, _) in bindings {
            self.scope.bind(*var);
        }
        let mut assignments = Vec::with_capacity(bindings.len());
        for (var, value) in bindings {
            let value = self.term(*value)?;
            let variable = self.add(Term::Var(self.scope.local(*var)?))?;
            assignments.push(self.add(Term::Assign(variable, value))?);
            self.scope.skip();
        }
        let mut result = self.term(body)?;
        self.scope.bound.truncate(depth);
        let void = self.add(Term::Base(Base::Void))?;
        for assignment in assignments.into_iter().rev() {
            result = self.add(Term::LetRun(Count::Many, false, void, assignment, result))?;
        }
        for (_, value) in bindings.iter().rev() {
            let ty = self.elaborator.code.ty(*value);
            result = self.add(Term::Declare(ty, result))?;
        }
        Ok(result)
    }

    /// Makes a procedure. A parameter that a `set!` names is copied into a variable that can change.
    fn lambda(&mut self, params: &[VarId], body: CodeId) -> Result<TermId, Refusal> {
        let depth = self.scope.bound.len();
        let mut types = Vec::with_capacity(params.len());
        for var in params {
            let Some(ty) = self.elaborator.code.var_type(*var) else {
                return Err(Refusal::Rule("a parameter has no type"));
            };
            types.push(ty);
            self.scope.bind(*var);
        }
        let mut copies = Vec::new();
        for (var, ty) in params.iter().zip(&types) {
            if self.elaborator.code.is_assigned(*var) {
                let param = self.add(Term::Var(self.scope.local(*var)?))?;
                self.scope.bind(*var);
                copies.push((*ty, param));
            }
        }
        let mut result = self.term(body)?;
        self.scope.bound.truncate(depth);
        for (ty, param) in copies.into_iter().rev() {
            result = self.add(Term::LetRun(Count::Many, true, ty, param, result))?;
        }
        result = self.add(Term::Body(Mode::Prog, result))?;
        for ty in types.into_iter().rev() {
            result = self.add(Term::Lam(Count::Many, ty, result))?;
        }
        Ok(result)
    }

    /// Returns the kernel's number for a library procedure with the types of this call. The kernel trusts the signature, so it has to be one of the library and not only what the call has.
    fn host(&mut self, id: BuiltinId, args: &[CodeId], ty: TermId) -> Result<u32, Refusal> {
        let (elaborator, unknown) = (&mut *self.elaborator, Refusal::Rule("unknown operation of the runtime"));
        let Shape::Base(result) = elaborator.shape(ty) else { return Err(unknown) };
        let mut used = HostSignature { params: Vec::with_capacity(args.len()), result };
        for arg in args {
            let Shape::Base(param) = elaborator.shape(elaborator.code.ty(*arg)) else { return Err(unknown) };
            used.params.push(param);
        }
        let builtin = elaborator.builtins.get(id);
        let for_numbers = match (builtin.operation, used.params.first()) {
            (Some(operation), Some(number)) if number.within(Base::Number) || *number == Base::Number => HostSignature::of_numbers(operation, *number, args.len()),
            _ => None,
        };
        if for_numbers.as_ref() != Some(&used) && HostSignature::of(elaborator.types, &builtin.scheme, args.len()).as_ref() != Some(&used) {
            return Err(unknown);
        }
        let key = (id, used);
        if let Some(number) = elaborator.hosts.get(&key) {
            return Ok(*number);
        }
        let number = elaborator.kernel.declare_host(&key.1.params, key.1.result)?;
        elaborator.hosts.insert(key, number);
        Ok(number)
    }

    // Lists. All types are closed, and a term that is used below new variables is shifted.

    /// Returns the type of the items of a list.
    fn item(&self, list: CodeId) -> Result<TermId, Refusal> {
        match self.elaborator.shape(self.elaborator.code.ty(list)) {
            Shape::List(item) => Ok(item),
            _ => Err(Refusal::Rule("this needs a list")),
        }
    }

    /// Returns a call of a constructor that takes types first.
    fn make(&mut self, data: u32, ctor: u32, mode: Mode, types: &[TermId], fields: &[TermId]) -> Result<TermId, Refusal> {
        let function = self.add(Term::Ctor(data, ctor))?;
        self.call_with_types(function, mode, types, fields)
    }

    fn call_with_types(&mut self, function: TermId, mode: Mode, types: &[TermId], args: &[TermId]) -> Result<TermId, Refusal> {
        let mut list = self.args(args)?;
        for ty in types.iter().rev() {
            list = self.add(Term::Arg(Count::Erased, *ty, list))?;
        }
        self.add(Term::App(mode, function, list))
    }

    fn var(&mut self, index: u32) -> Result<TermId, Refusal> {
        self.elaborator.kernel.store.var(index)
    }

    fn up(&mut self, term: TermId, from: TermId, to: TermId) -> Result<TermId, Refusal> {
        if from == to {
            return Ok(term);
        }
        self.add(Term::Up(to, term))
    }

    /// Returns a `match` whose arms learn nothing about `value`. Each arm takes the fields of its constructor, whose types are `fields`, and then a proof of nothing.
    fn plain_match(&mut self, types: u32, value: TermId, arms: &[(&[TermId], TermId)], ty: TermId) -> Result<TermId, Refusal> {
        let nothing = self.elaborator.kernel.store.nothing()?;
        let mut cases = self.elaborator.kernel.store.done();
        for (fields, body) in arms.iter().rev() {
            let body = self.add(Term::Body(Mode::Prog, *body))?;
            let mut arm = self.add(Term::Lam(Count::Erased, nothing, body))?;
            for field in fields.iter().rev() {
                arm = self.add(Term::Lam(Count::Many, *field, arm))?;
            }
            cases = self.add(Term::Case(arm, cases))?;
        }
        let found = self.add(Term::Match(types, value, cases))?;
        self.add(Term::The(ty, found))
    }

    /// Returns a total `match` on a list. The arms get the proof that `value` is the list of that arm, as the innermost variable. The second one is below the first item and the rest too.
    fn list_match(&mut self, value: TermId, item: TermId, empty: TermId, other: TermId, ty: TermId) -> Result<TermId, Refusal> {
        let list = Structs::list(&mut self.elaborator.kernel.store, item)?;
        let nil = self.make(Structs::LIST, 0, Mode::Total, &[item], &[])?;
        let statement = self.add(Term::Eq(list, value, nil))?;
        let body = self.add(Term::Body(Mode::Total, empty))?;
        let empty = self.add(Term::Lam(Count::Erased, statement, body))?;
        let inside = self.elaborator.kernel.store.shift(value, 2)?;
        let parts = [self.var(1)?, self.var(0)?];
        let cons = self.make(Structs::LIST, 1, Mode::Total, &[item], &parts)?;
        let statement = self.add(Term::Eq(list, inside, cons))?;
        let body = self.add(Term::Body(Mode::Total, other))?;
        let other = self.add(Term::Lam(Count::Erased, statement, body))?;
        let other = self.add(Term::Lam(Count::Many, list, other))?;
        let other = self.add(Term::Lam(Count::Many, item, other))?;
        let end = self.elaborator.kernel.store.done();
        let cases = self.add(Term::Case(other, end))?;
        let cases = self.add(Term::Case(empty, cases))?;
        let found = self.add(Term::Match(1, value, cases))?;
        self.add(Term::The(ty, found))
    }

    /// Returns what a test gives for an empty list.
    fn for_empty(test: ListTest) -> bool {
        test == ListTest::Null
    }

    fn list_test(&mut self, value: TermId, item: TermId, test: ListTest, mode: Mode) -> Result<TermId, Refusal> {
        let empty = self.elaborator.kernel.store.bool(Self::for_empty(test))?;
        let other = self.elaborator.kernel.store.bool(!Self::for_empty(test))?;
        let ty = self.add(Term::Base(Base::Bool))?;
        if mode == Mode::Total {
            return self.list_match(value, item, empty, other, ty);
        }
        let list = Structs::list(&mut self.elaborator.kernel.store, item)?;
        self.plain_match(1, value, &[(&[], empty), (&[item, list], other)], ty)
    }

    fn half(&mut self, value: CodeId, rest: bool, ty: TermId) -> Result<TermId, Refusal> {
        if let Shape::Pair(..) = self.elaborator.shape(self.elaborator.code.ty(value)) {
            let value = self.term(value)?;
            // The two types come first.
            return self.add(Term::Field(2 + u32::from(rest), value));
        }
        let item = self.item(value)?;
        let value = self.term(value)?;
        let list = Structs::list(&mut self.elaborator.kernel.store, item)?;
        let any = self.add(Term::Base(Base::Any))?;
        let void = self.add(Term::Lit(Lit::Void))?;
        let error = self.add(Term::Up(any, void))?;
        let raise = self.add(Term::Prim(Prim::Raise))?;
        let raised = self.call(raise, &[error])?;
        let raised = self.add(Term::Up(ty, raised))?;
        let part = self.var(2 - u32::from(rest))?;
        self.plain_match(1, value, &[(&[], raised), (&[item, list], part)], ty)
    }

    /// Returns a list as a pair or as `#<null>`. `proof` says what the test gave, and the arm for the other kind of list is closed with the contradiction. See `first` in `SizedLists.lean`.
    fn narrow_list(&mut self, value: CodeId, proof: VarId, test: ListTest, ty: TermId) -> Result<TermId, Refusal> {
        let item = self.item(value)?;
        let value = self.term(value)?;
        let proof = self.add(Term::Var(self.scope.local(proof)?))?;
        let list = Structs::list(&mut self.elaborator.kernel.store, item)?;
        if let Shape::Pair(..) = self.elaborator.shape(ty) {
            let nil = self.make(Structs::LIST, 0, Mode::Total, &[item], &[])?;
            let below = self.elaborator.kernel.store.shift(proof, 1)?;
            let impossible = self.impossible(item, nil, below, test, !Self::for_empty(test), ty)?;
            let parts = [self.var(2)?, self.var(1)?];
            let pair = self.make(Structs::PAIR, 0, Mode::Total, &[item, list], &parts)?;
            return self.list_match(value, item, impossible, pair, ty);
        }
        let null = self.add(Term::Lit(Lit::Other(crate::ty::Prim::Null as u32, 0)))?;
        let parts = [self.var(2)?, self.var(1)?];
        let cons = self.make(Structs::LIST, 1, Mode::Total, &[item], &parts)?;
        let below = self.elaborator.kernel.store.shift(proof, 3)?;
        let impossible = self.impossible(item, cons, below, test, Self::for_empty(test), ty)?;
        self.list_match(value, item, null, impossible, ty)
    }

    /// Returns a term of the type `ty` for an arm that cannot run. The list is `made`, as the innermost variable proves, and `proof` proves that the test gave `result`, which it does not for `made`.
    fn impossible(&mut self, item: TermId, made: TermId, proof: TermId, test: ListTest, result: bool, ty: TermId) -> Result<TermId, Refusal> {
        let bool_type = self.add(Term::Base(Base::Bool))?;
        let list = Structs::list(&mut self.elaborator.kernel.store, item)?;
        // First, the statement about `made` in place of the list.
        let any_list = self.var(0)?;
        let tested = self.list_test(any_list, item, test, Mode::Total)?;
        let statement = self.elaborator.kernel.store.gives(tested, result)?;
        let same = self.var(0)?;
        let moved = self.replace(list, statement, made, proof, same)?;
        // That says that `#t` is `#f`. This is a true statement for the one that the test gives, and `False` for the other.
        let store = &mut self.elaborator.kernel.store;
        let (truth, falsum) = (store.nothing()?, store.add(Term::False)?);
        let (first, second) = if result {
            (falsum, truth)
        } else {
            (truth, falsum)
        };
        let tested = store.var(0)?;
        let (yes, no) = (store.gives(tested, true)?, store.gives(tested, false)?);
        let choice = store.add(Term::Ite(tested, yes, first, no, second))?;
        let prop = store.sort(Level::Prop(0))?;
        let choice = store.add(Term::The(prop, choice))?;
        let refl = store.add(Term::Refl)?;
        let witness = store.add(Term::The(truth, refl))?;
        let target = store.bool(result)?;
        let contradiction = self.replace(bool_type, choice, target, witness, moved)?;
        self.add(Term::Absurd(ty, contradiction))
    }

    /// Returns `value` as one of the type `family` for `target`. It has that type for another term, and `proof` proves that the two are equal. `family` is below a variable of the type `ty`.
    fn replace(&mut self, ty: TermId, family: TermId, target: TermId, value: TermId, proof: TermId) -> Result<TermId, Refusal> {
        let body = self.add(Term::Body(Mode::Total, family))?;
        let family = self.add(Term::Lam(Count::Many, ty, body))?;
        let target = self.elaborator.kernel.store.call(family, &[target])?;
        self.add(Term::Down(target, value, proof))
    }

    /// Returns a value of the type `from` as one of the type `to`. See [`Structs::converts`].
    fn convert(&mut self, value: TermId, from: TermId, to: TermId) -> Result<TermId, Refusal> {
        let elaborator = &*self.elaborator;
        if elaborator.structs.is_up(&elaborator.kernel.store, from, to) {
            return self.up(value, from, to);
        }
        match (elaborator.shape(from), elaborator.shape(to)) {
            (_, Shape::Nullable(inner)) => {
                let value = self.convert(value, from, inner)?;
                self.up(value, inner, to)
            }
            (Shape::Base(_), Shape::List(item)) => {
                let nil = self.make(Structs::LIST, 0, Mode::Prog, &[item], &[])?;
                self.add(Term::LetRun(Count::Many, false, from, value, nil))
            }
            (Shape::Pair(first, rest), Shape::List(item)) => {
                let parts = self.converted_parts([first, rest], [item, to])?;
                let list = self.make(Structs::LIST, 1, Mode::Prog, &[item], &parts)?;
                self.plain_match(2, value, &[(&[first, rest], list)], to)
            }
            (Shape::Pair(first, rest), Shape::Pair(to_first, to_rest)) => {
                let parts = self.converted_parts([first, rest], [to_first, to_rest])?;
                let pair = self.make(Structs::PAIR, 0, Mode::Prog, &[to_first, to_rest], &parts)?;
                self.plain_match(2, value, &[(&[first, rest], pair)], to)
            }
            _ => Err(Refusal::Rule("a value cannot have this type")),
        }
    }

    /// Returns the two parts of a pair in the arm of a `match`, with other types.
    fn converted_parts(&mut self, from: [TermId; 2], to: [TermId; 2]) -> Result<[TermId; 2], Refusal> {
        let (first, rest) = (self.var(2)?, self.var(1)?);
        Ok([self.convert(first, from[0], to[0])?, self.convert(rest, from[1], to[1])?])
    }

    fn generic(&mut self, id: BuiltinId, types: &[TermId], args: &[CodeId], ty: TermId) -> Result<TermId, Refusal> {
        let unknown = Refusal::Rule("unknown library procedure");
        let Some(signature) = GenericSignature::of(self.elaborator.types, &self.elaborator.builtins.get(id).scheme, args.len()) else { return Err(unknown) };
        let known: HashMap<_, _> = signature.variables.iter().copied().zip(types.iter().copied()).collect();
        let mut terms = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(&signature.params) {
            let Some(param) = GenericSignature::translate(&mut self.elaborator.kernel.store, self.elaborator.types, *param, Variables::Exact(&known), 0)? else { return Err(unknown) };
            let from = self.elaborator.code.ty(*arg);
            let term = self.term(*arg)?;
            terms.push(self.up(term, from, param)?);
        }
        let Some(place) = self.scope.generics.get(&(id, args.len())).copied() else { return Err(unknown) };
        let function = self.add(Term::Var(self.scope.index(place)))?;
        let result = self.call_with_types(function, Mode::Prog, types, &terms)?;
        let Some(given) = GenericSignature::translate(&mut self.elaborator.kernel.store, self.elaborator.types, signature.result, Variables::Exact(&known), 0)? else { return Err(unknown) };
        self.up(result, given, ty)
    }
}
