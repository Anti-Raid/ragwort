//! Makes the kernel's terms from the typed program. Each variant of [`Expr`] becomes one form of the kernel.
//!
//! All types are closed so far, so they are the same below any number of variables.

use ragwort_typekernel::{Base, Context, Count, Ctor, Data, Level, Lit, Mode, Prim, Refusal, Term, TermId};

use crate::builtins::BuiltinId;
use crate::term::{GlobalId, VarId};

use super::code::{CodeId, Expr};
use super::types::HostSignature;
use super::{Elaborator, Global};

/// The variables around a term, the outermost first. The kernel numbers a variable by its distance.
#[derive(Clone, Debug)]
pub(super) struct Scope {
    /// Where the variables of the module are.
    globals: Vec<Option<usize>>,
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
        let mut scope = Scope { globals: vec![None; self.globals.len()], locals: vec![0; self.code.var_count()], bound: Vec::new() };
        let mut context = Context::EMPTY;
        for index in 0..self.globals.len() {
            if let Global::Variable(ty) = self.globals[index] {
                context = self.kernel.declare_variable(context, ty)?;
                scope.globals[index] = Some(scope.bound.len());
                scope.skip();
            }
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
                let number = self.host(id, args.len())?;
                let args = self.terms(&args)?;
                let function = self.add(Term::Prim(Prim::Host(number)))?;
                self.call(function, &args)
            }
            Expr::Make { kind, fields } => {
                let fields = self.terms(&fields)?;
                let function = self.add(Term::Ctor(kind, 0))?;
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
                let maker = self.add(Term::Ctor(kind, 0))?;
                self.add(Term::Up(ty, maker))
            }
            Expr::IsStruct { kind, value, .. } => {
                let function = self.add(Term::IsData(kind))?;
                self.is(function, value)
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

    fn host(&mut self, id: BuiltinId, count: usize) -> Result<u32, Refusal> {
        if let Some(number) = self.elaborator.hosts.get(&(id, count)) {
            return Ok(*number);
        }
        let signature = HostSignature::of(self.elaborator.types, &self.elaborator.builtins.get(id).scheme, count);
        let Some(signature) = signature else {
            return Err(Refusal::Rule("unknown operation of the runtime"));
        };
        let number = self.elaborator.kernel.declare_host(&signature.params, signature.result)?;
        self.elaborator.hosts.insert((id, count), number);
        Ok(number)
    }
}
