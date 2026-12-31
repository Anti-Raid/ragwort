//! Kernel terms that are written by hand.

use ragwort_typekernel::{Base, Context, Count, Ctor, Data, Kernel, Level, Lit, Mode, NumOp, NumRow, Place, Prim, Refusal, Term, TermId};

/// Makes terms for the tests below. All of them fit the limits.
pub struct Terms {
    pub kernel: Kernel,
}

impl Terms {
    pub fn new() -> Self {
        Self { kernel: super::kernel() }
    }

    pub fn add(&mut self, term: Term) -> TermId {
        self.kernel.store.add(term).expect("the term fits the limits")
    }

    pub fn base(&mut self, base: Base) -> TermId {
        self.add(Term::Base(base))
    }

    pub fn int(&mut self, value: i64) -> TermId {
        self.add(Term::Lit(Lit::Int(value)))
    }

    pub fn var(&mut self, index: u32) -> TermId {
        self.add(Term::Var(index))
    }

    pub fn call(&mut self, mode: Mode, function: TermId, arguments: &[TermId]) -> TermId {
        let mut list = self.kernel.store.done();
        for argument in arguments.iter().rev() {
            list = self.add(Term::Arg(Count::Many, *argument, list));
        }
        self.add(Term::App(mode, function, list))
    }

    pub fn plus(&mut self, left: TermId, right: TermId) -> TermId {
        let function = self.add(Term::Prim(Prim::Arith(NumOp::Add, NumRow::Fixed)));
        self.call(Mode::Total, function, &[left, right])
    }

    pub fn gives(&mut self, test: TermId, value: bool) -> TermId {
        self.kernel.store.gives(test, value).expect("the term fits the limits")
    }

    /// Returns `(-> (Int) Int)`, or `(=> (Int) Int)`.
    pub fn int_function(&mut self, mode: Mode) -> TermId {
        let int = self.base(Base::Int);
        let end = self.add(Term::Ret(mode, int));
        self.add(Term::Pi(Count::Many, int, end))
    }

    pub fn assume(&mut self, ty: TermId) -> Context {
        self.kernel.assume(Context::EMPTY, Count::Many, ty).expect("the type is right")
    }

    pub fn infer(&mut self, context: Context, term: TermId) -> Result<TermId, Refusal> {
        Ok(self.kernel.infer(Place::Runtime, context, term)?.ty)
    }

    pub fn refuse(&mut self, term: TermId, message: &str) {
        self.refuse_in(Context::EMPTY, term, message);
    }

    pub fn refuse_in(&mut self, context: Context, term: TermId, message: &str) {
        let refusal = self.infer(context, term).expect_err("the term has to be refused");
        assert_eq!(refusal.message(&self.kernel.store).lines().next(), Some(message));
    }
}

/// A field of a declaration: its count, its type, and whether it is mutable.
pub type Field = (Count, TermId, bool);

impl Terms {
    pub fn sort(&mut self) -> TermId {
        self.add(Term::Sort(Level::Type(0)))
    }

    /// Returns the data type `number` with these type arguments.
    pub fn data(&mut self, number: u32, parameters: &[TermId]) -> TermId {
        let mut list = self.kernel.store.done();
        for parameter in parameters.iter().rev() {
            list = self.add(Term::Arg(Count::Erased, *parameter, list));
        }
        let function = self.add(Term::Data(number));
        self.add(Term::App(Mode::Total, function, list))
    }

    /// Returns a function type with one parameter.
    pub fn function(&mut self, mode: Mode, parameter: TermId, result: TermId) -> TermId {
        let end = self.add(Term::Ret(mode, result));
        self.add(Term::Pi(Count::Many, parameter, end))
    }

    /// Returns the declaration of a type in `Type 0`. The type of a parameter or a field can mention the ones before it.
    pub fn declaration(&mut self, parameters: &[(TermId, bool)], variants: &[&[Field]]) -> Data {
        let number = self.kernel.next_data();
        let sort = self.sort();
        let mut ty = self.add(Term::Ret(Mode::Total, sort));
        for (domain, _) in parameters.iter().rev() {
            ty = self.add(Term::Pi(Count::Erased, *domain, ty));
        }
        let mut ctors = Vec::new();
        for fields in variants {
            let mut arguments = Vec::new();
            for index in (0..parameters.len()).rev() {
                arguments.push(self.var((index + fields.len()) as u32));
            }
            let result = self.data(number, &arguments);
            let mode = if fields.iter().any(|(_, _, mutable)| *mutable) {
                Mode::Prog
            } else {
                Mode::Total
            };
            let mut ty = self.add(Term::Ret(mode, result));
            for (count, domain, _) in fields.iter().rev() {
                ty = self.add(Term::Pi(*count, *domain, ty));
            }
            for (domain, _) in parameters.iter().rev() {
                ty = self.add(Term::Pi(Count::Erased, *domain, ty));
            }
            let mut cells = vec![false; parameters.len()];
            cells.extend(fields.iter().map(|(_, _, mutable)| *mutable));
            ctors.push(Ctor { ty, cells });
        }
        Data { ty, ctors, positive: parameters.iter().map(|(_, positive)| *positive).collect(), safe: false, exact: Vec::new(), covariant: Vec::new() }
    }

    pub fn declare(&mut self, parameters: &[(TermId, bool)], variants: &[&[Field]]) -> Result<u32, Refusal> {
        let data = self.declaration(parameters, variants);
        self.kernel.declare(vec![data])
    }

    pub fn refuse_type(&mut self, parameters: &[(TermId, bool)], variants: &[&[Field]], message: &str) {
        let before = self.kernel.next_data();
        let refusal = self.declare(parameters, variants).expect_err("the declaration has to be refused");
        assert_eq!(refusal.to_string(), message);
        assert_eq!(self.kernel.next_data(), before, "a refused type was added");
    }
}

/// Returns `term` once for each of its parts, with nonsense in place of that part.
pub fn with_each_part_replaced(kernel: &mut Kernel, term: TermId) -> Vec<TermId> {
    let one = kernel.store.add(Term::Lit(Lit::Int(1))).expect("the term fits the limits");
    let nonsense = kernel.store.call(one, &[]).expect("the term fits the limits");
    replace_parts(kernel, term, nonsense)
}

fn replace_parts(kernel: &mut Kernel, term: TermId, nonsense: TermId) -> Vec<TermId> {
    let shape = kernel.store.get(term);
    let mut ids = [kernel.store.done(); 5];
    for (index, (part, _)) in shape.parts().iter().enumerate() {
        ids[index] = part;
    }
    let mut results = Vec::new();
    for (index, (part, _)) in shape.parts().iter().enumerate() {
        let mut replacements = replace_parts(kernel, part, nonsense);
        replacements.push(nonsense);
        for replacement in replacements {
            let mut parts = ids;
            parts[index] = replacement;
            results.push(kernel.store.add(shape.with_parts(parts)).expect("the term fits the limits"));
        }
    }
    results
}
