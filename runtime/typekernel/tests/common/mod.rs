//! What several tests share.

#![allow(dead_code)]

pub mod programs;
pub mod script;
pub mod sexpr;
pub mod terms;
pub mod wider;

use ragwort_typekernel::{Count, Ctor, Data, Kernel, Level, Limits, Mode, Refusal, Term, TermId};

/// Declares `List` as the data type 0 and `Pair` as 1, like `containers` in `Containers.lean`.
pub fn declare_containers(kernel: &mut Kernel) -> Result<(), Refusal> {
    let mut types = Types { kernel };
    let sort = types.kernel.store.sort(Level::Type(0))?;
    let end = types.add(Term::Ret(Mode::Total, sort))?;
    let list_kind = types.pi(Count::Erased, sort, end)?;
    let pair_kind = types.pi(Count::Erased, sort, list_kind)?;

    let element = types.var(0)?;
    let nil = types.returns(0, &[element])?;
    let nil = types.pi(Count::Erased, sort, nil)?;
    let element = types.var(2)?;
    let cons = types.returns(0, &[element])?;
    let element = types.var(1)?;
    let rest = types.data(0, &[element])?;
    let cons = types.pi(Count::Many, rest, cons)?;
    let element = types.var(0)?;
    let cons = types.pi(Count::Many, element, cons)?;
    let cons = types.pi(Count::Erased, sort, cons)?;
    let list = Data { ty: list_kind, ctors: vec![Ctor { ty: nil, cells: vec![false] }, Ctor { ty: cons, cells: vec![false; 3] }], positive: vec![true], safe: true, exact: Vec::new(), covariant: vec![true] };

    let first = types.var(3)?;
    let second = types.var(2)?;
    let pair = types.returns(1, &[first, second])?;
    let parameter = types.var(1)?;
    let pair = types.pi(Count::Many, parameter, pair)?;
    let pair = types.pi(Count::Many, parameter, pair)?;
    let pair = types.pi(Count::Erased, sort, pair)?;
    let pair = types.pi(Count::Erased, sort, pair)?;
    let pair = Data { ty: pair_kind, ctors: vec![Ctor { ty: pair, cells: vec![false; 4] }], positive: vec![true, true], safe: true, exact: Vec::new(), covariant: vec![true, true] };
    kernel.declare(vec![list])?;
    kernel.declare(vec![pair])?;
    Ok(())
}

/// Short names for the types of the declarations.
struct Types<'kernel> {
    kernel: &'kernel mut Kernel,
}

impl Types<'_> {
    fn add(&mut self, term: Term) -> Result<TermId, Refusal> {
        self.kernel.store.add(term)
    }

    fn var(&mut self, index: u32) -> Result<TermId, Refusal> {
        self.kernel.store.var(index)
    }

    fn pi(&mut self, count: Count, domain: TermId, rest: TermId) -> Result<TermId, Refusal> {
        self.add(Term::Pi(count, domain, rest))
    }

    fn data(&mut self, data: u32, parameters: &[TermId]) -> Result<TermId, Refusal> {
        let mut arguments = self.kernel.store.done();
        for parameter in parameters.iter().rev() {
            arguments = self.add(Term::Arg(Count::Erased, *parameter, arguments))?;
        }
        let function = self.add(Term::Data(data))?;
        self.add(Term::App(Mode::Total, function, arguments))
    }

    fn returns(&mut self, data: u32, parameters: &[TermId]) -> Result<TermId, Refusal> {
        let ty = self.data(data, parameters)?;
        self.add(Term::Ret(Mode::Total, ty))
    }
}

/// Returns an empty kernel with the containers.
pub fn kernel() -> Kernel {
    let mut kernel = Kernel::new(Limits::default());
    declare_containers(&mut kernel).expect("the declarations fit the limits");
    kernel
}
