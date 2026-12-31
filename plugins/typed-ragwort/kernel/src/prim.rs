//! The signatures of the primitives. See `Prim.ty` in `Rules.lean`. The kernel trusts this table.

use crate::count::Count;
use crate::kernel::Kernel;
use crate::refusal::Refusal;
use crate::store::Store;
use crate::term::{Base, Level, Mode, Prim, Term, TermId};

impl Kernel {
    /// Adds an operation of the runtime that takes and returns values of basic types, such as `string-append`. Returns its number for [`Prim::Host`].
    ///
    /// The signature is trusted. A program cannot declare one, so call this only for operations that the runtime really has.
    pub fn declare_host(&mut self, takes: &[Base], gives: Base) -> Result<u32, Refusal> {
        let mut parameters = Vec::new();
        for base in takes {
            parameters.push((Count::Many, self.store.base(*base)?));
        }
        let result = self.store.base(gives)?;
        let ty = self.store.function_type(&parameters, Mode::Prog, result)?;
        self.module.host.push(ty);
        Ok(self.module.host.len() as u32 - 1)
    }

    /// Returns the type of a primitive, or nothing for an operation of the runtime that was not declared.
    pub(crate) fn prim_type(&mut self, prim: Prim) -> Result<Option<TermId>, Refusal> {
        if let Prim::Host(number) = prim {
            return Ok(self.module.host.get(number as usize).copied());
        }
        Ok(Some(self.store.prim_type(prim)?))
    }
}

impl Store {
    fn prim_type(&mut self, prim: Prim) -> Result<TermId, Refusal> {
        let any = self.base(Base::Any)?;
        let bool_type = self.base(Base::Bool)?;
        let void = self.base(Base::Void)?;
        // The parameters of primitives that take types. `first` is the innermost one.
        let types = (Count::Erased, self.sort(Level::Type(0))?);
        let first = self.var(0)?;
        let second = self.var(1)?;
        let third = self.var(2)?;
        match prim {
            Prim::Arith(op, row) => {
                let number = self.base(row.base())?;
                let result = self.base(op.gives(row))?;
                self.simple_type(&[number, number], op.mode(row), result)
            }
            Prim::Same(kind) => {
                let base = self.base(Base::Other(kind))?;
                self.simple_type(&[base, base], Mode::Total, bool_type)
            }
            Prim::StringLength => {
                let string = self.base(Base::String)?;
                let int = self.base(Base::Int)?;
                self.simple_type(&[string], Mode::Total, int)
            }
            Prim::Is(_) => self.simple_type(&[any], Mode::Total, bool_type),
            Prim::Freeze | Prim::CopyTable => self.simple_type(&[any], Mode::Prog, any),
            Prim::Read => self.simple_type(&[any, any], Mode::Prog, any),
            Prim::Write => self.simple_type(&[any, any, any], Mode::Prog, void),
            Prim::AsBox => {
                let result = self.add(Term::BoxOf(any))?;
                self.simple_type(&[any], Mode::Prog, result)
            }
            Prim::AsEffect => {
                let result = self.plain_effect(any, any)?;
                self.simple_type(&[any], Mode::Prog, result)
            }
            Prim::Raise => {
                let never = self.base(Base::Never)?;
                self.simple_type(&[any], Mode::Prog, never)
            }
            Prim::Box => {
                let result = self.add(Term::BoxOf(second))?;
                self.function_type(&[types, (Count::Many, first)], Mode::Prog, result)
            }
            Prim::Unbox => {
                let cell = self.add(Term::BoxOf(first))?;
                self.function_type(&[types, (Count::Many, cell)], Mode::Prog, second)
            }
            Prim::SetBox => {
                let cell = self.add(Term::BoxOf(first))?;
                self.function_type(&[types, (Count::Many, cell), (Count::Many, second)], Mode::Prog, void)
            }
            Prim::SameBox => {
                let left = self.add(Term::BoxOf(first))?;
                let right = self.add(Term::BoxOf(second))?;
                self.function_type(&[types, (Count::Many, left), (Count::Many, right)], Mode::Total, bool_type)
            }
            Prim::CallCc => {
                let never = self.base(Base::Never)?;
                let exit = self.function_type(&[(Count::Many, first)], Mode::Prog, never)?;
                let body = self.function_type(&[(Count::Many, exit)], Mode::Prog, second)?;
                self.function_type(&[types, (Count::Many, body)], Mode::Prog, second)
            }
            Prim::MakeEffect => {
                let answers = self.family_type(first)?;
                let result = self.add(Term::Effect(second, first))?;
                self.function_type(&[types, (Count::Erased, answers)], Mode::Prog, result)
            }
            Prim::Copy => {
                let resumption = self.add(Term::Resumption(second, first))?;
                let result = self.add(Term::Resumption(third, second))?;
                self.function_type(&[types, types, (Count::Many, resumption)], Mode::Prog, result)
            }
            Prim::Cancel => {
                let resumption = self.add(Term::Resumption(second, first))?;
                self.function_type(&[types, types, (Count::Many, resumption)], Mode::Prog, void)
            }
            Prim::IsNil | Prim::Truthy => self.function_type(&[types, (Count::Many, first)], Mode::Total, bool_type),
            Prim::Host(_) => Err(Refusal::Rule("unknown operation of the runtime")),
        }
    }

    fn simple_type(&mut self, takes: &[TermId], mode: Mode, gives: TermId) -> Result<TermId, Refusal> {
        let mut parameters = Vec::new();
        for ty in takes {
            parameters.push((Count::Many, *ty));
        }
        self.function_type(&parameters, mode, gives)
    }
}
