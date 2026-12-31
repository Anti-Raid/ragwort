//! Reads `proofs/typekernel/examples/programs.txt`, which Lean writes. See `Export.lean`: each form has the name of a variant of [`Term`], and the same parts.

use ragwort_typekernel::{Base, Context, Count, Ctor, Data, Kernel, Level, Limits, Lit, Mode, NumOp, NumRow, Place, Prim, Refusal, Term, TermId, TextId};

use super::sexpr::Sexpr;

type Result<T> = std::result::Result<T, String>;

pub struct Program {
    pub name: String,
    verdict: String,
    parts: Vec<Sexpr>,
}

impl Program {
    pub fn read_all(source: &str) -> Result<Vec<Self>> {
        let mut programs = Vec::new();
        for command in Sexpr::read_all(source)? {
            let Sexpr::List(_, items) = command else {
                return Err("expected a program".to_string());
            };
            let [Sexpr::Word(verdict), Sexpr::Text(name), parts @ ..] = items.as_slice() else {
                return Err("expected a program with a name".to_string());
            };
            programs.push(Self { name: name.clone(), verdict: verdict.clone(), parts: parts.to_vec() });
        }
        Ok(programs)
    }

    /// Returns the program once for each part of its term and of its types, with nonsense in place of that part.
    pub fn damaged(&self) -> Vec<Self> {
        let nonsense = Sexpr::read_all("(app total (int 1) done)").expect("this is one form").remove(0);
        let mut programs = Vec::new();
        for (index, part) in self.parts.iter().enumerate() {
            // The type of the program is no part of it.
            if self.verdict != "accepted" || index == 1 || index == 2 {
                continue;
            }
            for damaged in part.with_each_part_replaced(&nonsense) {
                let mut parts = self.parts.clone();
                parts[index] = damaged;
                programs.push(Self { name: self.name.clone(), verdict: self.verdict.clone(), parts });
            }
        }
        programs
    }

    /// Returns the answer of the kernel for an accepted program that was damaged, or nothing if it is no program any more.
    pub fn is_accepted(&self, kernel: &mut Kernel) -> Option<bool> {
        let [Sexpr::List(_, types), _, ty, term] = self.parts.as_slice() else {
            return None;
        };
        let mut reader = Reader { kernel };
        let declared = reader.declare(types).ok()?;
        if declared.is_err() {
            return Some(false);
        }
        let ty = reader.term(ty).ok()?;
        let term = reader.term(term).ok()?;
        Some(Self::check(kernel, term, ty).is_ok())
    }

    pub fn show(&self) -> String {
        let mut text = String::new();
        for part in &self.parts {
            part.write(&mut text);
            text.push('\n');
        }
        text
    }

    /// Returns nothing if the kernel gives the same answer as Lean, and otherwise what went wrong.
    pub fn run(&self, kernel: &mut Kernel) -> Result<()> {
        match (self.verdict.as_str(), self.parts.as_slice()) {
            ("accepted", [Sexpr::List(_, types), mode, ty, term]) => {
                let mut reader = Reader { kernel };
                reader.declare(types)?.map_err(|refusal| format!("a data type is refused: {refusal}"))?;
                let mode = Reader::mode(mode)?;
                let ty = reader.term(ty)?;
                let term = reader.term(term)?;
                let found = Self::check(kernel, term, ty).map_err(|refusal| refusal.message(&kernel.store))?;
                if found.fits(mode) {
                    Ok(())
                } else {
                    Err("this should be total".to_string())
                }
            }
            ("refused", [Sexpr::List(_, types), ty, term]) => {
                let mut reader = Reader { kernel };
                reader.declare(types)?.map_err(|refusal| format!("a data type is refused: {refusal}"))?;
                let ty = reader.term(ty)?;
                let term = reader.term(term)?;
                Self::expect_refusal(Self::check(kernel, term, ty))
            }
            ("refused-module", [Sexpr::List(_, types)]) => {
                let mut reader = Reader { kernel };
                Self::expect_refusal(reader.declare(types)?)
            }
            ("signature", [prim, ty]) => {
                let mut reader = Reader { kernel };
                let prim = reader.term(prim)?;
                let ty = reader.term(ty)?;
                let found = kernel.infer(Place::Runtime, Context::EMPTY, prim).map_err(|refusal| refusal.message(&kernel.store))?.ty;
                if found == ty {
                    Ok(())
                } else {
                    Err(format!("the type is {} and not {}", kernel.store.show(found), kernel.store.show(ty)))
                }
            }
            ("computes", [call, expected]) => {
                let mut reader = Reader { kernel };
                let call = reader.term(call)?;
                let expected = reader.term(expected)?;
                let found = kernel.compute_value(Context::EMPTY, call).map_err(|refusal| refusal.message(&kernel.store))?;
                if found == expected {
                    Ok(())
                } else {
                    Err(format!("the result is {} and not {}", kernel.store.show(found), kernel.store.show(expected)))
                }
            }
            ("within", [narrow, wide, expected]) => {
                if Reader::base(narrow)?.within(Reader::base(wide)?) == Reader::flag(expected)? {
                    Ok(())
                } else {
                    Err("the table of basic types is wrong".to_string())
                }
            }
            _ => Err("unknown verdict".to_string()),
        }
    }

    fn check(kernel: &mut Kernel, term: TermId, ty: TermId) -> std::result::Result<Mode, Refusal> {
        kernel.sort_of(Context::EMPTY, ty)?;
        Ok(kernel.check(Place::Runtime, Context::EMPTY, term, ty)?.mode)
    }

    fn expect_refusal<T>(result: std::result::Result<T, Refusal>) -> Result<()> {
        match result {
            Ok(_) => Err("this is accepted".to_string()),
            Err(Refusal::Limit) => Err("the kernel gave up".to_string()),
            Err(_) => Ok(()),
        }
    }
}

struct Reader<'kernel> {
    kernel: &'kernel mut Kernel,
}

impl Reader<'_> {
    /// Declares data types. Types with the same number are declared together.
    fn declare(&mut self, types: &[Sexpr]) -> Result<std::result::Result<(), Refusal>> {
        let mut groups: Vec<(u32, Vec<Data>)> = Vec::new();
        for ty in types {
            let (number, data) = self.data(ty)?;
            match groups.last_mut() {
                Some((last, group)) if *last == number => group.push(data),
                _ => groups.push((number, vec![data])),
            }
        }
        for (_, group) in groups {
            if let Err(refusal) = self.kernel.declare(group) {
                return Ok(Err(refusal));
            }
        }
        Ok(Ok(()))
    }

    fn data(&mut self, source: &Sexpr) -> Result<(u32, Data)> {
        let Sexpr::List(_, items) = source else {
            return Err("expected a data type".to_string());
        };
        let [Sexpr::Word(head), ty, positive, safe, exact, covariant, group, sources @ ..] = items.as_slice() else {
            return Err("expected a data type".to_string());
        };
        if head != "data" {
            return Err("expected a data type".to_string());
        }
        let ty = self.term(ty)?;
        let mut ctors = Vec::new();
        for source in sources {
            match source {
                Sexpr::List(_, items) if items.len() == 3 && Self::word(&items[0])? == "ctor" => ctors.push(Ctor { ty: self.term(&items[1])?, cells: Self::flags(&items[2])? }),
                _ => return Err("expected a constructor".to_string()),
            }
        }
        let data = Data { ty, ctors, positive: Self::flags(positive)?, safe: Self::flag(safe)?, exact: Self::flags(exact)?, covariant: Self::flags(covariant)? };
        Ok((Self::number(group)?, data))
    }

    fn word(source: &Sexpr) -> Result<&str> {
        match source {
            Sexpr::Word(word) => Ok(word),
            _ => Err(format!("expected a word instead of {source:?}")),
        }
    }

    fn number(source: &Sexpr) -> Result<u32> {
        Self::word(source)?.parse().map_err(|_| format!("expected a number instead of {source:?}"))
    }

    fn flag(source: &Sexpr) -> Result<bool> {
        Ok(Self::word(source)? == "#t")
    }

    fn flags(source: &Sexpr) -> Result<Vec<bool>> {
        match source {
            Sexpr::List(_, items) => items.iter().map(Self::flag).collect(),
            _ => Err("expected flags".to_string()),
        }
    }

    fn mode(source: &Sexpr) -> Result<Mode> {
        match Self::word(source)? {
            "total" => Ok(Mode::Total),
            "prog" => Ok(Mode::Prog),
            word => Err(format!("unknown mode `{word}`")),
        }
    }

    fn count(source: &Sexpr) -> Result<Count> {
        match Self::word(source)? {
            "erased" => Ok(Count::Erased),
            "once" => Ok(Count::Once),
            "many" => Ok(Count::Many),
            word => Err(format!("unknown count `{word}`")),
        }
    }

    fn base(source: &Sexpr) -> Result<Base> {
        if let Sexpr::List(_, items) = source
            && let [_, kind] = items.as_slice()
        {
            return Ok(Base::Other(Self::number(kind)?));
        }
        match Self::word(source)? {
            "Any" => Ok(Base::Any),
            "Never" => Ok(Base::Never),
            "Int" => Ok(Base::Int),
            "BigInt" => Ok(Base::BigInt),
            "Float" => Ok(Base::Float),
            "Number" => Ok(Base::Number),
            "String" => Ok(Base::String),
            "Bool" => Ok(Base::Bool),
            "Void" => Ok(Base::Void),
            "Nil" => Ok(Base::Nil),
            "None" => Ok(Base::None),
            word => Err(format!("unknown type `{word}`")),
        }
    }

    fn prim(source: &Sexpr) -> Result<Prim> {
        match Self::word(source)? {
            "string-length" => Ok(Prim::StringLength),
            "is-nil" => Ok(Prim::IsNil),
            "truthy" => Ok(Prim::Truthy),
            "box" => Ok(Prim::Box),
            "unbox" => Ok(Prim::Unbox),
            "set-box" => Ok(Prim::SetBox),
            "same-box" => Ok(Prim::SameBox),
            "freeze" => Ok(Prim::Freeze),
            "copy-table" => Ok(Prim::CopyTable),
            "read" => Ok(Prim::Read),
            "write" => Ok(Prim::Write),
            "as-box" => Ok(Prim::AsBox),
            "as-effect" => Ok(Prim::AsEffect),
            "raise" => Ok(Prim::Raise),
            "callcc" => Ok(Prim::CallCc),
            "make-effect" => Ok(Prim::MakeEffect),
            "copy" => Ok(Prim::Copy),
            "cancel" => Ok(Prim::Cancel),
            word => Err(format!("unknown primitive `{word}`")),
        }
    }

    fn arith(op: &Sexpr, row: &Sexpr) -> Result<Prim> {
        let op = match Self::word(op)? {
            "add" => NumOp::Add,
            "sub" => NumOp::Sub,
            "mul" => NumOp::Mul,
            "div" => NumOp::Div,
            "less" => NumOp::Less,
            "equal" => NumOp::Equal,
            word => return Err(format!("unknown operation `{word}`")),
        };
        let row = match Self::word(row)? {
            "fixed" => NumRow::Fixed,
            "exact" => NumRow::Exact,
            "float" => NumRow::Float,
            "number" => NumRow::Number,
            word => return Err(format!("unknown numbers `{word}`")),
        };
        Ok(Prim::Arith(op, row))
    }

    fn term(&mut self, source: &Sexpr) -> Result<TermId> {
        let term = match source {
            Sexpr::Word(word) => match word.as_str() {
                "#t" => Term::Lit(Lit::Bool(true)),
                "#f" => Term::Lit(Lit::Bool(false)),
                "#void" => Term::Lit(Lit::Void),
                "#nil" => Term::Lit(Lit::Nil),
                "#none" => Term::Lit(Lit::None),
                "False" => Term::False,
                "refl" => Term::Refl,
                "done" => Term::Done,
                _ => match word.parse() {
                    Ok(index) => Term::Var(index),
                    Err(_) => Term::Base(Self::base(source)?),
                },
            },
            Sexpr::List(_, items) => self.form(items)?,
            Sexpr::Text(_) => return Err("a string needs the form `string`".to_string()),
        };
        self.kernel.store.add(term).map_err(|refusal| refusal.to_string())
    }

    fn text_id(&mut self, text: &str) -> Result<TextId> {
        self.kernel.store.text_id(text).map_err(|refusal| refusal.to_string())
    }

    fn form(&mut self, items: &[Sexpr]) -> Result<Term> {
        let Some((head, parts)) = items.split_first() else {
            return Err("an empty form".to_string());
        };
        let term = match (Self::word(head)?, parts) {
            ("type", [level]) => Term::Sort(Level::Type(Self::number(level)?)),
            ("prop", [level]) => Term::Sort(Level::Prop(Self::number(level)?)),
            ("other", [_]) => Term::Base(Self::base(&Sexpr::List(0, items.to_vec()))?),
            ("int", [value]) => Term::Lit(Lit::Int(Self::word(value)?.parse().map_err(|_| "expected an integer")?)),
            ("big", [digits]) => Term::Lit(Lit::Big(self.text_id(Self::word(digits)?)?)),
            ("number", [Sexpr::Text(text)]) => Term::Lit(Lit::Number(self.text_id(text)?)),
            ("symbol", [kind, value]) => Term::Lit(Lit::Other(Self::number(kind)?, Self::number(value)?)),
            ("string", [Sexpr::Text(text)]) => {
                let id = self.kernel.store.text(text).map_err(|refusal| refusal.to_string())?;
                self.kernel.store.get(id)
            }
            ("arith", [op, row]) => Term::Prim(Self::arith(op, row)?),
            ("same", [kind]) => Term::Prim(Prim::Same(Self::number(kind)?)),
            ("is", [base]) => Term::Prim(Prim::Is(Self::base(base)?)),
            ("prim", [prim]) => Term::Prim(Self::prim(prim)?),
            ("data", [data]) => Term::Data(Self::number(data)?),
            ("ctor", [data, ctor]) => Term::Ctor(Self::number(data)?, Self::number(ctor)?),
            ("is-data", [data]) => Term::IsData(Self::number(data)?),
            ("pi", [count, domain, rest]) => Term::Pi(Self::count(count)?, self.term(domain)?, self.term(rest)?),
            ("lam", [count, domain, rest]) => Term::Lam(Self::count(count)?, self.term(domain)?, self.term(rest)?),
            ("such", [ty, test]) => Term::Such(self.term(ty)?, self.term(test)?),
            ("let-rec", [ty, value, body]) => Term::LetRec(self.term(ty)?, self.term(value)?, self.term(body)?),
            ("declare", [ty, body]) => Term::Declare(self.term(ty)?, self.term(body)?),
            ("ret", [mode, ty]) => Term::Ret(Self::mode(mode)?, self.term(ty)?),
            ("all", [statement]) => Term::All(self.term(statement)?),
            ("body", [mode, body]) => Term::Body(Self::mode(mode)?, self.term(body)?),
            ("app", [mode, function, arguments]) => Term::App(Self::mode(mode)?, self.term(function)?, self.term(arguments)?),
            ("app-any", [function, arguments]) => Term::AppAny(self.term(function)?, self.term(arguments)?),
            ("arg", [count, argument, rest]) => Term::Arg(Self::count(count)?, self.term(argument)?, self.term(rest)?),
            ("box-of", [ty]) => Term::BoxOf(self.term(ty)?),
            ("nullable", [ty]) => Term::Nullable(self.term(ty)?),
            ("effect", [request, answers]) => Term::Effect(self.term(request)?, self.term(answers)?),
            ("resumption", [answer, result]) => Term::Resumption(self.term(answer)?, self.term(result)?),
            ("eq", [ty, left, right]) => Term::Eq(self.term(ty)?, self.term(left)?, self.term(right)?),
            ("part", [small_type, small, large_type, large]) => Term::Part(self.term(small_type)?, self.term(small)?, self.term(large_type)?, self.term(large)?),
            ("fix", [parameters, body]) => Term::Fix(Self::number(parameters)?, self.term(body)?),
            ("ite", [test, yes, first, no, second]) => Term::Ite(self.term(test)?, self.term(yes)?, self.term(first)?, self.term(no)?, self.term(second)?),
            ("match", [parameters, value, arms]) => Term::Match(Self::number(parameters)?, self.term(value)?, self.term(arms)?),
            ("case", [arm, rest]) => Term::Case(self.term(arm)?, self.term(rest)?),
            ("field", [index, value]) => Term::Field(Self::number(index)?, self.term(value)?),
            ("set-field", [index, value, new]) => Term::SetField(Self::number(index)?, self.term(value)?, self.term(new)?),
            ("let", [count, ty, value, body]) => Term::Let(Self::count(count)?, self.term(ty)?, self.term(value)?, self.term(body)?),
            ("let-run", [count, assigned, ty, value, body]) => Term::LetRun(Self::count(count)?, Self::flag(assigned)?, self.term(ty)?, self.term(value)?, self.term(body)?),
            ("assign", [variable, value]) => Term::Assign(self.term(variable)?, self.term(value)?),
            ("up", [ty, inner]) => Term::Up(self.term(ty)?, self.term(inner)?),
            ("the", [ty, inner]) => Term::The(self.term(ty)?, self.term(inner)?),
            ("down", [ty, inner, proof]) => Term::Down(self.term(ty)?, self.term(inner)?, self.term(proof)?),
            ("proof", [inner]) => Term::Proof(self.term(inner)?),
            ("sides", [first, second]) => Term::Sides(self.term(first)?, self.term(second)?),
            ("absurd", [ty, proof]) => Term::Absurd(self.term(ty)?, self.term(proof)?),
            ("perform", [effect, request]) => Term::Perform(self.term(effect)?, self.term(request)?),
            ("handle", [body, arms]) => Term::Handle(self.term(body)?, self.term(arms)?),
            ("arm", [count, effect, request, resume, body, rest]) => {
                Term::Arm(Self::count(count)?, self.term(effect)?, self.term(request)?, self.term(resume)?, self.term(body)?, self.term(rest)?)
            }
            ("guard", [body, handler]) => Term::Guard(self.term(body)?, self.term(handler)?),
            ("assert", [base, inner]) => Term::Assert(Self::base(base)?, self.term(inner)?),
            (head, _) => return Err(format!("unknown form `{head}`")),
        };
        Ok(term)
    }
}

/// The programs that Lean wrote.
pub const PROGRAMS: &str = include_str!("../../../../proofs/typekernel/examples/programs.txt");

/// Returns a kernel without any types.
pub fn empty_kernel() -> Kernel {
    Kernel::new(Limits::default())
}
