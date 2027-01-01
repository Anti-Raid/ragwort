//! `enum:`, as types and definitions that the rest of the elaborator knows already.
//!
//! Each variant with fields of its own, such as `Shape:Circle`, is a struct. The enum `Shape` is a data type with one constructor for each variant, whose only part is
//! the variant. That constructor does not exist when the program runs: the value is the variant itself. So it is a conversion, like that of `'()` to a list.
//!
//! With `#:symbols`, the constructors have no parts, and stand for the symbols themselves.
//!
//! Everything that is known about an enum is written as the forms of a definition file, so the kernel checks the same things as for a library. The names in them are
//! `Enum:7` and `Variant:8` with the numbers of the data types, which no program can write.

use std::collections::HashSet;

use ragwort_typekernel::{Base, Count, Entry, Lit, Mode, Term, TermId};

use super::items::{Header, Item};
use super::terms::{Argument, ArmSource, Branch};
use super::{DataForm, Definitions, Elab, Excluded, Fact, Failure, Global, Name, Scope, TypeName, Typed, VariantTest};
use crate::sexpr::{SExpr, SExprKind};
use crate::term::{Problem, Span};

impl Definitions {
    /// In an enum with more variants, tests rule none out. Each variant needs a definition with a proof for each other one.
    const MAX_RULED_OUT: usize = 64;

    /// Returns the name in the definitions of an enum for its type or that of a variant.
    fn enum_name(&self, data: u32) -> String {
        if self.data[data as usize].owner.is_some() {
            format!("Variant:{data}")
        } else {
            format!("Enum:{data}")
        }
    }

    /// Returns the overload that is the test for an enum or a variant, or nothing for a struct, whose test the kernel knows.
    pub(super) fn enum_test(&self, data: u32) -> Option<String> {
        let names = &self.data[data as usize];
        if names.owner.is_some() || matches!(names.form, DataForm::Enum | DataForm::Symbols) {
            Some(format!("{}?", self.enum_name(data)))
        } else {
            None
        }
    }

    /// Returns the name in the definitions for the constructor of an enum with the number `index`.
    pub(super) fn wrapper(index: usize) -> String {
        format!("variant-{index}")
    }

    /// Adds the definitions for the enum with the number `data`. Its variants are the next `count` data types, or symbols. `tested` has the types whose tests the module uses.
    pub(super) fn define_enum(&mut self, data: u32, count: u32, tested: &HashSet<u32>, span: Span) -> Elab<()> {
        let whole = self.enum_name(data);
        self.types.insert(whole.clone(), TypeName::Data(data));
        let mut text = format!(
            "(test: {whole}?/any {whole}) (total: ({whole}?/own [e {whole}]) -> Bool #t) (overload: {whole}? {whole}?/own {whole}?/any) (common-type: {whole})"
        );
        if self.data[data as usize].form == DataForm::Symbols {
            let mut arms = String::new();
            for index in 0..count as usize {
                arms += &format!(" [{0} '{0}]", Self::wrapper(index));
            }
            text += &format!("(coerce: ({whole}-as-symbol [e {whole}]) -> Symbol (match e{arms}))");
        } else {
            for index in 0..count as usize {
                text += &self.variant_forms(data, index, count as usize, tested);
            }
        }
        // The constructors belong to this enum only while its definitions are read.
        for index in 0..count as usize {
            self.names.insert(Self::wrapper(index), Name::Constructor { data, ctor: index as u32 });
        }
        let trusted = self.trusted.len();
        let mut result = self.load_forms(data, &text, span);
        if result.is_ok() && self.data[data as usize].form == DataForm::Enum {
            result = self.define_last(data, count as usize, tested, span);
        }
        // The module itself declares them, so no file has to be trusted for it.
        self.trusted.truncate(trusted);
        for index in 0..count as usize {
            self.names.remove(&Self::wrapper(index));
        }
        result
    }

    /// Returns the definitions for one variant of an enum. Without a test in the module, only the one for an `Any` is there, for patterns.
    fn variant_forms(&mut self, data: u32, index: usize, count: usize, tested: &HashSet<u32>) -> String {
        let (whole, number) = (self.enum_name(data), data + 1 + index as u32);
        let own = self.enum_name(number);
        self.types.insert(own.clone(), TypeName::Data(number));
        let shared = format!(
            "(coerce: ({own}-as-enum [v {own}]) -> {whole} ({} v)) (total: ({own}?/own [v {own}]) -> Bool #t) (test: {own}?/any {own})",
            Self::wrapper(index)
        );
        if !tested.contains(&number) {
            return format!("{shared} (overload: {own}? {own}?/own {own}?/any)");
        }
        let (mut tests, mut parts) = (String::new(), String::new());
        for other in 0..count {
            let (answer, part) = if other == index {
                ("#t", "v")
            } else {
                ("#f", "(absurd h)")
            };
            tests += &format!(" [({} v) {answer}]", Self::wrapper(other));
            parts += &format!(" [({} v) {part}]", Self::wrapper(other));
        }
        format!(
            "{shared}
             (total: ({own}?/enum [e {whole}]) -> Bool (match e{tests}))
             (overload: {own}? {own}?/own {own}?/enum {own}?/any)
             (narrow: ({own}?/enum e) #t ({own}-is [e {whole}] h) -> {own} (match e{parts}))"
        )
    }

    /// Adds a definition for each variant that gives a value of the enum as this variant, if the tests for all others failed.
    fn define_last(&mut self, data: u32, count: usize, tested: &HashSet<u32>, span: Span) -> Elab<()> {
        let value = SExpr { kind: SExprKind::Symbol("e".to_string()), span };
        let untested = (data + 1..=data + count as u32).filter(|number| !tested.contains(number)).count();
        for index in 0..count {
            let number = data + 1 + index as u32;
            let own = self.enum_name(number);
            let is_tested = tested.contains(&number);
            let test = match self.names.get(&format!("{own}?/enum")) {
                Some(Name::Variable(level)) => Some(*level),
                _ => None,
            };
            if untested > usize::from(!is_tested) || count > Self::MAX_RULED_OUT {
                if test.is_some() {
                    self.variant_tests.push(VariantTest { variant: number, test, last: None });
                }
                continue;
            }
            let (mut tests, mut proofs, mut parts) = (Vec::with_capacity(count), Vec::with_capacity(count), String::new());
            for other in 0..count {
                if other == index {
                    parts += &format!(" [({} v) v]", Self::wrapper(other));
                    continue;
                }
                let test = self.enum_name(data + 1 + other as u32);
                tests.extend(SExpr::read_all(&format!("({test}?/enum e)"))?.into_iter().map(|test| (test, false)));
                proofs.push(format!("h{other}"));
                parts += &format!(" [({} v) (absurd h{other})]", Self::wrapper(other));
            }
            let result = SExpr { kind: SExprKind::Symbol(own.clone()), span };
            let whole = SExpr { kind: SExprKind::Symbol(self.enum_name(data)), span };
            let body = SExpr::read_all(&format!("(match e{parts})"))?.into_iter().next().unwrap_or_else(|| value.clone());
            let header = Header { name: format!("{own}-is-last"), type_vars: Vec::new(), params: vec![("e".to_string(), whole)], proofs, result, body };
            self.start_item();
            let last = self.define_total(&header, &tests, span)?;
            self.variant_tests.push(VariantTest { variant: number, test, last: Some(last) });
        }
        Ok(())
    }

    /// Notes that the test for a variant failed, and returns what the variable is if only one variant is left. `inside` is the scope of the branch, whose innermost variable
    /// is the proof.
    pub(super) fn rule_out(&mut self, inside: &mut Scope, test: TermId) -> Elab<()> {
        let Some((function, arguments)) = self.tested_call(inside, test)? else { return Ok(()) };
        let (Term::Var(index), [(_, value)]) = (self.kernel.store.get(function), arguments.as_slice()) else { return Ok(()) };
        let function = inside.depth - 1 - index;
        let Some(variant) = self.variant_tests.iter().find(|known| known.test == Some(function)).map(|known| known.variant) else { return Ok(()) };
        let Some(level) = self.tested_level(inside, *value) else { return Ok(()) };
        inside.excluded.push(Excluded { level, variant, value: *value, depth: inside.depth });
        let Some(whole) = self.data[variant as usize].owner else { return Ok(()) };
        let (mut left, mut proofs) = (None, Vec::new());
        for other in whole + 1..=whole + self.data[whole as usize].variants.len() as u32 {
            let mut proof = None;
            for known in inside.excluded.iter().filter(|known| known.level == level && known.variant == other) {
                let by = inside.depth - known.depth;
                // The proof is about the value as the test had it.
                if self.kernel.store.shift(known.value, by)? == *value {
                    proof = Some(self.kernel.store.var(by)?);
                }
            }
            match proof {
                Some(proof) => proofs.push((Count::Erased, proof)),
                None if left.is_none() => left = Some(other),
                None => return Ok(()),
            }
        }
        let Some(left) = left else { return Ok(()) };
        let Some(last) = self.variant_tests.iter().find(|known| known.variant == left).and_then(|known| known.last) else { return Ok(()) };
        let mut list = vec![(Count::Many, *value)];
        list.extend(proofs);
        let (function, arguments) = (self.variable(inside, last)?, self.argument_list(&list)?);
        let narrowed = Typed { term: self.add(Term::App(Mode::Total, function.term, arguments))?, ty: self.plain_type(left)?, mode: Mode::Total };
        inside.facts.push(Fact { level, value: narrowed, depth: inside.depth });
        Ok(())
    }

    fn load_forms(&mut self, data: u32, text: &str, span: Span) -> Elab<()> {
        let mut forms = SExpr::read_all(text)?;
        if self.data[data as usize].form == DataForm::Symbols {
            let names: Vec<String> = self.data[data as usize].variants.iter().filter_map(|variant| variant.symbol().map(str::to_string)).collect();
            for form in &mut forms {
                *form = Self::with_symbols(form, &names);
            }
        }
        for form in forms {
            let mut item = Item::read_one(&form)?;
            item.span = span;
            self.start_item();
            // The places in these forms mean nothing to the user.
            self.item(&item).map_err(|failure| match failure {
                Failure::Problem(problem) => Failure::Problem(Problem { span, ..problem }),
                refusal @ Failure::Refusal(_) => refusal,
            })?;
        }
        Ok(())
    }

    /// Returns the form with the symbol itself in each `(quote variant-3)`. A symbol can have any name, so it is never a part of the text.
    fn with_symbols(form: &SExpr, names: &[String]) -> SExpr {
        let SExprKind::List(shape, items, tail) = &form.kind else { return form.clone() };
        if let Some(("quote", [quoted])) = form.call()
            && let Some(position) = (0..names.len()).find(|index| quoted.symbol() == Some(&Self::wrapper(*index)))
        {
            let symbol = SExpr { kind: SExprKind::Symbol(names[position].clone()), span: quoted.span };
            return SExpr { kind: SExprKind::List(*shape, vec![items[0].clone(), symbol], None), span: form.span };
        }
        let items = items.iter().map(|item| Self::with_symbols(item, names)).collect();
        SExpr { kind: SExprKind::List(*shape, items, tail.clone()), span: form.span }
    }

    /// Returns the value of the type of its enum, if it is a variant. A variable that starts with one variant can get another later.
    pub(super) fn as_enum(&mut self, scope: &Scope, value: Typed) -> Elab<Typed> {
        let ty = self.exposed(scope, value.ty)?;
        let Some(whole) = self.data_of(ty).and_then(|data| self.data[data as usize].owner) else { return Ok(value) };
        let whole = self.plain_type(whole)?;
        self.convert(scope, value, whole, Span::default())
    }

    /// Returns a data type without parameters as a type.
    pub(super) fn plain_type(&mut self, data: u32) -> Elab<TermId> {
        let function = self.add(Term::Data(data))?;
        let done = self.kernel.store.done();
        self.add(Term::App(Mode::Total, function, done))
    }

    /// Returns the symbol as a value of the enum that is expected, if it is one of its variants.
    pub(super) fn symbol_of(&mut self, scope: &Scope, name: &str, hint: Option<TermId>, span: Span) -> Elab<Option<Typed>> {
        let Some(hint) = hint else { return Ok(None) };
        let mut wanted = self.exposed(scope, hint)?;
        if let Term::Nullable(inner) = self.kernel.store.get(wanted) {
            wanted = self.exposed(scope, inner)?;
        }
        let Some(data) = self.data_of(wanted).filter(|data| self.data[*data as usize].form == DataForm::Symbols) else { return Ok(None) };
        let Some(ctor) = self.data[data as usize].variants.iter().position(|variant| variant.symbol() == Some(name)) else {
            return Err(self.problem("unknown-variant", &[("name", format!("'{name}")), ("type", self.data[data as usize].name.clone())], span).into());
        };
        let constructor = self.add(Term::Ctor(data, ctor as u32))?;
        let done = self.kernel.store.done();
        let term = self.add(Term::App(Mode::Total, constructor, done))?;
        Ok(Some(Typed { term, ty: self.plain_type(data)?, mode: Mode::Total }))
    }

    /// Returns the value or the constructor that a variable of the module holds.
    pub(super) fn maker(&mut self, scope: &Scope, data: u32) -> Elab<Typed> {
        let constructor = self.add(Term::Ctor(data, 0))?;
        let names = &self.data[data as usize];
        if names.owner.is_some() && names.variants[0].fields.is_empty() {
            // There is one table of such a variant.
            let done = self.kernel.store.done();
            let term = self.add(Term::App(Mode::Total, constructor, done))?;
            return Ok(Typed { term, ty: self.plain_type(data)?, mode: Mode::Total });
        }
        Ok(Typed { term: constructor, ty: self.type_of_constant(scope, constructor)?, mode: Mode::Total })
    }

    /// Returns the struct or variant that a pattern names.
    pub(super) fn pattern_data(&self, name: &str) -> Option<u32> {
        self.structs.get(name).copied().filter(|data| self.data[*data as usize].form == DataForm::Struct)
    }

    /// Binds the fields of a pattern for the value `whole`.
    pub(super) fn pattern_fields(&mut self, scope: &Scope, whole: Typed, source: &ArmSource<'_>, data: u32) -> Elab<(Scope, Vec<(Typed, bool)>)> {
        let mut inside = scope.clone();
        let mut fields = Vec::with_capacity(source.fields.len());
        for (index, (name, var)) in (0..).zip(&source.fields) {
            let field = self.data[data as usize].variants[0].fields[index as usize].clone();
            let field = self.field(scope, whole, &field, source.span)?;
            let field = Typed { term: self.kernel.store.shift(field.term, index)?, ty: self.kernel.store.shift(field.ty, index)?, mode: field.mode };
            inside = self.extend_as(&inside, name, *var, Self::entry(field))?;
            fields.push((field, false));
        }
        Ok((inside, fields))
    }

    /// Elaborates a `match` on a value of the enum `data`.
    pub(super) fn match_enum(&mut self, scope: &Scope, data: u32, typed: Typed, sources: &[ArmSource<'_>], hint: Option<TermId>, span: Span) -> Elab<Typed> {
        let Typed { term, ty, mode } = typed;
        let names = self.data[data as usize].clone();
        let is_symbols = names.form == DataForm::Symbols;
        let mut full = Vec::with_capacity(names.variants.len());
        for (index, variant) in (1..).zip(&names.variants) {
            full.push(match variant.symbol() {
                Some(symbol) => format!("'{symbol}"),
                None => self.data[(data + index) as usize].name.clone(),
            });
        }
        // The variant that each arm takes, or nothing for an arm that takes all others.
        let mut chosen = Vec::with_capacity(sources.len());
        for source in sources {
            let Some(name) = &source.name else {
                chosen.push(None);
                continue;
            };
            let position = match source.tested {
                Some(number) => number.checked_sub(data + 1).map(|position| position as usize).filter(|position| *position < full.len()),
                None => full.iter().position(|full| full == name),
            };
            let Some(position) = position else {
                return Err(self.problem("unknown-variant", &[("name", name.clone()), ("type", names.name)], source.span).into());
            };
            chosen.push(Some(position));
            if !is_symbols && source.tested.is_none() {
                self.check_patterns(data + 1 + position as u32, std::slice::from_ref(source))?;
            }
        }
        let missing: Vec<String> = full.iter().enumerate().filter(|(index, _)| !chosen.iter().any(|arm| arm.is_none_or(|position| position == *index))).map(|(_, name)| format!("`{name}`")).collect();
        if !missing.is_empty() {
            return Err(self.problem("missing-arm", &[("name", missing.join(", "))], span).into());
        }
        let known = if mode == Mode::Total {
            Some(term)
        } else {
            None
        };
        let Term::App(_, _, params) = self.kernel.store.get(ty) else { return Err(self.unsupported("this `match`", span)) };
        let level = self.tested_level(scope, term);
        let void = self.add(Term::Base(Base::Void))?;
        let (mut branches, mut domains) = (Vec::with_capacity(full.len()), Vec::with_capacity(full.len()));
        for ctor in 0..full.len() as u32 {
            let Some(mut rest) = self.kernel.arm_type(Mode::Total, data, ctor, params, known, void)? else {
                return Err(self.unsupported("this `match`", span));
            };
            let Some(source) = sources.iter().zip(&chosen).find(|(_, arm)| arm.is_none_or(|position| position == ctor as usize)).map(|(source, _)| source) else { continue };
            let mut arm = scope.clone();
            let mut own = Vec::new();
            while let Term::Pi(count, domain, next) = self.kernel.store.get(rest) {
                own.push((count, domain));
                arm = self.extend(&arm, "", Entry::plain(count, domain))?;
                rest = next;
            }
            let (mut inside, mut fields) = (arm.clone(), Vec::new());
            if !is_symbols {
                let whole = self.variable(&arm, scope.depth)?;
                if let Some(level) = level {
                    // The matched variable is the variant here.
                    arm.facts.push(Fact { level, value: whole, depth: arm.depth });
                    inside.clone_from(&arm);
                }
                if source.name.is_some() && source.tested.is_none() {
                    (inside, fields) = self.pattern_fields(&arm, whole, source, data + 1 + ctor)?;
                }
            }
            let below = self.below(hint, scope, inside.depth - scope.depth)?;
            let value = self.infer(&inside, source.body, below)?;
            let value = self.wrapped(&inside, fields, value)?;
            branches.push(Branch { scope: arm, value, span: source.body.span() });
            domains.push(own);
        }
        self.finished_match(scope, data, term, mode, branches, domains, hint)
    }

    /// Returns a call of the test for a struct, an enum or a variant.
    pub(super) fn test_of_data(&mut self, scope: &Scope, data: u32, value: Typed, span: Span) -> Elab<Typed> {
        let Some(name) = self.enum_test(data) else {
            let test = self.add(Term::IsData(data))?;
            let term = self.kernel.store.call(test, &[value.term])?;
            return Ok(Typed { term, ty: self.add(Term::Base(Base::Bool))?, mode: Mode::Total });
        };
        let Some(Name::Overload(overload)) = self.names.get(&name).cloned() else { return Err(self.unsupported("this test", span)) };
        self.overloaded(scope, &name, &overload, &[Argument::Ready(value, span, None)], None, span)
    }

    /// Returns the name of the test that a variable of the module holds, if it is for an enum or a variant.
    pub(super) fn global_test(&self, global: u32) -> Option<String> {
        match self.globals.get(global as usize) {
            Some(Some(Global::Test(data))) => self.enum_test(*data),
            _ => None,
        }
    }

    /// Returns the symbol that a constructor of an enum with `#:symbols` stands for.
    pub(super) fn symbol_literal(&mut self, data: u32, ctor: u32) -> Option<Lit> {
        let name = self.data.get(data as usize)?.variants.get(ctor as usize)?.symbol()?.to_string();
        self.other_literal("symbol", &name)
    }
}
