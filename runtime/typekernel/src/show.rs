//! Terms as text, for messages.

use crate::store::Store;
use crate::term::{Base, Level, Lit, Mode, NumOp, Prim, Term, TermId};

/// The longest text that a message shows. Terms can be much larger than their number of parts, since equal parts are stored once.
const LONGEST: usize = 400;

impl Store {
    /// Returns a term as text. `v0` is the innermost variable, and `v1` the next one.
    pub fn show(&self, term: TermId) -> String {
        let mut text = String::new();
        self.write(term, &mut text);
        if text.len() > LONGEST {
            text = text.chars().take(LONGEST).collect();
            text.push_str(" ...");
        }
        text
    }

    fn write(&self, term: TermId, text: &mut String) {
        if text.len() > LONGEST {
            return;
        }
        let shape = self.get(term);
        match shape {
            Term::Var(index) => text.push_str(&format!("v{index}")),
            Term::Sort(Level::Type(0)) => text.push_str("Type"),
            Term::Sort(Level::Type(level)) => text.push_str(&format!("Type{level}")),
            Term::Sort(Level::Prop(_)) => text.push_str("Prop"),
            Term::Base(base) => text.push_str(Self::base_name(base)),
            Term::Lit(literal) => self.write_literal(literal, text),
            Term::Prim(prim) => text.push_str(&Self::prim_name(prim)),
            Term::IsData(data) => text.push_str(&format!("data{data}?")),
            Term::Data(data) => text.push_str(&format!("data{data}")),
            Term::Ctor(data, ctor) => text.push_str(&format!("ctor{data}.{ctor}")),
            Term::False => text.push_str("False"),
            Term::Refl => text.push_str("refl"),
            Term::Done => {}
            Term::Arg(_, argument, rest) => {
                text.push(' ');
                self.write(argument, text);
                self.write(rest, text);
            }
            Term::App(_, function, arguments) => {
                text.push('(');
                self.write(function, text);
                self.write(arguments, text);
                text.push(')');
            }
            Term::Pi(_, domain, rest) => {
                text.push('[');
                self.write(domain, text);
                text.push_str("] ");
                self.write(rest, text);
            }
            // The types that are written on terms make messages hard to read.
            Term::The(_, inner) | Term::Up(_, inner) | Term::Down(_, inner, _) | Term::Body(_, inner) => self.write(inner, text),
            _ => {
                text.push('(');
                text.push_str(Self::form_name(shape));
                for (part, _) in shape.parts().iter() {
                    if part != self.done() {
                        text.push(' ');
                        self.write(part, text);
                    }
                }
                text.push(')');
            }
        }
    }

    fn write_literal(&self, literal: Lit, text: &mut String) {
        match literal {
            Lit::Int(value) => text.push_str(&value.to_string()),
            Lit::Big(digits) | Lit::Number(digits) => text.push_str(self.get_text(digits)),
            Lit::Float(bits) => text.push_str(&f64::from_bits(bits).to_string()),
            Lit::Other(kind, value) => text.push_str(&format!("other{kind}.{value}")),
            Lit::String(string) => text.push_str(&format!("{:?}", self.get_text(string))),
            Lit::Bool(true) => text.push_str("#t"),
            Lit::Bool(false) => text.push_str("#f"),
            Lit::Void => text.push_str("#void"),
            Lit::Nil => text.push_str("#nil"),
            Lit::None => text.push_str("#none"),
        }
    }

    fn base_name(base: Base) -> &'static str {
        match base {
            Base::Any => "Any",
            Base::Never => "Never",
            Base::Int => "Int",
            Base::BigInt => "BigInt",
            Base::Float => "Float",
            Base::Number => "Number",
            Base::String => "String",
            Base::Bool => "Bool",
            Base::Void => "Void",
            Base::Nil => "Nil",
            Base::None => "None",
            Base::Other(_) => "Other",
        }
    }

    fn prim_name(prim: Prim) -> String {
        let name = match prim {
            Prim::Arith(NumOp::Add, _) => "+",
            Prim::Arith(NumOp::Sub, _) => "-",
            Prim::Arith(NumOp::Mul, _) => "*",
            Prim::Arith(NumOp::Div, _) => "/",
            Prim::Arith(NumOp::Less, _) => "<",
            Prim::Arith(NumOp::Equal, _) => "=?",
            Prim::StringLength => "string-length",
            Prim::Is(base) => return format!("{}?", Self::base_name(base).to_lowercase()),
            Prim::IsNil => "nil?",
            Prim::Truthy => "truthy?",
            Prim::Same(_) | Prim::SameBox => "eq?",
            Prim::Box => "box",
            Prim::Unbox => "unbox",
            Prim::SetBox => "set-box!",
            Prim::Freeze => "table-freeze!",
            Prim::CopyTable => "table-copy",
            Prim::Read => "table-ref",
            Prim::Write => "table-set!",
            Prim::AsBox => "as-box",
            Prim::AsEffect => "as-effect",
            Prim::Host(number) => return format!("host{number}"),
            Prim::Raise => "raise",
            Prim::CallCc => "call/cc",
            Prim::MakeEffect => "make-effect",
            Prim::Copy => "effect/copy",
            Prim::Cancel => "effect/cancel",
        };
        name.to_string()
    }

    fn form_name(term: Term) -> &'static str {
        match term {
            Term::Ret(Mode::Total, _) => "=>",
            Term::Ret(Mode::Prog, _) => "->",
            Term::All(_) => "forall",
            Term::Lam(..) => "lambda",
            Term::Fix(..) | Term::Again(..) => "recursive",
            Term::Let(..) | Term::LetRun(..) => "let",
            Term::LetRec(..) => "letrec",
            Term::Declare(..) => "declare",
            Term::Assign(..) => "set!",
            Term::SetField(..) => "set-field!",
            Term::Perform(..) => "perform",
            Term::Handle(..) => "handle",
            Term::Arm(..) => "arm",
            Term::Guard(..) => "guard",
            Term::Assert(..) => "assert",
            Term::AppAny(..) => "call",
            Term::BoxOf(_) => "Box",
            Term::Effect(..) => "Effect",
            Term::Resumption(..) => "Resumption",
            Term::Ite(..) => "if",
            Term::Match(..) => "match",
            Term::Case(..) => "case",
            Term::Field(..) => "field",
            Term::Nullable(_) => "nullable",
            Term::Such(..) => "Where",
            Term::Eq(..) => "=",
            Term::Part(..) => "smaller",
            Term::Proof(_) => "by",
            Term::Absurd(..) => "absurd",
            _ => "...",
        }
    }
}
