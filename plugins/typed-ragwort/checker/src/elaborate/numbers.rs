//! Arithmetic. The types of the arguments pick the operation, see "Numeric Types & Overflow Semantics" in SPEC.md.

use ragwort_typekernel::{Base, Lit, NumOp, NumRow};

use crate::builtins::{BuiltinId, Operation};
use crate::term::Span;

use super::code::{CodeId, Expr};
use super::terms::{Arg, Want};
use super::types::{HostSignature, Shape};
use super::{Elaborator, Failure, Step};

impl Elaborator<'_> {
    /// Returns the operation that takes numbers of both types without a loss.
    fn row_of(first: NumRow, second: NumRow) -> NumRow {
        if first == second {
            return first;
        }
        // An exact 0 can take the place of a float, as in `(* 0 1.5)`, so the result is only some number.
        NumRow::Number
    }

    /// Elaborates arguments that have to be numbers, and returns the operation for all of them.
    fn number_args(&mut self, name: &str, args: &[Arg]) -> Step<(Vec<CodeId>, NumRow)> {
        let (mut codes, mut row) = (Vec::with_capacity(args.len()), None);
        for arg in args {
            let code = self.visit_arg(*arg, Want::Infer)?;
            let ty = self.code.ty(code);
            let own = match self.shape(ty) {
                Shape::Base(Base::BigInt) => NumRow::Exact,
                Shape::Base(Base::Float) => NumRow::Float,
                Shape::Base(Base::Number) => NumRow::Number,
                // It never gets there.
                Shape::Base(Base::Never) => {
                    codes.push(code);
                    continue;
                }
                Shape::Base(Base::Any) => return Err(Failure::missing(self.arg_span(*arg), "arithmetic on `Any`")),
                _ => return Err(Failure::problem(self.arg_span(*arg), format!("`{name}` takes numbers, got `{}`", self.show(ty)))),
            };
            row = Some(match row {
                Some(row) => Self::row_of(row, own),
                None => own,
            });
            codes.push(code);
        }
        // `(+)` is 0.
        Ok((codes, row.unwrap_or(NumRow::Exact)))
    }

    /// Elaborates another procedure on numbers, such as `quotient` or `even?`. Returns nothing if `operation` is none.
    pub(super) fn on_numbers(&mut self, id: BuiltinId, operation: Operation, args: &[Arg], span: Span) -> Step<Option<CodeId>> {
        if HostSignature::of_numbers(operation, Base::Number, args.len()).is_none() {
            return Ok(None);
        }
        let name = &self.builtins.get(id).name;
        let (codes, row) = self.number_args(name, args)?;
        let Some(signature) = HostSignature::of_numbers(operation, row.base(), args.len()) else { return Ok(None) };
        let number = self.base(row.base())?;
        let mut args = Vec::with_capacity(codes.len());
        for code in codes {
            args.push(self.widen(code, number)?);
        }
        let ty = self.base(signature.result)?;
        Ok(Some(self.code.add(Expr::Builtin { id, args }, ty, span)))
    }

    /// Elaborates `+`, `-`, `*` and `/`.
    pub(super) fn numbers(&mut self, op: NumOp, name: &str, args: &[Arg], span: Span) -> Step<CodeId> {
        let (codes, mut row) = self.number_args(name, args)?;
        let is_sum = matches!(op, NumOp::Add | NumOp::Mul);
        let mut codes = codes.into_iter();
        let mut result = match codes.next() {
            Some(first) if codes.len() > 0 || is_sum => first,
            Some(only) => {
                // `(- x)` and `(/ x)`. A float needs `-0.0` here, since `(- 0.0 0.0)` is `0.0` and `(- 0.0)` is `-0.0`.
                let start = match (op, row) {
                    (NumOp::Div, NumRow::Float) => Lit::Float(1.0_f64.to_bits()),
                    (NumOp::Div, _) => Lit::Int(1),
                    (_, NumRow::Float) => Lit::Float((-0.0_f64).to_bits()),
                    (_, NumRow::Number) => return Err(Failure::missing(span, "the negative of a `Number`")),
                    _ => Lit::Int(0),
                };
                let start = self.literal(start, span)?;
                return self.number(op, row, start, only, span);
            }
            None if is_sum => {
                let start = i64::from(op == NumOp::Mul);
                return Ok(self.literal(Lit::Int(start), span)?);
            }
            None => return Err(Failure::problem(span, format!("`{name}` takes at least 1 arguments, got 0"))),
        };
        for code in codes {
            // The quotient of two integers can be a ratio.
            if op == NumOp::Div && self.code.ty(result) == self.base(Base::Number)? {
                row = NumRow::Number;
            }
            result = self.number(op, row, result, code, span)?;
        }
        Ok(result)
    }

    fn number(&mut self, op: NumOp, row: NumRow, left: CodeId, right: CodeId, span: Span) -> Step<CodeId> {
        let operand = self.base(row.base())?;
        let (left, right) = (self.widen(left, operand)?, self.widen(right, operand)?);
        let ty = self.base(op.gives(row))?;
        Ok(self.code.add(Expr::Number { op, row, left, right }, ty, span))
    }

    /// Elaborates a comparison of two numbers, or returns nothing for another test.
    pub(super) fn comparison(&mut self, name: &str, args: &[Arg], span: Span) -> Step<Option<CodeId>> {
        if !matches!(name, "=" | "<" | ">" | "<=" | ">=") {
            return Ok(None);
        }
        let (codes, row) = self.number_args(name, args)?;
        let (left, right) = (codes[0], codes[1]);
        match name {
            "=" => return Ok(Some(self.number(NumOp::Equal, row, left, right, span)?)),
            "<" => return Ok(Some(self.number(NumOp::Less, row, left, right, span)?)),
            _ => {}
        }
        // The other tests use an argument twice or in the other order, so both are computed first.
        let (first, second) = (self.code.new_var(Some(self.code.ty(left)), false), self.code.new_var(Some(self.code.ty(right)), false));
        let (small, large) = if name == "<=" {
            (first, second)
        } else {
            (second, first)
        };
        let mut test = self.compare_vars(NumOp::Less, row, small, large, span)?;
        if name != ">" {
            // `(<= x y)` is not `(not (< y x))`: both are false for a NaN.
            let same = self.compare_vars(NumOp::Equal, row, small, large, span)?;
            let yes = self.literal(Lit::Bool(true), span)?;
            test = self.branches(test, None, yes, same, span)?;
        }
        let inside = self.let_(second, right, test, span);
        Ok(Some(self.let_(first, left, inside, span)))
    }

    fn compare_vars(&mut self, op: NumOp, row: NumRow, left: crate::term::VarId, right: crate::term::VarId, span: Span) -> Step<CodeId> {
        let mut codes = Vec::with_capacity(2);
        for var in [left, right] {
            let Some(ty) = self.code.var_type(var) else {
                return Err(Failure::problem(span, "a variable of the elaborator has no type"));
            };
            codes.push(self.code.add(Expr::Local(var), ty, span));
        }
        self.number(op, row, codes[0], codes[1], span)
    }
}
