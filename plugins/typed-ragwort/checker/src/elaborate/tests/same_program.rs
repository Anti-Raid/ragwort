use ragwort_typekernel::{Lit, NumOp};

use super::Comparison;
use crate::builtins::Builtins;
use crate::elaborate::code::{Code, CodeId, Expr, ListTest};
use crate::elaborate::{Elaborated, Elaborator};
use crate::old_front::Front;
use crate::ty::Types;

/// Every form that the elaborator knows, with two parts of the same type wherever that is possible. The kernel cannot tell those apart.
const PROGRAMS: [&str; 15] = [
    "(define: (f [a (Nullable Bool)] [b (Nullable Bool)] [c Bool]) -> (Nullable Bool) (if (and (and c #nil) a) a (and a (and c b))))",
    "(define: (use [x Any]) -> Void (void)) (define: (f [n Int]) -> Void (let loop ((i 0) (j 1)) (if (< i n) (begin (use (loop 9 i)) (loop j i)) 5)) (use n))",
    "(define: (g [x Int] [y Int]) -> Int (- x y)) (define: (f [a Int] [b Int]) -> Int (g (g a b) 7)) (f 1 2)",
    "(define: (f [a Bool] [b Bool] [c Bool]) -> Int (if (or (and a b) (not c)) 1 (if (if a b c) 2 3)))",
    "(define: (f [a Bool] [b Bool] [c Bool]) -> Bool (or (and a b) (if b c (not a))))",
    "(define: (f [a Float] [b Float]) -> Bool (if (< a b) (> a b) (if (<= a b) (>= a b) (= a (- b)))))",
    "(struct: P ([x Int] [y Int #:mutable])) (define: (f [p P] [q P]) -> P (set! p.y q.x) (P q.y p.x))",
    "(struct: P ([x Int])) (struct: Q ([x Int])) (define: (f [v Any]) -> Int (cond ((P? v) v.x) ((Q? v) v.x) ((int? v) v) ((string? v) (string-length v)) (else 0)))",
    "(define: [total Int] 0) (define: [other Int] 0) (define: (f [n Int]) -> Void (let loop ((i 0) (s n)) (when (< i n) (set! total (+ total s)) (loop (+ i 1) i))) (set! other 5))",
    "(define: (f [x (Nullable Int)] [n Int]) -> Int (define (up [k Int]) -> Int (down (* k 2 3))) (define (down [k Int]) -> Int (if (< k n) (up k) k)) (let ((y (up n)) (z 4)) (set! n z) (if (nil? x) y (+ x z))))",
    "(define: (f [s Symbol] [t Symbol]) -> Any (f 'a 'b) (f t s) (string-append \"a\" \"b\") (let ((g (lambda ([x Any]) (x 1 2.5)))) (g #t)) 12345678901234567890)",
    "(define: (f [xs (List Int)] [ys (List Int)]) -> (List Int) (if (null? xs) (append ys xs) (if (pair? ys) (cons (car ys) (cdr xs)) (list (cadr xs) (car xs) (car (cddr xs))))))",
    "(define: (f [xs (List Int)] [ys (List Int)]) -> Int (foldl - (foldl + 0 xs) (map (lambda (x y) (- x y)) (cons 1 ys) '(3 4 5))))",
    "(define: (f [p (Pair Int Int)] [q (Pair Int Int)]) -> (Pair Int Int) (let ((r (cons (car p) (cdr q)))) (if (< (car r) (cdr r)) (cons (cdr r) (car r)) '(1 . 2))))",
    "(define: (f [v Any] [w Any]) -> Any (cond ((list? v) (reverse v)) ((pair? w) (cdr w)) ((pair? v) (car v)) ((null? w) '(a (b c) ())) (else (list v w))))",
];

impl Code {
    /// Returns wrong versions of a step.
    fn damaged(&self, id: CodeId, others: &[CodeId]) -> Vec<Expr> {
        let expr = self.expr(id);
        let mut wrong = Vec::new();
        match expr.clone() {
            Expr::Literal(Lit::Bool(value)) => wrong.push(Expr::Literal(Lit::Bool(!value))),
            Expr::Literal(_) => wrong.push(Expr::Literal(Lit::Int(99))),
            Expr::If { test, proof, then, other } if self.text(then) != self.text(other) => wrong.push(Expr::If { test, proof, then: other, other: then }),
            Expr::Then { first, second } => {
                wrong.push(Expr::Then { first: second, second: first });
                // This drops a step.
                wrong.push(Expr::Widen(second));
            }
            Expr::Number { op, row, left, right } => {
                wrong.push(Expr::Number { op, row, left: right, right: left });
                let op = if op == NumOp::Less {
                    NumOp::Equal
                } else {
                    NumOp::Less
                };
                wrong.push(Expr::Number { op, row, left, right });
            }
            Expr::Field { value, index } => wrong.push(Expr::Field { value, index: 1 - index }),
            Expr::SetField { value, index, new } => {
                wrong.push(Expr::SetField { value, index: 1 - index, new });
                wrong.push(Expr::SetField { value: new, index, new: value });
            }
            Expr::Call { callee, args } if args.len() > 1 => {
                let reversed = args.into_iter().rev().collect();
                wrong.push(Expr::Call { callee, args: reversed });
            }
            Expr::CallAny { callee, mut args } => {
                args.reverse();
                wrong.push(Expr::CallAny { callee, args });
            }
            Expr::Builtin { id, mut args } if args.len() > 1 => {
                args.reverse();
                wrong.push(Expr::Builtin { id, args });
            }
            Expr::Make { kind, mut fields } => {
                fields.reverse();
                wrong.push(Expr::Make { kind, fields });
            }
            Expr::Lambda { mut params, body } if params.len() > 1 => {
                params.reverse();
                wrong.push(Expr::Lambda { params, body });
            }
            Expr::Letrec { mut bindings, body } if bindings.len() > 1 => {
                bindings.reverse();
                wrong.push(Expr::Letrec { bindings, body });
            }
            Expr::IsStruct { kind, value, narrow } => wrong.push(Expr::IsStruct { kind: 1 - kind, value, narrow }),
            Expr::IsPair { id, list, value, narrow } => wrong.push(Expr::IsPair { id, list: !list, value, narrow }),
            Expr::TestList { value, test } => {
                let test = match test {
                    ListTest::Null => ListTest::Pair,
                    ListTest::Pair => ListTest::Null,
                };
                wrong.push(Expr::TestList { value, test });
            }
            Expr::Generic { id, types, mut args } if args.len() > 1 => {
                args.reverse();
                wrong.push(Expr::Generic { id, types, args });
            }
            Expr::Items { mut items, tail } => {
                let all = items.clone();
                if let Some(last) = items.pop() {
                    wrong.push(Expr::Items { items, tail });
                    if all.len() > 1 {
                        wrong.push(Expr::Items { items: all.into_iter().rev().collect(), tail });
                    }
                    wrong.push(Expr::Items { items: vec![last, last, last, last], tail });
                }
            }
            Expr::Pair { first, rest } => wrong.push(Expr::Pair { first: rest, rest: first }),
            Expr::Half { value, rest } => {
                wrong.push(Expr::Half { value, rest: !rest });
                // This leaves out a step.
                wrong.push(Expr::Widen(value));
            }
            _ => {}
        }
        // Any other step in its place is wrong too, unless it does the same.
        for other in others {
            if self.text(*other) != self.text(id) {
                wrong.push(self.expr(*other).clone());
            }
        }
        wrong
    }

    /// Shows what a step does. Steps with the same text do the same, apart from the value of a step that ends with `#<void>`, which nothing uses.
    fn text(&self, mut code: CodeId) -> String {
        loop {
            code = match self.expr(code) {
                Expr::Widen(inner) | Expr::Convert(inner) | Expr::Narrow { value: inner, .. } | Expr::NarrowList { value: inner, .. } => *inner,
                Expr::Then { first, second } if matches!(self.expr(*second), Expr::Literal(Lit::Void)) => *first,
                Expr::Call { callee, args } if args.is_empty() => match self.branch(*callee) {
                    Some(branch) => branch,
                    None => break,
                },
                _ => break,
            };
        }
        let mut shown = String::new();
        // The numbers of the parts say nothing.
        for word in format!("{:?}", self.expr(code)).split("CodeId(") {
            shown.push_str(word.trim_start_matches(|letter: char| letter.is_ascii_digit()));
        }
        for part in self.parts(code) {
            shown.push_str(&self.text(part));
        }
        shown
    }

    /// Returns the body of the procedure for a branch that the variable `callee` holds.
    fn branch(&self, callee: CodeId) -> Option<CodeId> {
        let Expr::Local(called) = self.expr(callee) else { return None };
        for id in self.ids() {
            if let Expr::Let { var, value, .. } = self.expr(id)
                && var == called
                && let Expr::Lambda { body, .. } = self.expr(*value)
            {
                return Some(*body);
            }
        }
        None
    }

    fn is_cast(&self, code: CodeId) -> bool {
        matches!(self.expr(code), Expr::Widen(_) | Expr::Convert(_) | Expr::Narrow { .. } | Expr::NarrowList { .. })
    }

    /// Adds the steps that `code` runs to `steps`.
    fn reachable(&self, code: CodeId, steps: &mut Vec<CodeId>) {
        if steps.contains(&code) {
            return;
        }
        steps.push(code);
        for part in self.parts(code) {
            self.reachable(part, steps);
        }
    }

    fn parts(&self, code: CodeId) -> Vec<CodeId> {
        match self.expr(code).clone() {
            Expr::Literal(_) | Expr::Local(_) | Expr::Global(_) | Expr::Maker(_) => Vec::new(),
            Expr::If { test, then, other, .. } => vec![test, then, other],
            Expr::Then { first, second } => vec![first, second],
            Expr::Let { value, body, .. } => vec![value, body],
            Expr::Letrec { bindings, body } => {
                let mut parts = vec![body];
                for (_, value) in bindings {
                    parts.push(value);
                }
                parts
            }
            Expr::SetLocal(_, value) | Expr::SetGlobal(_, value) | Expr::Widen(value) | Expr::Convert(value) | Expr::IsNil { value } => vec![value],
            Expr::Lambda { body, .. } => vec![body],
            Expr::Call { callee, mut args } | Expr::CallAny { callee, mut args } => {
                args.push(callee);
                args
            }
            Expr::Number { left, right, .. } => vec![left, right],
            Expr::Builtin { args, .. } | Expr::Generic { args, .. } => args,
            Expr::Items { mut items, tail } => {
                items.extend(tail);
                items
            }
            Expr::Pair { first, rest } => vec![first, rest],
            Expr::Make { fields, .. } => fields,
            Expr::Field { value, .. } | Expr::IsStruct { value, .. } | Expr::IsBase { value, .. } | Expr::Narrow { value, .. } => vec![value],
            Expr::Half { value, .. } | Expr::IsPair { value, .. } | Expr::TestList { value, .. } | Expr::NarrowList { value, .. } => vec![value],
            Expr::SetField { value, new, .. } => vec![value, new],
        }
    }
}

/// Damages each step of each program in many ways. The comparison has to notice, whether or not the types are still right.
#[test]
fn every_damaged_step_is_noticed() {
    let mut types = Types::new();
    let builtins = Builtins::load(&mut types).expect("the table of library procedures is right");
    let mut count = 0;
    for source in PROGRAMS {
        let module = Front::read(source, &builtins).expect("a module");
        let mut done: Elaborated = Elaborator::new(&module, &builtins, &types).elaborate().unwrap_or_else(|problems| panic!("{source}\n{problems}"));
        let mut steps = Vec::new();
        for item in done.items.clone() {
            done.code.reachable(item.code, &mut steps);
        }
        for step in &steps {
            // Casts change nothing, so a step may be replaced by a cast of itself.
            if done.code.is_cast(*step) {
                continue;
            }
            let mut others = Vec::new();
            for other in &steps {
                // A step cannot contain itself.
                let mut inside = Vec::new();
                done.code.reachable(*other, &mut inside);
                if !inside.contains(step) && !done.code.is_cast(*other) {
                    others.push(*other);
                }
            }
            for wrong in done.code.damaged(*step, &others) {
                let shown = format!("{wrong:?}");
                let right = done.code.replace(*step, wrong);
                assert!(Comparison::new(&module, &builtins, &done).check().is_err(), "nobody noticed {shown} in place of {right:?}:\n{source}");
                done.code.replace(*step, right);
                count += 1;
            }
        }
        assert!(Comparison::new(&module, &builtins, &done).check().is_ok(), "{source}");
    }
    assert!(count > 5_000, "only {count} damaged programs");
}
