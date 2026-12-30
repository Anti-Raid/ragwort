//! Runs functions in L5 form, before and after `Program::unbox`. Both have to give the same result for the same module variables, and the values that
//! the pass takes as fixnums have to be fixnums.

use ragwort_common_alloc::Arena as Trees;
use ragwort_common_intrinsics::Intrinsic;
use ragwort_common_types::gc::{Arena, Mutation, Value};
use ragwort_common_types::syntax::SyntaxSpan;
use std::vec::Vec;

use crate::front::{Core, Place};
use crate::passes::l5::{Block, End, Function, Inst, Program, UnboxedOp, Val};
use crate::passes::{CompilerOptions, Pipeline, Prim, SlotOp, Var};

/// A tagged value.
#[derive(Clone, Copy, Debug)]
enum Datum {
    /// An exact integer, a fixnum or a bignum.
    Int(i128),
    Float(f64),
    Bool(bool),
    Other,
}

impl PartialEq for Datum {
    fn eq(&self, other: &Datum) -> bool {
        match (*self, *other) {
            (Datum::Int(first), Datum::Int(second)) => first == second,
            // -0.0 is not 0.0, and any NaN is as good as another.
            (Datum::Float(first), Datum::Float(second)) => first.to_bits() == second.to_bits() || first.is_nan() && second.is_nan(),
            (Datum::Bool(first), Datum::Bool(second)) => first == second,
            (Datum::Other, Datum::Other) => true,
            _ => false,
        }
    }
}

impl Datum {
    fn is_fixnum(self) -> bool {
        matches!(self, Datum::Int(number) if number >= i128::from(Value::MIN_FIXNUM) && number <= i128::from(Value::MAX_FIXNUM))
    }
}

/// What a value of the function holds.
#[derive(Clone, Copy, Debug)]
enum Cell {
    Unset,
    Tagged(Datum),
    I64(i64),
    F64(f64),
    Bool(bool),
}

/// Why a run ends without a value.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Stop {
    /// The program raises an error.
    Raised,
    /// The interpreter does not go on: too many steps, or a number that it does not compute as the runtime does.
    GivesUp,
}

struct Run<'r> {
    slots: &'r [Datum],
    cells: Vec<Cell>,
    steps: usize,
}

impl Run<'_> {
    fn tagged(&self, value: Val) -> Datum {
        match self.cells[value.0 as usize] {
            Cell::Tagged(datum) => datum,
            other => panic!("{value} is {other:?}, not a tagged value"),
        }
    }

    fn i64(&self, value: Val) -> i64 {
        match self.cells[value.0 as usize] {
            Cell::I64(number) => number,
            other => panic!("{value} is {other:?}, not an unboxed fixnum"),
        }
    }

    fn f64(&self, value: Val) -> f64 {
        match self.cells[value.0 as usize] {
            Cell::F64(number) => number,
            other => panic!("{value} is {other:?}, not an unboxed flonum"),
        }
    }

    /// Runs `function`, whose parameters it does not set.
    fn run<'gc>(mc: &Mutation<'gc>, function: &Function<'_, 'gc>, slots: &[Datum], steps: usize) -> (Result<Datum, Stop>, usize) {
        let mut run = Run { slots, cells: vec![Cell::Unset; function.values as usize], steps };
        run.cells[function.this.0 as usize] = Cell::Tagged(Datum::Other);
        let result = run.blocks(mc, function);
        (result, steps - run.steps)
    }

    fn blocks<'gc>(&mut self, mc: &Mutation<'gc>, function: &Function<'_, 'gc>) -> Result<Datum, Stop> {
        let mut at = Block(0);
        loop {
            let block = &function.blocks[at.0 as usize];
            for inst in &block.insts {
                if self.steps == 0 {
                    return Err(Stop::GivesUp);
                }
                self.steps -= 1;
                let result = self.inst(mc, inst)?;
                self.cells[inst.defs()[0].0 as usize] = result;
            }
            match &block.end {
                End::Jump(to, args) => {
                    let passed: Vec<Cell> = args.iter().map(|arg| self.cells[arg.0 as usize]).collect();
                    for (param, cell) in function.blocks[to.0 as usize].params.iter().zip(passed) {
                        self.cells[param.0 as usize] = cell;
                    }
                    at = *to;
                }
                End::Branch { test, then, other } => {
                    let holds = match self.cells[test.0 as usize] {
                        Cell::Bool(holds) => holds,
                        Cell::Tagged(datum) => datum != Datum::Bool(false),
                        cell => panic!("a branch on {cell:?}"),
                    };
                    at = *other;
                    if holds {
                        at = *then;
                    }
                }
                End::Return(value) => return Ok(self.tagged(*value)),
                end => panic!("{end:?}"),
            }
        }
    }

    fn inst<'gc>(&self, mc: &Mutation<'gc>, inst: &Inst<'_, 'gc>) -> Result<Cell, Stop> {
        Ok(match inst {
            Inst::Const(_, value) => Cell::Tagged(Run::datum(mc, *value)),
            Inst::ConstI64(_, number) => Cell::I64(*number),
            Inst::ConstF64(_, number) => Cell::F64(*number),
            Inst::UnboxI64 { src, .. } => match self.tagged(*src) {
                datum @ Datum::Int(number) if datum.is_fixnum() => Cell::I64(number as i64),
                datum => panic!("{src} is {datum:?}, not a fixnum"),
            },
            Inst::UnboxF64 { src, .. } => match self.tagged(*src) {
                Datum::Float(number) => Cell::F64(number),
                datum => panic!("{src} is {datum:?}, not a flonum"),
            },
            Inst::BoxI64 { src, .. } => Cell::Tagged(Datum::Int(self.i64(*src).into())),
            Inst::BoxF64 { src, .. } => Cell::Tagged(Datum::Float(self.f64(*src))),
            Inst::BoxBool { src, .. } => match self.cells[src.0 as usize] {
                Cell::Bool(holds) => Cell::Tagged(Datum::Bool(holds)),
                cell => panic!("{src} is {cell:?}, not an unboxed boolean"),
            },
            Inst::TestFlonum { src, .. } => match self.tagged(*src) {
                Datum::Float(number) => Cell::Bool(Value::inline_flonum(number).is_some()),
                _ => Cell::Bool(false),
            },
            Inst::Unboxed { op, args, .. } => self.unboxed(*op, args),
            Inst::Prim { prim: Prim::Slot(SlotOp::Load, slot), .. } => Cell::Tagged(self.slots[*slot as usize]),
            Inst::Prim { prim: Prim::Intrinsic(intrinsic), args, spread: false, .. } => {
                let args: Vec<Datum> = args.iter().map(|arg| self.tagged(*arg)).collect();
                Cell::Tagged(Run::intrinsic(*intrinsic, &args)?)
            }
            inst => panic!("{inst:?}"),
        })
    }

    fn datum<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Datum {
        if let Some(number) = value.as_fixnum() {
            Datum::Int(number.into())
        } else if let Some(number) = value.as_flonum(mc) {
            Datum::Float(number)
        } else if value == Value::TRUE || value == Value::FALSE {
            Datum::Bool(value == Value::TRUE)
        } else {
            Datum::Other
        }
    }

    fn unboxed(&self, op: UnboxedOp, args: &[Val]) -> Cell {
        use UnboxedOp::*;
        match (op, args) {
            (BoolNot, &[only]) => match self.cells[only.0 as usize] {
                Cell::Bool(holds) => Cell::Bool(!holds),
                cell => panic!("{only} is {cell:?}, not an unboxed boolean"),
            },
            (I64ToF64, &[only]) => {
                let number = self.i64(only);
                assert_eq!(number as f64 as i64, number, "a flonum holds it");
                Cell::F64(number as f64)
            }
            (I64Add | I64Sub | I64Mul | I64BitAnd, &[left, right]) => {
                let (left, right) = (i128::from(self.i64(left)), i128::from(self.i64(right)));
                let result = match op {
                    I64Add => left + right,
                    I64Sub => left - right,
                    I64Mul => left * right,
                    _ => left & right,
                };
                assert!(Datum::Int(result).is_fixnum(), "{op:?} of {left} and {right} is no fixnum");
                Cell::I64(result as i64)
            }
            (I64Eq | I64Lt | I64Le | I64Gt | I64Ge, &[left, right]) => {
                let (left, right) = (self.i64(left), self.i64(right));
                Cell::Bool(match op {
                    I64Eq => left == right,
                    I64Lt => left < right,
                    I64Le => left <= right,
                    I64Gt => left > right,
                    _ => left >= right,
                })
            }
            (_, &[left, right]) => {
                let (left, right) = (self.f64(left), self.f64(right));
                match op {
                    F64Add => Cell::F64(left + right),
                    F64Sub => Cell::F64(left - right),
                    F64Mul => Cell::F64(left * right),
                    F64Div => Cell::F64(left / right),
                    F64Eq => Cell::Bool(left == right),
                    F64Lt => Cell::Bool(left < right),
                    F64Le => Cell::Bool(left <= right),
                    F64Gt => Cell::Bool(left > right),
                    _ => Cell::Bool(left >= right),
                }
            }
            _ => panic!("{op:?} of {args:?}"),
        }
    }

    fn intrinsic(intrinsic: Intrinsic, args: &[Datum]) -> Result<Datum, Stop> {
        use Intrinsic::*;
        Ok(match (intrinsic, args) {
            (Not, &[only]) => Datum::Bool(only == Datum::Bool(false)),
            (IsFixnum, &[only]) => Datum::Bool(only.is_fixnum()),
            // Flonums that are equal can be two objects.
            (Eq, &[Datum::Float(_), _] | &[_, Datum::Float(_)]) => return Err(Stop::GivesUp),
            (Eq, &[left, right]) => Datum::Bool(left == right),
            (Add | Sub | Mul | Div | BitwiseAnd, &[Datum::Int(left), Datum::Int(right)]) => {
                let result = match intrinsic {
                    Add => left.checked_add(right),
                    Sub => left.checked_sub(right),
                    Mul => left.checked_mul(right),
                    Div if right == 0 => return Err(Stop::Raised),
                    Div if left % right != 0 => None,
                    Div => Some(left / right),
                    _ => Some(left & right),
                };
                Datum::Int(result.ok_or(Stop::GivesUp)?)
            }
            (NumEq | Lt | Le | Gt | Ge, &[Datum::Int(left), Datum::Int(right)]) => Datum::Bool(match intrinsic {
                NumEq => left == right,
                Lt => left < right,
                Le => left <= right,
                Gt => left > right,
                _ => left >= right,
            }),
            (Add | Sub | Mul | Div | NumEq | Lt | Le | Gt | Ge, &[left, right]) => {
                let numbers = match (left, right) {
                    (Datum::Float(left), Datum::Float(right)) => [left, right],
                    (Datum::Float(left), Datum::Int(right)) => [left, Run::exact(right)?],
                    (Datum::Int(left), Datum::Float(right)) => [Run::exact(left)?, right],
                    _ => return Err(Stop::Raised),
                };
                if intrinsic == Mul && (left == Datum::Int(0) || right == Datum::Int(0)) {
                    return Ok(Datum::Int(0));
                }
                if intrinsic == Div && right == Datum::Int(0) {
                    return Err(Stop::Raised);
                }
                if intrinsic == Div && left == Datum::Int(0) {
                    // The runtime may give an exact 0.
                    return Err(Stop::GivesUp);
                }
                let [left, right] = numbers;
                match intrinsic {
                    Add => Datum::Float(left + right),
                    Sub => Datum::Float(left - right),
                    Mul => Datum::Float(left * right),
                    Div => Datum::Float(left / right),
                    NumEq => Datum::Bool(left == right),
                    Lt => Datum::Bool(left < right),
                    Le => Datum::Bool(left <= right),
                    Gt => Datum::Bool(left > right),
                    _ => Datum::Bool(left >= right),
                }
            }
            (BitwiseAnd, _) => return Err(Stop::Raised),
            _ => panic!("{intrinsic:?} of {args:?}"),
        })
    }

    fn exact(number: i128) -> Result<f64, Stop> {
        if number.abs() > 1 << 53 {
            return Err(Stop::GivesUp);
        }
        Ok(number as f64)
    }
}

/// What the pass did to a program.
#[derive(Default)]
struct Seen {
    /// The operations on unboxed fixnums and flonums in the text of the program.
    fixnums: usize,
    flonums: usize,
    /// The kinds that are tested before copies of loops.
    tests: usize,
    /// The results that were compared.
    compared: usize,
}

impl Seen {
    fn add(&mut self, program: &Program<'_, '_>) {
        for inst in program.root().blocks.iter().flat_map(|block| block.insts.iter()) {
            match inst {
                Inst::Unboxed { op, .. } if op.arg_rep() == crate::passes::l5::Rep::I64 => self.fixnums += 1,
                Inst::Unboxed { .. } => self.flonums += 1,
                Inst::TestFlonum { .. } => self.tests += 1,
                _ => {}
            }
        }
    }

    /// Compiles the expression from `build`, and compares its runs with and without the pass for each list of module variables in `inputs`. Returns
    /// the function after the pass as text.
    fn compare(&mut self, build: impl for<'gc> FnOnce(&Mutation<'gc>) -> Core<'gc>, inputs: &[Vec<Datum>]) -> String {
        const STEPS: usize = 3_000;
        Arena::new(1 << 24, 0).mutate(|mc| {
            let trees = Trees::new();
            let pipeline = Pipeline { runtime: &crate::compiler::NoRuntime, options: CompilerOptions::DEFAULT };
            let mut program = pipeline.core_to_l5(mc, &trees, &build(mc), &mut crate::passes::ir::Origins::default()).expect("it compiles");
            pipeline.optimize_l5(&mut program);
            let before = program.clone();
            program.unbox(mc, &trees).expect("the pass takes it");
            program.verify().unwrap_or_else(|error| panic!("{error}\n{before}\n{program}"));
            self.add(&program);
            for slots in inputs {
                let (expected, steps) = Run::run(mc, before.root(), slots, STEPS);
                if expected == Err(Stop::GivesUp) {
                    continue;
                }
                let (result, _) = Run::run(mc, program.root(), slots, steps * 4 + 200);
                assert_eq!(result, expected, "with {slots:?}\n{before}\n{program}");
                self.compared += 1;
            }
            program.to_string()
        })
    }
}

fn var<'gc>(var: u32) -> Core<'gc> {
    Core::Ref(Place::Local(Var(var)))
}

fn slot<'gc>(slot: u32) -> Core<'gc> {
    Core::Ref(Place::Slot { slot, checked: false })
}

fn int<'gc>(number: i64) -> Core<'gc> {
    Core::Quote(Value::fixnum(number).unwrap())
}

fn float<'gc>(mc: &Mutation<'gc>, number: f64) -> Core<'gc> {
    Core::Quote(Value::flonum(mc, number).unwrap())
}

fn call<'gc>(intrinsic: Intrinsic, left: Core<'gc>, right: Core<'gc>) -> Core<'gc> {
    Core::Intrinsic(Prim::Intrinsic(intrinsic), vec![left, right], None)
}

fn when<'gc>(test: Core<'gc>, then: Core<'gc>, other: Core<'gc>) -> Core<'gc> {
    Core::If(Box::new(test), Box::new(then), Box::new(other))
}

/// Binds variable `n` to module variable `n`, for each up to `count`.
fn with_slots<'gc>(count: u32, body: Core<'gc>) -> Core<'gc> {
    Core::Let((0..count).map(|n| (Var(n), slot(n))).collect(), Box::new(body))
}

fn again<'gc>(label: u32, args: Vec<Core<'gc>>) -> Core<'gc> {
    Core::Continue(Var(label), args, SyntaxSpan::default())
}

fn leave<'gc>(label: u32, value: Core<'gc>) -> Core<'gc> {
    Core::Break(Var(label), Box::new(value), SyntaxSpan::default())
}

const EDGES: [Datum; 16] = [
    Datum::Int(0),
    Datum::Int(1),
    Datum::Int(-1),
    Datum::Int(7),
    Datum::Int(10),
    Datum::Int(Value::MAX_FIXNUM as i128),
    Datum::Int(Value::MAX_FIXNUM as i128 - 2),
    Datum::Int(Value::MIN_FIXNUM as i128),
    Datum::Int(Value::MAX_FIXNUM as i128 + 1),
    Datum::Float(0.5),
    Datum::Float(-0.0),
    Datum::Float(f64::NAN),
    Datum::Float(f64::INFINITY),
    Datum::Float(1e300),
    Datum::Float(-3.0),
    Datum::Other,
];

/// Returns each pair of [`EDGES`].
fn pairs() -> Vec<Vec<Datum>> {
    EDGES.iter().flat_map(|first| EDGES.iter().map(move |second| vec![*first, *second])).collect()
}

#[test]
fn a_loop_on_unknown_numbers_gets_a_copy_for_flonums() {
    use Intrinsic::*;
    // (let it ((zr 0.0) (zi 0.0) (i 0)) (if (= i 10) i (if (> (+ (* zr zr) (* zi zi)) 4.0) i (it (+ (- (* zr zr) (* zi zi)) cr) (+ (* 2.0 (* zr zi)) ci) (+ i 1)))))
    let mut seen = Seen::default();
    let text = seen.compare(
        |mc| {
            let (zr, zi, i) = (10, 11, 12);
            let square = |z: u32| call(Mul, var(z), var(z));
            let next = vec![
                call(Add, call(Sub, square(zr), square(zi)), var(0)),
                call(Add, call(Mul, float(mc, 2.0), call(Mul, var(zr), var(zi))), var(1)),
                call(Add, var(i), int(1)),
            ];
            let escaped = call(Gt, call(Add, square(zr), square(zi)), float(mc, 4.0));
            let body = when(call(NumEq, var(i), int(10)), leave(5, var(i)), when(escaped, leave(5, var(i)), again(5, next)));
            let start = vec![(Var(zr), float(mc, 0.0)), (Var(zi), float(mc, 0.0)), (Var(i), int(0))];
            with_slots(2, Core::Loop(Var(5), start, Box::new(body)))
        },
        &pairs(),
    );
    assert_eq!(seen.tests, 2, "both numbers are tested once, before the loop:\n{text}");
    assert_eq!(seen.flonums, 9, "{text}");
    assert!(text.contains("i64.add"), "the counter has a range:\n{text}");
}

#[test]
fn a_count_to_a_constant_by_equality_has_a_range() {
    use Intrinsic::*;
    for (start, end, step) in [(0, 10, 1), (10, 0, -1), (-5, 5, 1)] {
        let mut seen = Seen::default();
        let text = seen.compare(
            |_| {
                let body = when(call(NumEq, var(1), int(end)), leave(5, var(1)), again(5, vec![call(Add, var(1), int(step))]));
                Core::Loop(Var(5), vec![(Var(1), int(start))], Box::new(body))
            },
            &[vec![]],
        );
        assert_eq!(seen.compared, 1);
        assert!(!text.contains(" + "), "from {start} to {end}:\n{text}");
        assert_eq!(seen.tests, 0, "a copy is not needed:\n{text}");
    }
    // This one never ends, and its counter becomes a bignum.
    let mut seen = Seen::default();
    let text = seen.compare(
        |_| {
            let body = when(call(NumEq, var(1), int(9)), leave(5, var(1)), again(5, vec![call(Add, var(1), int(2))]));
            Core::Loop(Var(5), vec![(Var(1), int(0))], Box::new(body))
        },
        &[vec![]],
    );
    assert!(text.contains("+"), "{text}");
    assert_eq!((seen.fixnums, seen.compared), (seen.fixnums.min(1), 0), "only the test may be on unboxed fixnums:\n{text}");
}

#[test]
fn a_count_between_unknown_ends_is_tested_before_the_loop() {
    use Intrinsic::*;
    for (step, mirrored) in [(1, false), (1, true), (-1, false), (-1, true)] {
        let mut seen = Seen::default();
        let text = seen.compare(
            |_| {
                let mut test = call(NumEq, var(2), var(1));
                if mirrored {
                    test = call(NumEq, var(1), var(2));
                }
                let body = when(test, leave(5, call(Mul, var(2), int(2))), again(5, vec![call(Add, var(2), int(step))]));
                with_slots(2, Core::Loop(Var(5), vec![(Var(2), var(0))], Box::new(body)))
            },
            &pairs(),
        );
        assert!(seen.compared > 40, "{}", seen.compared);
        assert!(text.contains("i64.add"), "{text}");
        assert_eq!(text.matches("i64.le").count() + text.matches("i64.ge").count(), 2, "one before the loop and one that ends it:\n{text}");
    }
}

#[test]
fn a_count_that_starts_past_its_end_does_not_end_there() {
    use Intrinsic::*;
    // (let out ((k 0) (sum 0))
    //   (if (= k 10) sum
    //       (let ((r (let it ((i 5) (s 1.0)) (if (= i k) i (if (> s 100.0) -1 (it (+ i 1) (* s 2.0)))))))
    //         (out (+ k 1) (+ (* sum 3) r)))))
    // `k` has a range, so the inner loop needs no test of kinds. But it starts past `k` in the first rounds.
    let mut seen = Seen::default();
    let text = seen.compare(
        |mc| {
            let round = again(6, vec![call(Add, var(3), int(1)), call(Mul, var(4), float(mc, 2.0))]);
            let next = when(call(Gt, var(4), float(mc, 100.0)), leave(6, int(-1)), round);
            let start = vec![(Var(3), int(5)), (Var(4), float(mc, 1.0))];
            let inner = Core::Loop(Var(6), start, Box::new(when(call(NumEq, var(3), var(1)), leave(6, var(3)), next)));
            let after = again(5, vec![call(Add, var(1), int(1)), call(Add, call(Mul, var(2), int(3)), var(7))]);
            let round = Core::Let(vec![(Var(7), inner)], Box::new(after));
            let body = when(call(NumEq, var(1), int(10)), leave(5, var(2)), round);
            Core::Loop(Var(5), vec![(Var(1), int(0)), (Var(2), int(0))], Box::new(body))
        },
        &[vec![]],
    );
    assert_eq!(seen.compared, 1);
    assert!(text.contains("i64.le") || text.contains("i64.ge"), "the inner loop has a copy:\n{text}");
}

#[test]
fn what_a_loop_takes_for_granted_says_nothing_about_the_code_before_it() {
    use Intrinsic::*;
    // (let ((y (+ x 1.0))) (let it ((i 0) (s 1.0)) (if (= i 10) s (it (+ i 1) (+ (* s x) y)))))
    let mut seen = Seen::default();
    let text = seen.compare(
        |mc| {
            let next = vec![call(Add, var(2), int(1)), call(Add, call(Mul, var(3), var(0)), var(1))];
            let body = when(call(NumEq, var(2), int(10)), leave(5, var(3)), again(5, next));
            let a_loop = Core::Loop(Var(5), vec![(Var(2), int(0)), (Var(3), float(mc, 1.0))], Box::new(body));
            with_slots(1, Core::Let(vec![(Var(1), call(Add, var(0), float(mc, 1.0)))], Box::new(a_loop)))
        },
        &EDGES.iter().map(|only| vec![*only]).collect::<Vec<_>>(),
    );
    assert_eq!(seen.tests, 2, "`x` and `y` are both tested:\n{text}");
}

#[test]
fn the_inner_loop_gets_a_copy_even_if_the_outer_one_could_have_one() {
    use Intrinsic::*;
    // (let out ((m 0) (sum 0))
    //   (if (= m n) sum
    //       (let ((x <slot 1>))
    //         (out (+ m 1) (+ sum (let it ((i 0) (s 1.0)) (if (= i 5) (if (< s 9.0) 1 2) (it (+ i 1) (+ (* s x) x)))))))))
    let mut seen = Seen::default();
    let text = seen.compare(
        |mc| {
            let next = again(6, vec![call(Add, var(3), int(1)), call(Add, call(Mul, var(4), var(1)), var(1))]);
            let result = when(call(Lt, var(4), float(mc, 9.0)), int(1), int(2));
            let start = vec![(Var(3), int(0)), (Var(4), float(mc, 1.0))];
            let inner = Core::Loop(Var(6), start, Box::new(when(call(NumEq, var(3), int(5)), leave(6, result), next)));
            let sum = Core::Let(vec![(Var(7), inner)], Box::new(again(5, vec![call(Add, var(8), int(1)), call(Add, var(9), var(7))])));
            let round = Core::Let(vec![(Var(1), slot(1))], Box::new(sum));
            let body = when(call(NumEq, var(8), var(0)), leave(5, var(9)), round);
            with_slots(1, Core::Loop(Var(5), vec![(Var(8), int(0)), (Var(9), int(0))], Box::new(body)))
        },
        &pairs(),
    );
    assert_eq!(seen.tests, 1, "`x` is tested before the inner loop:\n{text}");
    assert_eq!(text.matches("load-slot 1").count(), 1, "the outer loop is there once:\n{text}");
    assert!(text.contains("f64.mul"), "{text}");
}

#[test]
fn a_loop_on_unknown_numbers_in_a_counting_loop_gets_a_copy() {
    use Intrinsic::*;
    // (let out ((m 0) (sum 0))
    //   (if (< m n)
    //       (out (+ m 1)
    //            (+ sum (let ((cr <slot 1>) (ci <slot 2>))
    //                     (let it ((zr 0.0) (zi 0.0) (i 0))
    //                       (if (= i 10) i
    //                           (let ((r2 (* zr zr)) (i2 (* zi zi)))
    //                             (if (> (+ r2 i2) 4.0) i
    //                                 (it (+ (- r2 i2) cr) (+ (* 2.0 (* zr zi)) ci) (+ i 1)))))))))
    //       sum))
    let mut seen = Seen::default();
    let mut inputs = Vec::new();
    for numbers in pairs() {
        inputs.push(vec![Datum::Int(3), numbers[0], numbers[1]]);
    }
    let text = seen.compare(
        |mc| {
            let (zr, zi, i, r2, i2) = (10, 11, 12, 13, 14);
            let next = vec![
                call(Add, call(Sub, var(r2), var(i2)), var(1)),
                call(Add, call(Mul, float(mc, 2.0), call(Mul, var(zr), var(zi))), var(2)),
                call(Add, var(i), int(1)),
            ];
            let escaped = call(Gt, call(Add, var(r2), var(i2)), float(mc, 4.0));
            let squares = vec![(Var(r2), call(Mul, var(zr), var(zr))), (Var(i2), call(Mul, var(zi), var(zi)))];
            let round = Core::Let(squares, Box::new(when(escaped, leave(6, var(i)), again(6, next))));
            let start = vec![(Var(zr), float(mc, 0.0)), (Var(zi), float(mc, 0.0)), (Var(i), int(0))];
            let inner = Core::Loop(Var(6), start, Box::new(when(call(NumEq, var(i), int(10)), leave(6, var(i)), round)));
            let row = Core::Let(vec![(Var(1), slot(1)), (Var(2), slot(2))], Box::new(inner));
            let sum = Core::Let(vec![(Var(7), row)], Box::new(again(5, vec![call(Add, var(8), int(1)), call(Add, var(9), var(7))])));
            let body = when(call(Lt, var(8), var(0)), sum, leave(5, var(9)));
            with_slots(1, Core::Loop(Var(5), vec![(Var(8), int(0)), (Var(9), int(0))], Box::new(body)))
        },
        &inputs,
    );
    assert_eq!(seen.tests, 2, "{text}");
    assert_eq!(seen.flonums, 9, "{text}");
}

#[test]
fn ways_out_that_meet_again_take_the_values_of_the_loop() {
    use Intrinsic::*;
    // (let ((r (let it ((i 0) (a 1.0)) (if (= i 100) i (if (> a 9.0) i (it (+ i 1) (+ (* a 0.5) x))))))) (- (* r 2) r))
    let mut seen = Seen::default();
    let inputs: Vec<Vec<Datum>> = EDGES.iter().chain(&[Datum::Float(5.0)]).map(|only| vec![*only]).collect();
    let text = seen.compare(
        |mc| {
            let next = again(5, vec![call(Add, var(2), int(1)), call(Add, call(Mul, var(3), float(mc, 0.5)), var(0))]);
            let escape = when(call(Gt, var(3), float(mc, 9.0)), leave(5, var(2)), next);
            let start = vec![(Var(2), int(0)), (Var(3), float(mc, 1.0))];
            let a_loop = Core::Loop(Var(5), start, Box::new(when(call(NumEq, var(2), int(100)), leave(5, var(2)), escape)));
            let after = call(Sub, call(Mul, var(4), int(2)), var(4));
            with_slots(1, Core::Let(vec![(Var(4), a_loop)], Box::new(after)))
        },
        &inputs,
    );
    assert_eq!(seen.tests, 1, "{text}");
    assert_eq!(seen.flonums, 3, "{text}");
}

#[test]
fn a_loop_that_makes_a_call_is_not_copied() {
    use Intrinsic::*;
    // (let it ((i 0) (s 1.0)) (if (= i 10) s (begin (f) (it (+ i 1) (+ (* s x) x)))))
    Arena::new(1 << 24, 0).mutate(|mc| {
        let trees = Trees::new();
        let pipeline = Pipeline { runtime: &crate::compiler::NoRuntime, options: CompilerOptions::DEFAULT };
        let next = vec![call(Add, var(2), int(1)), call(Add, call(Mul, var(3), var(0)), var(0))];
        let round = Core::Let(vec![(Var(4), Core::App(Box::new(slot(1)), vec![], None))], Box::new(again(5, next)));
        let body = when(call(NumEq, var(2), int(10)), leave(5, var(3)), round);
        let core = with_slots(1, Core::Loop(Var(5), vec![(Var(2), int(0)), (Var(3), float(mc, 1.0))], Box::new(body)));
        let mut program = pipeline.core_to_l5(mc, &trees, &core, &mut crate::passes::ir::Origins::default()).expect("it compiles");
        pipeline.optimize_l5(&mut program);
        program.unbox(mc, &trees).expect("the pass takes it");
        program.verify().unwrap_or_else(|error| panic!("{error}\n{program}"));
        let text = program.to_string();
        assert_eq!(text.matches(" = call ").count(), 1, "{text}");
        assert!(!text.contains("test.f64"), "{text}");
    });
}

/// Makes programs at random, the same ones in every run.
struct Dice(u64);

impl Dice {
    fn roll(&mut self, sides: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 32) as u32 % sides
    }

    fn number<'gc>(&mut self, mc: &Mutation<'gc>) -> Core<'gc> {
        match self.roll(8) {
            0 => int(0),
            1 => int(1),
            2 => int(-1),
            3 => int(i64::from(self.roll(12))),
            4 => int(Value::MAX_FIXNUM - i64::from(self.roll(3))),
            5 => float(mc, 0.0),
            _ => float(mc, f64::from(self.roll(9)) * 0.25 - 1.0),
        }
    }

    fn operand<'gc>(&mut self, mc: &Mutation<'gc>, vars: &[u32]) -> Core<'gc> {
        if self.roll(4) == 0 {
            return self.number(mc);
        }
        var(vars[self.roll(vars.len() as u32) as usize])
    }

    fn sum<'gc>(&mut self, mc: &Mutation<'gc>, vars: &[u32], depth: u32) -> Core<'gc> {
        if depth == 0 || self.roll(4) == 0 {
            return self.operand(mc, vars);
        }
        let ops = [Intrinsic::Add, Intrinsic::Add, Intrinsic::Sub, Intrinsic::Mul, Intrinsic::Mul, Intrinsic::Div, Intrinsic::BitwiseAnd];
        let op = ops[self.roll(ops.len() as u32) as usize];
        let left = self.sum(mc, vars, depth - 1);
        call(op, left, self.sum(mc, vars, depth - 1))
    }

    fn test<'gc>(&mut self, mc: &Mutation<'gc>, vars: &[u32]) -> Core<'gc> {
        let ops = [Intrinsic::NumEq, Intrinsic::Lt, Intrinsic::Le, Intrinsic::Gt, Intrinsic::Ge];
        let op = ops[self.roll(ops.len() as u32) as usize];
        let left = self.operand(mc, vars);
        call(op, left, self.operand(mc, vars))
    }

    /// Returns a loop with three variables from `first` on, over those and `outer`. The first one often counts.
    fn a_loop<'gc>(&mut self, mc: &Mutation<'gc>, label: u32, first: u32, outer: &[u32], nested: bool) -> Core<'gc> {
        let mut vars = outer.to_vec();
        let mut start = vec![(Var(first), int(0))];
        if self.roll(2) == 0 {
            start[0].1 = self.operand(mc, outer);
        }
        for variable in first + 1..first + 3 {
            start.push((Var(variable), self.operand(mc, outer)));
        }
        vars.extend(first..first + 3);
        let mut limit = int(i64::from(self.roll(12)));
        if self.roll(2) == 0 {
            limit = var(outer[self.roll(outer.len() as u32) as usize]);
        }
        let ends = [Intrinsic::NumEq, Intrinsic::NumEq, Intrinsic::Ge, Intrinsic::Le, Intrinsic::Gt];
        let mut end = call(ends[self.roll(5) as usize], var(first), limit);
        if self.roll(8) == 0 {
            end = self.test(mc, &vars);
        }
        let mut inner = Vec::new();
        if nested {
            inner.push((Var(first + 3), self.a_loop(mc, label + 1, first + 10, &vars, false)));
            vars.push(first + 3);
        }
        let mut next = self.round(mc, label, first, &vars);
        if self.roll(3) == 0 {
            let test = self.test(mc, &vars);
            let mut other = self.round(mc, label, first, &vars);
            if self.roll(2) == 0 {
                other = leave(label, self.sum(mc, &vars, 1));
                if self.roll(2) == 0 {
                    other = leave(label, var(first + 1));
                }
            }
            next = when(test, other, next);
        }
        if nested {
            next = Core::Let(inner, Box::new(next));
        }
        // A value that is not made in the first test is not there when that ends the loop.
        let mut result = self.sum(mc, &(first..first + 3).chain(outer.iter().copied()).collect::<Vec<_>>(), 1);
        if self.roll(3) == 0 {
            // Another way out often gives the same variable.
            result = var(first + 1);
        }
        Core::Loop(Var(label), start, Box::new(when(end, leave(label, result), next)))
    }

    /// Returns the start of another round.
    fn round<'gc>(&mut self, mc: &Mutation<'gc>, label: u32, first: u32, vars: &[u32]) -> Core<'gc> {
        let count = match self.roll(8) {
            0 => self.sum(mc, vars, 2),
            1 | 2 => call(Intrinsic::Sub, var(first), int(1)),
            3 => call(Intrinsic::Add, var(first), int(-1)),
            _ => call(Intrinsic::Add, var(first), int(1)),
        };
        let second = self.sum(mc, vars, 2);
        again(label, vec![count, second, self.sum(mc, vars, 2)])
    }
}

#[test]
fn random_loops_give_the_same_with_and_without_the_pass() {
    const PROGRAMS: u64 = 300;
    let mut seen = Seen::default();
    for program in 1..=PROGRAMS {
        let mut dice = Dice(program.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut inputs = Vec::new();
        for _ in 0..12 {
            inputs.push((0..3).map(|_| EDGES[dice.roll(EDGES.len() as u32) as usize]).collect());
        }
        seen.compare(
            |mc| {
                let nested = dice.roll(3) == 0;
                let result = dice.a_loop(mc, 100, 10, &[0, 1, 2], nested);
                // The result of a loop goes on to other arithmetic.
                let after = dice.sum(mc, &[0, 50], 1);
                with_slots(3, Core::Let(vec![(Var(50), result)], Box::new(after)))
            },
            &inputs,
        );
    }
    assert!(seen.fixnums > 100 && seen.flonums > 100 && seen.tests > 20 && seen.compared > 500, "{} {} {} {}", seen.fixnums, seen.flonums, seen.tests, seen.compared);
}

#[test]
fn a_function_that_holds_many_unboxed_numbers_keeps_them_out_of_its_vectors() {
    use Intrinsic::*;
    Arena::new(1 << 24, 0).mutate(|mc| {
        let trees = Trees::new();
        let pipeline = Pipeline { runtime: &crate::compiler::NoRuntime, options: CompilerOptions::DEFAULT };
        // 50 numbers that are sure to be flonums and 50 other values, and then a sum of all numbers and a use of all values.
        let mut binds = Vec::new();
        for n in 0..50 {
            binds.push((Var(100 + n), call(Add, float(mc, f64::from(n)), Core::Intrinsic(Prim::Intrinsic(VectorLength), vec![slot(0)], None))));
            binds.push((Var(200 + n), slot(n)));
        }
        let mut sum = float(mc, 0.0);
        for n in 0..50 {
            sum = call(Add, sum, var(100 + n));
        }
        for n in 0..50 {
            sum = call(Cons, sum, var(200 + n));
        }
        let mut program = pipeline.core_to_l5(mc, &trees, &Core::Let(binds, Box::new(sum)), &mut crate::passes::ir::Origins::default()).expect("it compiles");
        pipeline.optimize_l5(&mut program);
        program.unbox(mc, &trees).expect("the pass takes it");
        program.pack(mc, &trees).expect("the values fit");
        program.verify().unwrap_or_else(|error| panic!("{error}\n{program}"));
        let text = program.to_string();
        assert!(text.contains("f64.add") && text.contains("item"), "{text}");
    });
}
