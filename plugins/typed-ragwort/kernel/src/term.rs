//! Terms of the kernel. See `Syntax.lean`: each variant of [`Term`] has the name of a constructor or an abbreviation there.

use crate::count::Count;

/// A term in a [`Store`](crate::Store). Equal terms have equal ids, since each term is stored once.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TermId(pub(crate) u32);

/// A string literal in a [`Store`](crate::Store).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TextId(pub(crate) u32);

/// Whether running a term always ends without an effect.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    Total,
    Prog,
}

impl Mode {
    pub fn join(self, other: Self) -> Self {
        match self {
            Self::Total => other,
            Self::Prog => Self::Prog,
        }
    }

    /// Returns whether code of this mode may stand where `allowed` is expected.
    pub fn fits(self, allowed: Self) -> bool {
        self == Self::Total || allowed == Self::Prog
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Level {
    Type(u32),
    /// Statements. Their values are proofs.
    Prop(u32),
}

impl Level {
    pub fn number(self) -> u32 {
        match self {
            Self::Type(number) | Self::Prop(number) => number,
        }
    }

    /// Returns the sort of a function type with a parameter of the level `parameter` and a result of this sort.
    pub fn above(self, parameter: u32) -> Self {
        match self {
            Self::Type(number) => Self::Type(number.max(parameter)),
            Self::Prop(number) => Self::Prop(number.max(parameter)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Base {
    Any,
    Never,
    Int,
    BigInt,
    Float,
    /// All numbers, also ratios and complex ones.
    Number,
    String,
    Bool,
    Void,
    Nil,
    None,
    /// Any other type whose values have no typed parts, such as symbols and characters. The elaborator gives each one a number.
    Other(u32),
}

impl Base {
    /// Returns whether `literal` is a value of this type.
    pub fn holds(self, literal: Lit) -> bool {
        self == Self::Any || self == literal.base() || literal.base().within(self)
    }

    /// Returns whether no value of this type counts as false. See `Base.alwaysTrue` in `Rules.lean`.
    pub fn is_always_true(self) -> bool {
        !matches!(self, Self::Any | Self::Bool | Self::Nil | Self::None)
    }

    /// Returns whether each value of this type is a value of the wider type `other`.
    pub fn within(self, other: Self) -> bool {
        matches!((self, other), (Self::Int, Self::BigInt | Self::Number) | (Self::BigInt | Self::Float, Self::Number))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lit {
    /// An integer of at most 63 bits. [`Lit::int`] makes one, and the kernel refuses larger ones.
    Int(i64),
    /// A `BigInt` that needs more than 63 bits, in decimal digits.
    Big(TextId),
    /// A ratio or a complex number, as it is written in a program. The kernel knows nothing about it except that it is a `Number`.
    Number(TextId),
    /// The bits of a `Float`. The kernel does not compute with it.
    Float(u64),
    String(TextId),
    Bool(bool),
    Void,
    Nil,
    None,
    /// `Other(type, value)`: a value of the type [`Base::Other`]. Two of them are the same exactly if their numbers are.
    Other(u32, u32),
}

impl Lit {
    /// Returns the literal for `value`, or nothing if it needs more than 63 bits.
    pub fn int(value: i64) -> Option<Self> {
        if (-(1 << 62)..1 << 62).contains(&value) {
            Some(Self::Int(value))
        } else {
            None
        }
    }

    pub fn base(self) -> Base {
        match self {
            Self::Int(_) => Base::Int,
            Self::Big(_) => Base::BigInt,
            Self::Number(_) => Base::Number,
            Self::Float(_) => Base::Float,
            Self::String(_) => Base::String,
            Self::Bool(_) => Base::Bool,
            Self::Void => Base::Void,
            Self::Nil => Base::Nil,
            Self::None => Base::None,
            Self::Other(kind, _) => Base::Other(kind),
        }
    }

    /// Returns whether an `if` takes the first branch for this value.
    pub fn truthy(self) -> bool {
        !matches!(self, Self::Bool(false) | Self::Nil | Self::None)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NumOp {
    Add,
    Sub,
    Mul,
    Div,
    Less,
    Equal,
}

impl NumOp {
    /// Returns the type of the result. The quotient of two integers can be a ratio.
    pub fn gives(self, row: NumRow) -> Base {
        match (self, row) {
            (Self::Less | Self::Equal, _) => Base::Bool,
            (Self::Div, NumRow::Float) => Base::Float,
            (Self::Div, _) => Base::Number,
            _ => row.base(),
        }
    }

    /// Returns whether there is always a result, apart from the size of an `Int`. A division by an exact zero has none, and complex numbers have no order.
    pub fn mode(self, row: NumRow) -> Mode {
        match (self, row) {
            (Self::Div, NumRow::Fixed | NumRow::Exact | NumRow::Number) | (Self::Less, NumRow::Number) => Mode::Prog,
            _ => Mode::Total,
        }
    }
}

/// The numbers that an operation is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NumRow {
    /// `Int`. A result that is too large is an error at run time.
    Fixed,
    /// `BigInt`.
    Exact,
    Float,
    /// All numbers.
    Number,
}

impl NumRow {
    pub fn base(self) -> Base {
        match self {
            Self::Fixed => Base::Int,
            Self::Exact => Base::BigInt,
            Self::Float => Base::Float,
            Self::Number => Base::Number,
        }
    }
}

/// An operation with a trusted signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Prim {
    Arith(NumOp, NumRow),
    StringLength,
    /// The test for a basic type, such as `int?`.
    Is(Base),
    IsNil,
    /// Whether an `if` takes the first branch for a value.
    Truthy,
    /// Whether two values of the type [`Base::Other`] with this number are the same.
    Same(u32),
    Box,
    Unbox,
    SetBox,
    /// Whether two boxes are the same one.
    SameBox,
    /// `table-freeze!`
    Freeze,
    /// `table-copy`
    CopyTable,
    /// `table-ref` in untyped code.
    Read,
    /// `table-set!` in untyped code.
    Write,
    /// Untyped code uses a value as a box. The operation on the box checks this at run time.
    AsBox,
    /// Untyped code uses a value as an effect.
    AsEffect,
    /// The operation of the runtime with this number. See [`Kernel::declare_host`](crate::Kernel::declare_host).
    Host(u32),
    Raise,
    /// `call/cc`
    CallCc,
    MakeEffect,
    /// `effect/copy`
    Copy,
    /// `effect/cancel`
    Cancel,
}

/// A term. Variables are numbered from the innermost binder, which is 0.
///
/// The comment of a binding variant names the part that is below the new variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Var(u32),
    // Constants
    Sort(Level),
    Base(Base),
    Lit(Lit),
    Prim(Prim),
    /// The data type with this number in the [`Module`](crate::Module).
    Data(u32),
    /// `Ctor(data, constructor)`
    Ctor(u32, u32),
    /// The test for the data type with this number.
    IsData(u32),
    /// The statement without a proof.
    False,
    /// The proof of `a = a`.
    Refl,
    // Functions, which take all their arguments at once
    /// `Pi(count, domain, rest)`: a parameter of a function type. `rest` is below it.
    Pi(Count, TermId, TermId),
    /// The end of a function type.
    Ret(Mode, TermId),
    /// The end of the type of a function that returns a proof.
    All(TermId),
    /// `Lam(count, domain, rest)`: a parameter of a function. `rest` is below it.
    Lam(Count, TermId, TermId),
    /// The end of the parameters of a function.
    Body(Mode, TermId),
    /// `App(mode, function, arguments)`
    App(Mode, TermId, TermId),
    /// `Arg(count, argument, rest)`
    Arg(Count, TermId, TermId),
    /// The end of a list of arguments or arms.
    Done,
    /// `Fix(parameters, body)`: a total function that calls itself.
    Fix(u32, TermId),
    /// What the body of a [`Term::Fix`] gets as its last argument. No program contains it.
    Again(u32, TermId),
    /// `Let(count, type, value, body)`: the value is total. `body` is below the variable.
    Let(Count, TermId, TermId, TermId),
    // Variables of programs
    /// `LetRun(count, assigned, type, value, body)`: the value is a program, or some [`Term::Assign`] names the variable. `body` is below the variable.
    LetRun(Count, bool, TermId, TermId, TermId),
    /// `LetRec(type, value, body)`. `value` and `body` are below the variable.
    LetRec(TermId, TermId, TermId),
    /// `Declare(type, body)`: the variable gets its value later, by a [`Term::Assign`]. `body` is below the variable.
    Declare(TermId, TermId),
    /// `Assign(variable, value)`
    Assign(TermId, TermId),
    // Conditions and data
    /// `Ite(test, yes, first, no, second)`: the statement `yes` holds in `first`, and `no` in `second`. Each branch is below the proof.
    Ite(TermId, TermId, TermId, TermId, TermId),
    /// `Match(parameters, value, arms)`
    Match(u32, TermId, TermId),
    /// `Case(arm, rest)`
    Case(TermId, TermId),
    /// `Field(index, value)`. The parameters of the type count as the first fields.
    Field(u32, TermId),
    /// `SetField(index, value, new)`
    SetField(u32, TermId, TermId),
    // Control
    /// `Perform(effect, request)`
    Perform(TermId, TermId),
    /// `Handle(body, arms)`
    Handle(TermId, TermId),
    /// `Arm(count, effect, request type, resume type, body, rest)`: an arm of a [`Term::Handle`]. The resume type is below the request, and `body` is below the
    /// request and the continuation, which may be used `count` times.
    Arm(Count, TermId, TermId, TermId, TermId, TermId),
    /// `Guard(body, handler)`: `handler` is below the error.
    Guard(TermId, TermId),
    // Untyped code
    /// `Assert(type, term)`: a test at run time.
    Assert(Base, TermId),
    /// `AppAny(function, arguments)`: a call of an untyped function.
    AppAny(TermId, TermId),
    // Types and statements
    BoxOf(TermId),
    /// `Effect(request type, answers)`: `answers` is a function from requests to the types of their answers.
    Effect(TermId, TermId),
    /// `Resumption(answer, result)`: the type of the continuation that a handler gets.
    Resumption(TermId, TermId),
    Nullable(TermId),
    /// `Such(type, test)`: the values that pass the test, which is below the value.
    Such(TermId, TermId),
    /// `Eq(type, left, right)`
    Eq(TermId, TermId, TermId),
    /// `Part(small type, small, large type, large)`: `small` is a part of the value `large`.
    Part(TermId, TermId, TermId, TermId),
    // Changes of the type
    /// `The(type, term)`: the term with its type written on it.
    The(TermId, TermId),
    /// `Up(type, term)`: the term as a value of a wider type.
    Up(TermId, TermId),
    /// `Down(type, term, proof)`: the term as a value of a narrower type.
    Down(TermId, TermId, TermId),
    Proof(TermId),
    /// `Sides(first, second)`: two proofs, that `z` is a part of `y`, and `y` of `x`.
    Sides(TermId, TermId),
    /// `Absurd(type, proof of False)`
    Absurd(TermId, TermId),
}

/// The direct parts of a term.
#[derive(Clone, Copy, Debug)]
pub struct Parts {
    ids: [TermId; 5],
    /// The number of new variables that each part is below.
    below: [u32; 5],
    count: usize,
}

impl Parts {
    fn new<const COUNT: usize>(parts: [(TermId, u32); COUNT]) -> Self {
        let mut ids = [TermId(0); 5];
        let mut below = [0; 5];
        for (index, (id, variables)) in parts.into_iter().enumerate() {
            ids[index] = id;
            below[index] = variables;
        }
        Self { ids, below, count: COUNT }
    }

    /// Returns the parts in order, each with the number of new variables that it is below.
    pub fn iter(self) -> impl Iterator<Item = (TermId, u32)> {
        self.ids.into_iter().zip(self.below).take(self.count)
    }
}

impl Term {
    pub fn parts(self) -> Parts {
        match self {
            Self::Var(_) | Self::Sort(_) | Self::Base(_) | Self::Lit(_) | Self::Prim(_) | Self::Data(_) | Self::Ctor(..) | Self::IsData(_) | Self::False | Self::Refl | Self::Done => Parts::new([]),
            Self::Ret(_, part) | Self::All(part) | Self::Body(_, part) | Self::Fix(_, part) | Self::Again(_, part) | Self::Field(_, part) | Self::Nullable(part) | Self::BoxOf(part) | Self::Assert(_, part) | Self::Proof(part) => Parts::new([(part, 0)]),
            Self::Pi(_, domain, rest) | Self::Lam(_, domain, rest) | Self::Such(domain, rest) | Self::Declare(domain, rest) | Self::Guard(domain, rest) => Parts::new([(domain, 0), (rest, 1)]),
            Self::App(_, first, second) | Self::Arg(_, first, second) | Self::Match(_, first, second) | Self::Case(first, second) | Self::The(first, second) | Self::Up(first, second) | Self::Absurd(first, second) | Self::Assign(first, second) | Self::SetField(_, first, second) | Self::Perform(first, second) | Self::Handle(first, second) | Self::AppAny(first, second) | Self::Effect(first, second) | Self::Resumption(first, second) | Self::Sides(first, second) => Parts::new([(first, 0), (second, 0)]),
            Self::Let(_, ty, value, body) | Self::LetRun(_, _, ty, value, body) => Parts::new([(ty, 0), (value, 0), (body, 1)]),
            Self::LetRec(ty, value, body) => Parts::new([(ty, 0), (value, 1), (body, 1)]),
            Self::Arm(_, effect, request, resume, body, rest) => Parts::new([(effect, 0), (request, 0), (resume, 1), (body, 2), (rest, 0)]),
            Self::Eq(first, second, third) | Self::Down(first, second, third) => Parts::new([(first, 0), (second, 0), (third, 0)]),
            Self::Part(first, second, third, fourth) => Parts::new([(first, 0), (second, 0), (third, 0), (fourth, 0)]),
            Self::Ite(test, yes, first, no, second) => Parts::new([(test, 0), (yes, 0), (first, 1), (no, 0), (second, 1)]),
        }
    }

    /// Returns the same kind of term with other parts, which must be as many as [`Term::parts`] has.
    pub fn with_parts(self, parts: [TermId; 5]) -> Self {
        let [first, second, third, fourth, fifth] = parts;
        match self {
            Self::Var(_) | Self::Sort(_) | Self::Base(_) | Self::Lit(_) | Self::Prim(_) | Self::Data(_) | Self::Ctor(..) | Self::IsData(_) | Self::False | Self::Refl | Self::Done => self,
            Self::Ret(mode, _) => Self::Ret(mode, first),
            Self::All(_) => Self::All(first),
            Self::Body(mode, _) => Self::Body(mode, first),
            Self::Fix(parameters, _) => Self::Fix(parameters, first),
            Self::Again(parameters, _) => Self::Again(parameters, first),
            Self::Field(index, _) => Self::Field(index, first),
            Self::Nullable(_) => Self::Nullable(first),
            Self::BoxOf(_) => Self::BoxOf(first),
            Self::Assert(base, _) => Self::Assert(base, first),
            Self::Proof(_) => Self::Proof(first),
            Self::Pi(count, ..) => Self::Pi(count, first, second),
            Self::Lam(count, ..) => Self::Lam(count, first, second),
            Self::Such(..) => Self::Such(first, second),
            Self::Declare(..) => Self::Declare(first, second),
            Self::Guard(..) => Self::Guard(first, second),
            Self::Assign(..) => Self::Assign(first, second),
            Self::SetField(index, ..) => Self::SetField(index, first, second),
            Self::Perform(..) => Self::Perform(first, second),
            Self::Handle(..) => Self::Handle(first, second),
            Self::AppAny(..) => Self::AppAny(first, second),
            Self::Effect(..) => Self::Effect(first, second),
            Self::Resumption(..) => Self::Resumption(first, second),
            Self::Sides(..) => Self::Sides(first, second),
            Self::App(mode, ..) => Self::App(mode, first, second),
            Self::Arg(count, ..) => Self::Arg(count, first, second),
            Self::Match(parameters, ..) => Self::Match(parameters, first, second),
            Self::Case(..) => Self::Case(first, second),
            Self::The(..) => Self::The(first, second),
            Self::Up(..) => Self::Up(first, second),
            Self::Absurd(..) => Self::Absurd(first, second),
            Self::Let(count, ..) => Self::Let(count, first, second, third),
            Self::LetRun(count, assigned, ..) => Self::LetRun(count, assigned, first, second, third),
            Self::LetRec(..) => Self::LetRec(first, second, third),
            Self::Eq(..) => Self::Eq(first, second, third),
            Self::Down(..) => Self::Down(first, second, third),
            Self::Part(..) => Self::Part(first, second, third, fourth),
            Self::Arm(count, ..) => Self::Arm(count, first, second, third, fourth, fifth),
            Self::Ite(..) => Self::Ite(first, second, third, fourth, fifth),
        }
    }
}
