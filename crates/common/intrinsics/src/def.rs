//! The declaration of an intrinsic: its name, arity and traits, the functions that run it, and its facts for the compiler. See
//! [`Def`].

use ragwort_common_types::gc::{Mutation, Value};
use ragwort_common_core::arity::{ExpectedArity, Shape};
use ragwort_common_core::kind::{Kind, Kinds};
use ragwort_common_core::module::Modules;
use ragwort_common_core::{Fault, Fuel, Operands, Traits};

use crate::Intrinsic;
use crate::simplify::Rule;

/// Backend-specific object classification needed by intrinsics that inspect procedure, coroutine, or continuation values
/// (`type-of`, `kind-index`, `kind-in?`, `procedure?`, `coroutine?`, `continuation?`, `keyword-procedure`,
/// `procedure-keywords`).
pub trait IntrinsicBackend {
    /// Returns the object kind table starting at [`ragwort_common_core::objects::Common::BASE`], passed to [`Kind::of_in`].
    fn kinds() -> &'static [Kind];
    /// Fixed GC type number of a continuation object, or `None` if no continuation objects can appear.
    const CONTINUATION_TYPE: Option<u16>;

    /// Returns the [`Kind`] of `value` in this backend.
    #[inline(always)]
    fn kind_of(value: Value<'_>) -> Kind {
        Kind::of_in(value, Self::kinds())
    }

    /// Returns whether `value` is callable as a procedure in this backend.
    #[inline(always)]
    fn is_procedure(value: Value<'_>) -> bool {
        Self::kind_of(value) == Kind::Procedure
    }

    /// Returns whether `value` is a coroutine in this backend.
    #[inline(always)]
    fn is_coroutine(value: Value<'_>) -> bool {
        Self::kind_of(value) == Kind::Coroutine
    }

    /// Returns whether `value` is a continuation object in this backend.
    #[inline(always)]
    fn is_continuation(value: Value<'_>) -> bool {
        Self::CONTINUATION_TYPE.is_some_and(|ty| value.object_parts().is_some_and(|(found, _)| found == ty))
    }
}

/// Backend for compile-time constant folding where only common/data objects exist (no backend closures, continuations,
/// or coroutines).
pub struct CommonBackend;

impl IntrinsicBackend for CommonBackend {
    #[inline(always)]
    fn kinds() -> &'static [Kind] {
        &[]
    }
    const CONTINUATION_TYPE: Option<u16> = None;
}

/// The entry point of an intrinsic for any number of arguments, passed as a slice. See [`ValueFns`].
pub type SliceFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, &mut Fault, &[Value<'gc>]) -> Value<'gc>;

/// The entry point of an intrinsic for one argument. See [`ValueFns`].
pub type OneFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, &mut Fault, Value<'gc>) -> Value<'gc>;

/// The entry point of an intrinsic for two arguments. See [`ValueFns`].
pub type TwoFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, &mut Fault, Value<'gc>, Value<'gc>) -> Value<'gc>;

/// The entry point of an intrinsic for three arguments. See [`ValueFns`].
pub type ThreeFn = for<'gc> fn(&Mutation<'gc>, &mut Fuel, &mut Fault, Value<'gc>, Value<'gc>, Value<'gc>) -> Value<'gc>;

/// The entry points of an intrinsic. `one`, `two` and `three` take their arguments in registers, and `slice` takes any other
/// number.
///
/// On error, an entry point writes the [`Fault`] to its out-parameter and returns [`Value::VALUES`], which no intrinsic returns.
#[derive(Clone, Copy, Debug)]
pub struct ValueFns {
    pub slice: SliceFn,
    pub one: OneFn,
    pub two: TwoFn,
    pub three: ThreeFn,
}

/// The most operands that [`ValueFns::call`] copies to an array on the stack. More are copied to a `Vec`.
const ON_STACK: usize = 8;

impl ValueFns {
    /// Unwraps `result`, or writes the error into `fault` and returns [`Value::VALUES`]. The entry points of `#[derive(Intrinsics)]`
    /// use it.
    #[doc(hidden)]
    #[inline(always)]
    pub fn returned<'gc>(result: Result<Value<'gc>, Fault>, fault: &mut Fault) -> Value<'gc> {
        match result {
            Ok(value) => value,
            Err(error) => {
                *fault = error;
                Value::VALUES
            }
        }
    }

    /// Writes `error` to `fault` and returns [`Value::VALUES`]. See [`ValueFns::returned`].
    #[doc(hidden)]
    #[cold]
    pub fn failed<'gc>(fault: &mut Fault, error: Fault) -> Value<'gc> {
        *fault = error;
        Value::VALUES
    }

    /// Runs the intrinsic on `operands`, through the entry point for their number.
    #[inline(always)]
    pub fn call<'gc>(&self, mc: &Mutation<'gc>, fuel: &mut Fuel, operands: impl Operands<'gc>) -> Result<Value<'gc>, Fault> {
        let mut fault = Fault::WrongType;
        let value = match operands.count() {
            1 => (self.one)(mc, fuel, &mut fault, operands.get(0)),
            2 => (self.two)(mc, fuel, &mut fault, operands.get(0), operands.get(1)),
            3 => (self.three)(mc, fuel, &mut fault, operands.get(0), operands.get(1), operands.get(2)),
            count if count <= ON_STACK => {
                let mut values = [Value::VOID; ON_STACK];
                for (position, slot) in values[..count].iter_mut().enumerate() {
                    *slot = operands.get(position);
                }
                (self.slice)(mc, fuel, &mut fault, &values[..count])
            }
            count => {
                let mut values = Vec::with_capacity(count);
                for position in 0..count {
                    values.push(operands.get(position));
                }
                (self.slice)(mc, fuel, &mut fault, &values)
            }
        };
        ValueFns::checked(value, fault)
    }

    /// Turns the value and the out-parameter `fault` of an entry point back into a `Result`. Callers start `fault` at
    /// [`Fault::WrongType`], so that a stray [`Value::VALUES`] still fails.
    #[inline(always)]
    pub fn checked<'gc>(value: Value<'gc>, fault: Fault) -> Result<Value<'gc>, Fault> {
        if value == Value::VALUES {
            return Err(fault);
        }
        Ok(value)
    }

    /// Returns whether an intrinsic of encoded arity `arity` takes `count` arguments.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn accepts(arity: i64, count: u64) -> bool {
        if arity == Shape::EVEN {
            return count.is_multiple_of(2);
        }
        Shape::of(arity).takes(count)
    }

    /// Returns whether an intrinsic of encoded arity `arity` takes only one, two or three arguments.
    #[doc(hidden)]
    #[inline(always)]
    pub const fn in_arrays(arity: i64) -> bool {
        let shape = Shape::of(arity);
        shape.required >= 1 && !shape.rest && shape.required + shape.optional <= 3
    }
}

/// The kinds that the arguments of an intrinsic have once a call returns. See [`Def::needs`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Needs {
    /// Any arguments may return.
    Any,
    /// The first argument has one of these kinds.
    First(Kinds),
    /// Every argument has one of these kinds.
    All(Kinds),
}

/// What a type predicate accepts, by the kinds of values. See [`Kind`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Test {
    /// The kinds whose values all pass.
    pub sure: Kinds,
    /// The kinds whose values may pass or fail, as numbers for `integer?`.
    pub maybe: Kinds,
    /// The predicate that every value passing this one also passes, as `integer?` for `exact-integer?`. The kinds can't say that.
    pub within: Option<Intrinsic>,
}

impl Test {
    /// Returns the kinds whose values may pass.
    pub const fn kinds(self) -> Kinds {
        self.sure.or(self.maybe)
    }

    /// Returns whether a value of kind `kind` passes, if its kind decides.
    pub const fn decides(self, kind: Kind) -> Option<bool> {
        if self.sure.has(kind) {
            Some(true)
        } else if self.maybe.has(kind) {
            None
        } else {
            Some(false)
        }
    }
}

/// The declaration of an intrinsic. `#[derive(Intrinsics)]` makes one for each operation. See [`Intrinsic::def`].
#[derive(Clone, Copy, Debug)]
pub struct Def {
    pub name: &'static str,
    /// The encoded arity, in the format of [`Shape`], or [`Shape::EVEN`].
    pub arity: i64,
    pub traits: Traits,
    /// The rule that simplifies its calls when code is compiled. See [`crate::simplify`].
    pub rule: Option<Rule>,
    /// The kind of every value it returns, for an operation that makes a new object.
    pub makes: Option<Kind>,
    /// The kinds of the values it returns, or [`Kinds::ALL`] if unknown. See [`Def::returns`].
    pub returns: Kinds,
    /// The kinds that its arguments have once a call returns.
    pub needs: Needs,
    /// What it accepts, for a type predicate.
    pub test: Option<Test>,
}

impl Def {
    /// Returns the declaration of an intrinsic with no facts.
    #[inline]
    pub const fn new(name: &'static str, arity: i64, traits: Traits) -> Self {
        Def { name, arity, traits, rule: None, makes: None, returns: Kinds::ALL, needs: Needs::Any, test: None }
    }

    /// Returns the declaration with the rule `rule`.
    pub const fn with_rule(self, rule: Rule) -> Self {
        Def { rule: Some(rule), ..self }
    }

    /// Returns the declaration of an operation whose values are new objects of kind `kind`.
    pub const fn with_kind(self, kind: Kind) -> Self {
        Def { makes: Some(kind), ..self }
    }

    /// Returns the declaration of an operation whose calls return values of `kinds`.
    pub const fn with_returns(self, kinds: Kinds) -> Self {
        Def { returns: kinds, ..self }
    }

    /// Returns the declaration of an operation whose arguments have the kinds `needs` once a call returns.
    pub const fn with_needs(self, needs: Needs) -> Self {
        Def { needs, ..self }
    }

    /// Returns the declaration of a type predicate that accepts what `test` says.
    pub const fn with_test(self, test: Test) -> Self {
        Def { test: Some(test), ..self }
    }

    /// Returns the kinds of the values that a call returns. An operation that makes a new object returns its kind.
    pub const fn returns(&self) -> Kinds {
        match self.makes {
            Some(kind) => Kinds::of(kind),
            None => self.returns,
        }
    }

    /// Returns whether the operation takes `count` arguments.
    #[inline]
    pub fn takes(&self, count: usize) -> bool {
        if self.arity == Shape::EVEN {
            return count.is_multiple_of(2);
        }
        Modules::takes(self.arity, count)
    }

    /// Returns the numbers of arguments the operation takes.
    pub fn expected_arity(&self) -> ExpectedArity {
        if self.arity == Shape::EVEN {
            return ExpectedArity::Even;
        }
        ExpectedArity::from(Shape::of(self.arity))
    }

    /// Returns the number of arguments of an operation that takes exactly that many, and `None` otherwise.
    pub fn exact_arity(&self) -> Option<u8> {
        match self.expected_arity() {
            ExpectedArity::Exactly(count) => u8::try_from(count).ok(),
            _ => None,
        }
    }

    const fn has(&self, flag: Traits) -> bool {
        self.traits.contains(flag)
    }

    /// See [`Traits::FOR_FIRST`].
    #[inline]
    pub const fn runs_for_first(&self) -> bool {
        self.has(Traits::FOR_FIRST)
    }

    /// See [`Traits::COMPILER_ONLY`].
    #[inline]
    pub const fn is_compiler_only(&self) -> bool {
        self.has(Traits::COMPILER_ONLY)
    }

    /// Returns whether a call with constant arguments can run at compile time. See [`Traits::FOLD`].
    pub const fn is_pure_foldable(&self) -> bool {
        self.has(Traits::FOLD)
    }

    /// See [`Traits::DISCARD`].
    pub const fn is_discardable(&self) -> bool {
        self.has(Traits::DISCARD)
    }

    /// See [`Traits::is_reorderable`].
    pub const fn is_reorderable(&self) -> bool {
        self.traits.is_reorderable()
    }

    /// See [`Traits::TRUTHY`].
    pub const fn is_always_truthy(&self) -> bool {
        self.has(Traits::TRUTHY)
    }

    /// See [`Traits::DYNAMIC`].
    pub const fn is_dynamic(&self) -> bool {
        self.has(Traits::DYNAMIC)
    }

    /// See [`Traits::is_stable`].
    pub const fn is_stable(&self) -> bool {
        self.traits.is_stable()
    }

    /// See [`Traits::COMMUTE`].
    pub const fn is_commutative_binary(&self) -> bool {
        self.has(Traits::COMMUTE)
    }

    /// See [`Traits::DIRECT`].
    #[inline(always)]
    pub const fn is_direct(&self) -> bool {
        self.has(Traits::DIRECT)
    }

    /// Returns whether a call makes a new object from its arguments. See [`Traits::CONSTRUCTS`].
    pub const fn constructs(&self) -> bool {
        self.has(Traits::CONSTRUCTS) && self.has(Traits::DISCARD)
    }
}

impl Intrinsic {
    /// Returns whether this operation inspects backend-owned object kinds or continuation tags (`IntrinsicBackend`).
    #[inline]
    pub const fn needs_backend(self) -> bool {
        matches!(
            self,
            Intrinsic::TypeOf
                | Intrinsic::KindIndex
                | Intrinsic::IsKindIn
                | Intrinsic::IsProcedure
                | Intrinsic::IsCoroutine
                | Intrinsic::IsContinuation
                | Intrinsic::MakeKeywordProcedure
                | Intrinsic::ProcedureKeywords
        )
    }

    /// Runs the operation on `args` outside a backend loop using backend `B`, as the compiler does to fold a call.
    pub fn run_outside<'gc, B: IntrinsicBackend>(
        self,
        mc: &Mutation<'gc>,
        args: &[Value<'gc>],
        fuel: &mut Fuel,
    ) -> Result<Value<'gc>, Fault> {
        let mut fault = Fault::WrongType;
        ValueFns::checked((self.fns::<B>().slice)(mc, fuel, &mut fault, args), fault)
    }
}
