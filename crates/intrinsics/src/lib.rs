//! Runs intrinsics. See [`Run`] and [`Apply`].
//!
//! This crate is internal and has no stable API. Embedders use the `ragwort` crate.

mod control;
mod lists;
mod numeric;
mod structs;
mod syntax;
mod tables;
mod text;
mod vectors;
mod builder;
mod fixnum;
mod weak;

use self::builder::BuilderOps;
use self::control::ControlOps;
use self::fixnum::FixnumOps;
use self::numeric::NumericOps;
use self::structs::StructsOps;
use self::syntax::SyntaxOps;
use self::tables::TablesOps;
use self::text::TextOps;
use self::lists::{Same, car, cdr, find};
use self::numeric::{Arith, arith, compare};
use self::text::{Order, compare_chars, string_interpolate};

use ragwort_types::external::ExternalRef;
use ragwort_types::gc::{Gc, Mutation, Value};
use ragwort_types::bytevector::AnyBytevector;
use ragwort_types::num::Nums;
use ragwort_types::pair::{Pair, Pairs};
use ragwort_types::string::Strings;
use ragwort_types::symbol::{Keyword, Symbol};
use ragwort_types::table::Table;
use ragwort_types::vector::{AnyVector, EveryVector};

use ragwort_vm_core::op::{Context, Fuel};
use ragwort_vm_core::{IntrinsicTable, Fault, Group, Groups, equal, op, printer, syntax_case};
use ragwort_vm_state::{coroutine, prompts, report};
use ragwort_vm_core::objects::{self, BoxFields, Condition, ModuleFields, Task, TaskFields};
use ragwort_vm_core::core_intrinsic::{CoreIntrinsic, Operands, Registers};
pub use ragwort_vm_core::is_procedure;

pub use builder::BuilderGroup;
pub use control::ControlGroup;
pub use fixnum::FixnumGroup;
pub use lists::ListsGroup;
pub use numeric::NumericGroup;
pub use structs::StructsGroup;
pub use syntax::SyntaxGroup;
pub use tables::TablesGroup;
pub use text::TextGroup;
pub use vectors::VectorsGroup;
pub use weak::WeakGroup;

/// The standard groups: the groups of the operations that are not intrinsics. Every language's library may name them, and a
/// machine that runs such code has them first. An embedder adds its groups after them:
///
/// ```ignore
/// type Bot = ragwort_intrinsics::Standard<ragwort_vm::intrinsics!(Discord)>;
/// ```
pub type Standard<Rest = ()> = (
    ListsGroup,
    (NumericGroup, (FixnumGroup, (TextGroup, (BuilderGroup, (VectorsGroup, (TablesGroup, (StructsGroup, (ControlGroup, (SyntaxGroup, (WeakGroup, Rest)))))))))),
);

/// The standard groups alone.
pub const STANDARD: Groups = Groups::of::<Standard>();

/// The tables of the standard groups, in order.
pub const TABLES: &[&IntrinsicTable] = &[
    ListsGroup::TABLE,
    NumericGroup::TABLE,
    FixnumGroup::TABLE,
    TextGroup::TABLE,
    BuilderGroup::TABLE,
    VectorsGroup::TABLE,
    TablesGroup::TABLE,
    StructsGroup::TABLE,
    ControlGroup::TABLE,
    SyntaxGroup::TABLE,
    WeakGroup::TABLE,
];

/// Runs an intrinsic outside the loop, as the compiler does to fold a call.
pub trait Run {
    fn run<'gc>(self, mc: &Mutation<'gc>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl Run for CoreIntrinsic {
    /// Evaluates the intrinsic directly on slice `args` without an active VM frame or task
    /// context, intended for compile-time constant folding. Callers are responsible for
    /// verifying whether the invocation is pure and foldable (e.g. operations creating or
    /// mutating boxes cannot be folded). Invoking dynamic intrinsics that require task state
    /// results in a [`Fault::Malformed`].
    #[inline]
    fn run<'gc>(self, mc: &Mutation<'gc>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        self.run_in(mc, None, args, fuel)
    }
}

/// The ways the loop runs an intrinsic.
pub trait Apply {
    fn run_in<'gc>(self, mc: &Mutation<'gc>, task: Option<Gc<'gc, Task>>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
    fn exec<'gc>(self, cx: &mut Context<'_, 'gc>, base: u8, args: u8) -> Result<Value<'gc>, Fault>;
    fn exec1<'gc>(self, cx: &mut Context<'_, 'gc>, register: u8) -> Result<Value<'gc>, Fault>;
    fn small1<'gc>(self, mc: &Mutation<'gc>, operand: Value<'gc>) -> Option<Value<'gc>>;
    fn small<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<Value<'gc>>;
    fn small_test<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool>;
    fn test_directly<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool>;
    fn exec2<'gc>(self, cx: &mut Context<'_, 'gc>, first: u8, second: u8) -> Result<Value<'gc>, Fault>;
    fn exec3<'gc>(self, cx: &mut Context<'_, 'gc>, first: u8, second: u8, third: u8) -> Result<Value<'gc>, Fault>;
    fn apply<'gc>(self, mc: &Mutation<'gc>, task: Option<Gc<'gc, Task>>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault>;
}

impl Apply for CoreIntrinsic {
    /// Evaluates the intrinsic on slice `args` within the context of the optionally provided `task`.
    #[inline]
    fn run_in<'gc>(self, mc: &Mutation<'gc>, task: Option<Gc<'gc, Task>>, args: &[Value<'gc>], fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        if self.arity().is_some_and(|arity| usize::from(arity) != args.len()) {
            return Err(Fault::Arity);
        }
        self.apply(mc, task, args, fuel)
    }

    /// Executes the intrinsic within execution context `cx`, reading `args` registers starting
    /// from frame register `base`. The caller must have verified that the registers reside within
    /// the frame and match the required arity. Deducts VM fuel for computationally intensive
    /// operations.
    #[inline(always)]
    fn exec<'gc>(self, cx: &mut Context<'_, 'gc>, base: u8, args: u8) -> Result<Value<'gc>, Fault> {
        let operands = Registers { frame: cx.frame, base, count: args };
        self.apply(cx.mc, Some(cx.task), operands, &mut cx.fuel)
    }

    /// Executes a unary intrinsic on operand register `register`, assuming the caller has verified
    /// the intrinsic accepts exactly one argument.
    #[inline(always)]
    fn exec1<'gc>(self, cx: &mut Context<'_, 'gc>, register: u8) -> Result<Value<'gc>, Fault> {
        let operands = [cx.frame.get(register)];
        self.apply(cx.mc, Some(cx.task), operands, &mut cx.fuel)
    }

    /// Returns the result of the intrinsic on one operand, for the instructions that take one
    /// operand. The intrinsics with this direct form are `car`, `cdr`, `null?`, `pair?`, `not` and `fixnum?`.
    ///
    /// Returns `None` if the intrinsic has no direct form, or if `car` or `cdr` gets no pair. The
    /// instruction then runs the intrinsic in the general way, which raises the error.
    #[inline(always)]
    fn small1<'gc>(self, mc: &Mutation<'gc>, operand: Value<'gc>) -> Option<Value<'gc>> {
        if !self.is_direct() {
            return None;
        }
        match self {
            CoreIntrinsic::Car => Some(Pair::of(operand)?.head(mc)),
            CoreIntrinsic::Cdr => Some(Pair::of(operand)?.tail(mc)),
            CoreIntrinsic::IsNull => Some(boolean(operand == Value::NULL)),
            CoreIntrinsic::IsPair => Some(boolean(Pair::of(operand).is_some())),
            CoreIntrinsic::Not => Some(boolean(operand.is_false())),
            CoreIntrinsic::IsFixnum => Some(boolean(operand.is_fixnum())),
            _ => None,
        }
    }

    /// Returns the result of the intrinsic on two simple operands, for the instructions that take
    /// two operands. The intrinsics with this direct form have the `DIRECT` flag. They are `+`,
    /// `-` and `*` of two small integers, their `fx` forms, `fxand`, `fxior` and `fxxor`, `string-cursor-after` and `string-builder-length-after` of a character, and the tests of
    /// [`CoreIntrinsic::small_test`].
    ///
    /// Returns `None` if the intrinsic has no direct form, if an operand is not simple enough,
    /// or if the result is not a small integer. The instruction then runs the intrinsic in the
    /// general way, which gives the same result.
    #[inline(always)]
    fn small<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<Value<'gc>> {
        if !self.is_direct() {
            return None;
        }
        match self {
            CoreIntrinsic::Add | CoreIntrinsic::FxAdd => left.fixnum_add(right),
            CoreIntrinsic::Sub | CoreIntrinsic::FxSub => left.fixnum_sub(right),
            CoreIntrinsic::Mul | CoreIntrinsic::FxMul => left.fixnum_mul(right),
            CoreIntrinsic::FxAnd => Value::fixnum(left.as_fixnum()? & right.as_fixnum()?),
            CoreIntrinsic::FxIor => Value::fixnum(left.as_fixnum()? | right.as_fixnum()?),
            CoreIntrinsic::FxXor => Value::fixnum(left.as_fixnum()? ^ right.as_fixnum()?),
            CoreIntrinsic::StringCursorAfter => {
                let (at, text) = left.as_cursor()?;
                Value::cursor(at + right.as_char()?.len_utf8(), text)
            }
            CoreIntrinsic::StringBuilderLengthAfter => Value::fixnum(left.as_fixnum()? + right.as_char()?.len_utf8() as i64),
            _ => self.test_directly(left, right).map(boolean),
        }
    }

    /// Returns the result of a test of two simple operands. The tests with this direct form are:
    ///
    /// - The numeric comparisons of two small integers, and their `fx` forms.
    /// - The comparisons of two characters.
    /// - `string-cursor=?` of two cursors.
    /// - `eq?`, which compares the value words.
    /// - `eqv?`. It holds for equal words, and fails for two different small integers.
    ///
    /// Returns `None` if the intrinsic is none of these, or if the operands need the general test.
    /// See [`CoreIntrinsic::small`].
    #[inline(always)]
    fn small_test<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool> {
        if !self.is_direct() {
            return None;
        }
        self.test_directly(left, right)
    }

    /// Returns the result of [`CoreIntrinsic::small_test`] for an intrinsic with the `DIRECT` flag.
    #[inline(always)]
    fn test_directly<'gc>(self, left: Value<'gc>, right: Value<'gc>) -> Option<bool> {
        Some(match self {
            CoreIntrinsic::NumEq | CoreIntrinsic::FxEq => left.as_fixnum()? == right.as_fixnum()?,
            CoreIntrinsic::Lt | CoreIntrinsic::FxLt => left.as_fixnum()? < right.as_fixnum()?,
            CoreIntrinsic::Gt | CoreIntrinsic::FxGt => left.as_fixnum()? > right.as_fixnum()?,
            CoreIntrinsic::Le | CoreIntrinsic::FxLe => left.as_fixnum()? <= right.as_fixnum()?,
            CoreIntrinsic::Ge | CoreIntrinsic::FxGe => left.as_fixnum()? >= right.as_fixnum()?,
            CoreIntrinsic::Eq => left == right,
            CoreIntrinsic::Eqv if left == right => true,
            CoreIntrinsic::Eqv => {
                left.as_fixnum()?;
                right.as_fixnum()?;
                false
            }
            CoreIntrinsic::StringCursorEq => left.as_cursor()? == right.as_cursor()?,
            CoreIntrinsic::CharEq => left.as_char()? == right.as_char()?,
            CoreIntrinsic::CharLt => left.as_char()? < right.as_char()?,
            CoreIntrinsic::CharGt => left.as_char()? > right.as_char()?,
            CoreIntrinsic::CharLe => left.as_char()? <= right.as_char()?,
            CoreIntrinsic::CharGe => left.as_char()? >= right.as_char()?,
            _ => return None,
        })
    }

    /// Executes a binary intrinsic on operand registers `first` and `second`, assuming the caller
    /// has verified the intrinsic accepts exactly two arguments.
    #[inline(always)]
    fn exec2<'gc>(self, cx: &mut Context<'_, 'gc>, first: u8, second: u8) -> Result<Value<'gc>, Fault> {
        let operands = [cx.frame.get(first), cx.frame.get(second)];
        self.apply(cx.mc, Some(cx.task), operands, &mut cx.fuel)
    }

    /// Executes a ternary intrinsic on operand registers `first`, `second`, and `third`, assuming the
    /// caller has verified the intrinsic accepts exactly three arguments.
    #[inline(always)]
    fn exec3<'gc>(self, cx: &mut Context<'_, 'gc>, first: u8, second: u8, third: u8) -> Result<Value<'gc>, Fault> {
        let operands = [cx.frame.get(first), cx.frame.get(second), cx.frame.get(third)];
        self.apply(cx.mc, Some(cx.task), operands, &mut cx.fuel)
    }

    /// Evaluates the intrinsic on `operands`, passing the optional running `task` context if
    /// present.
    #[inline(always)]
    fn apply<'gc>(self, mc: &Mutation<'gc>, task: Option<Gc<'gc, Task>>, operands: impl Operands<'gc>, fuel: &mut Fuel) -> Result<Value<'gc>, Fault> {
        Ok(match self {
            CoreIntrinsic::Winders => task.ok_or(Fault::Malformed)?.winders(mc),
            CoreIntrinsic::Add => arith(mc, fuel, Arith::Add, fixnum(0), operands.from(0))?,
            CoreIntrinsic::Mul => arith(mc, fuel, Arith::Mul, fixnum(1), operands.from(0))?,
            CoreIntrinsic::Sub if operands.count() == 0 => return Err(Fault::Arity),
            CoreIntrinsic::Sub => {
                let (first, rest) = if operands.count() == 1 {
                    (fixnum(0), 0)
                } else {
                    (operands.get(0), 1)
                };
                arith(mc, fuel, Arith::Sub, first, operands.from(rest))?
            }
            CoreIntrinsic::NumEq | CoreIntrinsic::Lt | CoreIntrinsic::Gt | CoreIntrinsic::Le | CoreIntrinsic::Ge if operands.count() == 0 => return Err(Fault::Arity),
            CoreIntrinsic::NumEq | CoreIntrinsic::Lt | CoreIntrinsic::Gt | CoreIntrinsic::Le | CoreIntrinsic::Ge => boolean(compare(mc, self, operands.from(0))?),
            CoreIntrinsic::Cons => made(mc, fuel, Pairs::new(mc).cons(operands.get(0), operands.get(1))?.value(mc)),
            CoreIntrinsic::Car => car(mc, operands.get(0))?,
            CoreIntrinsic::Cdr => cdr(mc, operands.get(0))?,
            CoreIntrinsic::Eq => boolean(operands.get(0) == operands.get(1)),
            CoreIntrinsic::Eqv => boolean(equal::eqv(mc, operands.get(0), operands.get(1))),
            CoreIntrinsic::Equal => {
                // `most` is the largest number of comparisons that the remaining fuel pays for. The cost is `compared / PER_FUEL` units, rounded down. So `fuel.left()` units pay for up to `(fuel.left() + 1) * PER_FUEL - 1` comparisons.
                let most = fuel.left().saturating_add(1).saturating_mul(equal::PER_FUEL) - 1;
                let (same, compared) = equal::equal(mc, operands.get(0), operands.get(1), most)?;
                fuel.spend(compared / equal::PER_FUEL)?;
                // The comparison can allocate. An external table or vector caches the values it reads from its host.
                made(mc, fuel, boolean(same))
            }
            CoreIntrinsic::IsNull => boolean(operands.get(0) == Value::NULL),
            CoreIntrinsic::IsPair => boolean(Pair::of(operands.get(0)).is_some()),
            CoreIntrinsic::IsList => boolean(Pairs::new(mc).is_list(operands.get(0))),
            CoreIntrinsic::Memq => find(mc, Same::Eq, false, operands.get(0), operands.get(1), fuel)?,
            CoreIntrinsic::Memv => find(mc, Same::Eqv, false, operands.get(0), operands.get(1), fuel)?,
            CoreIntrinsic::Member => find(mc, Same::Equal, false, operands.get(0), operands.get(1), fuel)?,
            CoreIntrinsic::IsBox => boolean(operands.get(0).downcast::<objects::Box>(mc).is_some()),
            CoreIntrinsic::Not => boolean(operands.get(0).is_false()),
            CoreIntrinsic::IsNil => boolean(operands.get(0) == Value::NIL),
            CoreIntrinsic::IsNone => boolean(operands.get(0) == Value::NONE),
            CoreIntrinsic::IsVoid => boolean(operands.get(0) == Value::VOID),
            CoreIntrinsic::TypeOf => ragwort_vm_core::kind::Kind::of(operands.get(0)).symbol(mc)?,
            CoreIntrinsic::KindIndex => Value::fixnum(i64::from(ragwort_vm_core::kind::Kind::of(operands.get(0)).number())).ok_or(Fault::OutOfRange)?,
            CoreIntrinsic::IsKindIn => {
                let kinds = operands.get(1).as_fixnum().and_then(ragwort_vm_core::kind::Kinds::from_bits).unwrap_or(ragwort_vm_core::kind::Kinds::NONE);
                boolean(kinds.has(ragwort_vm_core::kind::Kind::of(operands.get(0))))
            }
            CoreIntrinsic::IsBoolean => boolean(operands.get(0) == Value::TRUE || operands.get(0) == Value::FALSE),
            CoreIntrinsic::IsKeyword => boolean(Keyword::of(operands.get(0)).is_some()),
            CoreIntrinsic::IsSymbol => boolean(Symbol::of(operands.get(0)).is_some()),
            CoreIntrinsic::IsString => boolean(Strings::new(mc).string(operands.get(0)).is_some()),
            CoreIntrinsic::StringInterpolate if operands.count() == 0 => return Err(Fault::Arity),
            CoreIntrinsic::StringInterpolate => string_interpolate(mc, operands.get(0), operands.from(1), fuel)?,
            CoreIntrinsic::IsChar => boolean(operands.get(0).as_char().is_some()),
            CoreIntrinsic::CharEq | CoreIntrinsic::CharLt | CoreIntrinsic::CharGt | CoreIntrinsic::CharLe | CoreIntrinsic::CharGe if operands.count() == 0 => {
                return Err(Fault::Arity);
            }
            CoreIntrinsic::CharEq => boolean(compare_chars(Order::Eq, false, operands.from(0))?),
            CoreIntrinsic::CharLt => boolean(compare_chars(Order::Lt, false, operands.from(0))?),
            CoreIntrinsic::CharGt => boolean(compare_chars(Order::Gt, false, operands.from(0))?),
            CoreIntrinsic::CharLe => boolean(compare_chars(Order::Le, false, operands.from(0))?),
            CoreIntrinsic::CharGe => boolean(compare_chars(Order::Ge, false, operands.from(0))?),
            CoreIntrinsic::IsNumber | CoreIntrinsic::IsReal | CoreIntrinsic::IsRational | CoreIntrinsic::IsInteger | CoreIntrinsic::IsExactInteger => self.numeric(mc, operands)?,
            CoreIntrinsic::IsStructDerivedFrom => boolean(ragwort_vm_core::structs::of(mc, operands.get(0), ragwort_vm_core::structs::type_of(mc, operands.get(1))?).is_some()),
            CoreIntrinsic::VariantIndex => ragwort_vm_core::structs::variant_index(mc, operands.get(0), operands.get(1))?,
            CoreIntrinsic::StructRef => ragwort_vm_core::structs::field_of(mc, operands.get(0), operands.get(1), index(operands.get(2))?)?,
            CoreIntrinsic::StructField | CoreIntrinsic::StructFixedField => ragwort_vm_core::structs::field(mc, operands.get(0), index(operands.get(1))?)?,
            CoreIntrinsic::MakeStructType | CoreIntrinsic::MakeStruct | CoreIntrinsic::IsStruct | CoreIntrinsic::IsStructType | CoreIntrinsic::StructSet | CoreIntrinsic::SetStructFieldCheck | CoreIntrinsic::SetStructMeta | CoreIntrinsic::StructMeta | CoreIntrinsic::StructMetaRef | CoreIntrinsic::StructFieldCheck => {
                self.structs(mc, operands, fuel)?
            }
            CoreIntrinsic::DotRef | CoreIntrinsic::DotSet => self.dot(mc, operands, fuel)?,
            CoreIntrinsic::IsStringCursor => boolean(operands.get(0).as_cursor().is_some()),
            CoreIntrinsic::StringCursorEq | CoreIntrinsic::StringCursorAfter => self.cursors(operands)?,
            CoreIntrinsic::MakeStringBuilder | CoreIntrinsic::IsStringBuilder | CoreIntrinsic::StringBuilderLengthAfter | CoreIntrinsic::MakeStringBuffer | CoreIntrinsic::IsStringBuffer => self.builder(mc, operands, fuel)?,
            CoreIntrinsic::IsFixnum | CoreIntrinsic::FxAdd | CoreIntrinsic::FxSub | CoreIntrinsic::FxMul | CoreIntrinsic::FxEq | CoreIntrinsic::FxLt | CoreIntrinsic::FxGt | CoreIntrinsic::FxLe | CoreIntrinsic::FxGe | CoreIntrinsic::FxAnd | CoreIntrinsic::FxIor | CoreIntrinsic::FxXor => self.fixnums(operands)?,
            CoreIntrinsic::IsExternal => boolean(ExternalRef::of(operands.get(0)).is_some()),
            CoreIntrinsic::Void => Value::VOID,
            CoreIntrinsic::IsBytevector => boolean(AnyBytevector::of(operands.get(0)).is_some()),
            CoreIntrinsic::IsTable => boolean(Table::of(operands.get(0)).is_some()),
            // The two reads that take a table and nothing else are short, and do not go through the handler of the other table operations.
            CoreIntrinsic::TableLength => tables::length(mc, operands.get(0))?,
            CoreIntrinsic::IsTableFrozen => tables::frozen(mc, operands.get(0))?,
            CoreIntrinsic::MakeTableOf | CoreIntrinsic::MakeShapedTable | CoreIntrinsic::TableRef | CoreIntrinsic::TableSet | CoreIntrinsic::TableHas | CoreIntrinsic::TableFreeze => self.table(mc, operands, fuel)?,
            CoreIntrinsic::IsVector => boolean(EveryVector::of(operands.get(0)).is_some()),
            // A vector in the arena is read and written inline. An external vector, whose elements are owned by the host, is handled by an out-of-line function.
            CoreIntrinsic::VectorRef => match AnyVector::of(operands.get(0)) {
                Some(vector) => vector.get(mc, index(operands.get(1))?).ok_or(Fault::OutOfRange)?,
                None => vectors::external_ref(mc, operands.get(0), operands.get(1), fuel)?,
            },
            CoreIntrinsic::MakeBox => made(mc, fuel, Value::object(mc, objects::Box::new(mc, operands.get(0))?)),
            CoreIntrinsic::Unbox => operands.get(0).downcast::<objects::Box>(mc).ok_or(Fault::WrongType)?.value(mc),
            CoreIntrinsic::SetBox => {
                operands.get(0).downcast::<objects::Box>(mc).ok_or(Fault::WrongType)?.set_value(mc, operands.get(1));
                Value::VOID
            }
            CoreIntrinsic::Values | CoreIntrinsic::Taken | CoreIntrinsic::MakeKeywordProcedure | CoreIntrinsic::IsContinuation | CoreIntrinsic::IsCoroutine => self.control(mc, operands, fuel)?,
            CoreIntrinsic::ModuleRef => {
                let items = operands.get(0).downcast::<objects::Module>(mc).ok_or(Fault::WrongType)?.items(mc);
                let slot = operands.get(1).as_fixnum().ok_or(Fault::WrongType)?;
                let value = usize::try_from(slot).ok().filter(|&slot| slot < items.len()).map(|slot| items.get(slot)).ok_or(Fault::OutOfRange)?;
                if value == Value::UNDEFINED {
                    return Err(Fault::Unbound);
                }
                value
            }
            CoreIntrinsic::MakeSyntaxError => self.condition(mc, operands, fuel)?,
            CoreIntrinsic::IsProcedure => boolean(is_procedure(mc, operands.get(0))),
            CoreIntrinsic::IsErrorObject => boolean(operands.get(0).downcast::<Condition>(mc).is_some()),
            CoreIntrinsic::IsSyntax | CoreIntrinsic::IsIdentifier | CoreIntrinsic::SyntaxMatch | CoreIntrinsic::SyntaxBuild => self.syntax(mc, operands, fuel)?,
        })
    }
}


fn boolean<'gc>(flag: bool) -> Value<'gc> {
    if flag {
        Value::TRUE
    } else {
        Value::FALSE
    }
}

fn fixnum<'gc>(integer: i64) -> Value<'gc> {
    Value::fixnum(integer).expect("a small fixnum")
}

/// Resolves an index range `[start, end)` from the optional start (operand 1) and end (operand 2)
/// arguments for a sequence of length `len`, defaulting to `0` and `len` respectively and
/// ensuring `0 <= start <= end <= len`.
fn range<'gc>(len: usize, operands: impl Operands<'gc>) -> Result<(usize, usize), Fault> {
    let start = if operands.count() > 1 {
        index(operands.get(1))?
    } else {
        0
    };
    let end = if operands.count() > 2 {
        index(operands.get(2))?
    } else {
        len
    };
    if start > end || end > len {
        return Err(Fault::OutOfRange);
    }
    Ok((start, end))
}

/// Returns the fault for an argument `value` that must be a small integer but is not a fixnum:
/// [`Fault::OutOfRange`] if `value` is an exact integer too large to be a fixnum,
/// and [`Fault::WrongType`] otherwise.
fn not_fixnum<'gc>(mc: &Mutation<'gc>, value: Value<'gc>) -> Fault {
    if Nums::new(mc).integer(value).is_some() {
        Fault::OutOfRange
    } else {
        Fault::WrongType
    }
}

/// Validates that `value` is a non-negative fixnum, returning `usize` on success, or
/// [`Fault::WrongType`] if not a fixnum or [`Fault::OutOfRange`] if negative.
fn index(value: Value<'_>) -> Result<usize, Fault> {
    let number = value.as_fixnum().ok_or(Fault::WrongType)?;
    usize::try_from(number).map_err(|_| Fault::OutOfRange)
}

/// Returns newly allocated `value`, pausing the VM fuel budget if GC step thresholds have
/// been reached so the execution step can yield and the garbage collector can proceed at the next
/// call or jump boundary.
#[inline(always)]
pub(crate) fn made<'gc>(mc: &Mutation<'gc>, fuel: &mut Fuel, value: Value<'gc>) -> Value<'gc> {
    if mc.step_due() {
        fuel.pause();
    }
    value
}

