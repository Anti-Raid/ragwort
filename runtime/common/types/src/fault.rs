//! Runtime faults. See [`Fault`].

use std::fmt;

use ragwort_common_num::NumError;
use ragwort_common_string::StrError;

use crate::Error;
use crate::gc::{OutOfMemory, OutOfWork};
use crate::table::TableError;
use crate::vector::VectorError;

/// Represents virtual machine runtime faults and errors. Non-fatal faults are raised within the Scheme program as `Condition` objects and terminate execution only if unhandled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Indicates corrupt or invalid bytecode: an out-of-bounds constant or upvalue index, invalid register operand, or invalid arity passed to an intrinsic or request.
    Malformed,
    OutOfMemory,
    /// An intrinsic received an argument of an incompatible type (e.g. calling `car` on a non-pair value).
    WrongType,
    /// An index argument was negative or exceeded the valid bounds of the sequence.
    OutOfRange,
    /// Attempted mutation of an immutable object, such as a literal constant.
    Immutable,
    /// A procedure was called with an incorrect number of arguments.
    Arity,
    /// Attempted to invoke a value that is not a callable procedure.
    NotProcedure,
    /// Attempted to reference or mutate an undefined top-level variable.
    Unbound,
    /// Attempted to resume or execute a virtual machine whose task has already terminated.
    Finished,
    /// The virtual machine exhausted its allocated execution fuel, terminating task execution.
    OutOfFuel,
    /// User-level exception raised via `error` or `make-error`.
    Error,
    /// Attempted to resume a coroutine that is not in a pending state (i.e. already running, dead, or failed).
    NotPending,
    /// Syntax error (as created by `make-syntax-error`), indicating malformed syntax such as a macro use unmatched by any `syntax-case` pattern.
    Syntax,
    /// Single-value context received zero or multiple values (e.g. `(+ 1 (values 2 3))`).
    ValueCount,
    /// Invoked an expired continuation (`call/1cc` already resumed or returned; `call/ec` already exited).
    ContinuationUsed,
    /// Struct field lookup (`p.x`) named a missing field or a field private to another module.
    NoField,
    /// Host function yielded outside a coroutine.
    NoCoroutine,
    /// The host cancelled the machine.
    Cancelled,
    /// `(set! p.x v)` named a field that is declared with a predicate. Only the field's mutator checks the value.
    CheckedField,
    /// An operation declared with `builds` returned a value that is not an instance of its struct itself. The compiler relies on
    /// `builds`, so the value is not used. See `IntrinsicOp::builds`.
    NotBuilt,
    Num(NumError),
    Str(StrError),
    /// An argument was of the wrong type. Its kind is `wrong-type`, as for [`Fault::WrongType`], and the message names the argument.
    WrongArgument(Argument),
    /// An argument was outside the range that the operation takes. Its kind is `out-of-range`, as for [`Fault::OutOfRange`], and the
    /// message names the argument.
    ArgumentOutOfRange(Argument),
    /// An operation needs room that a collection inside the step could free. The instruction loop runs it again inside a
    /// `Collecting` scope, so no program sees this fault. Anywhere else it counts as [`Fault::OutOfMemory`].
    NeedsCollection,
    /// The list of arguments of a spread call, such as the last argument of `apply`, is not a proper list.
    ImproperList,
}

/// Names the argument of a [`Fault::WrongArgument`] or a [`Fault::ArgumentOutOfRange`], and says what it should have been.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Argument {
    /// The position of the argument, from `0`. A position above 255 is given as 255.
    pub position: u8,
    pub expected: Expected,
    /// Whether the fault is in an element of the argument, such as an item of a list, and not in the argument itself.
    pub element: bool,
}

impl Argument {
    /// Returns the argument at `position`, which should have been `expected`.
    pub fn new(position: usize, expected: Expected) -> Self {
        Argument { position: u8::try_from(position).unwrap_or(u8::MAX), expected, element: false }
    }

    /// Returns the same argument, with the fault in one of its elements.
    pub fn in_element(self) -> Self {
        Argument { element: true, ..self }
    }

    /// Returns the fault of this argument being of the wrong type.
    pub fn wrong_type(self) -> Fault {
        Fault::WrongArgument(self)
    }

    /// Returns the fault of this argument being out of range.
    pub fn out_of_range(self) -> Fault {
        Fault::ArgumentOutOfRange(self)
    }
}

/// What an argument should have been. See [`Argument`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expected {
    Boolean,
    Char,
    /// An exact integer of any size.
    Integer,
    /// An exact integer that fits Rust's `i8`, and so on for the integer types below.
    I8,
    I16,
    I32,
    I64,
    I128,
    U8,
    U16,
    U32,
    U64,
    U128,
    /// A real number, exact or not.
    Real,
    Number,
    String,
    Symbol,
    Keyword,
    List,
    Pair,
    Vector,
    Table,
    Struct,
    Procedure,
    Bytevector,
    Coroutine,
    Box,
    StringCursor,
    StringBuilder,
    StringBuffer,
    /// An error object.
    Error,
    Syntax,
    StructType,
    WeakRef,
    EphemeronTable,
    /// An external reference to Rust data of the type that the operation takes.
    External,
    /// A kind that has no name here.
    Other,
}

impl Expected {
    /// Returns a description for a message, such as `a string`.
    pub fn describe(self) -> &'static str {
        match self {
            Expected::Boolean => "a boolean",
            Expected::Char => "a character",
            Expected::Integer => "an exact integer",
            Expected::I8 => "an exact integer from -128 to 127",
            Expected::I16 => "an exact integer from -32768 to 32767",
            Expected::I32 => "an exact integer from -2147483648 to 2147483647",
            Expected::I64 => "an exact integer from -9223372036854775808 to 9223372036854775807",
            Expected::I128 => "an exact integer from -170141183460469231731687303715884105728 to 170141183460469231731687303715884105727",
            Expected::U8 => "an exact integer from 0 to 255",
            Expected::U16 => "an exact integer from 0 to 65535",
            Expected::U32 => "an exact integer from 0 to 4294967295",
            Expected::U64 => "an exact integer from 0 to 18446744073709551615",
            Expected::U128 => "an exact integer from 0 to 340282366920938463463374607431768211455",
            Expected::Real => "a real number",
            Expected::Number => "a number",
            Expected::String => "a string",
            Expected::Symbol => "a symbol",
            Expected::Keyword => "a keyword",
            Expected::List => "a list",
            Expected::Pair => "a pair",
            Expected::Vector => "a vector",
            Expected::Table => "a table",
            Expected::Struct => "a struct",
            Expected::Procedure => "a procedure",
            Expected::Bytevector => "a bytevector",
            Expected::Coroutine => "a coroutine",
            Expected::Box => "a box",
            Expected::StringCursor => "a string cursor",
            Expected::StringBuilder => "a string builder",
            Expected::StringBuffer => "a string buffer",
            Expected::Error => "an error object",
            Expected::Syntax => "a syntax object",
            Expected::StructType => "a struct type",
            Expected::WeakRef => "a weak reference",
            Expected::EphemeronTable => "an ephemeron table",
            Expected::External => "a host object of another kind",
            Expected::Other => "a value of another kind",
        }
    }
}

/// The description of a fault in a message. See [`Fault::describe`].
pub struct Described(Fault);

impl fmt::Display for Described {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Fault::WrongArgument(argument) | Fault::ArgumentOutOfRange(argument) => {
                let Argument { position, expected, element } = argument;
                let number = u16::from(position) + 1;
                let at = if element {
                    "an element of argument"
                } else {
                    "argument"
                };
                let problem = if matches!(self.0, Fault::WrongArgument(_)) {
                    "wrong type of"
                } else {
                    "out of range:"
                };
                write!(formatter, "{problem} {at} {number} (expected {})", expected.describe())
            }
            fault => formatter.write_str(fault.message()),
        }
    }
}

impl Fault {
    /// String names corresponding to fault kind codes, matching Scheme's `error-object-kind`.
    pub const KINDS: [&str; 26] = [
        "malformed",
        "out-of-memory",
        "wrong-type",
        "out-of-range",
        "immutable",
        "arity",
        "not-procedure",
        "unbound",
        "finished",
        "out-of-fuel",
        "error",
        "not-pending",
        "divide-by-zero",
        "no-exact-value",
        "not-integer",
        "too-long",
        "syntax",
        "not-utf8",
        "value-count",
        "continuation-used",
        "no-field",
        "no-coroutine",
        "cancelled",
        "checked-field",
        "not-built",
        "improper-list",
    ];

    /// Short human-readable descriptions indexed by [`Fault::kind`], shown after the operation name (e.g. `car: wrong type of argument: 5`).
    pub const MESSAGES: [&str; 26] = [
        "malformed bytecode",
        "out of memory",
        "wrong type of argument",
        "value out of range",
        "immutable object",
        "wrong number of arguments",
        "not a procedure",
        "undefined variable",
        "the program has finished",
        "out of fuel",
        "error",
        "coroutine is not suspended",
        "division by zero",
        "no exact value",
        "not an integer",
        "string too long",
        "bad syntax",
        "invalid UTF-8",
        "wrong number of values",
        "continuation already used",
        "no such field",
        "yield outside a coroutine",
        "the program was cancelled",
        "field has a predicate: assign it with its mutator",
        "result is not an instance of the struct it builds",
        "argument list is not a proper list",
    ];

    /// Returns the short description of this fault from [`Fault::MESSAGES`].
    pub fn message(self) -> &'static str {
        Self::MESSAGES[self.kind()]
    }

    /// Returns the description of this fault for a message. It is [`Fault::message`], or names the argument of a
    /// [`Fault::WrongArgument`] or a [`Fault::ArgumentOutOfRange`], such as `wrong type of argument 2 (expected a string)`.
    pub fn describe(self) -> Described {
        Described(self)
    }

    /// Returns the integer index corresponding to this fault in [`Fault::KINDS`].
    pub fn kind(self) -> usize {
        match self {
            Fault::Malformed => 0,
            Fault::OutOfMemory | Fault::NeedsCollection => 1,
            Fault::WrongType | Fault::WrongArgument(_) => 2,
            Fault::OutOfRange | Fault::Str(StrError::OutOfRange) | Fault::ArgumentOutOfRange(_) => 3,
            Fault::Immutable => 4,
            Fault::Arity => 5,
            Fault::NotProcedure => 6,
            Fault::Unbound => 7,
            Fault::Finished => 8,
            Fault::OutOfFuel => 9,
            Fault::Error => 10,
            Fault::NotPending => 11,
            Fault::Num(NumError::DivideByZero) => 12,
            Fault::Num(NumError::NoExactValue) => 13,
            Fault::Num(NumError::NotInteger) => 14,
            Fault::Str(StrError::TooLong) => 15,
            Fault::Syntax => 16,
            Fault::Str(StrError::NotUtf8) => 17,
            Fault::ValueCount => 18,
            Fault::ContinuationUsed => 19,
            Fault::NoField => 20,
            Fault::NoCoroutine => 21,
            Fault::Cancelled => 22,
            Fault::CheckedField => 23,
            Fault::NotBuilt => 24,
            Fault::ImproperList => 25,
        }
    }

    /// Returns the fault of kind `kind`, an index into [`Fault::KINDS`], without the detail that some faults of a kind carry.
    pub fn of_kind(kind: usize) -> Option<Fault> {
        const ALL: [Fault; 26] = [
            Fault::Malformed,
            Fault::OutOfMemory,
            Fault::WrongType,
            Fault::OutOfRange,
            Fault::Immutable,
            Fault::Arity,
            Fault::NotProcedure,
            Fault::Unbound,
            Fault::Finished,
            Fault::OutOfFuel,
            Fault::Error,
            Fault::NotPending,
            Fault::Num(NumError::DivideByZero),
            Fault::Num(NumError::NoExactValue),
            Fault::Num(NumError::NotInteger),
            Fault::Str(StrError::TooLong),
            Fault::Syntax,
            Fault::Str(StrError::NotUtf8),
            Fault::ValueCount,
            Fault::ContinuationUsed,
            Fault::NoField,
            Fault::NoCoroutine,
            Fault::Cancelled,
            Fault::CheckedField,
            Fault::NotBuilt,
            Fault::ImproperList,
        ];
        ALL.get(kind).copied()
    }

    /// Returns `true` for fatal faults that terminate execution immediately rather than raising a catchable condition (`Malformed`, `OutOfMemory`, `Finished`, `OutOfFuel`, `Cancelled`).
    #[inline]
    pub fn is_fatal(self) -> bool {
        matches!(self, Fault::Malformed | Fault::OutOfMemory | Fault::NeedsCollection | Fault::Finished | Fault::OutOfFuel | Fault::Cancelled)
    }
}

impl From<OutOfWork> for Fault {
    #[inline]
    fn from(_: OutOfWork) -> Self {
        Self::OutOfFuel
    }
}

impl From<OutOfMemory> for Fault {
    #[inline]
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<VectorError> for Fault {
    #[inline]
    fn from(error: VectorError) -> Self {
        match error {
            VectorError::Immutable => Self::Immutable,
            // External vector host rejected the value; surface as WrongType.
            VectorError::Refused => Self::WrongType,
            VectorError::OutOfRange => Self::OutOfRange,
            VectorError::Arena(error) => error.into(),
        }
    }
}

impl From<TableError> for Fault {
    #[inline]
    fn from(error: TableError) -> Self {
        match error {
            TableError::Immutable => Self::Immutable,
            // External table host rejected the key or value; surface as WrongType.
            TableError::Refused => Self::WrongType,
            TableError::Arena(error) => error.into(),
        }
    }
}

impl From<Error> for Fault {
    #[inline]
    fn from(error: Error) -> Self {
        match error {
            Error::OutOfMemory => Self::OutOfMemory,
            Error::OutOfWork => Self::OutOfFuel,
            Error::Num(error) => Self::Num(error),
            Error::Str(error) => Self::Str(error),
        }
    }
}
