//! Runtime faults. See [`Fault`].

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
    /// Invoked an expired continuation (`call/ec` already exited).
    ContinuationUsed,
    /// A strict table lacks the key that was read, or a sealed one the key that was set.
    NoField,
    /// Host function yielded outside a coroutine.
    NoCoroutine,
    /// The host cancelled the machine.
    Cancelled,
    /// `(set! p.x v)` named a field that is declared with a predicate. Only the field's mutator checks the value.
    CheckedField,
    Num(NumError),
    Str(StrError),
    /// The list of arguments of a spread call, such as the last argument of `apply`, is not a proper list.
    ImproperList,
    /// `co/yield-to` found no coroutine that catches its tag.
    UnhandledEffect,
    /// The copied effect passed through a coroutine without tags. The program may hold that one, and a copy would be another one.
    CannotCopy,
}

impl Fault {
    /// String names corresponding to fault kind codes, matching Scheme's `error-object-kind`.
    pub const KINDS: [&str; 27] = [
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
        "improper-list",
        "unhandled-effect",
        "cannot-copy",
    ];

    /// Short human-readable descriptions indexed by [`Fault::kind`], shown after the operation name (e.g. `car: wrong type of argument: 5`).
    pub const MESSAGES: [&str; 27] = [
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
        "argument list is not a proper list",
        "no handler for this effect",
        "cannot copy: the effect passed through a coroutine",
    ];

    /// Returns the short description of this fault from [`Fault::MESSAGES`].
    pub fn message(self) -> &'static str {
        Self::MESSAGES[self.kind()]
    }

    /// Returns the integer index corresponding to this fault in [`Fault::KINDS`].
    pub fn kind(self) -> usize {
        match self {
            Fault::Malformed => 0,
            Fault::OutOfMemory => 1,
            Fault::WrongType => 2,
            Fault::OutOfRange | Fault::Str(StrError::OutOfRange) => 3,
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
            Fault::ImproperList => 24,
            Fault::UnhandledEffect => 25,
            Fault::CannotCopy => 26,
        }
    }

    /// Returns the fault of kind `kind`, an index into [`Fault::KINDS`], without the detail that some faults of a kind carry.
    pub fn of_kind(kind: usize) -> Option<Fault> {
        const ALL: [Fault; 27] = [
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
            Fault::ImproperList,
            Fault::UnhandledEffect,
            Fault::CannotCopy,
        ];
        ALL.get(kind).copied()
    }

    /// Returns `true` for fatal faults that terminate execution immediately rather than raising a catchable condition (`Malformed`, `OutOfMemory`, `Finished`, `OutOfFuel`, `Cancelled`).
    #[inline]
    pub fn is_fatal(self) -> bool {
        matches!(self, Fault::Malformed | Fault::OutOfMemory | Fault::Finished | Fault::OutOfFuel | Fault::Cancelled)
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
            VectorError::OutOfRange => Self::OutOfRange,
        }
    }
}

impl From<TableError> for Fault {
    #[inline]
    fn from(error: TableError) -> Self {
        match error {
            TableError::Immutable => Self::Immutable,
            TableError::Absent => Self::NoField,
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
