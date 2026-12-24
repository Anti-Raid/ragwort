//! Describes runtime errors for every back end: decodes raised conditions, names the operations they blame, and turns the
//! call traces recorded in them into tracebacks. A runtime supplies what only it knows about its code through [`CodeInfo`].

use ragwort_common_types::gc::{Gc, Mutation, Value};
use ragwort_common_types::num::NumError;
use ragwort_common_types::pair::{Pair, Pairs};
use ragwort_common_types::string::{self, StrError, Strings};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::syntax::SyntaxSource;
use ragwort_common_types::vector::AnyVector;

use crate::failure::{Failure, Operation};
use crate::arity::ExpectedArity;
use crate::objects::{Condition, ConditionFields, Struct, StructFields, StructType, StructTypeFields};
use crate::{Argument, Fault};

/// What only a runtime knows about its procedures and code. A condition's trace holds pairs of a code value and a position
/// that the runtime chose, and only the runtime can read them.
pub trait CodeInfo<'gc>: Copy {
    /// Returns the name of `procedure`, or `None` if it is anonymous or not one of the runtime's procedures.
    fn procedure_name(self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<Symbol<'gc>>;
    /// Returns the positional arity of `procedure`, or `None` if it is not one of the runtime's procedures.
    fn procedure_arity(self, mc: &Mutation<'gc>, procedure: Value<'gc>) -> Option<ExpectedArity>;
    /// Returns whether `value` is a procedure of the runtime.
    fn is_procedure(self, mc: &Mutation<'gc>, value: Value<'gc>) -> bool;
    /// Returns the name that `write` gives `value` between `#<` and `>` if it is one of the runtime's own objects, which have no
    /// written form: `"procedure"`, `"continuation"` or `"coroutine"`. Returns `None` for any other value.
    fn object_name(self, mc: &Mutation<'gc>, value: Value<'gc>) -> Option<&'static str>;
    /// Appends the entries of a call that a trace recorded as `code` and `at`: the procedures inlined there, innermost
    /// first, then the procedure of `code`.
    fn locate(self, mc: &Mutation<'gc>, code: Value<'gc>, at: usize, entries: &mut Vec<Entry<'gc>>);
    /// Returns the Scheme name of the intrinsic numbered `number`, or `None` if the runtime has none.
    fn intrinsic_name(self, number: u16) -> Option<&'static str>;
    /// Returns the numbers of arguments that the intrinsic numbered `number` takes, or `None` if the runtime has none.
    fn intrinsic_arity(self, number: u16) -> Option<ExpectedArity>;
}

/// Builds and reads error reports and tracebacks for the runtime whose code `C` describes:
/// `Reports(mc, code).decode(raised)`.
#[derive(Clone, Copy)]
pub struct Reports<'m, 'gc, C>(pub &'m Mutation<'gc>, pub C);

impl<'gc, C: CodeInfo<'gc>> Reports<'_, 'gc, C> {
    /// Returns the Scheme name of `operation` (e.g. `car`), or `None` for [`Operation::First`].
    pub fn operation_name(self, operation: Operation) -> Option<&'static str> {
        match operation {
            Operation::Intrinsic(number) => self.1.intrinsic_name(number),
            Operation::Machine(op) => Some(op.name()),
            Operation::Host(_) | Operation::First => None,
        }
    }

    /// Returns the numbers of arguments that `operation` takes, if fixed or bounded.
    pub fn operation_arity(self, operation: Operation) -> Option<ExpectedArity> {
        match operation {
            Operation::Intrinsic(number) => self.1.intrinsic_arity(number),
            Operation::Machine(op) => Some(op.expected_arity()),
            Operation::Host(_) | Operation::First => None,
        }
    }

    /// Returns the expected arity of `procedure`, when it is a closure or a struct type constructor.
    pub fn procedure_expected_arity(self, procedure: Value<'gc>) -> Option<ExpectedArity> {
        let mc = self.0;
        if let Some(kind) = procedure.downcast::<StructType>(mc) {
            return Some(ExpectedArity::Exactly(StructTypeFields::fields(kind, mc)));
        }
        self.1.procedure_arity(mc, procedure)
    }

    /// Returns the name bound to `procedure`, or `None` for anonymous procedures and non-procedures.
    pub fn procedure_name(self, procedure: Value<'gc>) -> Option<Symbol<'gc>> {
        self.1.procedure_name(self.0, procedure)
    }

    /// Returns whether `value` is a valid target for [`Traits::FOR_FIRST`](ragwort_common_core::Traits::FOR_FIRST):
    /// a procedure, a symbol, or a `(symbol . ...)` pair (allowing hosts to attach dispatch metadata in the cdr).
    pub fn runs_for(self, value: Value<'gc>) -> bool {
        let mc = self.0;
        Symbol::of(value).is_some() || Pair::of(value).is_some_and(|entry| Symbol::of(entry.head(mc)).is_some()) || self.1.is_procedure(mc, value)
    }

    /// Extracts the display symbol from a [`Reports::runs_for`] target: the symbol itself, the car of a pair, or the procedure's name.
    pub fn named(self, value: Value<'gc>) -> Option<Symbol<'gc>> {
        let mc = self.0;
        if let Some(symbol) = Symbol::of(value) {
            return Some(symbol);
        }
        if let Some(entry) = Pair::of(value) {
            return Symbol::of(entry.head(mc));
        }
        self.procedure_name(value)
    }

    /// Resolves the display name and user-visible irritants for a condition.
    ///
    /// For [`Operation::First`], the first irritant names the operation (via [`Reports::named`]) and is stripped from the returned list.
    /// For [`Operation::Host`], the first irritant is the name of the host call.
    pub fn subject(self, operation: Option<Operation>, irritants: Value<'gc>) -> (Option<Name<'gc>>, Value<'gc>) {
        let mc = self.0;
        match operation {
            Some(Operation::First | Operation::Host(_)) => {
                let Some(cell) = Pair::of(irritants) else { return (None, irritants) };
                (self.named(cell.head(mc)).map(Name::Symbol), cell.tail(mc))
            }
            Some(operation) => (self.operation_name(operation).map(Name::Operation), irritants),
            None => (None, irritants),
        }
    }

    /// Returns the user-visible irritants of `condition` (see [`Reports::subject`]).
    pub fn irritants(self, condition: Gc<'gc, Condition>) -> Value<'gc> {
        let mc = self.0;
        let operation = condition.failure(mc).and_then(|failure| failure.operation);
        self.subject(operation, condition.irritants(mc)).1
    }

    /// Returns a list of `values`.
    pub fn list(self, values: impl DoubleEndedIterator<Item = Value<'gc>>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let pairs = Pairs::new(mc);
        let mut list = Value::NULL;
        for value in values.rev() {
            list = pairs.cons(value, list)?.value(mc);
        }
        Ok(list)
    }

    /// Returns the trace of `raised`, which a program raised: the one that it holds if it is a condition, or else `trace`.
    pub fn trace_of(self, raised: Value<'gc>, trace: Value<'gc>) -> Value<'gc> {
        let mc = self.0;
        match raised.downcast::<Condition>(mc) {
            Some(condition) => condition.trace(mc),
            None => trace,
        }
    }

    /// Returns the entries of the recorded `trace`, innermost first, and whether the trace was truncated.
    fn recorded(self, trace: Value<'gc>) -> (Vec<Entry<'gc>>, bool) {
        let mc = self.0;
        let mut entries = Vec::new();
        if let Some(length) = Pair::of(trace).and_then(|calls| calls.list_len(mc)) {
            let given = Entry::of_calls(mc, trace).unwrap_or_default();
            return (given, length > TRACE as u64);
        }
        let Some(calls) = AnyVector::of(trace) else { return (entries, false) };
        let len = calls.len(mc);
        for at in (0..len.saturating_sub(1)).step_by(2) {
            if calls.get(mc, at) == Some(Value::TRUE) {
                entries.push(Entry { name: Value::FALSE, source: Value::FALSE, offset: 0, inlined: false, gap: true });
                continue;
            }
            let code = calls.get(mc, at);
            let pc = calls.get(mc, at + 1).and_then(|entry| entry.as_fixnum()).and_then(|pc| usize::try_from(pc).ok());
            if let Some((code, pc)) = code.zip(pc) {
                self.1.locate(mc, code, pc, &mut entries);
            }
        }
        (entries, len % 2 == 1)
    }

    /// Resolves `source` and byte `offset` to `(source_name, one_based_line)`, returning `(None, 0)` if unknown.
    pub fn place(self, source: Value<'gc>, offset: u32) -> (Option<String>, u32) {
        let mc = self.0;
        let strings = Strings::new(mc);
        // If `source` is a string, it is the file name and `offset` is already a line number. Code inlined from another module records its origin this way.
        if let Some(name) = strings.string(source) {
            return (Some(string::to_string(&strings, name)), offset);
        }
        let Some(source) = SyntaxSource::of(source) else { return (None, 0) };
        let file = source.name(mc).map(|name| String::from_utf8_lossy(name.bytes(mc)).into_owned());
        let line = source.location(mc, offset).map_or(0, |location| location.line);
        (file, line)
    }

    /// Decodes the recorded `trace`: see [`Reports::trace_of`]. The result is empty for a value that is no trace, such as `#f`.
    pub fn trace(self, trace: Value<'gc>) -> Trace {
        let mc = self.0;
        let strings = Strings::new(mc);
        let (entries, truncated) = self.recorded(trace);
        let mut contexts = Vec::with_capacity(entries.len());
        for entry in entries {
            let procedure = Symbol::of(entry.name).map(|symbol| string::to_string(&strings, symbol.name(mc)));
            let (file, line) = self.place(entry.source, entry.offset);
            contexts.push(Context { procedure, top_level: entry.name == Value::VOID, file, line, inlined: entry.inlined, tail_calls: entry.gap });
        }
        Trace { contexts, truncated }
    }

    /// Builds the Scheme list for `error-object-traceback` from the recorded `trace`, with `(name file line)` entries
    /// (innermost first, `#f` when unknown, `(#f "(...tail calls...)" #f)` for tail-call gaps).
    pub fn traceback(self, trace: Value<'gc>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let (pairs, strings) = (Pairs::new(mc), Strings::new(mc));
        let (recorded, _) = self.recorded(trace);
        let mut entries = Vec::with_capacity(recorded.len());
        for entry in recorded {
            if entry.gap {
                let gap = string::from_str(&strings, GAP)?.value();
                entries.push(self.list([Value::FALSE, gap, Value::FALSE].into_iter())?);
                continue;
            }
            let name = Symbol::of(entry.name).map_or(Value::FALSE, |symbol| symbol.value(mc));
            let (file, line) = self.place(entry.source, entry.offset);
            let file = match file {
                Some(file) => string::from_str(&strings, &file)?.value(),
                None => Value::FALSE,
            };
            let line = if line == 0 {
                Value::FALSE
            } else {
                Value::fixnum(i64::from(line)).unwrap_or(Value::FALSE)
            };
            entries.push(self.list([name, file, line].into_iter())?);
        }
        let mut all = Value::NULL;
        for entry in entries.into_iter().rev() {
            all = pairs.cons(entry, all)?.value(mc);
        }
        Ok(all)
    }

    /// Decodes a raised value into a structured [`Raised`] variant without building a call trace.
    pub fn decode(self, raised: Value<'gc>) -> Raised<'gc> {
        let mc = self.0;
        let Some(condition) = raised.downcast::<Condition>(mc) else { return Raised::Value(raised) };
        let Some(&Failure { fault, operation }) = condition.failure(mc) else { return Raised::Value(raised) };
        let (message, operands) = (condition.message(mc), condition.irritants(mc));
        let first = Pair::of(operands).map(|cell| cell.head(mc));
        match fault {
            Fault::WrongType => Raised::WrongType { operation, operands, argument: None },
            Fault::WrongArgument(argument) => Raised::WrongType { operation, operands, argument: Some(argument) },
            Fault::OutOfRange => Raised::OutOfRange { operation, operands, argument: None },
            Fault::ArgumentOutOfRange(argument) => Raised::OutOfRange { operation, operands, argument: Some(argument) },
            Fault::Immutable => Raised::Immutable { operation, operands },
            Fault::Num(error) => Raised::Number { error, operation, operands },
            Fault::Str(error) => Raised::String { error, operation, operands },
            // The operation ran for the first value. The fault is reported as for a call of it: what it takes, and the number of the other values.
            // A host call's first irritant is its name, so it is reported the same way.
            Fault::Arity if matches!(operation, Some(Operation::First | Operation::Host(_))) => {
                let given = Pair::of(operands).and_then(|cell| Pairs::new(mc).list_len(cell.tail(mc)));
                Raised::Arity {
                    operation: None,
                    procedure: first,
                    expected: first.and_then(|proc| self.procedure_expected_arity(proc)),
                    given: given.and_then(|given| usize::try_from(given).ok()).unwrap_or(0),
                }
            }
            Fault::Arity if operation.is_some() => Raised::Arity {
                operation,
                procedure: None,
                expected: operation.and_then(|operation| self.operation_arity(operation)),
                given: Pair::of(operands).and_then(|cell| cell.list_len(mc)).unwrap_or(0) as usize,
            },
            Fault::Arity => {
                // A call's arity fault lists the procedure and the number of arguments it was given.
                let given = Pair::of(operands).and_then(|cell| Pair::of(cell.tail(mc))).and_then(|cell| cell.head(mc).as_fixnum());
                Raised::Arity {
                    operation,
                    procedure: first,
                    expected: first.and_then(|proc| self.procedure_expected_arity(proc)),
                    given: given.and_then(|given| usize::try_from(given).ok()).unwrap_or(0),
                }
            }
            // For the `values` operation, the irritants are the values it was given. For a load, the only irritant is the number of values.
            Fault::ValueCount if operation.is_some() => Raised::ValueCount { received: Pairs::new(mc).list_len(operands).and_then(|received| usize::try_from(received).ok()) },
            Fault::ValueCount => Raised::ValueCount { received: first.and_then(Value::as_fixnum).and_then(|received| usize::try_from(received).ok()) },
            Fault::NotProcedure => Raised::NotProcedure { value: first },
            Fault::Unbound => Raised::Unbound { name: first.and_then(Symbol::of) },
            Fault::Syntax => Raised::Syntax { message, irritants: operands },
            Fault::Error => Raised::Error { message, irritants: operands },
            fault => Raised::Other { fault, operation, operands },
        }
    }

    /// Returns the message and the irritants of the condition for [`Fault::NotBuilt`]. The message names the struct of the value
    /// that the operation returned and the struct that the operation builds. A value that is not a struct is the irritant.
    /// `irritants` are kept, with no message, if the operation or the value is unknown.
    pub fn not_built(self, operation: Option<Operation>, irritants: Value<'gc>) -> Result<(Value<'gc>, Value<'gc>), Fault> {
        let mc = self.0;
        let held = mc.not_built();
        mc.set_not_built(Value::NULL);
        // Only an operation that declares `builds` raises it. No intrinsic does; host calls will.
        let _ = operation;
        let declared: Option<&crate::structs::BuiltinStruct> = None;
        let (Some(declared), Some(cell)) = (declared, Pair::of(held)) else { return Ok((Value::VOID, irritants)) };
        let returned = cell.head(mc);
        let strings = Strings::new(mc);
        let wanted = declared.name;
        let kind = returned.downcast::<Struct>(mc).and_then(|made| made.kind(mc));
        let Some(kind) = kind else {
            let text = format!("returned a value that is not a struct but declared it would return an instance of struct {wanted}");
            let irritants = Pairs::new(mc).cons(returned, Value::NULL)?.value(mc);
            return Ok((string::from_str(&strings, &text)?.value(), irritants));
        };
        let mut name = String::new();
        if let Some(symbol) = Symbol::of(kind.name(mc)) {
            name = string::to_string(&strings, symbol.name(mc));
        }
        // A subtype keeps the id of the builtin struct. It can also have the struct's name.
        let text = if kind.builtin(mc) == declared.id() {
            format!("returned an instance of struct {name}, a subtype of {wanted}, but declared it would return an instance of struct {wanted}")
        } else {
            format!("returned an instance of struct {name} but declared it would return an instance of struct {wanted}")
        };
        Ok((string::from_str(&strings, &text)?.value(), Value::NULL))
    }

    /// Returns the symbol naming the operation blamed for `condition` (or the called procedure on an
    /// arity mismatch), or `#f` if unknown.
    pub fn who(self, condition: Gc<'gc, Condition>) -> Result<Value<'gc>, Fault> {
        let mc = self.0;
        let Some(failure) = condition.failure(mc) else { return Ok(Value::FALSE) };
        let operation = failure.operation;
        // Direct call arity faults have no operation; their first irritant is the callee.
        if operation.is_none() && failure.fault == Fault::Arity {
            let name = Pair::of(condition.irritants(mc)).and_then(|cell| self.procedure_name(cell.head(mc)));
            return Ok(name.map_or(Value::FALSE, |name| name.value(mc)));
        }
        match self.subject(operation, condition.irritants(mc)).0 {
            Some(Name::Operation(name)) => Ok(ragwort_common_types::symbol::Symbols::of_arena(mc)?.intern_str(&Strings::new(mc), name)?.value(mc)),
            Some(Name::Symbol(symbol)) => Ok(symbol.value(mc)),
            None => Ok(Value::FALSE),
        }
    }
}


/// Display name of the operation blamed for an error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name<'gc> {
    /// Static name of a built-in operation.
    Operation(&'static str),
    /// Procedure name or symbol targeted by a [`Traits::FOR_FIRST`](ragwort_common_core::Traits::FOR_FIRST) operation.
    Symbol(Symbol<'gc>),
}

/// The operation blamed for a fault, when it has a name, and the values it was given.
pub struct Origin<'gc> {
    pub operation: Option<Operation>,
    pub irritants: Value<'gc>,
}

/// The maximum number of calls a trace records. A deeper call stack is recorded from its innermost call outward and marked as truncated.
pub const TRACE: usize = 64;

/// Placeholder string shown in tracebacks for elided tail-call frames.
pub const GAP: &str = "(...tail calls...)";

/// Single frame in a call trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Context {
    /// Procedure name, or `None` for anonymous procedures and top-level code.
    pub procedure: Option<String>,
    /// `true` for a top-level form rather than a procedure.
    pub top_level: bool,
    /// Source name (typically a file path), or `None` if unknown.
    pub file: Option<String>,
    /// One-based source line of the active call or definition, or 0 if unknown.
    pub line: u32,
    /// `true` if inlined into its caller with no stack frame.
    pub inlined: bool,
    /// `true` if this entry represents elided tail-call frames (other fields are empty).
    pub tail_calls: bool,
}

/// Call trace of a raised condition, innermost frame first.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Trace {
    pub contexts: Vec<Context>,
    /// `true` if the stack exceeded [`TRACE`] and outermost frames were omitted.
    pub truncated: bool,
}

/// Raw trace entry before resolving source names and line numbers.
pub struct Entry<'gc> {
    pub name: Value<'gc>,
    pub source: Value<'gc>,
    pub offset: u32,
    pub inlined: bool,
    pub gap: bool,
}

/// The most bytes in a procedure name or a file name of a call given to [`Entry::of_calls`]. A trace is copied to be shown,
/// once for each call, so no call may make that copy large.
const CALL_TEXT: usize = 4096;

impl<'gc> Entry<'gc> {
    /// Returns the first [`TRACE`] calls of `calls`, a list of `(name file line)` as [`Reports::traceback`] makes it: a symbol
    /// or `#f`, a string or `#f`, and a line number or `#f`.
    ///
    /// Fails with [`Fault::WrongType`] if `calls` is not a list or one of those calls has another form, and with
    /// [`Fault::OutOfRange`] for a name longer than 4,096 bytes or a line that is no positive `u32`.
    pub fn of_calls(mc: &Mutation<'gc>, calls: Value<'gc>) -> Result<Vec<Self>, Fault> {
        let length = Pairs::new(mc).list_len(calls).ok_or(Fault::WrongType)?;
        let mut entries = Vec::new();
        let mut rest = calls;
        for _ in 0..length.min(TRACE as u64) {
            let cell = Pair::of(rest).ok_or(Fault::WrongType)?;
            entries.push(Self::of_call(mc, cell.head(mc))?);
            rest = cell.tail(mc);
        }
        Ok(entries)
    }

    /// Returns the call `(name file line)`. See [`Entry::of_calls`].
    fn of_call(mc: &Mutation<'gc>, call: Value<'gc>) -> Result<Self, Fault> {
        let strings = Strings::new(mc);
        if Pairs::new(mc).list_len(call) != Some(3) {
            return Err(Fault::WrongType);
        }
        let mut items = [Value::FALSE; 3];
        let mut rest = call;
        for item in &mut items {
            let cell = Pair::of(rest).ok_or(Fault::WrongType)?;
            *item = cell.head(mc);
            rest = cell.tail(mc);
        }
        let [name, source, line] = items;
        if name != Value::FALSE {
            let symbol = Symbol::of(name).ok_or(Fault::WrongType)?;
            if string::byte_len(&strings, symbol.name(mc)) > CALL_TEXT {
                return Err(Fault::OutOfRange);
            }
        }
        let mut gap = false;
        if source != Value::FALSE {
            let file = strings.string(source).ok_or(Fault::WrongType)?;
            let length = string::byte_len(&strings, file);
            if length > CALL_TEXT {
                return Err(Fault::OutOfRange);
            }
            gap = name == Value::FALSE && line == Value::FALSE && length == GAP.len() && string::to_string(&strings, file) == GAP;
        }
        if gap {
            return Ok(Entry { name: Value::FALSE, source: Value::FALSE, offset: 0, inlined: false, gap: true });
        }
        let mut offset = 0;
        if line != Value::FALSE {
            let number = line.as_fixnum().ok_or(Fault::WrongType)?;
            offset = u32::try_from(number).map_err(|_| Fault::OutOfRange)?;
            if offset == 0 {
                return Err(Fault::OutOfRange);
            }
        }
        Ok(Entry { name, source, offset, inlined: false, gap: false })
    }
}

/// Structured representation of a raised value for host matching, valid within the producing mutation.
/// `operation` is the failing built-in or host operation (if known) and `operands` are its arguments.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Raised<'gc> {
    /// An operation was given a value of the wrong type. `argument` names it, when the operation said which one.
    WrongType { operation: Option<Operation>, operands: Value<'gc>, argument: Option<Argument> },
    /// An operation was given an index or another value outside the range it accepts. `argument` names it, when the operation said
    /// which one.
    OutOfRange { operation: Option<Operation>, operands: Value<'gc>, argument: Option<Argument> },
    /// An operation tried to change an immutable object.
    Immutable { operation: Option<Operation>, operands: Value<'gc> },
    /// A numeric operation failed. `error` gives the reason.
    Number { error: NumError, operation: Option<Operation>, operands: Value<'gc> },
    /// A string operation failed. `error` gives the reason.
    String { error: StrError, operation: Option<Operation>, operands: Value<'gc> },
    /// A procedure or operation was called with a number of arguments it does not accept. `procedure` is the procedure that was called, when the call was to a procedure and not to a built-in operation.
    Arity { operation: Option<Operation>, procedure: Option<Value<'gc>>, expected: Option<ExpectedArity>, given: usize },
    /// A place that takes exactly one value received `received` values.
    ValueCount { received: Option<usize> },
    /// A call's target was not a procedure.
    NotProcedure { value: Option<Value<'gc>> },
    /// A variable was read or assigned before its definition ran.
    Unbound { name: Option<Symbol<'gc>> },
    /// A macro reported a syntax error.
    Syntax { message: Value<'gc>, irritants: Value<'gc> },
    /// The program called `(error message irritant ...)`.
    Error { message: Value<'gc>, irritants: Value<'gc> },
    /// A fault of any other kind.
    Other { fault: Fault, operation: Option<Operation>, operands: Value<'gc> },
    /// The program raised a value that is not an error object.
    Value(Value<'gc>),
}

/// A description of a raised value for a host: the raised value, the decoded error, and the calls that were in progress.
#[derive(Clone, Debug, PartialEq)]
pub struct Report<'gc> {
    /// The value that was raised.
    pub value: Value<'gc>,
    pub error: Raised<'gc>,
    pub trace: Trace,
}

impl<'gc> Report<'gc> {
    /// Describes `raised`, a value that a program raised, such as the value in [`Outcome::Raised`](crate::Outcome::Raised). `code` describes
    /// the runtime's code. `trace` is the trace that the runtime recorded for a value that is no condition, or `#f`.
    pub fn of<C: CodeInfo<'gc>>(mc: &Mutation<'gc>, code: C, raised: Value<'gc>, trace: Value<'gc>) -> Self {
        let reports = Reports(mc, code);
        Report { value: raised, error: reports.decode(raised), trace: reports.trace(reports.trace_of(raised, trace)) }
    }
}

