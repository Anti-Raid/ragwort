//! An [`CoreIntrinsic`] evaluates a primitive operation directly from its arguments within the
//! current VM step. It does not inspect or manipulate execution frames and never invokes procedures,
//! preventing suspension mid-execution or re-entrancy into the VM. Operations that call procedures
//! or alter continuations are dispatched as [`crate::Request`]s instead.
//!
//! A few intrinsics inspect or manipulate the running task's dynamic state; see
//! [`CoreIntrinsic::is_dynamic`].

mod operands;

pub use self::operands::{Operands, Rest};
pub use self::operands::Registers;

use ragwort_types::Wire;
use ragwort_types::gc::Value;
use ragwort_types::named;

named! {
    #[repr(u16)]
    #[data(Traits)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Wire)]
    pub enum CoreIntrinsic {
        /// `+`: adds numbers, computing fixnum addition in place and delegating other numeric
        /// representations to generic addition.
        Add = ("+", any(FOLD | REORDER | TRUTHY | COMMUTE | DIRECT)),
        /// `-`: unary `(- z)` computes arithmetic negation; variadic `(- z1 z2 ...)` subtracts each
        /// subsequent number from the first.
        Sub = ("-", any(FOLD | REORDER | TRUTHY | DIRECT)),
        /// `*`: multiplies numbers, computing fixnum multiplication in place and delegating other
        /// numeric representations to generic multiplication.
        Mul = ("*", any(FOLD | REORDER | TRUTHY | COMMUTE | DIRECT)),
        /// `(= z1 z2 ...)`: returns `#t` if all numeric arguments are numerically equal, regardless of
        /// exactness, and `#f` otherwise. Any comparison involving NaN evaluates to `#f`.
        NumEq = ("=", any(FOLD | DIRECT)),
        /// `(< x1 x2 ...)`: returns `#t` if the real arguments form a strictly monotonically increasing
        /// sequence. All arguments are type-checked even if an early comparison fails; comparing against
        /// NaN yields `#f`.
        Lt = ("<", any(FOLD | DIRECT)),
        /// `(> x1 x2 ...)`: returns `#t` if the real arguments form a strictly monotonically decreasing
        /// sequence, and `#f` otherwise.
        Gt = (">", any(FOLD | DIRECT)),
        /// `(<= x1 x2 ...)`: returns `#t` if the real arguments form a monotonically non-decreasing
        /// sequence, and `#f` otherwise.
        Le = ("<=", any(FOLD | DIRECT)),
        /// `(>= x1 x2 ...)`: returns `#t` if the real arguments form a monotonically non-increasing
        /// sequence, and `#f` otherwise.
        Ge = (">=", any(FOLD | DIRECT)),
        /// `number?`: returns `#t` if `x` is any number (equivalent to `complex?`), and `#f` otherwise.
        IsNumber = ("number?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `real?`: returns `#t` if `x` is a real number (a number whose imaginary part is zero), and `#f`
        /// otherwise.
        IsReal = ("real?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `rational?`: returns `#t` if `x` is a rational number (an exact rational number or a finite
        /// flonum), and `#f` otherwise.
        IsRational = ("rational?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `integer?`: returns `#t` if `x` is an integer (either an exact integer or an inexact flonum
        /// with no fractional part), and `#f` otherwise.
        IsInteger = ("integer?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `exact-integer?`: returns `#t` if `x` is an exact integer, and `#f` otherwise.
        IsExactInteger = ("exact-integer?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(cons a d)`: allocates and returns a new immutable pair with head `a` (`car`) and tail `d`
        /// (`cdr`).
        Cons = ("cons", takes(2, DISCARD | TRUTHY)),
        /// `(car lst)`: returns the head (first element) of pair `lst`.
        Car = ("car", takes(1, FOLD | REORDER | DIRECT)),
        /// `(cdr lst)`: returns the tail (second element) of pair `lst`.
        Cdr = ("cdr", takes(1, FOLD | REORDER | DIRECT)),
        // The composite accessors `caar` through `cddddr` apply `car` and `cdr` operations in
        // right-to-left order according to the characters in their names.
        /// `(eq? a b)`: returns `#t` if `a` and `b` share identical pointer or immediate value identity,
        /// and `#f` otherwise.
        Eq = ("eq?", takes(2, FOLD | DISCARD | COMMUTE | DIRECT)),
        /// `(eqv? a b)`: returns `#t` if `a` and `b` satisfy `eq?` or are numbers with identical numeric
        /// value and exactness, and `#f` otherwise.
        Eqv = ("eqv?", takes(2, FOLD | DISCARD | COMMUTE | DIRECT)),
        /// `(equal? a b)`: returns `#t` if `a` and `b` satisfy `eqv?` or are recursively structurally
        /// equivalent (comparing strings, pairs, vectors, boxes, or tables by content). Terminates on cyclic
        /// structures and deducts one VM fuel unit per 1,024 comparisons, raising [`Fault::OutOfFuel`](crate::Fault::OutOfFuel)
        /// if fuel is exhausted.
        Equal = ("equal?", takes(2, FOLD | COMMUTE | CHANGES)),
        /// `(null? x)`: returns `#t` if `x` is the empty list `'()`, and `#f` otherwise.
        IsNull = ("null?", takes(1, FOLD | DISCARD | PREDICATE | DIRECT)),
        /// `(pair? x)`: returns `#t` if `x` is a pair, and `#f` otherwise.
        IsPair = ("pair?", takes(1, FOLD | DISCARD | PREDICATE | DIRECT)),
        /// `(list? x)`: returns `#t` if `x` is a proper list (either the empty list `'()` or a chain of
        /// pairs terminating in `'()`), evaluated in $O(1)$ constant time.
        IsList = ("list?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(memq x xs)`: returns the first sublist of `xs` whose `car` is `eq?` to `x`, or `#f` if not
        /// found.
        Memq = ("memq", takes(2, FOLD)),
        /// `(memv x xs)`: returns the first sublist of `xs` whose `car` is `eqv?` to `x`, or `#f` if not
        /// found.
        Memv = ("memv", takes(2, FOLD)),
        /// `(member x xs)`: returns the first sublist of `xs` whose `car` is `equal?` to `x`, or `#f` if
        /// not found.
        Member = ("member", takes(2, FOLD | CHANGES)),
        /// `(box? x)`: returns `#t` if `x` is a box, and `#f` otherwise.
        IsBox = ("box?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(not x)`: boolean negation, returning `#t` if `x` is false (`#f`, `#nil` or `#none`), and `#f`
        /// for any other value.
        Not = ("not", takes(1, FOLD | DISCARD | DIRECT)),
        /// `(nil? x)`: returns `#t` if `x` is `#nil`, and `#f` otherwise.
        IsNil = ("nil?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(none? x)`: returns `#t` if `x` is `#none`, and `#f` otherwise.
        IsNone = ("none?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(void? x)`: returns `#t` if `x` is the void value, and `#f` otherwise.
        IsVoid = ("void?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(type-of x)`: returns the type-kind symbol of `x` (e.g. `pair`, `string`). See [`crate::kind::Kind`].
        TypeOf = ("type-of", takes(1, FOLD | DISCARD | TRUTHY)),
        /// `(kind-index x)`: returns the numeric kind discriminant of `x` for compiler `switch` dispatch. Discriminants are unstable across versions; user code should use `type-of`.
        KindIndex = ("kind-index", takes(1, FOLD | DISCARD | TRUTHY | COMPILER_ONLY)),
        /// `(kind-in? x kinds)`: returns `#t` if `x`'s kind discriminant bit is set in fixnum bitmask `kinds` (compiler-emitted for `type-of` comparisons and type-predicate disjunctions). Non-fixnum `kinds` acts as an empty bitmask and never faults.
        IsKindIn = ("kind-in?", takes(2, FOLD | DISCARD | COMPILER_ONLY)),
        /// `(boolean? x)`: returns `#t` if `x` is a boolean (`#t` or `#f`), and `#f` otherwise.
        IsBoolean = ("boolean?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(keyword? x)`: returns `#t` if `x` is a keyword (e.g. `#:name`), and `#f` otherwise.
        IsKeyword = ("keyword?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(symbol? x)`: returns `#t` if `x` is an interned symbol, and `#f` otherwise.
        IsSymbol = ("symbol?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(string? x)`: returns `#t` if `x` is a string, and `#f` otherwise.
        IsString = ("string?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(string-interpolate printer part ...)`: concatenates `part ...` into a string, passing non-string parts through `printer` (like `display`). If `printer` is `#f`, falls back to the arena's printer (or requires all parts to be strings if none is configured). Emitted by the expander for interpolated strings; see [`crate::printer`].
        StringInterpolate = ("string-interpolate", any(TRUTHY)),
        /// `char?`: returns `#t` if `x` is a character (Unicode scalar value), and `#f` otherwise.
        IsChar = ("char?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(string-cursor? x)`: returns `#t` if `x` is a string cursor (an O(1) position tied to a specific string's text; passing it to a different string raises an error), and `#f` otherwise.
        IsStringCursor = ("string-cursor?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(string-cursor=? a b)`: returns `#t` if cursors `a` and `b` denote the same position in the same text (equivalent to `eqv?`).
        StringCursorEq = ("string-cursor=?", takes(2, DIRECT)),
        /// `(string-cursor-after cursor c)`: returns the cursor immediately following character `c` (which must be the character at `cursor`), avoiding a string read.
        StringCursorAfter = ("string-cursor-after", takes(2, FOLD | TRUTHY | DIRECT)),
        /// `(char=? c1 c2 ...)`: returns `#t` if all character arguments have identical Unicode code
        /// points; validates character types across all arguments even if an inequality is found.
        CharEq = ("char=?", any(FOLD | DIRECT)),
        /// `(char<? c1 c2 ...)`: returns `#t` if the characters form a strictly increasing sequence
        /// by Unicode code point value.
        CharLt = ("char<?", any(FOLD | DIRECT)),
        /// `(char>? c1 c2 ...)`: returns `#t` if the characters form a strictly decreasing sequence
        /// by Unicode code point value.
        CharGt = ("char>?", any(FOLD | DIRECT)),
        /// `(char<=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-decreasing
        /// sequence by Unicode code point value.
        CharLe = ("char<=?", any(FOLD | DIRECT)),
        /// `(char>=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-increasing
        /// sequence by Unicode code point value.
        CharGe = ("char>=?", any(FOLD | DIRECT)),
        /// `(keyword-procedure plain core keywords required)`: constructs a keyword-accepting procedure
        /// wrapper from a plain procedure, core implementation, list of accepted keywords, and list of
        /// required keywords; see `ragwort_vm::keyword`. Flagged as [compiler-only](CoreIntrinsic::is_compiler_only):
        /// the core takes the internal "unsupplied" value for an omitted keyword, which code must not see.
        MakeKeywordProcedure = ("keyword-procedure", takes(4, COMPILER_ONLY)),
        /// `(make-struct-type name parent fields field-flags flags)`: internal compiler intrinsic
        /// constructing a new struct type descriptor; see [`crate::structs::make_type`]. Flagged as
        /// [compiler-only](CoreIntrinsic::is_compiler_only).
        MakeStructType = ("make-struct-type", takes(5, TRUTHY | COMPILER_ONLY)),
        /// `(make-struct type v ...)`: internal compiler intrinsic allocating an instance of struct
        /// `type`, supplying field values corresponding to all declared fields. Flagged as
        /// [compiler-only](CoreIntrinsic::is_compiler_only).
        MakeStruct = ("make-struct", any(TRUTHY | COMPILER_ONLY)),
        /// `(struct? v)`: returns `#t` if `v` is an instance of any struct type, and `#f` otherwise.
        IsStruct = ("struct?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(struct-type? v)`: returns `#t` if `v` is a struct type descriptor (e.g. `struct:name`),
        /// and `#f` otherwise.
        IsStructType = ("struct-type?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(struct-derived-from? v type)`: returns `#t` if `v` is an instance of `type` or any
        /// descendant subtype in its inheritance hierarchy, and `#f` otherwise.
        IsStructDerivedFrom = ("struct-derived-from?", takes(2, FOLD | REORDER)),
        /// `(variant-index v type)`: returns `v`'s 0-based variant index within enum `type`, or `#f` if `v` is not an instance of `type`. See [`crate::structs::variant_index`].
        VariantIndex = ("variant-index", takes(2, FOLD | REORDER)),
        /// `(struct-ref s type k)`: internal compiler intrinsic reading field index `k` of struct
        /// instance `s`, validating that `s` instantiates `type`. Flagged as
        /// [compiler-only](CoreIntrinsic::is_compiler_only).
        StructRef = ("struct-ref", takes(3, REORDER | COMPILER_ONLY)),
        /// `(struct-field s k)`: unchecked field accessor emitted by the compiler when the instance
        /// type and field offset `k` have been statically verified. Flagged as
        /// [compiler-only](CoreIntrinsic::is_compiler_only).
        StructField = ("struct-field", takes(2, DISCARD | COMPILER_ONLY)),
        /// `(struct-fixed-field s k)`: unchecked immutable field accessor emitted by the compiler
        /// for statically verified struct types and immutable fields, enabling common subexpression
        /// elimination. Flagged as [compiler-only](CoreIntrinsic::is_compiler_only).
        StructFixedField = ("struct-fixed-field", takes(2, DISCARD | COMPILER_ONLY)),
        /// `(struct-set! s type k v)`: internal compiler intrinsic mutating field index `k` of struct
        /// instance `s` to `v`, validating `type` conformance and raising [`Fault::Immutable`](crate::Fault::Immutable) if the
        /// field is not mutable. Flagged as [compiler-only](CoreIntrinsic::is_compiler_only).
        StructSet = ("struct-set!", takes(4, COMPILER_ONLY)),
        /// `(set-struct-field-check! type k predicate)`: sets the predicate of field `k`, which `type` declares with one. The code
        /// of a `struct` form calls it once for each such field.
        SetStructFieldCheck = ("set-struct-field-check!", takes(3, COMPILER_ONLY)),
        /// `(set-struct-meta! type meta)`: sets the meta table of `type` to the table `meta`, and freezes `meta`. With `#f`, `type`
        /// has none. The code of a `struct` or `enum` form with `#:meta` calls it once.
        SetStructMeta = ("set-struct-meta!", takes(2, COMPILER_ONLY)),
        /// `(struct-meta v)`: returns the meta table of `v`, a struct type or an instance of one, or `#f` if it has none. A type
        /// without `#:meta` has the meta table of its nearest supertype with `#:meta`. The compiler folds it on a value of known type.
        StructMeta = ("struct-meta", takes(1, 0)),
        /// `(struct-meta-ref v key)`: returns the entry for `key` in the meta table of `v`, a struct type or an instance of one, or `#f`
        /// if it has no meta table or the table has no such key. With a constant key it is emitted as `Op::StructMetaRefHinted`.
        StructMetaRef = ("struct-meta-ref", takes(2, 0)),
        /// `(struct-field-check type k)`: returns the predicate of field `k` of `type`, or `#f`. A constructor of a subtype gets the
        /// predicates of the fields that it inherits this way.
        StructFieldCheck = ("struct-field-check", takes(2, REORDER | COMPILER_ONLY)),
        /// `(dot-ref v name owner)`: evaluates `v.name`. For tables, returns the entry for `name` or `#nil` if absent. For structs, returns field `name` (using module token `owner` to permit private field access; see [`crate::structs::field_named`]), failing with [`Fault::NoField`](crate::Fault::NoField) if absent. Flagged as [compiler-only](CoreIntrinsic::is_compiler_only).
        DotRef = ("dot-ref", takes(3, REORDER | COMPILER_ONLY)),
        /// `(dot-set! v name owner value)`: sets `v.name` to `value` using the same lookup rules as `dot-ref`, inserting missing keys into tables and requiring mutable fields on structs. Flagged as [compiler-only](CoreIntrinsic::is_compiler_only).
        DotSet = ("dot-set!", takes(4, TRUTHY | COMPILER_ONLY)),
        /// `(external? x)`: returns `#t` if `x` is an external reference, a value of a host type, and `#f` otherwise.
        IsExternal = ("external?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(void x ...)`: ignores all arguments and returns the Scheme void value `#<void>`.
        Void = ("void", any(FOLD | DISCARD | TRUTHY)),
        /// `(bytevector? x)`: returns `#t` if `x` is a bytevector, and `#f` otherwise.
        IsBytevector = ("bytevector?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(vector? x)`: returns `#t` if `x` is a vector, and `#f` otherwise.
        IsVector = ("vector?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(vector-ref v k)`: returns the element at zero-based index `k` in vector `v`.
        VectorRef = ("vector-ref", takes(2, FOLD | CHANGES)),
        /// `(table? x)`: returns `#t` if `x` is a table, and `#f` otherwise.
        IsTable = ("table?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(table key value ...)`: allocates a table with an entry for each `key` and `value`, in that
        /// order. A key given twice keeps its first position and takes its last value.
        MakeTableOf = ("table", any(TRUTHY)),
        /// `(make-shaped-table shape value ...)`: allocates a table with the keys of `shape` and corresponding `value ...` in key order. Compiler-emitted for `table` calls with constant keys; see `ragwort_types::table::Shape`.
        MakeShapedTable = ("make-shaped-table", any(TRUTHY | COMPILER_ONLY)),
        /// `(table-ref t key default)`: returns the value of `key` in table `t`, or `default` if `t` has
        /// no such key.
        TableRef = ("table-ref", takes(3, REORDER)),
        /// `(table-set! t key value)`: sets `key` to `value` in table `t` (appending new keys at the end), returning `#<void>`.
        TableSet = ("table-set!", takes(3, TRUTHY)),
        /// `(table-has? t key)`: returns `#t` if table `t` has an entry for `key`, and `#f` otherwise.
        TableHas = ("table-has?", takes(2, REORDER)),
        /// `(table-length t)`: returns the number of entries in table `t`.
        TableLength = ("table-length", takes(1, REORDER | TRUTHY)),
        /// `(table-freeze! t)`: permanently freezes table `t` against further mutation and returns it.
        TableFreeze = ("table-freeze!", takes(1, TRUTHY)),
        /// `(table-frozen? t)`: returns `#t` if table `t` is frozen, and `#f` otherwise.
        IsTableFrozen = ("table-frozen?", takes(1, REORDER)),
        /// `(box x)`: allocates and returns a newly created mutable box initialized with value `x`.
        MakeBox = ("box", takes(1, DISCARD | TRUTHY)),
        /// `(unbox b)`: dereferences box `b`, returning its current stored value.
        Unbox = ("unbox", takes(1, REORDER)),
        /// `(set-box! b x)`: mutates box `b` to store value `x`, returning `#<void>`.
        SetBox = ("set-box!", takes(2, TRUTHY)),
        /// `(values x)`: returns `x`; fails with [`Fault::ValueCount`](crate::Fault::ValueCount) for any other argument count because intrinsics return a single value. Tail-position `values` compiles to [`Op::ReturnValues`](crate::Op::ReturnValues) instead.
        Values = ("values", any(DISCARD)),
        /// `(taken take index)`: the value at `index` of the values that the request `take` took. See `Request::Take`. It is
        /// [compiler-only](CoreIntrinsic::is_compiler_only), and it never runs: the compiler reads the value from where the
        /// call left it.
        Taken = ("taken", takes(2, DISCARD | COMPILER_ONLY)),
        /// `(module-ref m k)`: retrieves exported variable `k` from [`objects::Module`](crate::objects::Module) `m`, or raises
        /// [`Fault::Unbound`](crate::Fault::Unbound) if undefined (used when referencing exported mutable bindings across module
        /// boundaries).
        ModuleRef = ("module-ref", takes(2, 0)),
        /// `(make-syntax-error message form subform ...)`: constructs a macro syntax error condition
        /// with explanatory `message`, identifying malformed `form` and relevant `subform` context.
        MakeSyntaxError = ("make-syntax-error", any(TRUTHY)),
        /// `(make-string-builder bytes)`: allocates a string builder with initial capacity `bytes` and committed length 0.
        MakeStringBuilder = ("make-string-builder", takes(1, TRUTHY)),
        /// `(string-builder? x)`: returns `#t` if `x` is a string builder, and `#f` otherwise.
        IsStringBuilder = ("string-builder?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(string-builder-length-after length x)`: returns `length` plus the UTF-8 byte length of character or string `x`.
        StringBuilderLengthAfter = ("string-builder-length-after", takes(2, FOLD | TRUTHY | DIRECT)),
        /// `(make-string-buffer bytes)`: allocates an empty mutable string buffer with initial capacity `bytes`.
        MakeStringBuffer = ("make-string-buffer", takes(1, TRUTHY)),
        /// `(string-buffer? x)`: returns `#t` if `x` is a string buffer, and `#f` otherwise.
        IsStringBuffer = ("string-buffer?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(procedure? x)`: returns `#t` if `x` is callable (a closure, continuation, or keyword
        /// procedure), and `#f` otherwise.
        IsProcedure = ("procedure?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(continuation? x)`: returns `#t` if `x` is a continuation object ([`objects::Continuation`](crate::objects::Continuation)),
        /// whether delimited/composable or undelimited, and `#f` otherwise.
        IsContinuation = ("continuation?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(coroutine? x)`: returns `#t` if `x` is a coroutine object, and `#f` otherwise.
        IsCoroutine = ("coroutine?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(error-object? x)`: returns `#t` if `x` is an error condition object ([`Condition`](crate::objects::Condition)),
        /// whether created by `make-error` or VM faults, and `#f` otherwise.
        IsErrorObject = ("error-object?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(syntax? x)`: returns `#t` if `x` is a syntax object, and `#f` otherwise.
        IsSyntax = ("syntax?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(identifier? x)`: returns `#t` if syntax object `x` wraps a symbol, and `#f` otherwise.
        IsIdentifier = ("identifier?", takes(1, FOLD | DISCARD | PREDICATE)),
        /// `(syntax-match pattern input)`: matches syntax `input` against compiled
        /// [`SyntaxPattern`](crate::objects::SyntaxPattern), returning a vector of matched pattern
        /// variable bindings on success, or `#f` if the pattern does not match.
        SyntaxMatch = ("syntax-match", takes(2, 0)),
        /// `(syntax-build template value ...)`: instantiates
        /// [`SyntaxTemplate`](crate::objects::SyntaxTemplate) using the vector/list of pattern variable
        /// bindings `value ...` to construct a new syntax object.
        SyntaxBuild = ("syntax-build", any(0)),
        /// `(winders)`: returns the list of active dynamic winders for the current task delimited by
        /// the nearest continuation prompt, ordered innermost first.
        Winders = ("winders", takes(0, DISCARD | DYNAMIC)),
        /// `(fixnum? x)`: returns `#t` if `x` is a fixnum. The `fx` intrinsics take only fixnums.
        IsFixnum = ("fixnum?", takes(1, FOLD | DISCARD | PREDICATE | DIRECT)),
        /// `(fx+ a b)`: adds two fixnums. The sum must be a fixnum.
        FxAdd = ("fx+", takes(2, FOLD | REORDER | TRUTHY | COMMUTE | DIRECT)),
        /// `(fx- a b)`: subtracts fixnum `b` from fixnum `a`. The difference must be a fixnum.
        FxSub = ("fx-", takes(2, FOLD | REORDER | TRUTHY | DIRECT)),
        /// `(fx* a b)`: multiplies two fixnums. The product must be a fixnum.
        FxMul = ("fx*", takes(2, FOLD | REORDER | TRUTHY | COMMUTE | DIRECT)),
        /// `(fx= a b)`: returns `#t` if two fixnums are equal.
        FxEq = ("fx=", takes(2, FOLD | COMMUTE | DIRECT)),
        /// `(fx< a b)`: returns `#t` if fixnum `a` is less than fixnum `b`.
        FxLt = ("fx<", takes(2, FOLD | DIRECT)),
        /// `(fx> a b)`: returns `#t` if fixnum `a` is greater than fixnum `b`.
        FxGt = ("fx>", takes(2, FOLD | DIRECT)),
        /// `(fx<= a b)`: returns `#t` if fixnum `a` is at most fixnum `b`.
        FxLe = ("fx<=", takes(2, FOLD | DIRECT)),
        /// `(fx>= a b)`: returns `#t` if fixnum `a` is at least fixnum `b`.
        FxGe = ("fx>=", takes(2, FOLD | DIRECT)),
        /// `(fxand a b)`: the bitwise and of two fixnums.
        FxAnd = ("fxand", takes(2, FOLD | TRUTHY | COMMUTE | DIRECT)),
        /// `(fxior a b)`: the bitwise inclusive or of two fixnums.
        FxIor = ("fxior", takes(2, FOLD | TRUTHY | COMMUTE | DIRECT)),
        /// `(fxxor a b)`: the bitwise exclusive or of two fixnums.
        FxXor = ("fxxor", takes(2, FOLD | TRUTHY | COMMUTE | DIRECT)),
    }
}

/// Static metadata and behavioral properties declared for an intrinsic.
#[derive(Clone, Copy)]
struct Traits {
    /// The required argument count for the intrinsic, or `None` if it accepts a variable number
    /// of arguments.
    arity: Option<u8>,
    /// Bitflags defining intrinsic attributes, such as [`FOLD`], [`DISCARD`], and [`PREDICATE`].
    is: u16,
}

/// Constructs a [`Traits`] descriptor for an intrinsic requiring a fixed `arity` and the specified
/// attribute `is` bitflags (e.g. `FOLD | TRUTHY`, or `0` for no flags).
const fn takes(arity: u8, is: u16) -> Traits {
    Traits { arity: Some(arity), is }
}

/// Constructs a [`Traits`] descriptor for a variadic intrinsic accepting any number of arguments
/// with the given attribute `is` bitflags.
const fn any(is: u16) -> Traits {
    Traits { arity: None, is }
}

/// Flag indicating that invocations with constant arguments can be evaluated at compile time;
/// see [`CoreIntrinsic::is_pure_foldable`].
const FOLD: u16 = 1 << 0;
/// Flag indicating that an unused call can be eliminated as dead code; see
/// [`CoreIntrinsic::is_discardable`]. Unless flagged as [`DYNAMIC`], calls can also be safely
/// reordered.
const DISCARD: u16 = 1 << 1;
/// Flag indicating that calls have no observable side effects and can be evaluated in any
/// order, even if a call may fault on invalid operands; see [`CoreIntrinsic::is_reorderable`].
///
/// Includes reads of mutable state (e.g. table lookups): two reads can swap safely because neither modifies what the other reads, and the compiler only reorders within runs of `REORDER` ops (writes never carry this flag).
const REORDER: u16 = 1 << 2;
/// Flag indicating that the intrinsic is a unary type predicate that inspects a value's type and
/// never faults; see [`CoreIntrinsic::is_type_predicate`].
const PREDICATE: u16 = 1 << 3;
/// Flag indicating that normal execution of the intrinsic never returns a false value (`#f`,
/// `#nil` or `#none`); see [`CoreIntrinsic::is_always_truthy`].
const TRUTHY: u16 = 1 << 4;
/// Flag marking an intrinsic emitted only by the compiler or expander and inaccessible from user source; see [`CoreIntrinsic::is_compiler_only`].
const COMPILER_ONLY: u16 = 1 << 5;
/// Flag indicating that the intrinsic inspects or mutates dynamic execution state of the
/// current task (such as continuation marks or winders); see [`CoreIntrinsic::is_dynamic`].
const DYNAMIC: u16 = 1 << 6;
/// Flag indicating that binary applications of the intrinsic are commutative
/// (`f(a, b) == f(b, a)`); see [`CoreIntrinsic::is_commutative_binary`].
const COMMUTE: u16 = 1 << 7;
/// Flag indicating that 1- or 2-operand instructions execute the intrinsic on a fast path for simple operands; see `Apply::small1` and `Apply::small` in `ragwort-intrinsics`.
const DIRECT: u16 = 1 << 8;
/// Flag indicating that a [`FOLD`] intrinsic reads mutable state (e.g. vector elements) and is only foldable on immutable constant arguments; see [`CoreIntrinsic::is_stable`].
const CHANGES: u16 = 1 << 9;

/// Lookup table mapping each intrinsic to its [`Traits`] descriptor indexed by its discriminant
/// in [`CoreIntrinsic::ALL`], allowing $O(1)$ property queries via a simple memory load.
const TRAITS: [Traits; CoreIntrinsic::ALL.len()] = {
    let mut traits = [any(0); CoreIntrinsic::ALL.len()];
    let mut i = 0;
    while i < traits.len() {
        traits[i] = CoreIntrinsic::ALL[i].data();
        i += 1;
    }
    traits
};

impl CoreIntrinsic {
    /// Returns the required parameter count for the intrinsic, or `None` if it accepts variable
    /// arguments.
    #[inline]
    pub fn arity(self) -> Option<u8> {
        TRAITS[self as usize].arity
    }

    /// Returns the expected argument arity for this intrinsic, including range and minimum bounds
    /// for variadic intrinsics.
    pub fn expected_arity(self) -> Option<crate::ExpectedArity> {
        use crate::ExpectedArity::*;
        if let Some(arity) = self.arity() {
            return Some(Exactly(u32::from(arity)));
        }
        match self {
            CoreIntrinsic::Sub
            | CoreIntrinsic::NumEq
            | CoreIntrinsic::Lt
            | CoreIntrinsic::Gt
            | CoreIntrinsic::Le
            | CoreIntrinsic::Ge
            | CoreIntrinsic::CharEq
            | CoreIntrinsic::CharLt
            | CoreIntrinsic::CharGt
            | CoreIntrinsic::CharLe
            | CoreIntrinsic::CharGe
            | CoreIntrinsic::MakeStruct
            | CoreIntrinsic::MakeShapedTable
            | CoreIntrinsic::SyntaxBuild => Some(AtLeast(1)),
            CoreIntrinsic::MakeSyntaxError => Some(AtLeast(2)),
            CoreIntrinsic::MakeTableOf => Some(Even),
            _ => None,
        }
    }

    /// Returns whether the intrinsic's trait mask includes all bits specified in `flags`.
    const fn has(self, flags: u16) -> bool {
        TRAITS[self as usize].is & flags == flags
    }

    /// Returns whether invoking this intrinsic on constant arguments is referentially
    /// transparent (causing no side effects, reading no mutable state, and allocating no
    /// identity-bearing mutable objects), permitting compile-time constant folding via
    /// `ragwort_vm::Run::run`.
    pub const fn is_pure_foldable(self) -> bool {
        self.has(FOLD)
    }

    /// Returns whether a direct call with correct arity is guaranteed not to fault and
    /// produces no side effects, enabling dead-code elimination in effect contexts after
    /// evaluating argument expressions.
    pub const fn is_discardable(self) -> bool {
        self.has(DISCARD)
    }

    /// Returns whether a direct call with correct arity has no side effects and depends on no
    /// mutable state, allowing calls to be safely reordered; if an operand is invalid (such as
    /// taking `car` of a non-pair), reordering only affects which fault is triggered first.
    /// Intrinsics that access task state ([`CoreIntrinsic::is_dynamic`]) are not reorderable.
    pub const fn is_reorderable(self) -> bool {
        (self.has(DISCARD) && !self.has(DYNAMIC)) || self.has(REORDER)
    }

    /// Returns whether `self` is a unary type predicate that tests any input value for a
    /// specific type and never faults. If this predicate holds for a value, any disjoint
    /// predicate that it does not [imply](CoreIntrinsic::implies) is guaranteed to evaluate to false.
    pub const fn is_type_predicate(self) -> bool {
        self.has(PREDICATE)
    }

    /// The type predicates that hold for exactly one value, each paired with that value.
    const fn singletons<'gc>() -> [(Self, Value<'gc>); 4] {
        [(CoreIntrinsic::IsNull, Value::NULL), (CoreIntrinsic::IsNil, Value::NIL), (CoreIntrinsic::IsNone, Value::NONE), (CoreIntrinsic::IsVoid, Value::VOID)]
    }

    /// Returns the unique value satisfying type predicate `self` (e.g. `'()` for `null?`), or `None` if `self` matches multiple values or is not a predicate.
    pub fn sole_value<'gc>(self) -> Option<Value<'gc>> {
        Self::singletons().into_iter().find(|&(predicate, _)| predicate == self).map(|(_, value)| value)
    }

    /// Inverse of [`CoreIntrinsic::sole_value`]: returns the singleton type predicate for `value`, or `None` if none exists (`#f` has none because `not` also matches `#nil` and `#none`).
    pub fn predicate_of(value: Value<'_>) -> Option<Self> {
        Self::singletons().into_iter().find(|&(_, sole)| sole == value).map(|(predicate, _)| predicate)
    }

    /// Returns whether the type predicate `self` subsumes `other`, meaning that any value
    /// satisfying `self` necessarily satisfies `other` (for example, `null?` implies `list?`, and
    /// `integer?` implies `number?`).
    pub const fn implies(self, other: Self) -> bool {
        use CoreIntrinsic::*;
        matches!(
            (self, other),
            (IsNull, IsList)
                | (IsFixnum, IsNumber | IsReal | IsRational | IsInteger | IsExactInteger)
                | (IsContinuation, IsProcedure)
                | (IsIdentifier, IsSyntax)
                | (IsReal | IsRational | IsInteger | IsExactInteger, IsNumber)
                | (IsRational | IsInteger | IsExactInteger, IsReal)
                | (IsInteger | IsExactInteger, IsRational)
                | (IsExactInteger, IsInteger)
        )
    }

    /// Returns whether the type predicates `self` and `other` are mutually exclusive, such that
    /// no value can satisfy both, unless one implies the other or they represent overlapping types
    /// like `list?` and `pair?` (where a proper non-empty list is also a pair).
    pub fn is_disjoint_predicate(self, other: Self) -> bool {
        use CoreIntrinsic::*;
        self != other && !self.implies(other) && !other.implies(self) && !matches!((self, other), (IsList, IsPair) | (IsPair, IsList))
    }

    /// Returns whether successful (non-faulting) execution of this intrinsic is guaranteed to
    /// return a truthy value (any value that is not false: see `Value::is_false`).
    pub const fn is_always_truthy(self) -> bool {
        self.has(TRUTHY)
    }

    /// Returns whether `self` is an internal compiler-only intrinsic that user-level source
    /// code cannot directly invoke unless explicitly permitted by embedding configuration.
    ///
    /// Internal intrinsics provide primitive building blocks for struct definitions:
    ///
    /// - `make-struct-type`: creates a struct type descriptor.
    /// - `make-struct`, `struct-ref`, and `struct-set!`: provide constructor, accessor, and
    ///   mutator implementations.
    /// - `struct-field` and `struct-fixed-field`: allow optimized unchecked field reads emitted
    ///   when the compiler verifies struct types statically.
    ///
    /// Direct access to these intrinsics is restricted to ensure struct abstraction boundaries
    /// and field safety are preserved.
    pub const fn is_compiler_only(self) -> bool {
        self.has(COMPILER_ONLY)
    }

    /// Returns whether the intrinsic inspects or mutates dynamic task execution state (such
    /// as continuation marks, prompt tags, dynamic winders, or task identity). For example,
    /// `(mark-value key default)` retrieves dynamic parameter values.
    ///
    /// - All dynamic intrinsics except `set-winders!` are read-only.
    /// - Within a single execution frame, continuation marks and prompts change only across
    ///   requests, while winders are updated when `dynamic-wind` calls `set-winders!`.
    /// - The compiler will never reorder or constant-fold dynamic intrinsics; only unused
    ///   read-only dynamic calls may be eliminated, never `set-winders!`.
    /// - Invocations via `ragwort_vm::Run::run` fault with [`Fault::Malformed`](crate::Fault::Malformed) because no task
    ///   context is available.
    pub const fn is_dynamic(self) -> bool {
        self.has(DYNAMIC)
    }

    /// Returns whether the result depends solely on arguments (i.e. [foldable](CoreIntrinsic::is_pure_foldable) and reading no mutable state), so repeated calls with identical arguments either return the same value or fault identically.
    pub const fn is_stable(self) -> bool {
        self.has(FOLD) && !self.has(CHANGES)
    }

    /// Returns whether binary invocations of `self` satisfy commutativity
    /// (`f(a, b) == f(b, a)`).
    pub const fn is_commutative_binary(self) -> bool {
        self.has(COMMUTE)
    }

    /// Returns `(true, None)` for `car` and `(false, None)` for `cdr`. Composite accessors (e.g. `cadr`) live in the `lists` group and rewrite into these.
    pub const fn cxr_step(self) -> Option<(bool, Option<CoreIntrinsic>)> {
        use CoreIntrinsic::*;
        Some(match self {
            Car => (true, None),
            Cdr => (false, None),
            _ => return None,
        })
    }

    /// Returns whether 1- or 2-operand instructions dispatch this intrinsic via the fast path.
    #[inline(always)]
    pub const fn is_direct(self) -> bool {
        self.has(DIRECT)
    }
}
