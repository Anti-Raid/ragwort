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

mod rules;

use ragwort_types::Wire;
use ragwort_types::gc::Value;
use ragwort_types::named;

use crate::frame::ExpectedArity;
use crate::kind::{Kind, Kinds};
use crate::simplify::Rule;
use crate::Traits;

named! {
    #[repr(u16)]
    #[data(Declared)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Wire)]
    pub enum CoreIntrinsic {
        /// `+`: adds numbers, computing fixnum addition in place and delegating other numeric
        /// representations to generic addition.
        Add = ("+", any(FOLD | REORDER | TRUTHY | COMMUTE | DIRECT).returns(Kinds::of(Kind::Number)).needs_all(Kinds::of(Kind::Number))),
        /// `-`: unary `(- z)` computes arithmetic negation; variadic `(- z1 z2 ...)` subtracts each
        /// subsequent number from the first.
        Sub = ("-", at_least(1, FOLD | REORDER | TRUTHY | DIRECT).returns(Kinds::of(Kind::Number)).needs_all(Kinds::of(Kind::Number))),
        /// `*`: multiplies numbers, computing fixnum multiplication in place and delegating other
        /// numeric representations to generic multiplication.
        Mul = ("*", any(FOLD | REORDER | TRUTHY | COMMUTE | DIRECT).returns(Kinds::of(Kind::Number)).needs_all(Kinds::of(Kind::Number))),
        /// `(= z1 z2 ...)`: returns `#t` if all numeric arguments are numerically equal, regardless of
        /// exactness, and `#f` otherwise. Any comparison involving NaN evaluates to `#f`.
        NumEq = ("=", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `(< x1 x2 ...)`: returns `#t` if the real arguments form a strictly monotonically increasing
        /// sequence. All arguments are type-checked even if an early comparison fails; comparing against
        /// NaN yields `#f`.
        Lt = ("<", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `(> x1 x2 ...)`: returns `#t` if the real arguments form a strictly monotonically decreasing
        /// sequence, and `#f` otherwise.
        Gt = (">", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `(<= x1 x2 ...)`: returns `#t` if the real arguments form a monotonically non-decreasing
        /// sequence, and `#f` otherwise.
        Le = ("<=", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `(>= x1 x2 ...)`: returns `#t` if the real arguments form a monotonically non-increasing
        /// sequence, and `#f` otherwise.
        Ge = (">=", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `number?`: returns `#t` if `x` is any number (equivalent to `complex?`), and `#f` otherwise.
        IsNumber = ("number?", kind(Kind::Number, 0)),
        /// `real?`: returns `#t` if `x` is a real number (a number whose imaginary part is zero), and `#f`
        /// otherwise.
        IsReal = ("real?", inside(Kind::Number, CoreIntrinsic::IsNumber, 0)),
        /// `rational?`: returns `#t` if `x` is a rational number (an exact rational number or a finite
        /// flonum), and `#f` otherwise.
        IsRational = ("rational?", inside(Kind::Number, CoreIntrinsic::IsReal, 0)),
        /// `integer?`: returns `#t` if `x` is an integer (either an exact integer or an inexact flonum
        /// with no fractional part), and `#f` otherwise.
        IsInteger = ("integer?", inside(Kind::Number, CoreIntrinsic::IsRational, 0)),
        /// `exact-integer?`: returns `#t` if `x` is an exact integer, and `#f` otherwise.
        IsExactInteger = ("exact-integer?", inside(Kind::Number, CoreIntrinsic::IsInteger, 0)),
        /// `(cons a d)`: allocates and returns a new immutable pair with head `a` (`car`) and tail `d`
        /// (`cdr`).
        Cons = ("cons", takes(2, DISCARD | TRUTHY).makes(Kind::Pair)),
        /// `(car lst)`: returns the head (first element) of pair `lst`.
        Car = ("car", takes(1, FOLD | REORDER | DIRECT).rule(CoreIntrinsic::car).needs_first(Kinds::of(Kind::Pair))),
        /// `(cdr lst)`: returns the tail (second element) of pair `lst`.
        Cdr = ("cdr", takes(1, FOLD | REORDER | DIRECT).rule(CoreIntrinsic::cdr).needs_first(Kinds::of(Kind::Pair))),
        // The composite accessors `caar` through `cddddr` apply `car` and `cdr` operations in
        // right-to-left order according to the characters in their names.
        /// `(eq? a b)`: returns `#t` if `a` and `b` share identical pointer or immediate value identity,
        /// and `#f` otherwise.
        Eq = ("eq?", takes(2, FOLD | DISCARD | COMMUTE | DIRECT).rule(CoreIntrinsic::same).returns(BOOLEAN)),
        /// `(eqv? a b)`: returns `#t` if `a` and `b` satisfy `eq?` or are numbers with identical numeric
        /// value and exactness, and `#f` otherwise.
        Eqv = ("eqv?", takes(2, FOLD | DISCARD | COMMUTE | DIRECT).rule(CoreIntrinsic::same).returns(BOOLEAN)),
        /// `(equal? a b)`: returns `#t` if `a` and `b` satisfy `eqv?` or are recursively structurally
        /// equivalent (comparing strings, pairs, vectors, boxes, or tables by content). Terminates on cyclic
        /// structures and deducts one VM fuel unit per 1,024 comparisons, raising [`Fault::OutOfFuel`](crate::Fault::OutOfFuel)
        /// if fuel is exhausted.
        Equal = ("equal?", takes(2, FOLD | COMMUTE | CHANGES).rule(CoreIntrinsic::same).returns(BOOLEAN)),
        /// `(null? x)`: returns `#t` if `x` is the empty list `'()`, and `#f` otherwise.
        IsNull = ("null?", kind(Kind::Null, DIRECT)),
        /// `(pair? x)`: returns `#t` if `x` is a pair, and `#f` otherwise.
        IsPair = ("pair?", kind(Kind::Pair, DIRECT)),
        /// `(list? x)`: returns `#t` if `x` is a proper list (either the empty list `'()` or a chain of
        /// pairs terminating in `'()`), evaluated in $O(1)$ constant time.
        IsList = ("list?", list(0)),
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
        IsBox = ("box?", kind(Kind::Box, 0)),
        /// `(not x)`: boolean negation, returning `#t` if `x` is false (`#f`, `#nil` or `#none`), and `#f`
        /// for any other value.
        Not = ("not", takes(1, FOLD | DISCARD | DIRECT).returns(BOOLEAN)),
        /// `(nil? x)`: returns `#t` if `x` is `#nil`, and `#f` otherwise.
        IsNil = ("nil?", kind(Kind::Nil, 0)),
        /// `(none? x)`: returns `#t` if `x` is `#none`, and `#f` otherwise.
        IsNone = ("none?", kind(Kind::None, 0)),
        /// `(void? x)`: returns `#t` if `x` is the void value, and `#f` otherwise.
        IsVoid = ("void?", kind(Kind::Void, 0)),
        /// `(type-of x)`: returns the type-kind symbol of `x` (e.g. `pair`, `string`). See [`crate::kind::Kind`].
        TypeOf = ("type-of", takes(1, FOLD | DISCARD | TRUTHY).returns(Kinds::of(Kind::Symbol))),
        /// `(kind-index x)`: returns the numeric kind discriminant of `x` for compiler `switch` dispatch. Discriminants are unstable across versions; user code should use `type-of`.
        KindIndex = ("kind-index", takes(1, FOLD | DISCARD | TRUTHY | COMPILER_ONLY).returns(Kinds::of(Kind::Number))),
        /// `(kind-in? x kinds)`: returns `#t` if `x`'s kind discriminant bit is set in fixnum bitmask `kinds` (compiler-emitted for `type-of` comparisons and type-predicate disjunctions). Non-fixnum `kinds` acts as an empty bitmask and never faults.
        IsKindIn = ("kind-in?", takes(2, FOLD | DISCARD | COMPILER_ONLY).returns(BOOLEAN)),
        /// `(boolean? x)`: returns `#t` if `x` is a boolean (`#t` or `#f`), and `#f` otherwise.
        IsBoolean = ("boolean?", kind(Kind::Boolean, 0)),
        /// `(keyword? x)`: returns `#t` if `x` is a keyword (e.g. `#:name`), and `#f` otherwise.
        IsKeyword = ("keyword?", kind(Kind::Keyword, 0)),
        /// `(symbol? x)`: returns `#t` if `x` is an interned symbol, and `#f` otherwise.
        IsSymbol = ("symbol?", kind(Kind::Symbol, 0)),
        /// `(string? x)`: returns `#t` if `x` is a string, and `#f` otherwise.
        IsString = ("string?", kind(Kind::String, 0)),
        /// `(string-interpolate printer part ...)`: concatenates `part ...` into a string, passing non-string parts through `printer` (like `display`). If `printer` is `#f`, falls back to the arena's printer (or requires all parts to be strings if none is configured). Emitted by the expander for interpolated strings; see [`crate::printer`].
        StringInterpolate = ("string-interpolate", any(TRUTHY).returns(Kinds::of(Kind::String))),
        /// `char?`: returns `#t` if `x` is a character (Unicode scalar value), and `#f` otherwise.
        IsChar = ("char?", kind(Kind::Char, 0)),
        /// `(string-cursor? x)`: returns `#t` if `x` is a string cursor (an O(1) position tied to a specific string's text; passing it to a different string raises an error), and `#f` otherwise.
        IsStringCursor = ("string-cursor?", kind(Kind::StringCursor, 0)),
        /// `(string-cursor=? a b)`: returns `#t` if cursors `a` and `b` denote the same position in the same text (equivalent to `eqv?`).
        StringCursorEq = ("string-cursor=?", takes(2, DIRECT)),
        /// `(string-cursor-after cursor c)`: returns the cursor immediately following character `c` (which must be the character at `cursor`), avoiding a string read.
        StringCursorAfter = ("string-cursor-after", takes(2, FOLD | TRUTHY | DIRECT)),
        /// `(char=? c1 c2 ...)`: returns `#t` if all character arguments have identical Unicode code
        /// points; validates character types across all arguments even if an inequality is found.
        CharEq = ("char=?", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `(char<? c1 c2 ...)`: returns `#t` if the characters form a strictly increasing sequence
        /// by Unicode code point value.
        CharLt = ("char<?", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `(char>? c1 c2 ...)`: returns `#t` if the characters form a strictly decreasing sequence
        /// by Unicode code point value.
        CharGt = ("char>?", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `(char<=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-decreasing
        /// sequence by Unicode code point value.
        CharLe = ("char<=?", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `(char>=? c1 c2 ...)`: returns `#t` if the characters form a monotonically non-increasing
        /// sequence by Unicode code point value.
        CharGe = ("char>=?", at_least(1, FOLD | DIRECT).returns(BOOLEAN)),
        /// `(keyword-procedure plain core keywords required)`: constructs a keyword-accepting procedure
        /// wrapper from a plain procedure, core implementation, list of accepted keywords, and list of
        /// required keywords; see `ragwort_vm::keyword`. Flagged as [compiler-only](CoreIntrinsic::is_compiler_only):
        /// the core takes the internal "unsupplied" value for an omitted keyword, which code must not see.
        MakeKeywordProcedure = ("keyword-procedure", takes(4, COMPILER_ONLY)),
        /// `(make-struct-type name parent fields field-flags flags)`: internal compiler intrinsic
        /// constructing a new struct type descriptor; see [`crate::structs::Structs::make_type`]. Flagged as
        /// [compiler-only](CoreIntrinsic::is_compiler_only).
        MakeStructType = ("make-struct-type", takes(5, TRUTHY | COMPILER_ONLY)),
        /// `(make-struct type v ...)`: internal compiler intrinsic allocating an instance of struct
        /// `type`, supplying field values corresponding to all declared fields. Flagged as
        /// [compiler-only](CoreIntrinsic::is_compiler_only).
        MakeStruct = ("make-struct", at_least(1, TRUTHY | COMPILER_ONLY)),
        /// `(struct? v)`: returns `#t` if `v` is an instance of any struct type, and `#f` otherwise.
        IsStruct = ("struct?", kind(Kind::Struct, 0)),
        /// `(struct-type? v)`: returns `#t` if `v` is a struct type descriptor (e.g. `struct:name`),
        /// and `#f` otherwise.
        IsStructType = ("struct-type?", kind(Kind::StructType, 0)),
        /// `(struct-derived-from? v type)`: returns `#t` if `v` is an instance of `type` or any
        /// descendant subtype in its inheritance hierarchy, and `#f` otherwise.
        IsStructDerivedFrom = ("struct-derived-from?", takes(2, FOLD | REORDER)),
        /// `(variant-index v type)`: returns `v`'s 0-based variant index within enum `type`, or `#f` if `v` is not an instance of `type`. See [`crate::structs::Structs::variant_index`].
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
        /// `(dot-ref v name owner)`: evaluates `v.name`. For tables, returns the entry for `name` or `#nil` if absent. For structs, returns field `name` (using module token `owner` to permit private field access; see [`crate::structs::Structs::field_named`]), failing with [`Fault::NoField`](crate::Fault::NoField) if absent. Flagged as [compiler-only](CoreIntrinsic::is_compiler_only).
        DotRef = ("dot-ref", takes(3, REORDER | COMPILER_ONLY)),
        /// `(dot-set! v name owner value)`: sets `v.name` to `value` using the same lookup rules as `dot-ref`, inserting missing keys into tables and requiring mutable fields on structs. Flagged as [compiler-only](CoreIntrinsic::is_compiler_only).
        DotSet = ("dot-set!", takes(4, TRUTHY | COMPILER_ONLY)),
        /// `(external? x)`: returns `#t` if `x` is an external reference, a value of a host type, and `#f` otherwise.
        IsExternal = ("external?", kind(Kind::External, 0)),
        /// `(void x ...)`: ignores all arguments and returns the Scheme void value `#<void>`.
        Void = ("void", any(FOLD | DISCARD | TRUTHY).rule(CoreIntrinsic::void)),
        /// `(bytevector? x)`: returns `#t` if `x` is a bytevector, and `#f` otherwise.
        IsBytevector = ("bytevector?", kind(Kind::Bytevector, 0)),
        /// `(vector? x)`: returns `#t` if `x` is a vector, and `#f` otherwise.
        IsVector = ("vector?", kind(Kind::Vector, 0)),
        /// `(vector-ref v k)`: returns the element at zero-based index `k` in vector `v`.
        VectorRef = ("vector-ref", takes(2, FOLD | CHANGES).needs_first(Kinds::of(Kind::Vector).or(Kinds::of(Kind::External)))),
        /// `(table? x)`: returns `#t` if `x` is a table, and `#f` otherwise.
        IsTable = ("table?", kind(Kind::Table, 0)),
        /// `(table key value ...)`: allocates a table with an entry for each `key` and `value`, in that
        /// order. A key given twice keeps its first position and takes its last value.
        MakeTableOf = ("table", even(TRUTHY)),
        /// `(make-shaped-table shape value ...)`: allocates a table with the keys of `shape` and corresponding `value ...` in key order. Compiler-emitted for `table` calls with constant keys; see `ragwort_types::table::Shape`.
        MakeShapedTable = ("make-shaped-table", at_least(1, TRUTHY | COMPILER_ONLY)),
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
        MakeBox = ("box", takes(1, DISCARD | TRUTHY).makes(Kind::Box)),
        /// `(unbox b)`: dereferences box `b`, returning its current stored value.
        Unbox = ("unbox", takes(1, REORDER).rule(CoreIntrinsic::unbox).needs_first(Kinds::of(Kind::Box))),
        /// `(set-box! b x)`: mutates box `b` to store value `x`, returning `#<void>`.
        SetBox = ("set-box!", takes(2, TRUTHY).needs_first(Kinds::of(Kind::Box))),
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
        MakeSyntaxError = ("make-syntax-error", at_least(2, TRUTHY)),
        /// `(make-string-builder bytes)`: allocates a string builder with initial capacity `bytes` and committed length 0.
        MakeStringBuilder = ("make-string-builder", takes(1, TRUTHY).makes(Kind::StringBuilder)),
        /// `(string-builder? x)`: returns `#t` if `x` is a string builder, and `#f` otherwise.
        IsStringBuilder = ("string-builder?", kind(Kind::StringBuilder, 0)),
        /// `(string-builder-length-after length x)`: returns `length` plus the UTF-8 byte length of character or string `x`.
        StringBuilderLengthAfter = ("string-builder-length-after", takes(2, FOLD | TRUTHY | DIRECT)),
        /// `(make-string-buffer bytes)`: allocates an empty mutable string buffer with initial capacity `bytes`.
        MakeStringBuffer = ("make-string-buffer", takes(1, TRUTHY).makes(Kind::StringBuffer)),
        /// `(string-buffer? x)`: returns `#t` if `x` is a string buffer, and `#f` otherwise.
        IsStringBuffer = ("string-buffer?", kind(Kind::StringBuffer, 0)),
        /// `(procedure? x)`: returns `#t` if `x` is callable (a closure, continuation, or keyword
        /// procedure), and `#f` otherwise.
        IsProcedure = ("procedure?", kind(Kind::Procedure, 0)),
        /// `(continuation? x)`: returns `#t` if `x` is a continuation object ([`objects::Continuation`](crate::objects::Continuation)),
        /// whether delimited/composable or undelimited, and `#f` otherwise.
        IsContinuation = ("continuation?", inside(Kind::Procedure, CoreIntrinsic::IsProcedure, 0)),
        /// `(coroutine? x)`: returns `#t` if `x` is a coroutine object, and `#f` otherwise.
        IsCoroutine = ("coroutine?", kind(Kind::Coroutine, 0)),
        /// `(error-object? x)`: returns `#t` if `x` is an error condition object ([`Condition`](crate::objects::Condition)),
        /// whether created by `make-error` or VM faults, and `#f` otherwise.
        IsErrorObject = ("error-object?", kind(Kind::Error, 0)),
        /// `(syntax? x)`: returns `#t` if `x` is a syntax object, and `#f` otherwise.
        IsSyntax = ("syntax?", kind(Kind::Syntax, 0)),
        /// `(identifier? x)`: returns `#t` if syntax object `x` wraps a symbol, and `#f` otherwise.
        IsIdentifier = ("identifier?", inside(Kind::Syntax, CoreIntrinsic::IsSyntax, 0)),
        /// `(syntax-match pattern input)`: matches syntax `input` against compiled
        /// [`SyntaxPattern`](crate::objects::SyntaxPattern), returning a vector of matched pattern
        /// variable bindings on success, or `#f` if the pattern does not match.
        SyntaxMatch = ("syntax-match", takes(2, 0)),
        /// `(syntax-build template value ...)`: instantiates
        /// [`SyntaxTemplate`](crate::objects::SyntaxTemplate) using the vector/list of pattern variable
        /// bindings `value ...` to construct a new syntax object.
        SyntaxBuild = ("syntax-build", at_least(1, 0)),
        /// `(winders)`: returns the list of active dynamic winders for the current task delimited by
        /// the nearest continuation prompt, ordered innermost first.
        Winders = ("winders", takes(0, DISCARD | DYNAMIC)),
        /// `(fixnum? x)`: returns `#t` if `x` is a fixnum. The `fx` intrinsics take only fixnums.
        IsFixnum = ("fixnum?", inside(Kind::Number, CoreIntrinsic::IsExactInteger, DIRECT)),
        /// `(fx+ a b)`: adds two fixnums. The sum must be a fixnum.
        FxAdd = ("fx+", takes(2, FOLD | REORDER | TRUTHY | COMMUTE | DIRECT).returns(Kinds::of(Kind::Number)).needs_all(Kinds::of(Kind::Number))),
        /// `(fx- a b)`: subtracts fixnum `b` from fixnum `a`. The difference must be a fixnum.
        FxSub = ("fx-", takes(2, FOLD | REORDER | TRUTHY | DIRECT).returns(Kinds::of(Kind::Number)).needs_all(Kinds::of(Kind::Number))),
        /// `(fx* a b)`: multiplies two fixnums. The product must be a fixnum.
        FxMul = ("fx*", takes(2, FOLD | REORDER | TRUTHY | COMMUTE | DIRECT).returns(Kinds::of(Kind::Number)).needs_all(Kinds::of(Kind::Number))),
        /// `(fx= a b)`: returns `#t` if two fixnums are equal.
        FxEq = ("fx=", takes(2, FOLD | COMMUTE | DIRECT).returns(BOOLEAN).needs_all(Kinds::of(Kind::Number))),
        /// `(fx< a b)`: returns `#t` if fixnum `a` is less than fixnum `b`.
        FxLt = ("fx<", takes(2, FOLD | DIRECT).returns(BOOLEAN).needs_all(Kinds::of(Kind::Number))),
        /// `(fx> a b)`: returns `#t` if fixnum `a` is greater than fixnum `b`.
        FxGt = ("fx>", takes(2, FOLD | DIRECT).returns(BOOLEAN).needs_all(Kinds::of(Kind::Number))),
        /// `(fx<= a b)`: returns `#t` if fixnum `a` is at most fixnum `b`.
        FxLe = ("fx<=", takes(2, FOLD | DIRECT).returns(BOOLEAN).needs_all(Kinds::of(Kind::Number))),
        /// `(fx>= a b)`: returns `#t` if fixnum `a` is at least fixnum `b`.
        FxGe = ("fx>=", takes(2, FOLD | DIRECT).returns(BOOLEAN).needs_all(Kinds::of(Kind::Number))),
        /// `(fxand a b)`: the bitwise and of two fixnums.
        FxAnd = ("fxand", takes(2, FOLD | TRUTHY | COMMUTE | DIRECT).returns(Kinds::of(Kind::Number)).needs_all(Kinds::of(Kind::Number))),
        /// `(fxior a b)`: the bitwise inclusive or of two fixnums.
        FxIor = ("fxior", takes(2, FOLD | TRUTHY | COMMUTE | DIRECT).returns(Kinds::of(Kind::Number)).needs_all(Kinds::of(Kind::Number))),
        /// `(fxxor a b)`: the bitwise exclusive or of two fixnums.
        FxXor = ("fxxor", takes(2, FOLD | TRUTHY | COMMUTE | DIRECT).returns(Kinds::of(Kind::Number)).needs_all(Kinds::of(Kind::Number))),
    }
}

/// What the declaration of an intrinsic says about it.
#[derive(Clone, Copy)]
struct Declared {
    /// The numbers of arguments it takes, or `None` for any number.
    arity: Option<ExpectedArity>,
    is: Traits,
    /// What it accepts, for a type predicate.
    test: Option<Test>,
    /// The kind of every value it returns, for an operation that makes a new object.
    makes: Option<Kind>,
    /// The kinds of the values it returns, if known. A type predicate returns booleans, and a maker returns its kind.
    returns: Kinds,
    /// The kinds that its arguments have once a call returns. A call with other arguments faults.
    needs: Needs,
    rule: Option<Rule>,
}

/// The kinds that the arguments of an intrinsic need for a call to return. See [`CoreIntrinsic::needs`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Needs {
    /// Any arguments may return.
    Any,
    /// The first argument has one of these kinds.
    First(Kinds),
    /// Every argument has one of these kinds.
    All(Kinds),
}

impl Declared {
    /// Returns the declaration with result kind `kind`.
    const fn makes(self, kind: Kind) -> Self {
        Declared { makes: Some(kind), ..self }
    }

    /// Returns the declaration whose calls return values of `kinds`.
    const fn returns(self, kinds: Kinds) -> Self {
        Declared { returns: kinds, ..self }
    }

    /// Returns the declaration whose first argument has one of `kinds` once a call returns.
    const fn needs_first(self, kinds: Kinds) -> Self {
        Declared { needs: Needs::First(kinds), ..self }
    }

    /// Returns the declaration whose arguments all have one of `kinds` once a call returns.
    const fn needs_all(self, kinds: Kinds) -> Self {
        Declared { needs: Needs::All(kinds), ..self }
    }

    /// Returns the declaration with the rule `rule`. See [`crate::simplify`].
    const fn rule(self, rule: Rule) -> Self {
        Declared { rule: Some(rule), ..self }
    }
}

/// What a type predicate accepts, by the kinds of values. See [`Kind`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Test {
    /// The kinds whose values all pass.
    pub sure: Kinds,
    /// The kinds whose values may pass or fail, as numbers for `integer?`.
    pub maybe: Kinds,
    /// The predicate that every value passing this one also passes, as `integer?` for `exact-integer?`. The kinds can't say that.
    pub within: Option<CoreIntrinsic>,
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

/// Declares an intrinsic that takes `arity` arguments, with the flags `is` (e.g. `FOLD | TRUTHY`, or `0` for none).
const fn takes(arity: u8, is: u16) -> Declared {
    with_arity(Some(ExpectedArity::Exactly(arity as u32)), is)
}

/// Declares an intrinsic that takes any number of arguments.
const fn any(is: u16) -> Declared {
    with_arity(None, is)
}

/// Declares an intrinsic that takes `least` or more arguments.
const fn at_least(least: u32, is: u16) -> Declared {
    with_arity(Some(ExpectedArity::AtLeast(least)), is)
}

/// Declares an intrinsic that takes an even number of arguments.
const fn even(is: u16) -> Declared {
    with_arity(Some(ExpectedArity::Even), is)
}

const fn with_arity(arity: Option<ExpectedArity>, is: u16) -> Declared {
    Declared { arity, is: Traits::from_bits_retain(is), test: None, makes: None, returns: Kinds::ALL, needs: Needs::Any, rule: None }
}

/// Declares the type predicate of the values of `kind`.
const fn kind(kind: Kind, is: u16) -> Declared {
    predicate(Test { sure: Kinds::of(kind), maybe: Kinds::NONE, within: None }, is)
}

/// Declares a type predicate that some values of `kind` pass. Every value that passes it passes `within`.
const fn inside(kind: Kind, within: CoreIntrinsic, is: u16) -> Declared {
    predicate(Test { sure: Kinds::NONE, maybe: Kinds::of(kind), within: Some(within) }, is)
}

/// Declares `list?`: the empty list passes, and a pair may.
const fn list(is: u16) -> Declared {
    predicate(Test { sure: Kinds::of(Kind::Null), maybe: Kinds::of(Kind::Pair), within: None }, is)
}

const fn predicate(test: Test, is: u16) -> Declared {
    Declared { test: Some(test), returns: BOOLEAN, ..takes(1, FOLD | DISCARD | PREDICATE | is) }
}

const BOOLEAN: Kinds = Kinds::of(Kind::Boolean);

const FOLD: u16 = Traits::FOLD.bits();
const DISCARD: u16 = Traits::DISCARD.bits();
const REORDER: u16 = Traits::REORDER.bits();
const PREDICATE: u16 = Traits::PREDICATE.bits();
const TRUTHY: u16 = Traits::TRUTHY.bits();
const COMPILER_ONLY: u16 = Traits::COMPILER_ONLY.bits();
const DYNAMIC: u16 = Traits::DYNAMIC.bits();
const COMMUTE: u16 = Traits::COMMUTE.bits();
const DIRECT: u16 = Traits::DIRECT.bits();
const CHANGES: u16 = Traits::CHANGES.bits();

/// The declaration of each intrinsic, indexed by its discriminant.
const DECLARED: [Declared; CoreIntrinsic::ALL.len()] = {
    let mut declared = [any(0); CoreIntrinsic::ALL.len()];
    let mut i = 0;
    while i < declared.len() {
        declared[i] = CoreIntrinsic::ALL[i].data();
        i += 1;
    }
    declared
};

impl CoreIntrinsic {
    /// Returns the required parameter count for the intrinsic, or `None` if it accepts other numbers of arguments.
    #[inline]
    pub fn arity(self) -> Option<u8> {
        match DECLARED[self as usize].arity {
            Some(ExpectedArity::Exactly(count)) => u8::try_from(count).ok(),
            _ => None,
        }
    }

    /// Returns the numbers of arguments the intrinsic takes, or `None` if it takes any number.
    pub const fn expected_arity(self) -> Option<ExpectedArity> {
        DECLARED[self as usize].arity
    }

    /// Returns the flags of the intrinsic.
    pub const fn traits(self) -> Traits {
        DECLARED[self as usize].is
    }

    /// Returns what the intrinsic accepts, if it is a type predicate.
    pub const fn test(self) -> Option<Test> {
        DECLARED[self as usize].test
    }

    /// Returns the kind of the values that the intrinsic makes, if it makes a new object.
    pub const fn makes(self) -> Option<Kind> {
        DECLARED[self as usize].makes
    }

    /// Returns the kinds of the values that a call returns, or [`Kinds::ALL`] if unknown.
    pub const fn returns(self) -> Kinds {
        match DECLARED[self as usize].makes {
            Some(kind) => Kinds::of(kind),
            None => DECLARED[self as usize].returns,
        }
    }

    /// Returns the kinds that the arguments of a call have once it returns.
    pub const fn needs(self) -> Needs {
        DECLARED[self as usize].needs
    }

    /// Returns the rule of the intrinsic. See [`crate::simplify`].
    pub const fn rule(self) -> Option<Rule> {
        DECLARED[self as usize].rule
    }

    /// Returns whether the intrinsic's trait mask includes all bits specified in `flags`.
    const fn has(self, flags: u16) -> bool {
        DECLARED[self as usize].is.bits() & flags == flags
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
        self.traits().is_reorderable()
    }

    /// Returns whether `self` is a unary type predicate that tests any input value for a
    /// specific type and never faults. If this predicate holds for a value, any disjoint
    /// predicate that it does not [imply](CoreIntrinsic::implies) is guaranteed to evaluate to false.
    pub const fn is_type_predicate(self) -> bool {
        self.has(PREDICATE)
    }

    /// Returns the one value that type predicate `self` accepts (e.g. `'()` for `null?`), if it accepts one value.
    pub fn sole_value<'gc>(self) -> Option<Value<'gc>> {
        let test = self.test()?;
        if !test.maybe.is_empty() {
            return None;
        }
        test.sure.single()?.sole_value()
    }

    /// Returns the type predicate that accepts only `value`, if there is one (`#f` has none: `not` also accepts `#nil` and `#none`).
    pub fn predicate_of(value: Value<'_>) -> Option<Self> {
        let kind = Kind::of(value);
        if kind.sole_value() != Some(value) {
            return None;
        }
        Kinds::of(kind).predicate()
    }

    /// Returns whether every value that type predicate `self` accepts is accepted by `other` (for example, `null?` implies
    /// `list?`, and `integer?` implies `number?`). The kinds of the [`Test`]s say so, or a chain of [`Test::within`].
    pub const fn implies(self, other: Self) -> bool {
        let (Some(test), Some(wide)) = (self.test(), other.test()) else { return false };
        if !test.kinds().is_empty() && test.kinds().without(wide.sure).is_empty() {
            return true;
        }
        let mut at = test.within;
        let mut steps = 0;
        while let Some(next) = at
            && steps < CoreIntrinsic::ALL.len()
        {
            if next as u16 == other as u16 {
                return true;
            }
            at = match next.test() {
                Some(next) => next.within,
                None => None,
            };
            steps += 1;
        }
        false
    }

    /// Returns whether no value passes both type predicates `self` and `other`.
    pub fn is_disjoint_predicate(self, other: Self) -> bool {
        let (Some(test), Some(wide)) = (self.test(), other.test()) else { return false };
        self != other && test.kinds().and(wide.kinds()).is_empty()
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
        self.traits().is_stable()
    }

    /// Returns whether binary invocations of `self` satisfy commutativity
    /// (`f(a, b) == f(b, a)`).
    pub const fn is_commutative_binary(self) -> bool {
        self.has(COMMUTE)
    }

    /// Returns whether 1- or 2-operand instructions dispatch this intrinsic via the fast path.
    #[inline(always)]
    pub const fn is_direct(self) -> bool {
        self.has(DIRECT)
    }
}
