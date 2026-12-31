# Ragwort

Ragwort is a scheme-like language (with some functionality taken from racket) w/ support for first class continuations, first class (and VM-optimized) coroutines, algebraic effects, an optional type system and more that is designed specifically to be sandboxed against untrusted user input.

## Builtin Datatypes

### Basic Datatypes

There are 17 basic datatypes in Ragwort as listed below. Their friendly type as returned by `type-of` is listed in square brackets

1. Procedure / "Lambda" [`'procedure`]
    - Built with `(lambda (args ...) body ...)`, `(case-lambda ((args ...) body ...) ...)`, or `(define (name args ...) body ...)`
    - Continuations (`k` inside `call/cc` or `call/ec`) and algebraic effect resumptions (`k` inside `handle` arms) are also procedures (`procedure?` is `#t` for all of them)
2. Symbol (`'this-is-a-symbol`) [`'symbol`]
    - Built with a quoted literal `'name` or `(string->symbol s)`
3. Keyword (`#:foo`) [`'keyword`]
    - Built with a literal `#:name` or `(string->keyword s)`
4. Character / Char (`#\a`) [`'char`]
    - Built with a literal `#\a` or `(integer->char n)`
5. String (`"this is a string"`) [`'string`]
    - Built with a literal `"..."`, interpolated string `#~"text {expr}"`, `(make-string k [c])`, `(string c ...)`, or `(list->string cs)`
6. Boolean (`#t`, `#f`) [`'boolean`]
    - Literals `#t` and `#f`
7. Nil (`#nil`) [`'nil`]
    - Literal `#nil`
8. None (`#none`) [`'none`]
    - Literal `#none`
9. Void [`'void`], returned by all operations that do not have a well-defined return, like `set!`
    - Built with `(void)`
10. Number [`'number`], which comes in the following tower:
    - Fixnum (63-bit signed exact integer, auto-promotes to a bignum when needed)
    - Bignum (arbitrary-precision exact integer)
    - Rational (exact ratio between 2 integers, which may be fixnums or bignums)
    - Flonum (64-bit IEEE-754 float, stored inline when possible and boxed otherwise)
    - Complex (real + imaginary part, exact or inexact)
    - Built with numeric literals (`42`, `1/3`, `3.14`, `1+2i`), and `(make-rectangular x y)` / `(make-polar m a)` for complex numbers
11. Pair / "Cons Cell" [`'pair`]
    - Built with `(cons a d)`, `(list a b ...)`, `(list* a ... d)`, or a quoted literal `'(a . b)`
12. Empty/Null List [`'null`]
    - Literal `'()`
    - Note that an empty list is distinct from a pair and can be used to create proper lists
13. Vector [`'vector`], fixed-size array of elements, can be mutable or frozen
    - Built with `(vector a b ...)`, `(make-vector k [fill])`, `(list->vector xs)`, or an immutable literal `#(a b ...)`
14. Bytevector [`'bytevector`], which is a fixed-size packed array of bytes, similar to a Javascript `Uint8Array` or a Luau `buffer`, can be mutable or frozen just like vectors
    - Built with `(make-bytevector k [fill])`, `(string->utf8 s)`, or an immutable literal `#u8(b ...)`
15. Tables [`'table`], hash-table w/ optional shape
    - Built with a table literal `{k1 v1 ...}` (keys and values are expressions), `(make-table [capacity])`, `(table k1 v1 ...)`, `(list->table alist)`, or `(make-typed-table type v ...)`
16. Box [`'box`], which is a mutable cell containing one value, similar to a mutable vector with a single element
    - Built with `(box v)`
17. Error / Exception objects [`'error`]
    - Raised via `(error message irritant ...)` (or built directly with `(rg/intr make-error message irritant ...)`)

> **Truthiness:** `#f`, `#nil`, and `#none` are the only falsy values in Ragwort. This is an intentional deviation from Scheme, which only treats `#f` as falsy.

### Advanced Datatypes

There are 9 advanced datatypes in Ragwort as listed below. Their friendly type as returned by `type-of` is listed in square brackets

1. Table Type / Table Shape [`'table-type`], which allows capturing the 'shape' of a table as a first-class object which then enables the much faster creation of tables using said 'shape'
    - Built with `(make-table-type name fields mutable [meta])` (or defined via `struct` / `define-table-type`)
2. Coroutine [`'coroutine`], which is similar to a Lua coroutine/thread
    - Built with `(make-coroutine f [tags])`
3. External [`'external`], which is a reference to an object held by the underlying embedder/host
    - Created by the embedder/host (no Scheme-side constructor)
    - Externals in Ragwort are first-class objects. This means that you can pass them as function arguments or store them in boxes, vectors or tables
    - You can use `(external-kind ext)` to get the host-defined 'kind' of an external. The exact meaning of an `external-kind` is host/embedder dependent
4. Syntax object [`'syntax`], usually only used in macros and allows for storage of lexical scoping related information needed for macro hygiene in `syntax-case` amongst other things
    - Built with `#'form` / `` #`form `` or `(datum->syntax context datum)`
5. String Cursor [`'string-cursor`], which is a zero allocation typed immediate (byte offset + string hash) for O(1) UTF-8 iteration
    - Built with `(string-cursor-start s)`, `(string-cursor-end s)`, `(string-index->cursor s k)`, or `(string-offset->cursor s offset)`
6. String Builder [`'string-builder`], low-level `call/cc` safe buffer to build a string with
    - Built with `(make-string-builder [capacity])`
7. String Buffer [`'string-buffer`], wrapper over a String Builder that stores the length as well (not `call/cc` safe but easier to use)
    - Built with `(make-string-buffer [capacity])`
8. Weak reference [`'weak`], a weakly held reference to an object `o`
    - Built with `(make-weak o)`
    - Can be upgraded to a full reference if not already collected using `(weak/upgrade w)` (returns `#nil` once collected)
    - Exact collection timings/pacing is undefined and should not be relied on
9. Ephemeron Table [`'ephemeron-table`], a table of values weakly held by their key
    - Built with `(make-ephemeron-table)`
    - Note that a value referencing its own key won't keep the table entry alive
