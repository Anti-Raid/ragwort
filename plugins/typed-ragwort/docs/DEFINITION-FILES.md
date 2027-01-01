# Definition files

Plan and format, agreed on in parts on 2027-01-01. **Steps 1 to 6 of section 8 are done.** The files are in `definitions/`, and `checker/src/elab` reads them and checks modules with them. `ragwort-optimizer` does not use them yet. The rules of the kernel are in [EXP-LAMBDA-KERNEL.md](EXP-LAMBDA-KERNEL.md), and the language is in [SPEC.md](SPEC.md).

## 1. What they are for

A definition file says everything that the type checker knows about a library: types, overloads, what a test proves, conversions, and the texts of errors. The Rust code knows only the forms of the language.

The reason is how much one new type costs without them. Lists needed no change in the kernel, but eight new kinds of steps and about 960 lines of Rust in the elaborator. Vectors, tables and enums would have cost the same again.

| Part | Its job | Trusted? |
|---|---|---|
| Definition files | What a library means | Most forms are checked by the kernel, some are trusted (section 3) |
| Elaborator (Rust, new: `checker/src/elab`) | Turns a program into a kernel program: finds types, overloads, conversions and proofs | No. The kernel refuses its mistakes |
| Kernel (Rust, as it is) | Checks that program | Yes. Its rules are proven in Lean |
| `same_program` | Checks that the kernel program is still the one in the source | Yes |

The old elaborator (`checker/src/elaborate`) and the old checker (`check.rs`) stay for comparison until the new one can do what they can. Nothing is deleted without asking the user.

## 2. An example

This is a part of `definitions/list.rg`, which the kernel accepts:

```scheme
(library list)

(enum: (List a) Nil (Cons [first a] [rest (List a)]))
(enum: (Pair a b) (MakePair [first a] [second b]))
(runtime-form: List [Nil '()] [Cons pair] #:join append)
(runtime-form: Pair [MakePair pair])

; `null?` for a list is a definition that types can compute with. For any other value it is a test of the runtime.
(total: (null?/list [a] [xs (List a)]) -> Bool
  (match xs [Nil #t] [(Cons x rest) #f]))
(test: null?/any Null)
(overload: null? null?/list null?/any)

; After `(null? xs)` gave #f, xs is a pair. `h` is the proof of that.
(narrow: (null?/list xs) #f (not-null [a] [xs (List a)] h) -> (Pair a (List a))
  (match xs [Nil (absurd h)] [(Cons x rest) (MakePair x rest)]))

; A pair that ends in a list can stand where a list is needed. `first` and `rest` convert the parts, and the elaborator makes them.
(coerce: (pair-as-list [a b c] [p (Pair a b)] [first (=> (a) c)] [rest (=> (b) (List c))]) -> (List c)
  (Cons (first p.first) (rest p.second)))

(primitive: car/list (forall (a) (-> ((List a)) a)))
(total: (car/pair [a b] [p (Pair a b)]) -> a p.first)
(overload: car car/pair car/list #:else "`car` takes a pair or a list, got `{1}`")

(define: (map/one [a b] [f (-> (a) b)] [xs (List a)]) -> (List b)
  (match xs [Nil '()] [(Cons x rest) (cons (f x) (map/one f rest))]))
(overload: map map/one)

(hint: (List a) (Pair b c) "the list can be empty: test it with `null?` first")
```

## 3. The format

```text
file     ::= item ...
header   ::= (name [a ...] [x T] ...)          [a ...] are type variables. They are found by the elaborator and erased
library  ::= (library name)                    the items below are about this library
```

An item sees only the items before it, except for the types of one group that mention each other.

**Checked by the kernel**

| Form | Meaning |
|---|---|
| `(enum: (D a ...) C (C [field T] ...) ...)`, `(struct: ...)`, `(define-type ...)` | Types, as in a program |
| `(total: header -> T body)` | A definition that always ends. Types can compute with it. If the body is `(if x #t #f)` or `(if x #f #t)` with the only parameter, as for `not`, a test as its argument still narrows |
| `(define: header -> T body)` | Gives a library procedure its type, by a definition with the same behavior. The runtime keeps its own version |
| `(narrow: (test x) result header -> T body)` | In the branch where the test gave `result`, `x` is the value of this definition. The last parameter is the proof of that. `(down x)` as the body is `x` as a narrower type that the kernel knows from the test itself |
| `(coerce: header -> T body)` | The first parameter can stand where a `T` is needed. Other parameters are procedures that convert the parts, and the elaborator makes them. A form with such parameters is checked twice, as a total procedure and as a program, since some conversions are programs for the kernel. One for each pair of types, and no chains |

**Trusted**

| Form | What has to be true |
|---|---|
| `(primitive: name T)` | The operation of the runtime gives a value of its type, raises an error or never returns. If its result is `Any`, the value hides nothing that untyped code could break |
| `(primitive-each: name [T A B ...] type #:else "text")` | The same, for each of the types `A B ...` in place of `T` |
| `(test: name T)` | The test takes any value, and is true only for values of the type `T`. For `Null` and types with parts, types do not know the answer: the runtime sees the same value in several kernel types |
| `(runtime-form: D [C value] ... #:join name)` | These native values are the constructors. Quoted data and rest arguments use this. `#:join` names the procedure that joins two of them, for long constants |
| `(kernel: name operation ...)`, `(primitive-type: Name kernel-name #:literal kind)` | The name stands for this operation or type of the kernel |

Two more things are trusted: a library procedure behaves as the type of its `define:` says, and a step of `coerce:` or `narrow:` changes nothing at run time (section 7).

**Only help the elaborator.** A mistake here can refuse a correct program, or give a bad message, and never lets a wrong one pass.

| Form | Meaning |
|---|---|
| `(overload: name alternative ... #:fold #:chain #:else "text")` | The alternatives are types of the one procedure `name`. The first one that fits the arguments and the expected type is taken. With `#:fold`, more arguments are taken two at a time, from the left. With `#:chain`, neighbors are compared, as in `(< a b c)` |
| `(inline: (name x ...) body)` | A call is this expression, which is checked with the types of the call, as `(cadr x)` is `(car (cdr x))` |
| `(common-type: T)` | A type to try where two types have to become one, such as `Number` for an `Int` and a `Float` |
| `(special: name form)` | The language itself handles calls of this procedure: `field`, `set-field`, or `unsupported` |
| `(hint: (S a ...) (T b ...) "text")` | A help for a mismatch between these types |
| `(refuse: name "text")` | This name cannot be used in typed code |
| `(message: key "text")` | The text of an error of the language itself |

An overload cannot choose between different procedures, since types do not exist at run time.

**A value or `#nil` is a `(Nullable T)`**, and that is the only form for now (user, 2027-01-01: "(Nullable T) for now, T? later as a reader trick"). `(Nullable (Nullable T))` is the same type as `(Nullable T)`, also if a
generic type makes it. The kernel has a rule for that, `subNested` in Lean.
The name is not `Optional`, since nothing is wrapped: an enum `(Option a)` could be added as a definition. Two things are open for `T?`:

- The test for a struct `Point` is called `Point?` too, so a reader that turns each `T?` into `(Nullable T)` would break `(Point? x)`. It has to know where a type stands, which a context-free reader does not.
- The old checker, `scheme/typed` and the test programs use `T?`. They need the long form, or `T?` has to be back, before `ragwort-optimizer` uses the new elaborator.

## 4. Errors

Every text is in a definition file. Rust gives the key and the values:

```scheme
(message: arity "`{name}` takes {expected} arguments, got {count}")
(message: mismatch "expected `{expected}`, got `{got}`")
```

In an `#:else`, `{1}` is the type of the first argument, and `{bad}` the type of the first argument that fits nowhere. A test checks that each key has a text, and that the text uses only values that exist.

## 5. Files of users

Every module can have a definition file, with all forms, also the trusted ones. The user decided this on 2027-01-01: "we can just trust them all as ragwort is sandboxed anyways and the optimizer is smth a user would prob run on their own system during dev time (w/ some future unsafe ragwort forms)".

- *Proposal, not confirmed:* the definitions of `shapes.rg` are in `shapes.types.rg` next to it. Then the expander needs no change, and an untyped library can get types without being edited.
- A report names the trusted forms that its result relies on, if they are not ragwort's own.
- A wrong trusted form can break the program that uses it, and nothing outside of its sandbox. Once types make code faster, that code still pays for its fuel and memory, and the host still checks every value that it gets.

## 6. Generic and dependent types

Both are in the new elaborator from the start, since they shape its core. The kernel accepts both as it is (tried with programs written by hand).

- **One mechanism for both.** A call leaves *holes* that are filled in from the arguments and the expected type. A hole can stand for a type, as `a` in `(List a)`, or for a value, as `n` in `(Below n)`.
- **Any rank.** A parameter can be generic itself, as in `[f (forall (a) (-> (a) a))]`. Its type has to be written.
- **Generic procedures in containers.** `List` is declared once more, one level higher, if a program needs `(List (forall (a) (-> (a) a)))`. The elaborator finds the level. At run time there is one kind of list.
- **Parameter types can mention earlier arguments**, which have to be total then.
- **Proofs are found in this order:** both sides compute to the same, a test around the code says it, or it follows by sums and products. If none does, the error says which statement is missing. A search for inequalities comes later.
- **Long constants** become parts of 100 items that `#:join` puts together. 300,000 items take the kernel 0.4 s.

## 7. Records: structural types

`(Record [x Int] [y Int])` is the type of every table with at least these fields, if they are read-only. `struct:` and `enum:` still go by name. Only the new elaborator has it (`checker/src/elab/records.rs`).

For the kernel, a record is a data type of its own, and a struct is converted by building a record from its fields. The program that runs has no such step: it passes the struct itself. So the kernel cannot see two rules:

1. **A record never becomes an `Any`.** The struct can have a field that the record does not show, such as a `(-> (Int) Int)`. Untyped code could find it and call it with a string.
2. **The conversion is total**, so it reads no field that can change. The kernel would see a copy, while the record is the struct itself and changes with it.

`same_program` checks for every conversion that it only builds its argument again, with the same parts at the same places, that it is total, and that no record type is open to untyped code. `checker/tests/both.rs` has hostile programs for both rules. A `Record` without fields is refused, since the value would not occur in its conversion.

**Proven in Lean** on 2027-01-01 (`LeaveOut.same_outcome` in [the proofs](../proofs/README.md)): with these two rules, and if no `match` is on a record, leaving the step out does not change how a program ends or what it
gives. Examples show that each of the two rules is needed. Not proven: that the rules of the kernel ensure these conditions in every step of an accepted program, and the same for conversions inside of a list or a procedure and for a
pair as a list. Those rely on `same_program` and on tests.

Limits: a procedure that returns its record has forgotten the other fields. Reading a field looks it up by name. `table-length` and `table-keys` see the hidden fields. Frozen plain tables as records, and a test that turns a record back into a struct, are not worked out.

### What `same_program` trusts

It uses nothing that the elaborator found out, and refuses every difference that it does not know. It trusts:

- the kernel's types, such as which struct a field belongs to,
- the declarations of the module, and what the files say about names: which alternatives an `overload:` has, and what an `inline:` stands for,
- that a `coerce:` or a `narrow:` gives its argument itself. `optimizer/tests/definitions.rs` compares that with the runtime.

## 8. Steps

| | Step | Done when |
|---|---|---|
| 1 | Lean: leaving out a conversion does not change what a program does | **Done** for a struct as a record, see section 7 for what is missing |
| 2 | The reader of the files, and `core`, `number` and `list` | **Done:** `checker/tests/definitions.rs`. The kernel accepts each definition, and 11 planted mistakes are refused |
| 3 | The trusted forms of these files | **Done:** `optimizer/tests/definitions.rs`, which is made from the files. Each definition runs next to the library procedure, each trusted type is compared with results, and types compute like the runtime. 14 mistakes that the kernel accepts are found |
| 4 | Calls: generic ones of any rank, parameter types that depend on arguments, overloads, conversions | **Done:** `checker/tests/both.rs`, together with step 5 |
| 5 | `if`, narrowing, loops, `struct:`, `Record` | **Done:** `checker/tests/both.rs` runs all test programs through both elaborators. No program gets a worse verdict, and `a_record_never_becomes_an_any` and `a_record_has_no_field_that_can_change` test the rules of section 7 |
| 6 | `same_program` for the new elaborator | **Done:** `checker/src/elab/same_program.rs`. It writes both programs without types (`plain.rs`) and compares them. Its test makes about 16,000 wrong versions of 21 programs, and each is noticed |
| 7 | All test programs through both, then `ragwort-optimizer` uses the new one | No program gets a worse verdict. `translate.rs` then has to keep `(and a b)` as `(let ((t a)) (if t b t))`, as `front.rs` does. `old_front.rs` and `Term::WasFalse` go with the old checkers |
| 8 | Dependent types in programs: `total:`, and proofs from tests | Needs the number of a local variable in types, see below |
| 9 | Enums, vectors, tables, effects | Each is a file, with as little Rust as possible |

One change is needed outside of the plugin, for step 8: in `[k (Below n)]`, the data of an expanded module names `n`, but does not say which variable of that name it is (`core_data.rs`, `docs/EXPANDED-MODULES.md`, `ragwort::host::expanded`).

## 9. What is known, and what is open

- `builtins.rgt` has 403 names: 116 plain operations, 32 tests, 46 generic ones, 59 with optional or rest arguments, 29 on numbers whose types only Rust knows, 78 without a type, 38 that need vectors, tables, boxes, coroutines or several values, and 5 others. Until a file has a name, its type comes from there.
- All entries can be loaded for each check: 2,000 small procedures take the kernel about 130 ms with 50 or with 300 entries, and 72 ms without any.
- The definitions of ragwort's own files are checked by a test, and not in each run.
- Refused as not supported: `(down x)`, `struct:` in a definition file, a `total:` definition that calls itself, and quoted constants other than `'()`.
- Names that no file has yet get their type from `builtins.rgt`. Optional and rest arguments become an overload for each number of arguments, up to 8. What their tests say about a value is not used.
- `'()` is a `Null`, which becomes a list where one is needed. `(cons 1 '())` without an expected type is a list.
- A call is tried again with the expected type and the common types if its arguments alone give no fitting type. Retries and conversions of parts have a limit for each definition.
- Loading all files and `builtins.rgt` takes 17 ms in a release build. One session needs this once.
- *Open:* a struct inside of a list, a procedure or a `Nullable` does not become a record.
- *Open:* a field of a record with the name of a struct. The reader of expanded modules takes it for the struct.
- *Open:* an unnamed type variable is shown as `_` in errors.
