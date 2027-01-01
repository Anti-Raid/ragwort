# Definition files

Plan and format, agreed on in parts on 2027-01-01. **Steps 1 to 7 of section 8 are done, and the enums, vectors, boxes and tables of step 9.** The files are in `definitions/`, and `checker/src/elab` reads them and checks modules with them, also for `ragwort-optimizer`. The rules of the kernel are in [EXP-LAMBDA-KERNEL.md](EXP-LAMBDA-KERNEL.md), and the language is in [SPEC.md](SPEC.md).

## 1. What they are for

A definition file says everything that the type checker knows about a library: types, overloads, what a test proves, conversions, and the texts of errors. The Rust code knows only the forms of the language.

The reason is how much one new type costs without them. Lists needed no change in the kernel, but eight new kinds of steps and about 960 lines of Rust in the elaborator. Vectors, tables and enums would have cost the same again.

| Part | Its job | Trusted? |
|---|---|---|
| Definition files | What a library means | Most forms are checked by the kernel, some are trusted (section 3) |
| Elaborator (Rust, new: `checker/src/elab`) | Turns a program into a kernel program: finds types, overloads, conversions and proofs | No. The kernel refuses its mistakes |
| Kernel (Rust, as it is) | Checks that program | Yes. Its rules are proven in Lean |
| `same_program` | Checks that the kernel program is still the one in the source | Yes |

`ragwort-optimizer` uses this. An older checker with a table of its own (`check.rs`, `builtins.rgt`) is gone since 2027-01-01. If a module has a part that the elaborator does not know, the report names it, and the rest is still checked.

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
| `(opaque: (D [a #:mutable] b ...) #:view)` | A type such as `Vector`, whose values only trusted procedures make and use. With `#:mutable`, they can write parts of the type `a`: then `a` has to match exactly, and only with `Any` can a value go to untyped code. Any other parameter can get wider. With `#:view`, no value ever becomes an `Any` |
| `(total: header -> T body)` | A definition that always ends. Types can compute with it. If the body is `(if x #t #f)` or `(if x #f #t)` with the only parameter, as for `not`, a test as its argument still narrows |
| `(define: header -> T body)` | Gives a library procedure its type, by a definition with the same behavior. The runtime keeps its own version |
| `(narrow: (test x) result header -> T body)` | In the branch where the test gave `result`, `x` is the value of this definition. The last parameter is the proof of that. `(down x)` as the body is `x` as a narrower type that the kernel knows from the test itself |
| `(coerce: header -> T body)` | The first parameter can stand where a `T` is needed. Other parameters are procedures that convert the parts, and the elaborator makes them. A form with such parameters is checked twice, as a total procedure and as a program, since some conversions are programs for the kernel. One for each pair of types, and no chains |

**Trusted**

| Form | What has to be true |
|---|---|
| `(subtype: (name [a ...] [x From]) T)` | A value of the type `From` is one of the type `T` as it is, and every procedure for a `T` works with it. This is a conversion that does nothing when the program runs |
| `(primitive: name T)` | The operation of the runtime gives a value of its type, raises an error or never returns. `T` can have `#:opt` and `#:rest` parameters, and with `#:rest k v` the rest arguments take turns. If its result is `Any`, the value hides nothing that untyped code could break |
| `(primitive-each: name [T A B ...] type #:else "text")` | The same, for each of the types `A B ...` in place of `T` |
| `(test: name T)`, `(test: (name [a ...] [x From]) T)` | The test takes any value, or one of the type `From`, and is true only for values of the type `T`. For `Null` and types with parts, types do not know the answer: the runtime sees the same value in several kernel types |
| `(runtime-form: D [C value] ... #:join name)` | These native values are the constructors. Quoted data and rest arguments use this. `#:join` names the procedure that joins two of them, for long constants |
| `(untyped: name ...)` | These procedures have no type here. They are an `Any`, which is always right if they give out nothing that untyped code could misuse |
| `(kernel-type: Name kernel-name)` | The name stands for this type of the kernel, which takes two others: `effect` or `resumption` |
| `(kernel: name operation ...)`, `(primitive-type: Name kernel-name #:literal kind)` | The name stands for this operation or type of the kernel |

Two more things are trusted: a library procedure behaves as the type of its `define:` says, and a step of `coerce:` or `narrow:` changes nothing at run time (section 7).

**Only help the elaborator.** A mistake here can refuse a correct program, or give a bad message, and never lets a wrong one pass.

| Form | Meaning |
|---|---|
| `(overload: name alternative ... #:any name ... #:fold #:chain #:else "text")` | The alternatives are types of the one procedure `name`. Those after `#:any` are only for a first argument that is an `Any`, and the others only for any other one. The first one that fits the arguments and the expected type is taken. With `#:fold`, more arguments are taken two at a time, from the left. With `#:chain`, neighbors are compared, as in `(< a b c)` |
| `(inline: (name x ...) body)` | A call is this expression, which is checked with the types of the call, as `(cadr x)` is `(car (cdr x))` |
| `(common-type: T)`, `(common-type: [a ...] T)` | A type to try where two types have to become one, such as `Number` for an `Int` and a `Float`. With type variables, each of the values suggests what they are: a `(Table Symbol Int)` and a `(FrozenTable Symbol Int)` become a `(ReadTable Symbol Int)` |
| `(special: name form)` | The language itself handles calls of this procedure: `field`, `set-field`, `values`, `receive` (for `call-with-values`), or `unsupported` |
| `(hint: (S a ...) (T b ...) "text")` | A help for a mismatch between these types |
| `(refuse: name "text")` | This name cannot be used in typed code |
| `(danger: name "text")` | This procedure or operation can break the types of a program. Typed code has to write it in `rg/danger`, and each use is reported, also in untyped code |
| `(message: key "text")` | The text of an error of the language itself |

An overload cannot choose between different procedures, since types do not exist at run time.

**A value or `#nil` is a `(Nullable T)`**, and that is the only form for now (user, 2027-01-01: "(Nullable T) for now, T? later as a reader trick"). `(Nullable (Nullable T))` is the same type as `(Nullable T)`, also if a
generic type makes it. The kernel has a rule for that, `subNested` in Lean.
The name is not `Optional`, since nothing is wrapped: an enum `(Option a)` could be added as a definition. Two things are open for `T?`:

- The test for a struct `Point` is called `Point?` too, so a reader that turns each `T?` into `(Nullable T)` would break `(Point? x)`. It has to know where a type stands, which a context-free reader does not.
- The macros of `scheme/typed` still write `T?` as `(? T)`. The checker refuses that and names the long form. All programs here use the long form (user, 2027-01-01: "rename them to Nullable T").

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

`same_program` checks for every conversion that it only builds its argument again, with the same parts at the same places, that it is total, and that no record type is open to untyped code. `checker/tests/features.rs` has hostile programs for both rules. A `Record` without fields is refused, since the value would not occur in its conversion.

**Proven in Lean** on 2027-01-01 (`LeaveOut.same_outcome` in [the proofs](../proofs/README.md)): with these two rules, and if no `match` is on a record, leaving the step out does not change how a program ends or what it
gives. Examples show that each of the two rules is needed. Not proven: that the rules of the kernel ensure these conditions in every step of an accepted program, and the same for conversions inside of a list or a procedure and for a
pair as a list. Those rely on `same_program` and on tests.

Limits: a procedure that returns its record has forgotten the other fields. Reading a field looks it up by name. `table-length` and `table-keys` see the hidden fields. Frozen plain tables as records, and a test that turns a record back into a struct, are not worked out.

### Vectors, boxes and tables

They are three `opaque:` types in `definitions/`. For the kernel, each is a data type with a field for each parameter. No program makes or reads that field: it only gives the type its behavior.

| | Who can write | Wider parts | Goes to untyped code |
|---|---|---|---|
| `(Table K V)`, `(Vector T)`, `(Box T)` | everyone who has it | no | only with `Any` in place of each parameter |
| `(FrozenTable K V)`, `(FrozenVector T)` | nobody | yes | if its parts can |
| `(ReadTable K V)`, `(ReadVector T)`, `(ReadBox T)` | others, through another type | yes | never |

The first two kinds are subtypes of the third, so a procedure that only reads takes both. `table-freeze!` gives a `FrozenTable`: it is the same table, and code that still has it as a `Table` gets an error when it writes.

Two things would be unsound:

- A `ReadTable` as an `Any`. It can be a `(Table Symbol Int)` that is still in use, and untyped code could write a string to it. That is why these types have `#:view`.
- A `Record` or a `struct:` as a `ReadTable`. A record can have a field that its type does not show, so looking up a key could give a value of another type.

`same_program` takes a read of a field in the source literally. Only the kernel knows that a value is a struct, and a strict table without the key raises an error.

### Enums

`checker/src/elab/enums.rs` needs nothing new from the kernel. For `(enum: Shape (Circle [r Int]) Empty)`:

- Each variant, such as `Shape:Circle`, is a struct. `Shape` is a data type with one constructor for each variant, whose only part is the variant. At run time that constructor does not exist.
- The conversion to `Shape`, the tests and what they say about a variable are forms of a definition file, which `define_enum` writes for each enum. The kernel checks them as it does for a library. Only the tests on an `Any` are trusted.
- A failed test rules out its variant. If one variant is left, the value is that one, by a definition that gets a proof from each failed test. This goes up to 64 variants, since the checks grow fast with their number.
- The definitions for the test of a variant are only made if the module uses the test. Each has a case for every variant, and most modules test few.
- With `#:symbols`, a constructor has no parts and stands for its symbol. A quoted symbol becomes one where the enum is expected.

`same_program` compares a `match` variant by variant: for each one, it follows the tests of the source that this variant passes.

The jump table of a large `match` arrives at the checker as a `match` whose patterns are tests (`Pattern::Test`). A module with 400 variants and a `match` on all of them takes about 0.15 s in a release build, and an empty one 0.07 s.

The translator of `ragwort-optimizer` reads a procedure without parameters that is called in one place at that call. `match` makes one for each arm before it tests anything, so its body could not use what the test says.

### Optional and rest parameters, and `case-lambda`

`checker/src/elab/clauses.rs` needs nothing new from the kernel either. `(define: (f [x Int] [y Int 10]) ...)` has the type `(-> (Int #:opt Int) Int)`. For the kernel, its value has one procedure for each number of
arguments, and a last one that gets the rest arguments as a list. When the program runs, there is only `f`.

- A call chooses the part by its number of arguments. The first clause that takes them runs, as in the runtime (`Dispatch` in `checker/src/term.rs`).
- The body of each clause is checked once. A part with fewer arguments works out the defaults from left to right and calls the whole procedure.
- Inside of the body, a rest parameter `[xs Int]` is a `(List Int)`.
- A procedure with several numbers of arguments can be used as one that takes fewer of them, as in `(map f xs)`.

The kernel cannot see that such a use still is the whole procedure. Take `f` with the type `(-> (Any #:opt Int) Any)`: as a `(-> (Any) Any)` it could become an `Any`, and untyped code could then pass it a string for the `Int`.
So a procedure only loses parts if its new type can never become an `Any`, or if the lost parts take anything. A type variable counts as an `Any`, since a caller can choose that. `Definitions::hides` is this rule, and
`same_program` checks it again. It is not in the Lean proofs.

Limits: in a real module, the type of a rest parameter is written `. #^(type Int) xs`, since `. [xs Int]` reads as two more parameters. A parameter that `set!` changes cannot stand next to a default that is no constant. A struct
field with such a procedure is never open to untyped code. A generic one cannot be in a list or a struct, as for other generic procedures.

### `guard`

The kernel has a rule for it: the raised value is an `Any`, and the body and the handler have one type. A clause such as `((string? e) e)` narrows `e` like any other test. Without a clause that fits, the value is raised again, which
fits every type. What `raise` takes has to fit `Any`, so a typed vector cannot be raised. The errors of the runtime are the exception, see `rg/danger` below.

### Effects

`effect.rg` has the types `(Effect Request Answer)` and `(Resume Answer Result)`, and the procedures of `scheme/effect`. `perform` and `make-effect` are definitions there, whose bodies use the steps of the kernel
(`kernel-perform`, `kernel-make-effect`). Only `handle` is a form that the elaborator knows, and the kernel's rule for it was there before.

- The type of the whole `handle` is the expected one, or that of its body. Each arm has to fit it, and its `k` returns it. If an arm returns another type than the body, write the type.
- `k` is a `(Resume Answer Result)`. It can be used as a procedure, but no procedure can be used as a `k`, since `effect/copy` and `effect/cancel` call it with a symbol.
- A second call of `k` is an error where one call can follow another. Calls in different branches are fine, and so is one in the body of a `guard` and one in its handler. Calls in a procedure count only within it, since
  nothing says when it runs. The runtime checks every call.
- Which effects a procedure performs is not in its type. Without a handler, `perform` raises `unhandled-effect`.
- A real module has what `handle` expands to. The translator knows it by the call of `%run`, a private procedure of the library that no other code can name.

### Several values

- `(Values Int String)` is the type of a result with two values, in programs and in these files: `(primitive: exact-integer-sqrt (-> (Int) (Values Int Int)))`. `(Values)` is no value, and `(Values T)` is just `T`.
- It is no type for a variable, an argument or a field. A type variable can stand for several values only in a procedure that passes on what another one returns, such as `dynamic-wind`. Its type shows that: the variable is only the result of procedures, and it is the result of the procedure itself too. If the code of such a procedure puts the result into a variable, the runtime raises an error.
- For the kernel, the values are one struct with a field for each, and `let-values` is a `match` on it (`elab/values.rs`). The struct does not exist at run time. Nothing in the kernel or the proofs changed.
- The result of untyped code is an `Any`, which can also be several values. `let-values` takes them as `Any`s, and the runtime raises an error if the number is wrong. For the kernel this is an operation from `Any` to `(Values Any Any)`, which is trusted. `same_program` only allows it right in a `let-values` with the same number of variables.
- A consumer can take the rest of the values of untyped code as a list: `(let-values (((a . rest) (untyped))) ...)`. The consumer has to be a `lambda`, a procedure that the module defines and never changes, or a library procedure such as `list`. The type of a parameter can leave out that it also takes other numbers of arguments, and the result for those can have another type. With such a consumer, or an untyped one, the whole call is one of untyped code, and its result is an `Any`. `same_program` checks this again.
- `define-values` is a `receive` with a `set!` for each variable, which has no value before. Reading it too early is an error when the program runs, as for a variable of `define`. The checker does not warn of it.
- `(define-values: ([q Int] r . #^(type Int) rest) ...)` has types, also at the top level. A plain `define-values` at the top level is untyped code, as a plain `define` is. Each `set!` has to fit the type.
- As a value, `values` has the type that is needed there, and so has `call-with-values`.
- A library procedure with a rest parameter can be a `(-> (#:rest Int) ...)`. Its type is added for each module that uses it as a value (`define_wholes`).

### `rg/danger` and `rg/unsafe`

| | `(rg/danger expr)` | `(rg/unsafe fast safe)` |
|---|---|---|
| What can go wrong | A value does not fit its type | The memory of the runtime is damaged |
| What is allowed inside | What a `danger:` names, such as `error-object-irritants` | Unsafe intrinsics |
| Who insists on it | This checker, in typed code | The expander of ragwort, in all code |

They are about different things, and neither allows what the other does. Neither turns a check of types off: everything inside has to have the right types, and both versions of an `rg/unsafe` the same one.

`optimizer/src/danger.rs` looks for dangerous operations in the expanded code of each module, typed or not. Untyped code matters, since it can catch the error of typed code. The places are in the report after the verdict,
unless no module has typed code. So a plain `ok` means that the types hold, if all modules of the program were checked and its unsafe code is right. `dangerous_places_are_reported` in `optimizer/tests/check.rs` tests this.

To this checker, an `rg/unsafe` is an `if` whose test nobody knows, so both versions are checked. It does not report them: wrong unsafe code can break anything, and looking for `rg/unsafe` in the source finds it.

An unsafe intrinsic has its type in `general.rg`, in the library `unsafe`. So far there is only `dummy-unsafe`, which returns its argument.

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
| 4 | Calls: generic ones of any rank, parameter types that depend on arguments, overloads, conversions | **Done:** `checker/tests/features.rs`, together with step 5 |
| 5 | `if`, narrowing, loops, `struct:`, `Record` | **Done:** `checker/tests/features.rs` runs all test programs through both elaborators. No program gets a worse verdict, and `a_record_never_becomes_an_any` and `a_record_has_no_field_that_can_change` test the rules of section 7 |
| 6 | `same_program` for the new elaborator | **Done:** `checker/src/elab/same_program.rs`. It writes both programs without types (`plain.rs`) and compares them. Its test makes about 16,000 wrong versions of 21 programs, and each is noticed |
| 7 | All test programs through both, then `ragwort-optimizer` uses the new one | **Done:** no program gets a worse verdict, with the checker's own front and with the real expander (`optimizer/tests/check.rs`). The older checker and its tests are gone since |
| 8 | Dependent types in programs: `total:`, and proofs from tests | Needs the number of a local variable in types, see below. Section 10 comes first: the same in definition files |
| 9 | Enums, vectors, tables, effects | Each is a file, with as little Rust as possible. **Done for enums, vectors, boxes, tables, optional and rest parameters, `case-lambda`, `guard` and effects:** `containers`, `enums`, `several_numbers_of_arguments`, `guards` and `effects` in `checker/tests/features.rs`, and the tests of the same names in `optimizer/tests/check.rs` |

One change is needed outside of the plugin, for step 8: in `[k (Below n)]`, the data of an expanded module names `n`, but does not say which variable of that name it is (`core_data.rs`, `docs/EXPANDED-MODULES.md`, `ragwort::host::expanded`).

## 9. What is known, and what is open

- All procedures of the libraries are in the files, and `checker/tests/libraries.rs` compares the names and the numbers of arguments with the sources. About 80 are `untyped:`, which means that they are an `Any`.
- All entries can be loaded for each check: 2,000 small procedures take the kernel about 130 ms with 50 or with 300 entries, and 72 ms without any.
- The definitions of ragwort's own files are checked by a test, and not in each run.
- Refused as not supported: `(down x)`, `struct:` in a definition file, a `total:` definition that calls itself, and quoted constants other than `'()`.
- Optional and rest arguments of a `primitive:` become an overload for each number of arguments, up to 8 and as many as a module needs.
- `'()` is a `Null`, which becomes a list where one is needed. `(cons 1 '())` without an expected type is a list.
- A call is tried again with the expected type and the common types if its arguments alone give no fitting type. Retries and conversions of parts have a limit for each definition.
- Loading all files takes about 20 ms in a release build. One session needs this once.
- The error object of a runtime fault has the values of the failed operation in `error-object-irritants`, as they are. So a `(Vector Int)` from a failed `vector-ref` can get to untyped code, which can write a string to it. The
  user wants to keep live values there, so this is not prevented but reported: see the next section.
- A program with `rg/danger` can have values that do not fit their types. So an optimizer must not remove a check of the runtime because of a type in such a program, or wrong types would become damaged memory.
- A future optimizer must not conclude from the type `Table` or `Vector` that a value can be written: `table-freeze!` freezes a table that other code still has as a `Table`, and a test on an `Any` gives a `Vector` for a frozen
  one too. It also must not expect a resumption to get only values of its type, since `effect/cancel` and `effect/copy` pass it a symbol.
- `(if x ...)` says in its first branch that a `(Nullable T)` is a `T`. In the second one it is `#nil`, unless a `T` can count as false too: `Bool`, `None`, `Any` and type variables. So `(and f (f 1))` is the result of `f` or `#nil`.
- *Open:* `apply` with a list, `assert-type`, `inst`, and a field of a struct whose name is computed. Only the older checker knew them, and nothing checked its work.
- *Open:* a constant such as `#(1 2)`. The data of an expanded module has its items, and the checker does not read them yet.
- *Open:* a `(List (Vector Int))` is no `(List (ReadVector Int))`. A conversion works on the value itself, not inside of a list or another container, as for records.
- *Open:* `#:symbols` works in the checker only. The `enum` of the runtime has no such form, so `enum:` of `scheme/typed` refuses it.
- *Open:* a struct inside of a list, a procedure or a `Nullable` does not become a record.
- *Open:* a field of a record with the name of a struct. The reader of expanded modules takes it for the struct.
- *Open:* an unnamed type variable is shown as `_` in errors.

## 10. Plan: dependent types in definition files, `type-of` and `assert-type`

**Step A is built, and nothing else of this.** The order is the user's wish of 2027-01-02: first the general rule and dependent types in these files, so that `type-of` needs no logic of its own.

### Step A: learn from computed tests (built)

If a test is computed from smaller tests, a branch learns each smaller answer that must have held. The elaborator writes the proofs (`checker/src/elab/learned.rs`), and the kernel checks them. Nothing in the kernel or in Lean changed.

```scheme
(let ((ok (and (int? x) (int? y)))) (if ok (+ x y) 0))   ; both are an Int in the first branch
```

- It goes from one simple test to the next. If only one answer can lead to the outcome, that answer holds, and what is left of the test gives the outcome. If both can, the answers that all ways share hold.
- The proofs come from a few lemmas about `if` that the kernel checks once (`checker/src/elab/cases.rs`).
- What a stored test such as `ok` says is found where the variable gets its value, and has a name there. So tests can be made of other stored tests to any depth.
- Each proof is an erased variable around the code, if the code uses it. `same_program` skips these.
- Missing a fact is no error: the branch then knows less. The search stops after 20,000 steps, since a test can have exponentially many ways. Other misses are rare: a stored test only remembers answers that narrow a variable.
- `checker/tests/computed_tests.rs` compares 800 random branches with all ways in which the parts of their tests can turn out. In a longer run with 23,200 branches, none knew too much, and 99.5% of what holds was found.
- Time in a release build: 0.14 s for an `and` with 150 tests, 0.03 s for 40 stored tests that are made of each other.

### Step B: dependent types and dependent pairs

```scheme
(define-type (Payload [kind Symbol])
  (if (eq? kind 'count) Int (if (eq? kind 'name) String Any)))
(enum: Message (MakeMessage [kind Symbol] [data (Payload kind)]))
```

| Feature | Today |
|---|---|
| Later parameter types that use earlier arguments, `(= a b)`, `(Where ...)` | Supported |
| A field whose type mentions an earlier field | The code allows it, without a test |
| `if` inside of a type | Missing |
| A field that uses a type function, as `(Payload kind)` | Missing. A declaration cannot mention definitions, so the elaborator has to write their bodies there |
| A test that simplifies a type: once `kind` is `'count`, `(Payload kind)` is `Int` | Missing. The kernel has the step (`cast`), and the elaborator has to write it, for the type of a value and for the expected type |

- `eq?`, `eqv?` and `equal?` on two symbols become something that types can compute. The kernel has the operation (`Prim::Same`).
- **The kernel needs a small rule:** if the test `(eq? a b)` on two symbols gave `#t`, then `a = b`. It has this rule for numbers only (`equalOfTest`). Without the equation, a true `(eq? kind 'name)` does not say that `kind` is not `'count`, so a type with three or more cases stays as it is. The rule comes first in Lean, with its proof, and then in Rust.
- A mutable field cannot be mentioned in a type, since the type could change after the test. The kernel refuses this already.

### Step C: `type-of` is a definition

```scheme
(total: (type-of/any [x Any]) -> Symbol
  (if (number? x) 'number (if (string? x) 'string ...)))
```

Step A then narrows `x` after `(eq? (type-of x) 'string)`, also if a variable holds the kind, as in `match`. No code of the checker mentions `type-of`. This step does not need the new rule.

- A value that cannot be an `Any`, such as a `(Vector Int)`, keeps the type that `type-of` has today and learns nothing. Rewriting the test into `(string? x)` would refuse such programs, which are accepted now.
- The symbols are coarse: `'number` gives a `Number`, `'table` a `(Table Any Any)` and `'pair` a `(Pair Any Any)`. `int?` and the test of a struct are still needed.
- `type-of` is not made from a dependent pair of a symbol and a value. For the kernel, an `Any` becomes a `(Pair Any Any)` only by a program, so types could not compute with such a pair.
- `case` becomes `(equal? t 'string)` for a clause with one name, as `match` does it. That is a change in the expander of ragwort. A clause with several names works and teaches nothing.

### Step D: `assert-type`

A macro of `scheme/typed`, which the checker sees as an ordinary `if`:

```scheme
(assert-type Int e)
(the Int (let ((t e)) (if (int? t) t (rg/intr wrong-type 'assert-type t 'Int))))
```

- A table in the macro has the tests of the built-in types, and any other type `Point` uses `Point?`. `(Nullable T)` also lets `#nil` pass. A wrong test in the table is no hole, since the checker then refuses the program. A test compares the table with these files.
- `(assert-type (List Int) x)` is refused for an `Any`, since `list?` does not say what is in the list: use `(List Any)` and check each item. Without the checker, it only tests `list?` at run time.
- A procedure type is refused, since no test can tell.
- `Term::Assert` in the checker goes away.

### Tests

- **Wrong programs are refused:** `data` used as an `Int` without a test or after another test, and a message whose data does not fit its `kind`.
- **`type-of`** is compared with the runtime by `optimizer/tests/definitions.rs`, as each definition is. The value of a host (`external`) cannot be made there.
- **Speed** is measured after step C, since `type-of` has about 27 cases and a large `case` asks for many of them.

After this, step 8 gives the same features to programs.
