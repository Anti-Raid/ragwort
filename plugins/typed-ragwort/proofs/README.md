# The rules of typed ragwort, in Lean

This project states the kernel rules of [EXP-LAMBDA-KERNEL.md](../docs/EXP-LAMBDA-KERNEL.md) so that Lean can check
claims about them. If this project and the plan disagree, `Typekernel/TypedEquality.lean` is right.

It says nothing about the Rust code of the kernel. It uses only Lean itself, and no part of ragwort needs it to build.

```sh
~/.elan/bin/lake build
```

| File | Contents |
|---|---|
| `Count` | Use counts and their laws |
| `Numbers` | Integers, ratios, floats and complex numbers, and the laws of the exact ones |
| `Syntax` | Terms, renaming and substitution |
| `Arithmetic` | The table of `+`, `-`, `*`, `/`, `<` and `=`: which numbers they take and give |
| `Rules` | What the typing rules use: contexts, data types, fields and `match` arms |
| `TypedEquality` | **The typing rules**, with an equality that knows types |
| `Reduce` | Evaluation of types, and that its order does not matter |
| `Terms` | Facts about evaluation, arguments, function types and data types |
| `Machine` | What it means that a run does not go wrong |
| `Values` | What tests see of a value, and how many arguments it takes |
| `Erase` | Removing types and proofs |
| `Run` | A machine that runs erased programs, with errors, effects and `call/cc` |
| `LeaveOut` | Conversions to records that are left out of the program that runs |
| `Modules` | Definitions, and both results for whole modules |
| `Untyped` | An untyped language, and that all its programs are accepted |
| `NumberExamples` | Examples with numbers |
| `InTypes` | What is accepted at run time is accepted in types |
| `Sums`, `SumsSound` | Terms with `+`, `-` and `*` that are the same after multiplying out are equal |
| `SizedLists` | Lists with their length in the type |
| `Append` | `append` with the lengths in its type |
| `Checker` | A checker that runs, for the total part. It returns the proof of `Ok` with its answer |
| `Sexpr`, `Script`, `ScriptExamples` | Proofs as text, see below |
| `LocalState` | `set!` on local variables, translated to total code |
| `CheckedConstructors` | Constructors that check each field, which untyped code may use |
| `Safety` | What enters `Any` |
| `Attacks` | Attacks that the rules refuse |
| `Examples` | Test runs of the machine, and a program that the rules accept |
| `Containers` | Lists, pairs, vectors and tables, as ordinary declarations |
| `Functions` | `case-lambda`, optional and rest arguments, several results |
| `Variants` | Single variants of an enum, and enums of symbols |
| `Cleanup` | `after` thunks |
| `Total` | `length` and `sum-to`, which call themselves |
| `Conversions` | What needs no rule: rebuilt structs, pairs as lists, open levels and modes |
| `Answers` | An effect whose answer has a type that depends on the request |
| `Limits` | Closed terms have results, and terms that assume something false need not |
| `Relations` | The model of the rules: a type says which terms are equal, and not only which terms belong to it |
| `Twins`, `Levels` | When two types have the same structure |
| `RelationRules`, `RelationData`, `RelationRecursion`, `RelationSound` | Each rule respects that model |
| `RelationDeclared` | Accepted data types are right, so nothing proves `False` |
| `TypesSame` | Equal values make equal types |
| `Live/` | The same for running programs, up to `Live/Declared.lean` with `Live.never_wrong` |
| `Counts` | The use counts of the rules are those of the erased program |
| `Check` | A tactic that checks simple types in the examples |
| `Explained` | Which types the proof can explain |
| `Compare` | **How the kernel compares two terms**: a function with a limit, which runs |
| `Compared` | Its first stage, which only evaluates, is right |
| `Tracked`, `TrackedEval` | What is known about the types inside of a term, also after evaluation |
| `TrackedSteps` | Each step that the second stage takes keeps the types (`eval_tracked`) |
| `TwinLevels`, `CompareSound`, `CompareRight` | Its second stage, which looks at types, is right (`equalAt_right`) |
| `CompareExamples` | What it finds, what it refuses, and which equal terms it does not find |
| `SameTerms` | `f` is `(lambda (x) (f x))`, and `p` is `(Vec2 (Vec2-x p) (Vec2-y p))` |
| `Export` | The proven examples as text, for the tests of the Rust kernel |
| `Status` | Which theorems are proven. The build fails if this list is wrong |

## What is proven

The names below are in the namespace `Typekernel.Core`, except for those about evaluation.

- **Equality knows types.** `f` is equal to `(lambda (x) (f x))` (`wrapped_same`), also as a test (`choose_same`) and below a binder
  (`below_binder`). A struct without mutable fields is equal to itself built again from its fields (`vec2_same`, `pair_same`). Equal terms can
  replace each other everywhere, also in types. Two equal closed terms of a basic type have the same result (`same_result`), so functions with
  different results stay different (`different`).
- **The kernel's comparison can be trusted.** `equalAt` is a function that runs. If it says that two checked terms are equal, they are
  (`equalAt_right`), whatever the limit is. The rule `compared` lets a derivation use its answer, and S1 to S3 cover that rule too. It never
  mixes up `(lambda (x) x)` and `(lambda (x) 0)` (`never_mixed_up`).
- `(the B t)` is `t` with its type written on it. The elaborator writes one on each `if`, `match` and recursive function. Then the comparison knows the type
  of `((if b f g) h)`, too (`chosen_compared`).
- Substitution behaves as expected (`subst_subst`, `inst_subst`).
- The order in which types are evaluated does not matter (`Par.diamond`), so equal terms have a common result (`Equal.join`). Types of
  different form are never equal: `Int` is not `String` or a function type, and no `Type` is its own type.
- **S2:** no total term proves `False` (`no_proof_of_false`), in every module whose declarations are accepted (`Accepted`). Programs may
  occur, but the proof says nothing about what they do.
- **S1, S3:** accepted programs never use a value against its type and never read anything erased (`Live.never_wrong`), in the same modules. This
  covers every rule in `TypedEquality`: functions, `let`, `letrec`, `set!`, boxes, `if`, narrowing, subtyping, `Any` and calls of untyped values,
  `assert`, `raise`, `guard`, `call/cc`, effects with handlers, and data types with `match`, reading and writing fields, and the test `S?`.
- Data types may be generic and may contain themselves: directly, below other types, in mutable fields and boxes, in callbacks, and in the
  result of a total function (`followed_never_wrong`). Types may refer to each other (`firstOfFolder_never_wrong`).
- The same holds for whole modules (`never_wrong_module`, `no_proof_of_false_module`). A module is a chain of `let`s, so a definition sees only
  the earlier ones and cannot prove `False` by naming itself (`no_circular_proof`). Functions that call each other are declared first
  (`parity_never_wrong`). Types know the values of total definitions (`counting_ok`). `no_proof_of_false_module` is about modules in which no
  definition has to run first, since a definition of type `Never` proves `False` to code that never runs.
- A handler can keep the rest of the body as `k`, use it later below other work, use it twice (an ordinary error) or drop it
  (`resuming_never_wrong`, `twice_never_wrong`, `leaving_never_wrong`). An effect without a handler is an ordinary error
  (`unhandled_never_wrong`).
- `effect/copy` gives a second continuation that works once as well (`bothWays_never_wrong`). It takes a `resumption`, which only a handler
  makes, and not any function (`function_not_resumption`).
- **Untyped code cannot break typed code** (`untyped_never_wrong`). `Code` is an untyped language with functions, `set!`, boxes, reading and
  writing fields, errors, `call/cc` and effects. All its programs are accepted (`embed_ok`), also when they use the exports of a typed
  module (`exports_never_wrong`). Host functions are such programs. Coroutines are one too (`coroutine_never_wrong`).
- **Arithmetic has the types that its table says** (`NumOp.eval_gives`), for integers of any size, ratios, floats and complex numbers. `Int + Int` gives an
  `Int` or an overflow error, or a `BigInt` and never an error (`NumOp.exact_small`). Typed code computes the same numbers as untyped code
  (`NumOp.number_exact`, `NumOp.number_float`, `NumOp.fixed_exact`). `(* 0 1.5)` is an exact 0, so its type is `Number` (`zero_stays_exact`).
- **`set!` on local variables can be translated away**, so a total function may use it. For a small language with two `Int` variables, `if` and nested loops,
  the version with `set!` and the total one always end in the same way, also with the same overflow errors (`LocalState.same_outcome`). The rules accept
  the translation as total (`LocalState.pure_accepted`).
- **A type can hold the length of a list**, as `{xs : (List Int) | (= (length xs) n)}` for any `n` (`sized_ok`, `three_sized`). `first` takes only lists that
  are not empty, and has no check (`first_never_wrong`).
- **Sums are equal if they have the same parts**, in any order (`sameSums`, `same_literal`): `1 + n` is `n + 1` for an unknown `n`. With that, `append` has the type
  "a list of `m` elements and a list of `n` elements give a list of `m + n` elements", for each type of the elements (`Sized.append_accepted`, `Sized.append_never_wrong`). Products are multiplied out
  (`value_times`), so `(* m (+ n 1))` is `(+ (* m n) m)`. Above a limit (`mostParts`) a product stays as it is.
  The comparison evaluates the parts first, and compares parts that are written differently like any two terms, so `(length (Cons 5 xs))` is `(+ (length xs) 1)` (`sameSum_counts`).
- **A test `(= a b)` for `Int`s and the equality of `a` and `b` can be exchanged** (`equalOfTest`, `testOfEqual`).
- Untyped code may build values of a `struct:` with a constructor that checks each field (`checkedConstructor_ok`, `constructors_never_wrong`). A wrong
  field is an ordinary error. The fields can be basic types, other structs, `Any`, and each of these or `#nil`. A field with a function
  accepts any function, and each call checks the result (`toTyped_ok`, `toStored_ok`, `handlers_never_wrong`).
- A type that claims to be safe for `Any` has only safe parts (`safe_data`). The rule missed the arguments of generic types at first. A
  struct with a field `(Wrap (=> (Int) Int))` was accepted, and untyped code could call the function with a string (`leaked`). It is
  refused now (`leak_refused`).
- Untyped code can freeze a struct, after which a typed write is an ordinary error (`writeFrozen_never_wrong`).
- **Total functions may call themselves** (`fix_member`, `Live.fix_real`), on parts of a value or on smaller numbers that are not below 0. `length` works for each type of elements (`listLength_accepted`), and the test in `sum-to` is its proof
  (`sumTo_accepted`). A call with the same argument is refused (`not_smaller`).
- The type of an answer may depend on the request (`asked_never_wrong`).
- A closed total term has a result (`closed_ends`, `closed_data_ends`).
- A struct is equal to the same struct put together again from its fields (`rebuilt_accepted`, for pairs of basic types).
- **Most of the language is defined and not built in.** Containers (`containers_good`), forms of functions (`functions_good`), single variants
  (`sideOf_never_wrong`), enums of symbols (`blue_ok`, `green_refused`) and clean-up steps (`withAfter_accepted`) are declarations and
  programs. The kernel has no rule of their own for them.
- Untyped code may use a `(Vector Any)`, a `(Table Any Any)` and a `(FrozenVector Int)`, but no `(Vector Int)` (`anyVector_safe`,
  `anyTable_safe`, `frozenInts_safe`, `ints_refused`). After `(list? x)`, an `Any` is a `(List Any)`, and so on (`narrowed`).
- A `(Nullable (Nullable A))` is a `(Nullable A)` (the rule `subNested`).
- A `(List Int)` is a `(List Number)` in programs (`ints_wider`, `Live.similar_widens`). A vector is not (`covariantVector_refused`).
- An operation of the runtime on basic types, such as `string-append` or `sin`, has one rule. Its signature is trusted (`Prim.host`).
- Untyped code may copy a struct, and the copy is right for the same types (`Live.copyTable_real`).
- A proof that `a = b` turns a value of type `P a` into one of type `P b` (the rule `cast`).
- Total functions do not enter `Any` as total (`total_not_safe`, for functions without parameters).
- **A conversion of a struct to a record can be left out** (`LeaveOut.same_outcome`). The kernel checks a program that builds the record from fields of the
  struct, and the program that runs passes the struct itself. Both end in the same way and with the same result, or neither ends. This is for the whole
  machine, with `set!`, effects and `call/cc`. It has conditions, see below. Without them it is wrong: untyped code would see a field that the record hides
  (`hidden_field_seen`), and a field that changes would change the record (`changed_field_seen`).
- The use counts of the rules are exactly those of the erased program (`counted_of_ok`).
- What is not used at run time does not occur in the erased program (`unused_of_ok`).
- Total code can tell boxes apart (`sameBoxFn_accepted`), and types and running programs agree about it (`twoBoxes_never_wrong`).
- The rules refuse: writing the address of a box, using a variable too often, reading an erased variable, leaving out an argument, a total
  read of an assigned or `letrec` variable, a total `perform`, a type as a run-time value, a data type to the left of a total arrow in its own field, a missing
  `match` arm, and a total `match` on data with mutable fields.
- The rules accept `countdown`, which calls itself, and `assignX`, which uses `set!`. The proof about programs covers both.
- The rules accept `inc`, which narrows an `Any` with `int?`, `area`, which matches on an enum, `areaAny`, which first tests an `Any` with
  `Shape?`, and `firstOfPair`, which reads a field of a generic struct. The proof about programs covers the last three.
- `lengthOf3`, which counts a list with a function that calls itself, and `firstChild`, which looks into a tree with a list of children,
  never go wrong.
- `clickWidget`, which calls a callback that takes its own widget, `clickButton`, which first replaces the callback, and `ownParent`, whose
  mutable field holds the value itself, never go wrong. Neither does `clickAgain`, whose callback calls itself forever through the mutable
  field.
- `Accepted` refuses a type that takes itself in a total function (`bad_refused`), also inside of another type (`hidden_refused`) or
  through another type of its group (`group_refused`), a parameter that wrongly claims to be used positively (`pred_not_positive`), a type for
  `Any` with a mutable field that is not an `Any` (`open_refused`), and a type that mentions a field which contains the type itself
  (`chain_refused`). Lean refuses the last one too.

## What is not proven

No theorem is missing a proof for the rules that are here. A new promise without one goes into the list `missing` of `Status`, and **nothing may
rely on it**. Not stated here at all:

- That comparing two types always ends. It does not: with a proof of something false as an argument, a term can evaluate in a circle
  (`loop_accepted`, `loop_circle`). `equalAt` has a limit on the depth.
- That `equalAt` finds each equality of the rules. It does not, see `CompareExamples`. It then refuses a correct program.
- How long `equalAt` takes. Without a memory for compared pairs, the time can double with each level of two different terms.
- Anything about the Rust code, or about the rules that the next section lists.
- That each accepted program meets the conditions of `LeaveOut.same_outcome` (`LeaveOut.Obeys`): each conversion reads only fields that cannot change, and no
  untyped operation or `match` gets a record. The rules are made for it: reading a mutable field is not total, and a record type is not open to untyped code.
  But the proof of `Live.never_wrong` only says that nothing goes wrong, and would have to say this for each step too. The theorem also assumes that an
  operation of the host gives the same in both runs (`LeaveOut.HostSame`).
- The same for other conversions: a pair as a list, a list of structs as a list of records, and a procedure on records as one on structs.
- That the runtime finds a field of a record by its name. In `LeaveOut`, a record has each field at the same place as the struct.
- That the native vectors, tables, lists and calls of the runtime behave like the definitions here. Tests have to compare them.
- That an operation of the runtime gives a result of the type in its signature.
- That the Rust code for numbers gives the results of `Numbers`. On 2026-12-31, 180,000 random cases of all kinds of numbers gave the same, to the
  last bit.
- The translation of `set!` for more than the small language of `LocalState`: any number of variables of any type, `match`, and loops over a list. The
  elaborator also uses functions for the code after an `if`, where `LocalState` repeats that code in both branches.
- That an `Int` at run time has 63 bits. The rule `lit` takes any number, while `+` in the machine raises an error for a result that is too large. The
  Rust kernel has to refuse a larger literal in code that runs.

A value of a recursive type is built by finitely many constructors, and that is part of its meaning (`Within`). The number of constructors
inside of each other gets smaller with each call, so recursion ends.

Untyped code must not get the type of a `struct:`: with `make-typed-table` it could build a value with wrong fields. `forged` in `Examples`
shows what happens then. It is proven that a constructor which checks each field is safe (`constructors_never_wrong`), but not that the runtime
has no other way. That is a condition on the runtime (Gate A in the plan), and so is that Rust does no more with values than `Code` can.

In the proofs, a box is the term `address n`, so `eq?` on boxes can be total. The kernel must refuse programs that contain an address
(`no_address`). A total `eq?` on functions would be wrong, since functions with equal code are equal in types.

## Rules of stage 1 that are missing here

- Struct equality by fields for structs with mutable fields. Two such structs can be different objects, so it would be wrong.
- `(Pair a (List a))` as a `(List a)` without a conversion. `pairToList` converts it.
- Recursion on the result of a function that is a field, as in `(Node [next (=> (Bool) Choice)])`.
- `such` takes a test. A condition that is any statement comes with stage 3.

## Differences from the source language

- A variant without fields is a call without arguments here (`(Shape:Empty)`), while the source names a value.
- A definition is a variable of the outermost scope, while the kernel gives it a name. A data type cannot mention definitions.
- The elaborator picks the clause of a `case-lambda` and makes the list of the rest arguments. The source does neither.
- `letrec` with several variables is `declare` for each variable, and then assignments.
- Each `match` arm and each branch of an `if` has a parameter for its proof, which erasure turns into a hole.

The step that compares the erased program with the source has to know both.

## Changing a rule

1. Change `TypedEquality`, and `Run` if programs behave differently. Change `Compare` if the kernel shall find new equalities.
2. Repair the proofs that fail. If one cannot be repaired, the rule or the claim is wrong.
3. Add the attack that made the change necessary to `Attacks`.
4. Update the plan, then the Rust kernel.
5. If an example in `Export` changed, the build says that `examples/programs.txt` is old. Write it again with
   `lake env lean --run ExportPrograms.lean examples/programs.txt`, and run the tests of `plugins/typed-ragwort/kernel`.

## Proofs as text

`examples/*.scm` are proofs as S-expressions, which each build checks. To check another file:

    lake env lean --run CheckFile.lean my-proof.scm

```scheme
(total: (length [a Type #:erased] [xs (List a) #:smaller]) Int
  (match [h xs]
    [(Nil) 0]
    [(Cons x rest) (+ 1 (length a rest (by h)))]))
(theorem: (grid [rows Int] [cols Int]) (= (* (+ rows 1) cols) (+ (* rows cols) cols)) refl)
(run (length Int (list Int 7 8 9)) 3)
```

| Form | Meaning |
|---|---|
| `(total: (f [x A] ...) B e)`, `(define: x A e)` | A total function, and a value |
| `(theorem: (f [x A] ...) P e)`, `(theorem: f P e)` | A proof `e` of the statement `P` |
| `(define-type T A)`, `(define-type (T [x A] ...) B)` | A type |
| `[x A #:erased]`, `[x A #:once]` | Counts of a parameter |
| `[x A #:smaller]` | This parameter gets smaller when the function calls itself. Each such call takes one more argument, the proof of that |
| `(equal a b)`, `(not-equal a b)` | What the kernel finds equal |
| `(run e v)` | Accepts `e`, runs it, and expects the literal `v` |
| `(refused c)` | Expects that `c` is refused |
| `(=> ([x A] ...) B)`, `(-> (A ...) B)`, `(forall ([x A] ...) P)` | Types of total functions and of programs, and statements |
| `(Where [x A] test)`, `(= a b)`, `(= A a b)` | The values that pass a test, and the statement that two terms are equal |
| `(=? a b)`, `<`, `+`, `-`, `*`, `int?`, `string?` | Tests and operations for `Int`, and tests for `Any` |
| `(lambda ([x A]) e)`, `(let ([x e]) e)`, `(list A e ...)`, `(first p)`, `(second p)` | As usual |
| `(if [h test] a b)`, `(match [h v] [(Nil) a] [(Cons x xs) b])` | `h` is the proof of what the test gave, or of what `v` is. Its name starts with `h`, and it can be left out |
| `(the A e)`, `(as A e)` | `e` with its type written on it, and `e` as a value of a wider type |
| `(as A e q)` | `e` as a value of a narrower type. `q` proves that it passes the test |
| `(replace [x B] q e)` | `q` proves `a = b`, and `e` has the type `B` for `x = a`. The result has it for `x = b` |
| `(by q)` | What follows from `q`: that a part is smaller, that a value of a `Where` type passes its test, or that a test `=?` and `=` say the same |
| `refl`, `(absurd A q)` | The proof of `a = a`, and anything from a proof of `False` |

- Nothing is inferred. Types of elements are written out, as in `(Cons Int 1 (Nil Int))`.
- The only data types are `List` and `Pair`. Programs with effects, `set!`, boxes and mutable fields are not supported.
- In messages, `v0` is the innermost variable, `v1` the next one, and so on.
- The reader and the names are not trusted: the checker sees only the resulting term. What a statement says still depends on them, so read the statement and not only the word "accepted".
