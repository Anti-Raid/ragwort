# The rules of typed ragwort, in Lean

This project states the kernel rules of [EXP-LAMBDA-KERNEL.md](../../docs/typed-ragwort/EXP-LAMBDA-KERNEL.md) so that Lean can check
claims about them. If this project and the plan disagree, `Typekernel/Rules.lean` is right.

It says nothing about the Rust code of the kernel. It uses only Lean itself, and no part of ragwort needs it to build.

```sh
~/.elan/bin/lake build
```

| File | Contents |
|---|---|
| `Count` | Use counts and their laws |
| `Syntax` | Terms, renaming and substitution |
| `Rules` | The typing rules |
| `Reduce` | Evaluation of types, and that its order does not matter |
| `Values` | What tests see of a value, and how many arguments it takes |
| `Real` | Which values of the machine stand for which terms, for `Any` |
| `Model` | What each type means: its terms, and the values that stand for them |
| `Types` | Types of a sort, function types and the types of the primitives |
| `Data` | What constructors, `match` arms and fields mean |
| `Consistent` | Each rule respects those meanings |
| `Declared` | Accepted data types are right, so nothing proves `False` |
| `Erase` | Removing types and proofs |
| `Run` | A machine that runs erased programs, with errors, effects and `call/cc` |
| `Heap` | When a heap and the fields of data are right |
| `Running` | What it means that running a term does not go wrong |
| `Primitives` | Each primitive gives a value of its type |
| `RunData` | The steps of `match`, fields and the test `S?` |
| `NeverWrong` | Running what each rule accepts does not go wrong |
| `Safety` | The promises S1 to S3 of the plan |
| `Attacks` | Attacks that the rules refuse |
| `Examples` | Test runs of the machine, and a program that the rules accept |
| `Status` | Which theorems are proven. The build fails if this list is wrong |

## What is proven

- Substitution behaves as expected (`subst_subst`, `inst_subst`).
- The order in which types are evaluated does not matter (`Par.diamond`), so equal terms have a common result (`Equal.join`). Types of
  different form are never equal: `Int` is not `String` or a function type, and no `Type` is its own type.
- No total term proves `False` (`no_proof_of_false_plain`), in modules without definitions whose data types are simple (`Module.Simple`):
  they do not contain themselves and have no mutable fields. Generic types are included. Every other rule in `Rules` is
  covered. Programs may occur, but the proof says nothing about what they do.
- Accepted programs never use a value against its type and never read anything erased (`never_wrong_plain`). This covers functions, `let`,
  `letrec`, `set!`, boxes, `if`, narrowing, subtyping, `Any` and calls of untyped values, `assert`, `raise`, `guard`, `call/cc`, and
  simple data types with `match`, fields and the test `S?`. It does not cover other data types, definitions and effects.
- Total functions do not enter `Any` as total (`total_not_safe`, for functions without parameters).
- The use counts of the rules are exactly those of the erased program (`counted_of_ok`).
- What is not used at run time does not occur in the erased program (`unused_of_ok`).
- Total code can tell boxes apart (`sameBoxFn_accepted`), and types and running programs agree about it (`twoBoxes_never_wrong`).
- The rules refuse: writing the address of a box, using a variable too often, reading an erased variable, leaving out an argument, a total
  read of an assigned or `letrec` variable, a total `perform`, a type as a run-time value, a data type to the left of a total arrow in its own field, a missing
  `match` arm, and a total `match` on data with mutable fields.
- The rules accept `countdown`, which calls itself, and `assignX`, which uses `set!`. The proof about programs covers both.
- The rules accept `inc`, which narrows an `Any` with `int?`, `area`, which matches on an enum, `areaAny`, which first tests an `Any` with
  `Shape?`, and `firstOfPair`, which reads a field of a generic struct. The proof about programs covers the last three.
- `Module.Simple` refuses a type that contains itself (`num_not_simple`).

## What is not proven

- `never_wrong`: accepted programs never use a value against its type, now also with everything that `never_wrong_plain` leaves out.
- `no_proof_of_false`: no total term proves `False`, now also with all data types and definitions.

Types such as lists need meanings for types that mention themselves, and effects need statements about handlers.

`Module.Good` checks a declaration in the module that already contains it, which goes in a circle. `Module.Simple` checks it with the
earlier types only, and `Good` has to become like that when it covers types that contain themselves.

`Any` promises nothing about the fields of a type with parameters. No rule reads them from an `Any`.

In the proofs, a box is the term `address n`, so `eq?` on boxes can be total. The kernel must refuse programs that contain an address
(`no_address`). A total `eq?` on functions would be wrong, since functions with equal code are equal in types.

The results about equality assume a module without definitions, like `never_wrong` itself.

These are `sorry` in `Safety`. **Nothing may rely on them, and the compiler may not trust types before `never_wrong` is proven.**

## Rules of stage 1 that are missing here

- Data: the type of a single variant (`E:V`), a type below another data type in its own fields (a tree with a list of trees), types that
  refer to each other, `(List Int) ≤ (List Number)`, `#:symbols` enums, and the equality of a struct with its fields put together again.
- Optional and rest parameters, `case-lambda`, several values.
- `letrec` with several variables.
- Module rules for untyped code and exports, and levels that a definition leaves open.
- Equality of `f` and `λx. (f x)`.
- Most types and primitives: `Rules` has one or two of each sort.

## Differences from the source language

- A variant without fields is a call without arguments here (`(Shape:Empty)`), while the source names a value.
- Each `match` arm and each branch of an `if` has a parameter for its proof, which erasure turns into a hole.

The step that compares the erased program with the source has to know both.

## Changing a rule

1. Change `Rules`, and `Run` if programs behave differently.
2. Repair the proofs that fail. If one cannot be repaired, the rule or the claim is wrong.
3. Add the attack that made the change necessary to `Attacks`.
4. Update the plan, then the Rust kernel.
