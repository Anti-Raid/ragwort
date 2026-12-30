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
| `Real` | Which values of the machine stand for which terms, for `Any` |
| `Model` | What each type means: its terms, and the values that stand for them |
| `Consistent` | Each rule respects those meanings, so nothing proves `False` |
| `Erase` | Removing types and proofs |
| `Run` | A machine that runs erased programs, with errors, effects and `call/cc` |
| `NeverWrong` | Running what each rule accepts does not go wrong |
| `Safety` | The promises S1 to S3 of the plan |
| `Attacks` | Attacks that the rules refuse |
| `Examples` | Test runs of the machine, and a program that the rules accept |
| `Status` | Which theorems are proven. The build fails if this list is wrong |

## What is proven

- Substitution behaves as expected (`subst_subst`, `inst_subst`).
- The order in which types are evaluated does not matter (`Par.diamond`), so equal terms have a common result (`Equal.join`). Types of
  different form are never equal: `Int` is not `String` or a function type, and no `Type` is its own type.
- No total term proves `False`, in modules without data types and definitions (`no_proof_of_false_plain`). Every other rule in `Rules` is
  covered. Programs may occur, but the proof says nothing about what they do.
- Accepted programs never use a value against its type and never read anything erased (`never_wrong_plain`). This covers functions, `let`,
  `if`, narrowing, subtyping, `Any` and calls of untyped values, `assert`, `raise`, `guard` and `call/cc`. It does not cover data types,
  definitions, assigned variables, `letrec`, boxes and effects.
- Total functions do not enter `Any` as total (`total_not_safe`, for functions without parameters).
- The use counts of the rules are exactly those of the erased program (`counted_of_ok`).
- What is not used at run time does not occur in the erased program (`unused_of_ok`).
- The rules refuse: using a variable too often, reading an erased variable, leaving out an argument, a total read of an assigned or
  `letrec` variable, a total `perform`, a type as a run-time value, a data type to the left of a total arrow in its own field, a missing
  `match` arm, and a total `match` on data with mutable fields.
- The rules accept `inc`, which narrows an `Any` with `int?`, and `area`, which matches on an enum. The declaration of the enum is valid.

## What is not proven

- `never_wrong`: accepted programs never use a value against its type, now also with everything that `never_wrong_plain` leaves out.
- `no_proof_of_false`: no total term proves `False`, now also with data types and definitions.

Assigned variables, `letrec` and boxes need statements about the heap, and effects need statements about handlers.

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
