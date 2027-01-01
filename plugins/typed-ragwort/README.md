# Typed ragwort

Types for ragwort, as a plugin: ragwort itself does not know of them. It runs typed code as if it had no types, and `ragwort-optimizer` checks the types.

| Folder | What it is |
| --- | --- |
| `optimizer` | The program. It lets the normal runtime expand a module and gives the code to the checker. |
| `checker` | Finds the types, and writes a program for the kernel. |
| `definitions` | What the checker knows about ragwort's libraries: their types, which tests say what, and the texts of errors. See [DEFINITION-FILES.md](docs/DEFINITION-FILES.md). |
| `kernel` | Confirms the types. It is small, and its rules are proven to be sound. |
| `proofs` | The proofs, in Lean. |
| `docs` | [SPEC.md](docs/SPEC.md) has the rules, [EXAMPLES.md](docs/EXAMPLES.md) shows them, and [EXP-LAMBDA-KERNEL.md](docs/EXP-LAMBDA-KERNEL.md) is the plan. `drafts` has older designs. |

The syntax is in ragwort's library `scheme/typed`, whose macros leave the types in syntax properties.

## Check a module

```scheme
; main.rg
(require scheme scheme/typed shapes)
(define: (area [p Point]) -> Int (* p.x p.y))
```

```sh
scripts/build-wasm-gc.sh       # once, in the root of the repository
cd plugins/typed-ragwort
cargo run --release -p ragwort-optimizer -- check shapes=shapes.rg main.rg
```

Give each module that `main.rg` requires as `name=path`, in the order in which they require each other. They are checked too. Then they run, in the runtime's sandbox, since their macros can be
needed. `main.rg` does not run.

| Output | Meaning |
| --- | --- |
| `main.rg: ok` | The kernel confirmed the types. |
| `main.rg: no mistakes found, but some of it was not checked` | The next lines are the parts that the checker does not know yet, such as functions with several values. |
| `main.rg: ok, no typed code` | Nothing is typed here, and nothing breaks the types of other modules. |
| `main.rg: the types do not hold if these places break them:` | The next lines are places with an operation such as `error-object-irritants`, which can give a typed value to code that breaks its type. They are allowed, and up to you to check. |
| `main.rg:3:31: ...` | A mistake, or something that the checker cannot read yet. |

The exit code is 0 if all is right, 1 if not, and 2 if a file is missing or the runtime failed.

The first run compiles the runtime to machine code and keeps it in your cache folder, `~/Library/Caches/ragwort-optimizer` on a Mac and `~/.cache/ragwort-optimizer` on Linux. Later runs start in under
0.1 s. The file is only used for exactly this runtime, and only if nobody else can write it. `--no-cache` turns this off, and you can delete the file at any time.

## What is missing

- Types make no code faster yet.
- `scheme/typed` does not have `enum:` with `#:symbols`, `declare`, `inst`, `assert-type`, or type variables yet.
- The type of a rest parameter is written `. #^(type Int) xs`. `. [xs Int]` reads as two more parameters.
- A module that uses functions of a host cannot run here, so no module that requires it can be checked.
- If a part of a module was not checked, other modules see only the types that are written in it.
