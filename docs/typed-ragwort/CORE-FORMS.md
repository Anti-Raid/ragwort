# A module as data

`gch_expand_module` expands a module and returns its code as ordinary ragwort lists. `Host::expand` does the same from Rust. It is for programs that read code and do not run it: a type
checker, an optimizer, a linter, or a tool that shows what a macro expands to.

- Every macro is expanded and every name is resolved, so a reader needs no knowledge of scopes.
- None of the module's forms run. Its macros do, and each module that it requires must have been loaded and run before.
- The types that are written in the code are in the data, but only as syntax. Nothing in ragwort checks them or knows what they mean.

**Do not trust the types.** A module can write any type on anything. A program that relies on them has to check them first.

## The module

The data is a list of entries. Each starts with its name. Look entries up by name, since a later version may add some.

| Entry | What it holds |
| --- | --- |
| `(version 1)` | The version of this format. It changes when a reader of the old format would misread the new one. |
| `(module name)` | The module's name. |
| `(files "a.rg" ...)` | The files that places are in. A file of another module is here if one of its macros made code. |
| `(variables (name type assigned?) ...)` | The module's variables. Code names a variable by its position in this list, its *slot*. `type` is `#f` if none is written. `assigned?` tells whether a `set!` changes it. |
| `(types ...)` | The table types and enums that the module defines, see below. |
| `(provide ...)` | What the module provides: `(variable name slot)`, `(syntax name)` for a macro, or `(import name module slot original-name)` for something that it passes on. |
| `(forms ...)` | The top-level forms in order: `(define slot value)`, `(expression value)`, or `(define-types value)`, which is the code that a `struct:` or an `enum` expands to. |

Two modules with the same name cannot be told apart in the data, so give each module its own.

### Types that a module defines

`(table name slot type test constructor? ((field type mutable?) ...))`

- `slot` is the variable with the name of the form, such as `point`. It holds the constructor, or the type itself if `constructor?` is `#f`.
- `type` and `test` are the slots of `point-type` and `point?`.
- An enum is `(enum name slot type test #f ())`. Its variants follow it, each a `(variant ...)` with the parts of a `table`. The `slot` of a variant without fields holds its one table.

## Expressions

Every expression is `(kind place part ...)`. `place` is `(file start end)`: a position in `files`, and the bytes where the code starts and ends. It is `#f` for code that comes from no source,
such as the `let` that joins the expressions of a body. A `lambda` knows only where it starts, so its `end` is its `start`.

Code that a macro adds has the place where the macro is used.

| Expression | Meaning |
| --- | --- |
| `(quote place value)` | A constant. It can be a value that no source can write, such as a table type. |
| `(local place id)` | A local variable. Each has a number of its own in the module. |
| `(variable place slot)` | A variable of the module. |
| `(import place module slot name)` | The variable `slot` of another module, which calls it `name`. It is the module that defines the variable, not one that passes it on. |
| `(if place test then else)` | |
| `(switch place index (arm ...) default)` | Evaluates arm number `index`, or `default` if there is none. |
| `(let place ((binder value) ...) body)` | |
| `(letrec place ((binder value) ...) body)` | Evaluates the values in order, as `letrec*` does. |
| `(set-local place id value)` | |
| `(set-variable place slot value)` | |
| `(call place procedure argument ...)` | |
| `(primitive place library name argument ...)` | An operation of the runtime. `library` is `intrinsic`, `request`, `machine`, or `host` for a host function. |
| `(apply-primitive place library name argument ...)` | The same, where the last argument is a list with the remaining arguments. |
| `(lambda place clause)` | |
| `(case-lambda place clause ...)` | |
| `(loop place label ((binder value) ...) body)` | Runs `body` again until a `break`. The end of `body` starts the next round with the same values. |
| `(block place label body)` | Runs `body` once. |
| `(break place label value)` | Leaves the loop or block with `value`. |
| `(continue place label value ...)` | Starts the next round. Without values, the variables keep theirs. |
| `(receive place (binder ...) producer body)` | Binds the several values of `producer`. |
| `(guard place binder body handler)` | Evaluates `handler` with the raised value if `body` raises one. |
| `(the place type value)` | `value`, which the source says has `type`. |
| `(typed place value)` | `value` is typed code, from a `define:` or a `typed-lambda`, in code that is not. |

- A *binder* is `(id name type)`. `name` is `#f` for a variable that has no name in the source.
- A *clause* is `(id ((binder) ...) rest result body)`. A parameter with a default is `(binder default)`. `rest` is a binder or `#f`. `result` is the written result type or `#f`.
- `and`, `or`, `cond`, `let*` and named `let` are macros, so they are here as what they expand to. For example, `(and a b)` is `(let place (((8 t #f) a)) (if place (local place 8) b (local place 8)))`.

## Types

A type is the syntax that stands in the source, with each name resolved:

- a symbol, such as `Int`, if nothing in the program has that name
- `#(name #t slot)` for a variable of this module, such as the name of a `struct:`
- `#(name module slot)` for a variable of another module
- `#(name #f #f)` for anything else that the program binds, such as a local variable or a macro
- `(? type)` for a name that ends in `?`, such as `Int?`

## Example

```scheme
(define: (scale [n Int] [by Int 2]) -> Int
  (* n by))
```

```scheme
((version 1)
 (module main)
 (files "main.rg")
 (variables (scale #f #f))
 (types)
 (provide)
 (forms
  (define 0
    (typed (0 0 54)
      (lambda (0 0 0)
        (0 (((0 n Int)) ((1 by Int) (quote (0 32 33) 2))) #f Int
           (call (0 45 53) (import #f scheme/number 2 *) (local (0 48 49) 0) (local (0 50 52) 1))))))))
```
