# A module as data

`gch_expand_module` expands a module and returns its code as ordinary ragwort lists. `Host::expand` does the same from Rust. It is for programs that read code and do not run it: a type
checker, an optimizer, a linter, or a tool that shows what a macro expands to.

- Every macro is expanded and every name is resolved, so a reader needs no knowledge of scopes.
- None of the module's forms run. Its macros do, and each module that it requires must have been loaded and run before.
- Notes are in the data, such as the types that are written in the code.

**Do not trust a note.** A module can write any type on anything, and nothing in ragwort checks it. A program that relies on a note has to check it first.

## Notes

A note says something about code and never changes what the code does:

```scheme
#^"Adds one."                       ; on a definition: each variable that it defines gets the note
(define (inc #^(type Int) n)        ; on a name
  #^(inline always) (add n 1))      ; on an expression
```

- A note is `(key)` or `(key datum)`. The datum is syntax, which nothing evaluates. `#^"text"` is short for `#^(doc "text")`.
- A note is written right before what it is on: `[#^"The number." n 5]`, not `#^"The number." [n 5]`. Every name that a form binds can have notes, also a rest parameter, as in
  `(a . #^(k) rest)`. The name of a `define-syntax` and code that runs during expansion get none.
- On a name, the note becomes a part of the name, so a macro sees a plain identifier. On anything else, `#^(key datum) x` reads as the form `(rg/note (key datum) x)`, as `'x` reads as
  `(quote x)`. A macro that takes a list apart would lose a note that is a part of the list.
- If there are several notes with the same key, the outermost one counts. The data has all of them, outermost first.
- The compiler ignores notes. Tools should ignore keys that they do not know.

Macros can use them too:

- `(syntax-note #'name 'key)` gives the datum of a note on the name itself, or else on the variable that the name refers to, also an imported one. It is syntax, `#t` for a note without a
  datum, or `#f` without a note. Expressions cannot be asked.
- `#^` works in templates, also with pattern variables and `#,`: `#'(define #^(doc text) name value)`. If the variable stands for a name, the name gets the note. If it stands for anything
  else, that is put into an `rg/note` form.
- `(syntax-with-note #'x 'key datum)` does the same in code. With `#t` as the datum, the note is `(key)`.
- A macro that makes a new name from text loses the notes, and `syntax->datum` leaves them out.

The names in a note mean what they mean where the note is. In the note on a parameter they can be earlier parameters, and in a `let` they are the names around the `let`.

Ragwort itself gives no key a meaning, except that it writes `macro`. The reader writes `doc`, and the macros of the library `scheme/typed` write the others:

| Key | Who writes it |
| --- | --- |
| `(doc "text")` | `#^"text"` |
| `(type T)` | `define:`, `the`, `[name Type]`, and `-> Type` on the body of a procedure. The variable of a procedure has `(-> (T ...) R)` if all of its types are written. `T?` is `(? T)` |
| `(fields (...))` | `struct:`, on the type's name: `(name T)` or `(name T #:mutable)` for each field |
| `(typed)` | `define:`, on the variable, and `typed-lambda`. The code in it is typed code |
| `(macro name)` | an expression that the macro `name` made. Only in the data |

A macro at the top level sees only the notes above it, since a module's forms are expanded in order before its procedures are.

## The module

The data is a list of entries. Each starts with its name. Look entries up by name, since a later version may add some.

| Entry | What it holds |
| --- | --- |
| `(version 1)` | The version of this format. It changes when a reader of the old format would misread the new one. |
| `(module name)` | The module's name. |
| `(files "a.rg" ...)` | The files that places are in. A file of another module is here if one of its macros made code. |
| `(variables (name (note ...) assigned?) ...)` | The module's variables. Code names a variable by its position in this list, its *slot*. Some hold a macro, or something that only ragwort uses. `assigned?` tells whether a `set!` changes it. |
| `(types ...)` | The table types and enums that the module defines, see below. |
| `(provide ...)` | What the module provides: `(variable name slot)`, `(syntax name)` for a macro, or `(import name module slot original-name)` for something that it passes on. |
| `(forms ...)` | The top-level forms in order: `(define slot value)`, `(expression value)`, or `(define-types value)`, which is the code that a `struct:` or an `enum` expands to. |

Two modules with the same name cannot be told apart in the data, so give each module its own.

### Types that a module defines

`(table name slot type test constructor? ((field (note ...) mutable?) ...))`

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
| `(note place note value)` | `value`, with one note on it. |

- A *binder* is `(id name (note ...))`. `name` is `#f` for a variable that has no name in the source.
- A *clause* is `(id ((binder) ...) rest body)`. A parameter with a default is `(binder default)`. `rest` is a binder or `#f`.
- `and`, `or`, `cond`, `let*` and named `let` are macros, so they are here as what they expand to, with a `macro` note. For example, `(and a b)` is
  `(note place (macro and) (let place (((8 t ()) a)) (if place (local place 8) b (local place 8))))`.

## The datum of a note

It is the syntax that stands in the source, with each name resolved:

- a symbol, such as `Int`, if nothing in the program has that name
- `#(name #t slot)` for a variable of this module, such as the name of a `struct:`
- `#(name module slot)` for a variable of another module
- `#(name #f #f)` for anything else that the program binds, such as a local variable or a macro

## Example

```scheme
(require scheme/typed)
(define: (scale [n Int] [by Int 2]) -> Int
  (* n by))
```

```scheme
((version 1)
 (module main)
 (files "main.rg")
 (variables (scale ((typed)) #f))
 (types)
 (provide)
 (forms
  (define 0
    (lambda (0 23 23)
      (0 (((0 n ((type Int)))) ((1 by ((type Int))) (quote (0 55 56) 2))) #f
         (note (0 23 77) (type Int)
           (let (0 23 77) ()
             (call (0 68 76) (import #f scheme/number 2 *) (local (0 71 72) 0) (local (0 73 75) 1)))))))))
```
