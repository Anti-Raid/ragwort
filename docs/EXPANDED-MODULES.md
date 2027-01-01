# A module as data

`gch_expand_module` expands a module and returns its code as ordinary ragwort lists. `Host::expand` does the same from Rust. It is for programs that read code and do not run it: a type
checker, an optimizer, a linter, or a tool that shows what a macro expands to.

- Every macro is expanded and every name is resolved, so a reader needs no knowledge of scopes.
- None of the module's forms run. Its macros do, and each module that it requires must have been loaded and run before.
- Properties are in the data, such as the types that are written in the code.

**Do not trust a property.** A module can write any type on anything, and nothing in ragwort checks it. A program that relies on a property has to check it first.

## Properties

A property says something about code and never changes what the code does:

```scheme
#^"Adds one."                       ; on a definition: each variable that it defines gets the property
(define (inc #^(type Int) n)        ; on a name
  #^(inline always) (add n 1))      ; on an expression
```

- A property is `(key)` or `(key datum)`. The datum is syntax, which nothing evaluates. `#^"text"` is short for `#^(doc "text")`.
- A property is written right before what it is on: `[#^"The number." n 5]`, not `#^"The number." [n 5]`. Every name that a form binds can have properties, also a rest parameter, as in
  `(a . #^(k) rest)`. The name of a `define-syntax` and code that runs during expansion get none.
- A property is a part of the syntax that it is on: a name, a list, a vector or a literal. A macro sees the same form with a property and without one. The properties on a macro use go to what the macro
  makes. A macro that takes a list apart and makes a new one of its items loses the properties on the list, but not those on the items. `syntax-copy-properties` keeps them.
- A property on a list where a name is meant is an error, as in `(define #^(k) (f x) x)`. It is written on the name: `(define (#^(k) f x) x)`.
- `quote` and `syntax->datum` leave properties out.
- If there are several properties with the same key, the outermost one counts. The data has all of them, outermost first.
- The compiler ignores properties. Tools should ignore keys that they do not know.

Macros can use them too:

- `(syntax-property stx 'key)` gives the datum of a property on any syntax. For a name without such a property, it gives that of the variable that the name refers to, also an imported one if its module keeps the
  property. The datum is syntax, `#t` for a property without a datum, or `#f` without a property.
- `#^` works in templates, also with pattern variables and `#,`: `#'(define #^(doc text) name value)`. The property goes on what the variable stands for.
- `(syntax-property-symbol-keys stx)` lists the keys of the properties that are written on `stx` itself.
- `(syntax-copy-properties from to)` gives `to` with the properties on `from` in front of its own, for a macro that makes a list again.
- `(syntax-property stx 'key datum)` gives `stx` with one more property. With `#t` as the datum, the property is `(key)`.
- `(doc-of name)` is the text of the `doc` property on `name`, or `#f`. The text is in the code that it expands to.
- A macro that makes a new name from text loses the properties.

A module drops its properties once it is loaded. To keep some for the macros of other modules, it names their keys where it provides the names:

```scheme
(provide (properties-out (doc) inc add))            ; keeps the texts, but no types
(provide (properties-out (doc type) (all-defined-out)))
```

A kept property takes 56 bytes and its datum. `properties-out` can be around any other form of `provide`, but not inside an `except-out`. A module that passes on a name of another one passes on its kept
properties. An embedder may get an option to keep more properties than that, but none to keep fewer, since macros can rely on them. `gch_expand_module` always gives all properties of the module that it expands.

The names are those of Racket where the meaning is the same. The differences from Racket:

- The datum is syntax, not any value. A macro that wants to pass on a procedure or a table keeps it in a variable of `define-for-syntax` and puts its name in the property.
- `(syntax-property #'x 'key)` also finds the properties of the variable that `x` refers to.
- `(syntax-property stx 'key)` gives `#t`, not a datum, for a property without one.
- What stays for other modules is in `provide`, not in the call that adds the property.

The names in a property mean what they mean where the property is. In the property on a parameter they can be earlier parameters, and in a `let` they are the names around the `let`.

Ragwort itself gives no key a meaning, except that it writes `macro`, `danger` and `unsafe`. The reader writes `doc`, and the macros of the library `scheme/typed` write the others:

| Key | Who writes it |
| --- | --- |
| `(doc "text")` | `#^"text"` |
| `(type T)` | `define:`, `the`, `[name Type]`, and `-> Type` on the body of a procedure. The variable of a procedure has `(-> (T ...) R)` if all of its types are written. `T?` is `(? T)` |
| `(fields (...))` | `struct:`, on the type's name, and `enum:`, on the name of each variant: `(name T)` or `(name T #:mutable)` for each field |
| `(typed)` | `define:`, on the variable, and `typed-lambda`. The code in it is typed code |
| `(danger)` | `rg/danger` |
| `(unsafe)` | `rg/unsafe`. `(rg/unsafe fast safe)` is `(if place (quote #f #t) fast safe)` with this property, and the host decides which one runs. Only in the data |
| `(macro name)` | an expression that the macro `name` made. Only in the data |

A macro at the top level sees only the properties above it, since a module's forms are expanded in order before its procedures are.

## The module

The data is a list of entries. Each starts with its name. Look entries up by name, since a later version may add some.

| Entry | What it holds |
| --- | --- |
| `(version 1)` | The version of this format. It changes when a reader of the old format would misread the new one. |
| `(module name)` | The module's name. |
| `(files "a.rg" ...)` | The files that places are in. A file of another module is here if one of its macros made code. |
| `(variables (name (property ...) assigned?) ...)` | The module's variables. Code names a variable by its position in this list, its *slot*. Some hold a macro, or something that only ragwort uses. `assigned?` tells whether a `set!` changes it. |
| `(types ...)` | The table types and enums that the module defines, see below. |
| `(provide ...)` | What the module provides: `(variable name slot)`, `(syntax name)` for a macro, or `(import name module slot original-name)` for something that it passes on. |
| `(forms ...)` | The top-level forms in order: `(define slot value)`, `(expression value)`, or `(define-types value)`, which is the code that a `struct:` or an `enum` expands to. A `define-values` is an `expression` that assigns its variables, and no `define` has them. |

Two modules with the same name cannot be told apart in the data, so give each module its own.

### Types that a module defines

`(table name slot type test constructor? ((field (property ...) mutable?) ...))`

- `slot` is the variable with the name of the form, such as `point`. It holds the constructor, or the type itself if `constructor?` is `#f`.
- `type` and `test` are the slots of `point-type` and `point?`.
- Two types can have the same name, as printed text shows. In the runtime's memory, each constant in the forms is the type itself, so a reader there can tell them apart. `ragwort::host::expanded` gives each
  type a number.
- An enum is `(enum name slot type test #f ())`. Its variants follow it, each a `(variant ...)` with the parts of a `table`. The `slot` of a variant without fields holds its one table.

## Expressions

Every expression is `(kind place part ...)`. `place` is `(file start end)`: a position in `files`, and the bytes where the code starts and ends. It is `#f` for code that comes from no source,
such as the `let` that joins the expressions of a body. A `lambda` knows only where it starts, so its `end` is its `start`.

Code that a macro adds has the place where the macro is used.

| Expression | Meaning |
| --- | --- |
| `(quote place value)` | A constant. It can be a value that no source can write, such as a table type. |
| `(undefined place)` | No value yet. Only a `define-values` in a body has it, as the value of each variable in a `letrec`. A later binding assigns them, and reading one before is an error. |
| `(local place id)` | A local variable. Each has a number of its own in the module. |
| `(variable place slot)` | A variable of the module. |
| `(import place module slot name)` | The variable `slot` of another module, which calls it `name`. It is the module that defines the variable, not one that passes it on. |
| `(if place test then else)` | |
| `(switch place index (arm ...) default)` | Evaluates arm number `index`, or `default` if there is none. |
| `(let place ((binder value) ...) body)` | |
| `(letrec place ((binder value) ...) body)` | Evaluates the values in order, as `letrec*` does. Reading a variable before its value is there is an error. |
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
| `(property place property value)` | `value`, with one property on it. |

- A *binder* is `(id name (property ...))`. `name` is `#f` for a variable that has no name in the source.
- A *clause* is `(id ((binder) ...) rest body)`. A parameter with a default is `(binder default)`. `rest` is a binder or `#f`.
- `and`, `or`, `cond`, `let*` and named `let` are macros, so they are here as what they expand to, with a `macro` property. For example, `(and a b)` is
  `(property place (macro and) (let place (((8 t ()) a)) (if place (local place 8) b (local place 8))))`.

## The datum of a property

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
         (property (0 23 77) (type Int)
           (let (0 23 77) ()
             (call (0 68 76) (import #f scheme/number 2 *) (local (0 71 72) 0) (local (0 73 75) 1)))))))))
```
