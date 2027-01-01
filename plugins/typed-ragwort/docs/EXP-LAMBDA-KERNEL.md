# Experimental plan: a dependently typed kernel for typed ragwort

Status: **plan of 2026-12-30.** The Rust kernel in [`plugins/typed-ragwort/kernel`](../kernel/src/lib.rs) has all rules, and `ragwort-optimizer check` uses it. The rules are written in Lean in [`plugins/typed-ragwort/proofs`](../proofs/README.md), and where the two disagree, the Lean version is right.
 [SPEC.md](SPEC.md) still describes what the checker does. Where this plan differs from it, section 13 says so.

Typed ragwort gets one core language in which types are ordinary terms, as in Lean 4, and in which each variable says how often it may be used, as in Idris 2. A small **kernel** checks fully explicit programs in that language. Today's checker becomes the **elaborator**: it infers what the source leaves out and hands an explicit program to the kernel. Ordinary code must stay linear to check.

Priorities, in this order: soundness, expressiveness, room to make it fast. The amount of code does not decide anything here.

---

## 1. What is promised

| | Promise | Holds for |
|---|---|---|
| **S1** | A value of type `T` really is a `T` when code reads it. Code can still raise an error, run out of fuel or never return. | All code that the kernel accepts |
| **S2** | There is no total term of type `False`. | `total:` code and proofs |
| **S3** | Removing everything marked erased does not change what a program does. | All code that the kernel accepts |
| **S4** | A fast path gives the same answer as the slow rules. It only saves fuel. | Elaborator and kernel |
| **S5** | Code without dependent types is checked in linear time. | Ordinary code |
| **S6** | No source text can crash, hang or exhaust the host. | Everything, untrusted input included |

S1 and S3 are what the compiler relies on once it trusts types. S2 matters because a proof that is erased and wrong would break S1.

These promises are goals of the design. Section 9 says how each one is tested, and what is not proven.

## 2. Parts

```text
source
  │  expander
  ▼
term::Module          resolved terms, as today
  │  elaborator       plugins/typed-ragwort/checker: inference, unification, messages
  ▼
kernel program        every type argument, cast, proof and use count written out
  │  kernel           plugins/typed-ragwort/kernel: checks only, infers nothing
  ▼
accepted ──► erase ──► must equal the resolved terms ──► compiler
```

1. **The kernel is a crate of its own**, `plugins/typed-ragwort/kernel`, and depends only on the digits of `runtime/common/num`. The elaborator depends on it only to build kernel programs. It does not use the kernel's rules or its equality, so a mistake must be made twice to get through.
2. **The kernel checks the program that runs.** The elaborator writes one typed program (`elaborate/code.rs`), and both the kernel terms and the compiler's code are made from it. Otherwise a bug in the
   elaborator could get a different program checked than the one that is compiled.
3. **The elaborated program is compared with the source** (user, 2026-12-31), by code of its own (`elaborate/same_program.rs`). The kernel checks types only, so it would accept two `Int`
   arguments in the wrong order. The comparison refuses every difference that it does not know: casts, `and` / `or` / `not` as several `if`s, `>` as `<`, and a few more. It found a bug on
   its first day: a loop whose result was dropped gave `#<void>` to its own body. What is still trusted: the translations of the typed program to the kernel and to the compiler's code. Tests
   run typed programs next to the same programs without types for that.
4. **The kernel never guesses.** It has no metavariables, no overloads and no search. If something is missing, the program is rejected as an internal error of the elaborator.
5. **Checking is optional** (user, 2026-12-31). It happens in a separate program, `ragwort-optimizer`, and never in the runtime, see section 7. The runtime therefore must not trust any type.

### What still has to be trusted

- The kernel, and the erasure step.
- The table of primitive signatures. A wrong line in `builtins.rgt` is a false axiom, and no kernel can notice it. The kernel gets its own reviewed table, with a mode for each primitive (section 3).
- The runtime behaviour that each rule assumes, for example that typed `Int` arithmetic traps on overflow (section 10).
- The expander and the compiler after the kernel.

## 3. The core language

### 3.1 Terms

```text
π ::= 0 | 1 | ω                       how often a variable may be used
ε ::= total | prog | e                what running it may do; e is a mode variable

s ::= Type ℓ | Prop ℓ                 sorts, ℓ = 0, 1, 2, ...

t, A ::= x | s | literal | primitive
       | Π(π̄ x̄ : Ā) →ε B              function type, later types and B may mention x̄
       | λε(π̄ x̄ : Ā). t | t ā         all arguments at once
       | let π x : A = t in u
       | D ā | C ā                    declared type, constructor
       | match | if | v.k
       | fix                          recursion, see 3.5
       | a =_A b | refl | transport P p t
       | False | absurd A p | arith
       | pack t p | value w | evidence w
       | up B t                       to a wider type
       | the B t                      t, with its type written on it
       | down B x p̄                   to a narrower type, with evidence
       | perform | handle | cells, guards, continuations   (mode prog)
```

Every generic function, type function, sized type and proof uses the same `Π`. There is no separate `forall`.

### 3.2 Modes: total and program

- **`total`** code has no effects, reads nothing mutable, and terminates. Only total terms may occur in types, in proofs and in erased positions.
- **`prog`** code is everything else: `set!`, loops, effects, `call/cc`, calls of untyped code.

Making a closure is total, whatever its body does. Calling it has the mode of its arrow. Reading a variable is total, since it holds a finished value, unless some `set!` assigns it; then each read is `prog`.

**Types mention values, never computations.** If the type of a call depends on an argument, the argument must be total. Otherwise the elaborator binds it with `let` first, and the type mentions the variable. This is what keeps mutation, effects and `call/cc` out of types. Combining dependent types with effects without such a restriction is known to go wrong ([Pédrot and Tabareau 2020](https://popl20.sigplan.org/details/POPL-2020-Research-Papers/7/The-Fire-Triangle-How-to-Mix-Substitution-Dependent-Elimination-and-Effects)).

**One mode variable for each definition.** `map` is total if the function passed to it is total. In a `total:` definition, a parameter written with `->` therefore gets the mode variable `e`, and so does the result arrow. The body is checked once with `total ≤ e ≤ prog`, and each call picks `e`. Users never write it.

### 3.3 Use counts

`0` is erased, `1` means **at most once**, `ω` means any number of times. The order is `0 ≤ 1 ≤ ω`.

```text
0 + ρ = ρ      1 + 1 = ω      ω + ρ = ω
0 · ρ = 0      1 · ρ = ρ      ω · 0 = 0      ω · 1 = ω
branches: the larger count
```

In Idris 2, `1` means exactly once. Here a handler may drop `k` to leave early, so "at most once" is the useful meaning.

- **The compiler may trust `0`.** Nothing erased is ever read at run time.
- **The compiler may not trust `1`.** `call/cc` and `effect/copy` can enter the same code again. The runtime keeps its check that `k` is used once, and `1` only finds mistakes early.
- A closure that may run more than once uses what it captures `ω` times. So a `k` that is stored or captured is bound with `ω`, and only the runtime checks it.

### 3.4 Universes and propositions

`Type 0 : Type 1 : Type 2 …`. Without levels, `Type : Type` would make `False` provable. Users do not write levels; the elaborator finds them, and moves between levels are explicit in the kernel, as `up`.

`Prop ℓ` holds statements. Any two proofs of one statement are equal, and proofs are always erased. Two differences from Lean:

- **`Prop` is predicative**, so a statement about all types of level ℓ lives above ℓ. An impredicative `Prop` together with proof-irrelevant equality breaks normalization ([Abel and Coquand 2020](https://arxiv.org/abs/1911.08174)). They leave open whether the predicative case is safe. If it is not, checking can run out of work, but `False` does not become provable by that.
- **Only `False` and equality can be used to make non-proofs.** Lean also allows this for termination proofs (`Acc`), and Carneiro names that kind of elimination as the reason why Lean's type equality is undecidable ([slides](https://www.math.uwo.ca/faculty/kapulkin/seminars/hottestfiles/Carneiro-2025-02-06-HoTTEST.pdf)).

There are no user axioms. A program that cannot prove something uses `assert-type` or an ordinary test.

### 3.5 Recursion in total code

A total function may call itself, if each such call proves that something gets smaller. There is one rule for this (`fix` in section 4.5), with two orders:

1. **Parts.** The function names a value, and each call gets one that has fewer constructors inside of each other. A `match` gives the proof: in the arm for `(Cons first rest)`, `rest` is a part of the list. Reading an immutable field gives one too. Parts of parts count as well.
2. **Numbers.** The function names an `Int`, and each call has a smaller one that is not below 0. An ordinary `if` with the two comparisons gives the proof.

What gets smaller may be any total term over the arguments, such as `(length xs)`. So the arguments may come in any order, and functions with several arguments need nothing new. The elaborator finds the proofs in the common cases, and the kernel only checks them. The same rule gives proofs by induction, since a "for all" statement is a function too.

Not a part: what is inside of an `Any`, since its type does not say how it was built, and the result of calling a function that is a field.

**There is no other recursion in total code.** Reading a variable of a `letrec`, or a module variable that is defined later, is `prog`. Otherwise a function could call itself through that variable and still count as total.

### 3.6 Data types

- The kernel has data types with **parameters only**. The elaborator turns an index into an erased equality field:

  ```text
  VCons [m] [x a] [xs (Vec a m)] : (Vec a (+ m 1))
  ⇒  VCons : (0 m : Nat) (x : a) (xs : Vec a m) (0 p : n = m + 1) → Vec a n
  ```

  So the kernel needs no unification of indices, which is one of the hardest parts of other kernels. `match` binds `p`, and the elaborator uses it. The cost is more `transport` terms, all of them erased.
- **Positivity:** a type may not occur to the left of a `total` arrow in its own fields. To the left of a `prog` arrow it may, since total code cannot call such a function.
- **Mutable fields** can be read by `prog` code only.
- `struct:` and `enum:` as they are today are the case without indices and proofs.

### 3.7 Numbers

- `Nat` is new: an `Int` that is not negative, with the same representation. Sizes need it, since over `Int` the equation `m + 1 = 0` has a solution.
- In types, `Nat` and `Int` are the mathematical numbers. At run time an operation returns the same number or traps, so a value that exists always fits its type.
- So the kernel computes with exact numbers, and never with an `i64` that wraps around: with `MAX + 1 ≡ MIN` in types, one could prove `False`. If a number gets too large for
  the kernel, it may leave the sum as it is, or say that it gave up.
- `Int + Int` has two operations, one that gives an `Int` or an error, and one that always gives a `BigInt`. The elaborator only uses the second one since 2026-12-31, see "Programs
  see one kind of integer" in section 10.
- The kernel has one table of the types of arithmetic. **Its rows are proven right in Lean on 2026-12-31** (`Arithmetic.lean`), for integers, ratios, floats and complex numbers.
  They are the source for the table in Rust. `sin`, `exp` and the like stay trusted signatures.
- An `Int` literal in code that runs has to fit into 63 bits. A larger one is a `BigInt`. The Lean rule does not check this yet.
- The Rust kernel computes with integers of any size, with the digits of `runtime/common/num`, its only dependency. Of a ratio or a complex literal it knows only that it
  is a `Number`.
- Sums are kept in a sorted standard form (`2·m·n + m + 1`), and that form is part of type equality. So `n + 1` and `1 + n` are the same type index without a proof. This is a rule of the language and not a fast path, since it decides which programs are accepted.
- Inequalities are never part of type equality. The elaborator finds the proof (which facts to add up, with which factors), and the kernel checks the sum.
- The kernel does not compute with `Float`s in types. It would have to match the runtime bit for bit. The rules allow it, and Lean proves that it is right with a model that has one
  `NaN`. So **no total operation may tell two `NaN`s apart**, such as one that gives the bits of a `Float`: their bits differ between processors.

## 4. The kernel rules

These are all rules, for all stages. The number in brackets after a name is the stage that adds it. Two things are left out until they are designed: `(Record fields)` for plain tables, and quotients or other new kinds of data.

### 4.0 How to read them

```text
Γ                      the variables in scope: x :π A, or x :π A := v if the value is known
Γ ⊢ε t : A ▹ U         t has type A, running it has mode ε, and it uses variables as U says
Γ ⊢0 t : A             t is erased: it must be total, and no use inside it counts
A ≡ B                  A and B are the same type (4.7)
A ≤ B                  every value of A is also a value of B (4.8)
x̄ : Ā                  a list x₁ : A₁, x₂ : A₂, ... in which later types can mention earlier variables
B[a/x]                 B with a in place of x
δ ⊔ ε                  the larger mode, total ≤ e ≤ prog
```

Four conditions hold everywhere:

1. Every type in a rule is itself checked with `⊢0`.
2. If `A : Prop`, a term of type `A` must be total, a variable of type `A` must have count `0`, and a function with result `A` must have a total arrow. Kernel programs mark such a function type, since it is a statement itself ("for all"). Programs hand out proofs only inside data, as erased fields.
3. Leaving the scope of `x :π A` with use `ρ` needs `ρ ≤ π`.
4. Types and proofs exist only in erased places. A type cannot be an ordinary argument, since erasure would leave nothing to pass.

**Functions take all their arguments at once.** `(f a b)` is one call with two arguments, as at run time, and `(-> () Int)` takes none. A call that omits an argument is refused.

### 4.1 Variables, constants, sorts

```text
(Var) [1]       x :π A ∈ Γ                         ⇒  Γ ⊢total x : A ▹ {x: 1}
(Late) [1]      as (Var), with mode prog, if some `set!` assigns x, or if x is a `letrec` variable or a module variable
                that is declared before its value is known, see (Define)
(Const) [1]     c : A is defined earlier, or primitive      ⇒  Γ ⊢total c : A[l̄, ε] ▹ 0
                a definition can leave levels l̄ and one mode e open, and each use picks them
(Lit) [1]       a literal has its type: 3 : Int, "s" : String, 'red : Colour, ...
(Sort) [1]      Type ℓ : Type (ℓ+1)                Prop ℓ : Type (ℓ+1)
```

### 4.2 Functions and `let`

```text
(Pi) [1]        Γ ⊢0 Āᵢ : sort ℓᵢ      Γ, x̄ ⊢0 B : s ℓ
                ⇒  Γ ⊢0 Π(π̄ x̄ : Ā) →ε B : s (max ℓ̄ᵢ ℓ)

(Lam) [1]       Γ, x̄ :π̄ Ā ⊢δ t : B ▹ U     δ ≤ ε
                ⇒  Γ ⊢total λε(π̄ x̄ : Ā). t : Π(π̄ x̄ : Ā) →ε B ▹ U

(App) [1]       Γ ⊢δ f : Π(π̄ x̄ : Ā) →ε B ▹ U
                each argument aᵢ : Aᵢ[ā/x̄] ▹ Vᵢ with mode γᵢ
                πᵢ = 0 ⇒ aᵢ is erased        γᵢ ≠ total ⇒ no later type and not B mentions xᵢ
                ⇒  Γ ⊢(δ ⊔ γ̄ ⊔ ε) f ā : B[ā/x̄] ▹ U + Σ πᵢ·Vᵢ

(Opt) [1]       a function type can end in optional parameters and a rest parameter. No type mentions them.
                inside: x : A with a default d : A, and the rest is a (List A). A call may leave them out
(Case) [1]      a `case->` function has several parameter lists. A call uses the first one that takes its number of arguments

(Mode) [1]      Γ ⊢total t : A ▹ U, A is not a statement   ⇒  Γ ⊢ε t : A ▹ U
                needed when one branch of an `if` is total and the other one is a program

(Let) [1]       Γ ⊢total t : A ▹ U     Γ, x :π A := t ⊢ε u : B ▹ V     no `set!` assigns x
                ⇒  Γ ⊢ε let π x : A = t in u : B[t/x] ▹ π·U + V

(Let-P) [1]     Γ ⊢δ t : A ▹ U     δ ≠ total     π ≠ 0     Γ, x :π A ⊢ε u : B ▹ V     x not in B
                ⇒  Γ ⊢(δ ⊔ ε) let π x : A = t in u : B ▹ π·U + V

(Let-Set) [1]   as (Let-P) for any mode δ, if some `set!` assigns x. Then x has the count ω and is (Late), the whole `let` has the mode
                prog, and no type knows the value of x, since it can change

(Values) [1]    (values ā) : (Values Ā), only as the result of a function or the value of `let-values`. It is not a value itself
```

A sequence `(begin a b)` is a `let` whose variable is not used.

### 4.3 Data

```text
(Data) [1]      data D (p̄ : P̄) : Type ℓ with constructors Cⱼ (π̄ x̄ : F̄ⱼ)
                every field type is at level ≤ ℓ. D occurs in a field only as a whole field type, below other data at a
                parameter that is used positively, in the result of a function field, in a function field with a prog arrow, in a
                mutable field, or in a box. A field has the count 0 or ω
                types that refer to each other are declared as one group, and "D" above means every type of the group. The
                elaborator finds the groups, and the kernel checks each with only the types before it. D itself may be used only
                as described here, and its constructors not at all
                no type mentions a mutable field, or a field whose type contains D. Lean has the same limit
                values of D may enter `Any` only if untyped code may have everything in them: each field type is AnySafe, with
                all arguments of generic types in it, such as `T` in `(Wrap T)`, and mutable fields have the type `Any`. No field
                is a function or a box that mentions D
                each parameter has a flag that says whether fields use it only positively. The flag is checked like D itself, and a
                flagged parameter is a type at a level ≤ ℓ that the types of later parameters do not mention
                two more flags for each parameter: `covariant` says that D p ≤ D q if p ≤ q, and `exact` says that values are
                AnySafe only if the parameter is `Any` itself. With `exact`, a mutable part of that type is allowed
                nobody writes these flags. The elaborator sets them where the fields allow it, and the kernel only checks them

(Con) [1]       ā fits the fields of C             ⇒  C p̄ ā : D p̄, with modes and uses as in (App)

(Match) [1]     Γ ⊢total v : D p̄ ▹ U      D has no mutable fields      Γ ⊢0 M v : a sort, also if D has no constructors
                for each constructor Cⱼ:  Γ, x̄ :(π̄ⱼ) F̄ⱼ, q :0 (v = Cⱼ p̄ x̄) ⊢ε tⱼ : M (Cⱼ p̄ x̄) ▹ Vⱼ
                ⇒  Γ ⊢ε match v {tⱼ} : M v ▹ U + larger of V̄ⱼ
(Match-P) [1]   as (Match) for any other v, with mode prog: no q, and the result type does not mention v
                an arm that cannot happen is `absurd`, and the source need not write it

(Match-N) [3]   the same for n : Nat, with the arms `0` and `m + 1`, where q :0 (n = m + 1)

(If) [1]        Γ ⊢total b : A ▹ U
                Γ, q :0 (truthy b = #t) ⊢ε t : M #t ▹ V        Γ, q :0 (truthy b = #f) ⊢ε u : M #f ▹ W
                ⇒  Γ ⊢ε if b t u : M (truthy b) ▹ U + larger of V, W
                a test that is not total gives no q. `truthy` is false for #f, #nil and #none. If b is a Bool, q says (b = #t) or (b = #f)

(Field) [1]     v : S     ⇒  v.k : Fₖ      total for an immutable field, prog for a mutable one
(Field-Set) [1] v : S, k mutable, a : Fₖ   ⇒  Γ ⊢prog set v.k a : Void
                it raises an ordinary error if `table-freeze!` made the field read-only
```

### 4.4 Proofs

```text
(Eq-Type) [1]   a, b : A, A : Type ℓ               ⇒  (a = b) : Prop ℓ
(Refl) [1]      a ≡ b                              ⇒  refl : (a = b)
(Transp) [2]    Γ ⊢0 p : (a =_A b)     Γ ⊢0 M : Π(x : A) →total Type ℓ     Γ ⊢ε t : M a ▹ U
                ⇒  Γ ⊢ε transport M p t : M b ▹ U
                in Lean this is `cast`, and it is proven. Lean writes it as `down (M b) t p`
(Absurd) [1]    Γ ⊢0 p : False                     ⇒  Γ ⊢total absurd A p : A ▹ 0
(Prop-Data) [4] And, Or, Exists and user-defined statements are data in Prop. `match` on their proofs only gives proofs

(Such) [1]      T : Type ℓ, and x : T ⊢total b : Bool   ⇒  {x : T | b} : Type ℓ
                x : T total, p :0 (b = #t)         ⇒  down {x : T | b} x p : {x : T | b}
                w : {x : T | b}                    ⇒  passes w :0 (b[w/x] = #t),   and {x : T | b} ≤ T
(Where) [3]     the same with any statement P instead of a test. Only the version with a test is in Lean

(Arith) [3]     facts hᵢ :0 (eᵢ ≤ fᵢ) over Nat or Int, and whole numbers cᵢ ≥ 0
                Σ cᵢ·(fᵢ − eᵢ) has the standard form of a negative number
                ⇒  arith c̄ h̄ : False
(Antisym) [3]   (a ≤ b) and (b ≤ a)                ⇒  (a = b)
```

`(a ≤ b)` stands for `((<= a b) = #t)`. A failed test gives `b + 1 ≤ a`, and `0 ≤ n` holds for each `n : Nat`.

### 4.5 Recursion

```text
(Fix) [2]       T = Π(π̄ x̄ : Ā) →total B, or a "for all" statement
                Γ, x̄ ⊢total m : any type M, or Int for the second order
                F : Π(π̄ x̄ : Ā) (self :ω S) →total B,   where  S = Π(π̄ ȳ : Ā) (q :0 m[ȳ/x̄] smaller than m) →total B[ȳ/x̄]
                ⇒  Γ ⊢total fix F : T        with ω times the uses of F
                smaller than, for data:  (part y x) : Prop 0, which also names the types of y and x
                smaller than, for Int:   ((and (<= 0 y) (< y x)) = #t)
(Part) [2]      q :0 (x = C p̄ ā), D has no mutable fields
                ⇒  partOf q i : (part aᵢ x)
(Part-F) [2]    v : a struct S without a mutable field k         ⇒  partOf-field v k : (part v.k v)
(Part-N) [2]    a proof that y is a part of x : A holds for x : A? as well
(Part-T) [2]    q :0 (part z y), r :0 (part y x)   ⇒  partOf-trans q r : (part z x)

(Rec) [1]       Γ, f̄ : Ā (Late) ⊢ λs or other terms t̄ : Ā     ⇒  letrec, named `let`, and modules
                a function that calls itself this way has a prog arrow
```

### 4.6 Programs

Everything here has mode `prog`.

```text
(Set) [1]       x : A assigned, a : A              ⇒  set! x a : Void

(Effect) [1]    Q : Type 0, r : Q ⊢ R : Type 0     ⇒  (Effect (r : Q) R) : Type 0       R mentions r from stage 2 on
                in Lean, R is kept as a total function from requests to types
(Make) [1]      make-effect : (Effect (r : Q) R)
(Perform) [1]   f : (Effect (r : Q) R), a : Q      ⇒  perform f a : R[a/r]       a must be total if R mentions r
                R[a/r] is checked to be a type
(Handle) [1]    body : B ▹ U       fᵢ : (Effect (r : Qᵢ) Rᵢ) ▹ Vᵢ
                Γ, v :ω Qᵢ, k :πᵢ (Resume Rᵢ[v/r] B) ⊢ armᵢ : B ▹ Wᵢ       the type of k is checked to be a type
                ⇒  handle body {fᵢ v k ⇒ armᵢ} : B ▹ ω·(U + ΣVᵢ + ΣWᵢ)
(Resume) [1]    R : Type 0, B : Type ℓ             ⇒  (Resume R B) : Type ℓ      only a handler makes one
(Copy) [1]      effect/copy : (-> ((Resume a b)) (Resume a b))        effect/cancel : (-> ((Resume a b)) Void)       a, b : Type 0

(Guard) [1]     body : B ▹ U     Γ, x :ω Any ⊢ h : B ▹ V     ⇒  guard body {x ⇒ h} : B ▹ U + V
                the sum and not the larger one, as the body can stop halfway

(Assert) [1]    t : A, A ≤ Any or A ≤ T, a run-time test decides T     ⇒  assert-type T t : T
(App-Any) [1]   f : Any, ā : Any                   ⇒  f ā : Any
                kernel programs mark such a call, since only it keeps its checks when the compiler trusts types
```

`raise`, `call/cc`, `call/ec`, boxes, vectors, tables and coroutines need no rules. They are primitives with a type, for example `raise : (-> (Any) Never)`.

**Identity.** `eq?` on two boxes is total. In the proofs a box is its address, so types and running code agree about which boxes are the same. No program can contain an address. The same works for vectors and tables. `eq?` on functions must have the mode `prog`: types treat functions with equal code as equal, and a running program does not.

### 4.7 When two types are the same

`≡` is the smallest relation that respects the forms of terms and has the cases below. It does not look at types.

```text
(β) [1]         (λtotal x̄. t) ā  ≡  t[ā/x̄]
(δ) [1]         a variable or constant with a known total value  ≡  that value
(ζ) [1]         let x = t in u  ≡  u[t/x]
(ι) [1]         match (C p̄ ā) {…}  ≡  the arm of C with ā,  (C ā).k ≡ aₖ,
                if v t u ≡ t or u  for any value v: a literal, or a function
(fix) [2]       (fix F) ā  ≡  F ā (fix F)          the kernel does this only if m[ā/x̄] evaluates to a constructor or a number
(up) [1]        up B t  ≡  t,   the B t  ≡  t,   down B x p̄ ≡ x,   value (pack t p) ≡ t
(transp) [2]    transport M p t  ≡  t
(proof) [1]     proof p ≡ proof q           kernel programs mark proofs, and all marked proofs are equal
(prim) [1]      a primitive marked as computing, applied to values  ≡  its result, for example (int? 5) ≡ #t
                                             `eq?` on boxes compares their addresses
(sum) [3]       sums over Nat and Int are equal if their standard forms are              proven for Int and BigInt
(= to ≡) [3]    q : (= (= a b) #t)  ⇒  (proof q) : (= a b)        and back             a, b : Int
```

**Calls and `let`s are marked as total or not, and only total ones are evaluated.** An effect is therefore never dropped or repeated. Evaluation does go into the bodies of `prog` functions. An earlier version of this plan forbade that, but then one type could evaluate to two results that never meet. In Lean it is proven that this cannot happen now.

**Equality has a type.** The relation above compares terms by evaluation only, so `f` and `(lambda (x) (f x))` are different in it, and no rule can
change that: `(if (lambda (x) (f x)) t u)` evaluates to `t`, while `(if f t u)` does not evaluate for an unknown `f` (`eta_differs` in Lean). The
kernel therefore uses `Γ ⊢ a ≡ b : A`, which says that `a` and `b` are equal at the type `A`:

```text
(Same-β) [1]    a, b : A total, a ≡ b by the cases above        ⇒  a ≡ b : A
(Same-η) [1]    f : Π(π̄ x̄ : Ā) →ε B                             ⇒  f ≡ λε x̄. (f x̄) : Π(π̄ x̄ : Ā) →ε B
(Same-Π) [1]    f x̄ ≡ g x̄ : B for new variables x̄, both total   ⇒  f ≡ g : Π(π̄ x̄ : Ā) →total B
(Same-S) [1]    S is a struct without mutable fields, a.k ≡ b.k : Fₖ for each field k     ⇒  a ≡ b : S
                so p ≡ (Vec2 p.x p.y)
(Same-P) [1]    p, q : P and P is a statement                   ⇒  p ≡ q : P
(Same-In) [1]   a ≡ b : A     Γ, x : A ⊢ t : B total            ⇒  t[a/x] ≡ t[b/x] : B[a/x]
                it is symmetric and transitive, and A may be replaced by an equal type
(Same-C) [1]    a, b : A total, the types and known values in Γ are checked, and the comparison of section 8 says yes   ⇒  a ≡ b : A
(Conv) [1]      Γ ⊢ε t : A ▹ U     A ≡ B : a sort               ⇒  Γ ⊢ε t : B ▹ U
(The) [1]       Γ ⊢ε t : B ▹ U     B is a type                  ⇒  Γ ⊢ε the B t : B ▹ U
```

The kernel does not search for a derivation with these rules. It runs the comparison of section 8 and uses (Same-C). The other rules say which
equalities hold, and the proofs use them. All of this is proven in Lean for every rule there, with S1 to S3 (`TypedEquality.lean`). A struct with mutable fields does not get
(Same-S), since two such structs with equal fields can be different objects.

The proof needs some checks that evaluation alone did not need:

- In `transport`, `M` must be a type for each `x`, and not only for the two ends of the proof.
- The result type of a total call and of a field, the type of each `match` arm, and both types in a `part` statement are checked to be types.
- In a function subtype, the parameter type of the wider function is checked. It is a part of a type that was checked already, so an
  implementation gets this for free.

### 4.8 When a value fits a wider or narrower type

Subtyping is used only where the program has an `up`:

```text
(Up) [1]        Γ ⊢ε t : A ▹ U     A ≤ B            ⇒  Γ ⊢ε up B t : B ▹ U

A ≤ A                Never ≤ A                Type ℓ ≤ Type ℓ'  if ℓ ≤ ℓ'
Nat ≤ Int ≤ BigInt ≤ Number                   Float ≤ Number
A ≤ A?               Nil ≤ A?                 A? ≤ B?  if A ≤ B
{x : T | b} ≤ T      so D.C p̄ ≤ D p̄, and symbol enum ≤ Symbol (section 5a)
Null ≤ (List A)     (Pair A B) ≤ (List C)  if A ≤ C, B ≤ (List C)
D p̄ ≤ D q̄            if pᵢ ≤ qᵢ where D is covariant in that parameter, and pᵢ ≡ qᵢ otherwise. See (Widen)
{x : T | P} ≤ T
(Resume R B) ≤ Π(ω x : R) →prog B       never the other way
Π(π̄ x̄ : Ā) →δ B  ≤  Π(π̄ x̄ : Ā') →ε B'   if Ā' ≤ Ā, B ≤ B', δ ≤ ε, and the counts are the same
A ≤ Any              if AnySafe(A)
```

Two details matter for the proofs:

- A step from `A` to `C` through `B` needs `B` to be a valid type. The kernel checks this, since `B` need not occur anywhere else.
- Function types are compared one parameter at a time. The types after a parameter are compared with that parameter at the narrower type `Ā'`. A "for all" statement is only a subtype of an equal one.

```text
(Widen) [1]     Γ ⊢ε t : A ▹ U     A is wider-compatible with B     ⇒  Γ ⊢prog up B t : B ▹ U
                this holds for everything above, for D p̄ ≤ D q̄, for A? ≤ B? with such types, and for functions with a prog arrow
```

A `(List Int)` is a `(List Number)`, but only with the mode `prog`. The value is the same, while the term in types is another one: `(Cons Int 1 Nil)` names the type `Int`. So a proof about a list does not carry over to the wider list. Constructors with a field type that mentions an earlier field cannot be covariant.

`Null ≤ (List A)` and `(Pair A B) ≤ (List C)` are not in Lean, where a list is an enum of its own. There, a small function turns a pair that ends in a list into a list (`pairToList`). The elaborator puts it in, and the compiler can leave it out, since both look the same at run time.

`AnySafe(A)` is the list of SPEC.md section 3 with the changes of section 5 below. It needs `A : Type 0`.

```text
(Down) [1]      Γ ⊢0 p̄ : results of tests on x, and x is not (Late)     ⇒  Γ ⊢total down B x p̄ : B ▹ {x: 1}
                a fixed table lists which tests allow which step:
                (int? x) = #t      from Any or Number   to Int          and so on for each kind
                (S? x) = #t        from Any             to S Any ...    the result has the mode prog. Each parameter of S has to be
                                                                        covariant or exact, so `list?` gives a (List Any), and
                                                                        `vector?` a (Vector Any)
                (none? x) = #t     from Any             to None
                (nil? x) = #f      from A?              to A
                (D.C? x) = #t      from D p̄             to D.C p̄
                (D.C? x) = #f      from D p̄             to the only variant that is left
```

A function that comes out of `Any` always has a `prog` arrow.

### 4.9 Modules and erasure

```text
(Define) [1]    · ⊢ε t : A       later code knows the value of a total definition, and only the type of another one
                t and A are checked with only the definitions before it, never with itself
                functions that call themselves or each other are declared first, with their types. They are (Late), so their arrows
                are prog, and an assignment gives them their values
                a data type cannot mention definitions, so the elaborator unfolds names of types in it
(Prim) [1]      a primitive has the type, mode and computing mark of the kernel's table. This is trusted
(Untyped) [1]   a plain `define` has type Any, or a procedure of Any. Each typed variable that it reads must be AnySafe,
                and each one that it assigns must be Any
(Export) [1]    what untyped modules can see must be AnySafe
(Total) [2]     a `total:` definition is checked with ε = total, or with the mode e for its function parameters
```

Erasure removes types, erased arguments, erased fields, erased `let`s and proofs, and turns `up B t`, `down B x p̄`, `transport M p t`, `pack t p` and `value w` into the term inside. Arms that are `absurd` disappear. What remains must be the resolved source, term by term.

## 5. How this meets `Any`

`Any` stays, with `AnySafe` deciding what may enter it. Dependent types add these rules:

| Type | `AnySafe`? | Why |
|---|---|---|
| Function with an erased parameter | No | Untyped code would call it without the proof |
| `(value-of k)` with unknown `k` | Only if every result is | The checker cannot see which one it is |
| Struct or enum that holds a `=>` function | No | See below |
| Enum with proof fields, such as `Vec` | As its other fields | Values are immutable, and only the typed constructor makes them |
| `(Where [x T] P)` | As `T` | At run time it is just the value |

**A total function must not come back out of `Any` as total.** Otherwise `Any` hides a type that contains itself. A struct `S` with a field `f` of type `(=> (Any) Int)` could be put into its own `f` through `Any`, recovered with `S?`, and called again forever, in code that counts as total. So `=>` functions lose their totality when they enter `Any`, and what cannot lose it (a struct field) may not enter.

`assert-type` works for types that a run-time test can decide. A size or a proof cannot be tested, so `(assert-type (Vec Int n) x)` is an error. Code counts the elements and builds the `Vec` instead.

### Untyped code

The Lean project has a small untyped language (`Untyped.lean`): functions, `set!`, boxes, `table-ref` and `table-set!` on a `struct:`, `S?`, errors, `call/cc`, and effects with `effect/copy` and `effect/cancel`. **Every program of it is accepted** when all its types are `Any` (`embed_ok`). So no untyped code that uses typed definitions can make a value have a wrong type (`untyped_never_wrong`). Three things follow from this:

- **Host functions** need no rule of their own, as long as Rust does no more with a value than untyped code can. A Rust function has the type `(-> (Any ...) Any)`.
- **Coroutines** need none either. `make-coroutine`, resuming and yielding are a program of that language (`makeCoroutine` in `Examples.lean`). The runtime has to behave like it, see section 10.
- What untyped code reads from a value is an `Any` again. This is why a type is AnySafe only if everything inside of it is.

`table-copy` is in that language too. The copy gets mutable fields of its own, with the same types (`copyTable_real`). `table-delete!` and `table-clear!` on a struct are ordinary errors, so they need nothing.

`make-typed-table` is not in that language on purpose. With the type of a `struct:`, untyped code could build one with wrong fields, and typed code would go wrong (`forged` in `Examples.lean`). That is Gate A.

## 5a. What is a definition, and what the kernel has to trust

The kernel knows few things. Most of the language is defined with them, and the kernel checks those definitions like any other code. The Lean project has each of these definitions, with a program that uses it.

| Part of the language | Definition | Lean file |
|---|---|---|
| `(List a)`, `(Pair a b)`, `(FrozenVector a)` | Immutable data, covariant | `Containers` |
| `(Vector a)` | A struct with a list of boxes, `exact` | `Containers` |
| `(Table k v)` | A struct of functions that share a private box, `exact`. Untyped code can call them but cannot reach the box | `Containers` |
| `case-lambda`, `case->` | A struct with one function for each number of arguments. The elaborator picks the field | `Functions` |
| Optional arguments | A second clause that has the default | `Functions` |
| A list with its length in the type | `{xs : (List a) | (= (length xs) n)}` | `SizedLists` |
| `set!` on local variables in total code | New variables, and loops as total functions | `LocalState` |
| Rest arguments | One parameter that takes a list | `Functions` |
| `(values a b)`, `let-values` | A struct that is not AnySafe, and reading its fields | `Functions` |
| `E:V` | `{x : E | (E:V? x)}`, where the test is a `match` | `Variants` |
| `(enum: Color #:symbols red blue)` | `{x : Symbol | (or (eq? x 'red) (eq? x 'blue))}` | `Variants` |
| `after` thunks of `dynamic-wind` | A typed function that runs at one more place | `Cleanup` |
| Coroutines | A program of the untyped language | `Examples` |

**The price is one more thing to trust.** The runtime does not run these definitions. It has a real vector and not a list of boxes. So somebody has to make sure that `vector-ref` behaves like its definition, and the Lean proof says nothing about that. Each such pair of a definition and native code needs tests against each other. The same holds for a `case-lambda` that is called by its number of arguments.

### The entries of `builtins.rgt`

| Entries | Number | In the kernel |
|---|---|---|
| Fixed arguments of basic types, such as `string->symbol`, `char-upcase`, `bytevector-u8-ref` | 99 | A trusted signature each, all with one rule (`Prim.host` in Lean) |
| The same with optional or rest arguments, such as `atan`, `string=?` | 43 | Definitions around operations with a fixed number of arguments |
| Tests such as `string?` | 32 | Basic types have one rule. Tests of containers are `(S? x)` |
| Generic, or about containers, such as `map`, `vector-ref`, `call/cc` | 89 | Mostly definitions. `box`, `unbox`, `set-box!` and `call/cc` are rules |
| Basic types and `Any`, such as `+` on any numbers | 61 | `+`, `-`, `*`, `/`, `<` and `=` have proven types (`Arithmetic`). The others are signatures, or definitions that test the arguments first |
| Without a type, such as `caddr` | 76 | `Any` |

A trusted signature says only that the result has the right type. Types know nothing else about it, so nothing can be proven about `(sin x)`, for example. Such an operation can get a definition later, where a proof needs one. A basic operation with the mode `total` needs a rule for its result in types. Today these are `+` and `<` on `Int`, `string-length`, and `eq?` on symbols and on boxes.

### Intrinsics

Typed code may call an intrinsic, as in `(rg/intr car xs)` (user, 2026-12-31). **The signatures belong to the intrinsics and not to the library procedures.** Most library
procedures are ragwort code around intrinsics, so the kernel can check that code. Then only the signatures of the intrinsics are trusted, and a procedure such as `map`
is not.

- On 2026-12-31 there are 273 intrinsics. `builtins.rgt` has a typed entry with the same name for 227 of them. 30 are listed there as `Any`, and 16 are missing. An entry
  describes the library procedure, so each one has to be compared with its intrinsic, which can take other numbers of arguments.
- An intrinsic without a signature takes and returns `Any`. That is right, since untyped code can do the same call. The arguments must be AnySafe.
- `make-typed-table` stays refused in typed code, also with `rg/intr`.
- A test calls each intrinsic with values of its parameter types and compares the result with the signature. It also compares the signature with the arity, `returns` and
  `needs_first` in `intrinsic.rs`.

## 6. What the source looks like

```scheme
;; generics: as today, `[a]` is a group of erased, inferred parameters
(define: (twice [a] [f (-> (a) a)] [x a]) -> a (f (f x)))

;; a type that depends on a value
(enum: Request (get-user [id String]) (send [channel String] [text String]))
(total: (answer [r Request]) -> Type
  (match r [(Request:get-user _) User] [(Request:send _ _) Message]))
(define: [Api (Effect [r Request] (answer r))] (make-effect))
;; (perform Api (Request:get-user id)) : User

;; sizes
(enum: (Vec [a Type] [n Nat])
  (VNil                           : (Vec a 0))
  (VCons [m] [x a] [xs (Vec a m)] : (Vec a (+ m 1))))
(total: (vappend [a n m] [xs (Vec a n)] [ys (Vec a m)]) -> (Vec a (+ n m))
  (match xs
    [Vec:VNil ys]
    [(Vec:VCons x rest) (Vec:VCons x (vappend rest ys))]))

;; an untagged union, as a checked `Any`
(total: (text-or-int? [x Any]) -> Bool (or (string? x) (int? x)))
(define-type TextOrInt (Where [x Any] (text-or-int? x)))
```

| Form | Meaning |
|---|---|
| `total:` | Like `define:`, but checked to be pure and to terminate |
| `(=> (A) B)` | Total function. `(-> (A) B)` stays "may do anything" |
| `[n Nat #:erased]`, `[k T #:once]` | Use counts `0` and `1`. Without a mark: `ω` |
| `(= a b)`, `(Where [x T] P)` | Equality, and values of `T` for which `P` holds. A `Bool` test `b` stands for `(= b #t)` |
| `(define-type N T)` | A name for a type |
| `#:measure e` | What gets smaller with each call, if it is not simply an argument |

- **Inferred variables must be listed**, as `[a n m]` above. Letting unknown names become variables would turn a misspelt type into a generic function without an error.
- `Type`, `Prop` and `(= a b)` have meaning only inside types and proofs. No type exists at run time, so code cannot ask what `a` is.
- There is no search for something like `Ord a`. It is passed as an ordinary value. A search can be added to the elaborator later without a change to the kernel.

`Partial` and `keyof` become total functions over a list of fields, together with a type `(Record fields)` for plain tables. That needs typed plain tables, which the SPEC does not have yet. They are a separate piece of work, and Discord data needs them whether or not this plan is built.

## 7. The elaborator

### The definition files

**Agreed on 2027-01-02** after a review that the user passed on: lists needed no change in the kernel, but eight new kinds of steps and about 960 lines in `checker/src/elaborate`. The user wants "to avoid hardcoding
where possible too (using the type defs where possible)", and "as much elaborator work as possible to be done in these def files (maybe even errors?)". So a new elaborator, `checker/src/elab`, works
on the types of the kernel and knows only the forms of the language. Everything about a library is in `plugins/typed-ragwort/definitions`. The old elaborator and the old checker stay until the new one
can do what they can, and nothing is deleted without asking.

A definition file is a typed module with some more forms:

```text
(library name)                                the items below are about this library
(enum: (D a ...) C (C [field T] ...) ...)     a data type. The kernel checks it
(total: (name [a ...] [x T] ...) -> T body)   a definition that always ends. The kernel checks it, and types can compute with it
(define: (name [a ...] [x T] ...) -> T body)  a definition for the type of a library procedure. The kernel checks it, and the runtime has its own version
(narrow: (test x) result (name ...) -> T body)  in the branch of an `if` where the test gave `result`, x is the value of this definition, which also gets that as a proof. `(down x)` is x
                                              as a narrower type that the kernel knows from the test itself
(coerce: (name ...) -> T body)                a value of the type of x can stand where a T is needed. One for each pair of types, and no chains. Parameters after x are procedures that convert
                                              the parts, and the elaborator makes them
(overload: name alternative ... #:fold #:else "message")
                                              the first alternative that fits. With `#:fold`, more arguments are taken two at a time, from the left
(primitive: name T)                           trusted: an operation of the runtime
(primitive-each: name [T A B ...] type #:else "message")
                                              an overload of one primitive for each of the types
(test: name T)                                trusted: a test that takes any value, and is true only for values of the type T
(kernel: name operation ...)                  an operation that the kernel knows
(primitive-type: Name kernel-name #:literal kind)
(runtime-form: D [C '()] [C pair])            trusted: which native values the constructors are. Quoted data and rest arguments use this too
(common-type: T)                              a type to try where two types have to become one
(special: name form)                          a procedure that the language itself handles, such as `table-ref` with the name of a field
(hint: (S a ...) (T b ...) "message")         a help for a type mismatch. In messages, {1} is the type of the first argument, {bad} that of the first one that fits nowhere
(refuse: name "message")
(message: key "text with {values}")           the text of an error of the language itself
```

What is trusted besides the forms marked above: a step of `coerce:` or `narrow:` changes nothing at run time, and the library procedure of a `define:` has the type of its definition. Tests have to
compare both with the runtime.

Names that no file has yet come from `builtins.rgt`, each as a `primitive:` or a `test:`.

**Only planned so far** (user, 2027-01-02: "for now can we continue planning"). What was read and measured for it:

- *What stays in Rust:* the forms of the language (`if`, `let`, `letrec`, `lambda`, calls, `match`, `set!`, loops), and four searches: for the types that a generic call leaves open, for the alternative of an
  overload, for a conversion, and for what a test says about a variable. None of them names a type or a procedure of a library. `same_program` stays too, on the kernel's terms.
- *Errors:* every text is in a file. Rust gives the key and the values, and a test checks that each key has a text with the right values. The two checkers have about 80 texts now.
- *The 403 names of `builtins.rgt`:* 116 plain primitives, 32 tests, 46 generic ones, 59 with optional or rest arguments, 29 on numbers whose types only Rust knows today, 78 without a type, 38 that need vectors,
  tables, boxes, coroutines or several values, and 5 others. Optional arguments become an overload, and a rest argument is one parameter that is a list.
- *Definitions are checked by a test, and not in each run.* The files belong to the program, so they cannot change after that.
- *Cost:* 2,000 procedures with five calls each take the kernel 72 ms without library entries in front of them, and about 130 ms with 50 or with 300. So the entries can all be loaded, always in the same order.
- *Long lists:* the limit on nesting refuses a quoted list of 300 items. With a limit of 100,000 and a large stack, 3,000 items take 3.4 ms, and 30,000 are still too many.
- *Shown with the kernel as it is:* both narrowings of a list, a pair as a list, a test that is defined by another test, and that a fact works neither in the other branch nor for another list. The definition of a
  conversion that gets the conversions of the parts is accepted, but using one inside of another is not shown yet.

Order: (1) the reader of the files, with a test that the kernel accepts each definition. (2) `core`, `number` and `list`, compared with the runtime. (3) Calls, generic calls, overloads and conversions.
(4) `if`, narrowing, loops, `struct:`. (5) `same_program`. (6) All test programs through the old elaborator and the new one, then the optimizer uses the new one. (7) Enums, generic procedures of programs,
vectors, tables and effects, each as a file and with as little Rust as possible.

### The first elaborator

**Started on 2026-12-31** in `plugins/typed-ragwort/checker/src/elaborate`. `elaborate_source` turns a module into kernel terms, and the kernel checks them.

- It covers procedures with a fixed number of arguments, local and module variables, `set!`, named `let`, arithmetic, `struct:`, tests that narrow a variable (`int?`, `nil?`, `P?`, also below
  `and`, `or` and `not`), and library procedures on basic types. Everything else is an error that says "not supported yet".
- The old checker is unchanged. All its test programs run through both, and they have to agree. Of 295 programs, 41 have typed code that the elaborator covers completely.
- A test made of `and`, `or` and `not` becomes several `if`s, so that the kernel gets one simple proof for each fact. A branch that is reached from several places becomes a local procedure.
- What the kernel cannot notice: untyped code that uses a typed definition, since it never sees untyped code (`check_boundary`), and a wrong entry in the table of library procedures.
- Limits: terms nested more than 400 deep are refused, which is a `cond` with about 200 clauses. The old checker takes 2,000. Checking 2,000 small procedures takes 39 ms, and 8 ms
  with the old checker.

**The runtime does not contain the checker** (user, 2026-12-31): "i'd like for typechecking/kernel to be optional, w/ a ragwort-optimizer program thats separate". So no crate of the
runtime depends on `plugins/typed-ragwort/checker` or `plugins/typed-ragwort/kernel`. While the type system is being worked on, it stays outside of ragwort's core, but "still parsed in expander so optimizer can
just use core form".

**The syntax is a library of Scheme macros**, `runtime/scheme/base/prelude/typed.rg` (built 2026-12-31): `define:`, `typed-lambda`, `struct:`, `the`, and its own `lambda`, `case-lambda`,
`let`, `let*`, `letrec` and `letrec*`, which take `[name Type]`. They write each type as a property and leave the rest as it is, so typed code runs like code without types. The core knows
properties, not types. The library also has `int?` and `float?`. A typed module requires `scheme/typed`, which `scheme` leaves out. Not read yet: `enum:`, `declare`, `inst`, `assert-type`,
`(rg/typed)`, type variables, and the types of `make-effect`.

- In such a module, `[x N]` in any `lambda` is a parameter with the type `N` if `N` starts with a capital letter. `define` stays that of untyped code, also inside a `define:`.
- Typed code loads in about 1.4 times the time of the same code without types for a small procedure (52 and 37 microseconds), and 1.13 times for one with about 80 names and numbers (151 and 133). The version in Rust before it took 1.9 times.

**`ragwort-optimizer check` is built** (2027-01-01), see [the README](../README.md). The user does not want a second copy of the runtime (2026-12-31), so linking the runtime into a file of the optimizer's own is out. The user
approved this design on 2026-12-31, also since it "allows for plugins on top of ragwort":

- `ragwort-optimizer` is a native program. It has the checker and the kernel in it, and loads the same runtime file as every other host.
- The runtime has one export that expands a module and returns its core forms as ordinary ragwort data (lists, symbols, constants), which a host can read or print already. **Built on
  2026-12-31:** `gch_expand_module`, `Host::expand`, and the format in `docs/EXPANDED-MODULES.md`.
- The data has the places in the source and the types that are written there. The types are syntax: names with what they refer to, and lists. The core does not know what they mean, so the
  type system can change alone. Nothing is made for them in a normal load.
- **Types are properties** (user, 2026-12-31: "i want macros to be able to see types etc too", "macros can leave notes too", "w/ like rg/note form etc"). `#^(key datum)` puts a property on what follows, macros read
  the properties on a name with `syntax-property`, and the compiler ignores them. Macros see types that are written, also of imports. Types that have to be worked out are for the optimizer, since the
  checker is not in the runtime. See `runtime/scheme/base/src/properties.rs`.
- **A property is a part of the syntax that it is on**, whatever that is, like a mark (user: "can those be attributes on a datum (datum marks so to speak)", and later "an attached note on any syntax
  object that a macro can also place"). So a macro sees the same form with a property and without one. A macro that builds a list again has to put the property on it again. `#^"text" x` is a `doc` property.
  This replaced `rg/doc`, its short form `~` (user: "yes, drop ~, do we even need rg/doc"), and the form `rg/note`, which macros took for a part of the program. Values of a running program
  have no properties.
- **The name is Racket's** (user, 2026-12-31: "can/should we rename notes to syntax properties (like racket)"). They were called notes before. A module drops them once it is loaded, except for
  those that its `(provide (properties-out (key ...) spec ...))` names, since "type info isnt needed beyond the modules compilation". An embedder may keep more later, but no fewer.
- **The data stays lists** (user: "lists are prob better then as a serialization format if they can be read cross-lang/directly from linear memoruy"). `ragwort::host::expanded` reads them into Rust
  types, for any plugin. A schema file that names the parts of each kind of expression, for tools in other languages, waits until the format has settled.
- `optimizer/src/translate.rs` makes the checker's terms from that, in place of `front.rs`, which only the checker's own tests use now. `and`, `or`, sequences and named `let` are found again by
  their shapes, so it does not matter which macro made them.
- The kernel's part of the checker runs first. If it says "not supported yet", the checker for the whole language decides, and the report says that the kernel did not confirm the module.
- A `match` has the type of the struct as a constant. The translation finds the struct by the value and never by its name: an untyped struct can have the name of a typed one, and the kernel cannot
  see such a mistake, since it gets the wrong struct.
- The type of a struct with typed fields, such as `Point-type`, is refused as a value in all code: with it, `make-typed-table` could make a struct with wrong fields.
- To expand a module, the modules that it requires must have run, as in a normal load. So checking runs the top-level code of required modules, in the sandbox.

A version that was linked into the runtime worked for a day and was taken out. It is saved in `~/rgy/typekernel-backups/typed-linked-into-runtime`. What it showed:

- The expander can give the checker its terms, with the real macros and scopes (`typed/read.rs`), and the compiler's code can be made from the checked program (`typed/build.rs`).
- Running programs with and without types found mistakes that the kernel cannot see (`tests/typed.rs`). `ragwort-optimizer` needs such tests too.
- Types can go from module to module as plain data, and two structs are the same if their table types are the same object (`typed/imports.rs`). This passed its tests, but the planted-bug run for it was stopped.
- It made the runtime file 13% larger, and the first typed form of a module cost 0.5 ms.
- Typed code was not faster, since nothing used the types. Each `+`, `-` and `*` on `Int` had one check more: up to about 1 ns for each round of a loop in compiled code, and small loops
  took about 2.4 times as long in bytecode. That was measured on code written by hand, not on the finished feature.

Fixed in the elaborator on the way, and kept:

- `(and a b)` gives the false value of `a`, which can be `#nil`, as ragwort's macro does.
- A branch that several paths reach is shared where the paths part, so that earlier facts still hold in it, as in `(if (and (int? x) (or p q)) .. x ..)`.

1. **One path for all code in the end.** Stage 1 keeps the two-phase inference of `infer.rs`. Stage 2 adds general unification and runs both on the same programs. If the answers agree, `infer.rs` can be retired. No existing code is deleted without asking the user first. It is fine if this is slower at first (user, 2026-12-30): unification is then optimized, and the work limit bounds it meanwhile. Promise S5 must hold again before typed code is on by default.
   It writes `(the B t)` around each `if`, `match` and recursive function, see section 8.
2. **Unification solves only cases with one answer** (a variable applied to different variables). Others wait until more is known. If one is left at the end, it is an error that asks for a type.
3. **`match` on an indexed enum** solves the equations of the indices. An arm that cannot happen is left out, and the elaborator gives the kernel the proof.
4. **Facts for inequalities** come from the tests around the code. The search is linear arithmetic with a limit, and gives a checkable proof.
5. **`set!` in total code** (user, 2026-12-31). A `set!` cannot be total by itself: a proof of `x = 1` would be wrong after `(set! x 2)`. But a function that assigns only its own
   local variables gives the same result for the same arguments. So the elaborator translates it before the kernel sees it: each `set!` makes a new variable, and a loop
   becomes a total function that takes the variables as arguments. No kernel rule is needed. `LocalState.lean` proves for a small language that both versions
   always end in the same way.
   - Allowed: local variables in straight code, `if`, `match`, and loops that have to end: over a list, or with something that gets smaller.
   - Refused: a variable that a stored or returned `lambda` uses, a module variable, a box, a mutable field. The message names the variable and the reason.
   - The compiler compiles the translated version, so that the kernel and the compiler see the same program. The variables need no boxes.
   - The kernel cannot notice a translation that is well typed but wrong. Tests run both versions.
6. **Messages never show kernel terms** unless asked. When two types differ, the message shows the first place where they differ, with the unfolded and the written form.

## 8. Speed and limits

### Fast cases, in the order they are tried

| Case | Work |
|---|---|
| Same id | None. Terms without free variables are stored once |
| Both sides marked simple | Compare part by part, without evaluation |
| Same function on both sides | Compare the arguments first, unfold only if that fails |
| Sums | Compare the standard forms |
| Anything else | Unfold the newer definition first, lazily, and remember the result |

A type is **simple** if it has no parameter that a type mentions, no type function, no proof and no sort. The mark is computed once, when the type is stored, in both the elaborator and the kernel.

The slow path evaluates to closures and compares the results, instead of substituting into terms.

### How the kernel compares two terms

`Compare.lean` has this method as a function that runs, `equalAt`. It is proven that a "yes" is right for checked terms (`equalAt_right`). A "no" only means that no
equality was found.

**First stage, without types.** Two terms are equal if they are identical, or if their parts are equal. Otherwise both are evaluated until their form is
known, and their parts are compared again. All proofs are equal. Almost all comparisons should end here.

**Second stage, at the type `A`.** It starts if the first one finds nothing. The first case that says yes ends it:

1. `A` is a statement: equal, as both are proofs of it.
2. `A` is a sort: compare two types part by part. The parts of two function types are compared with a new variable for each parameter.
3. `A` is a function type: call both with new variables. Compare the results at the result type, or for a `prog` function the two bodies step by step.
4. Both are calls or field reads that wait for a variable: compare the functions first, whose type then gives the types of the arguments. This is tried
   before definitions are unfolded, and after it only if unfolding changed something.
5. Both are an `if`, a `match` or a call of a recursive function that waits for a variable: compare the tests or the matched values, and then the branches, arms
   or arguments. An `if` that tests a function takes its first branch, since functions always count as true.
6. `A` is a struct with one variant and no mutable fields, and one side is a constructor call or the struct has no fields: compare field by field.

All steps of evaluation keep the types of what is inside, so the second stage goes on after them: definitions, calls, `let`, known branches and arms, fields of a
known struct, and steps of a recursive function. This is proven (`eval_tracked`). Only `up` and `down` are kept as they are.

**The elaborator writes `(the B t)` around each `if`, `match` and recursive function.** These forms do not show their own type. If one of them waits for a value and stands
where a function or a struct is needed, as in `((if b f g) h)`, then the kernel reads the type there. Programmers do not write it, and it is gone at run time.

Two `prog` functions of the same type always count as equal in the model, since types say nothing about what a program does. Saying "equal" about them can therefore
never break a proof. The method is stricter than it has to be, and only says "equal" if both do the same steps. That part is not a theorem.

The Rust kernel has to add three things that the proof does not need:

- **A budget for all steps together**, besides the limit on the depth. The limit in Lean is on the depth only.
- **A memory for compared pairs**, also for those that were not equal. Without it, two different terms of nested calls take twice as long for each level, and `if`s inside the
  test of another `if` up to four times.
- **A message of its own when the limit is reached**, "gave up", so that it is not taken for "these types differ".

Any of these can only turn a "yes" into a "no", so the proof still covers the result. The Rust code itself is not proven: tests compare its answers with `equalAt`.

**What it does not find.** The rules say these are equal, and the kernel refuses them all the same:

- Terms that need more steps than the limit. Comparison does not always end, so there has to be one.
- Terms that need types below an `up` or `down` which only one side has, such as `(up Any (up Int t))` and `(up Any u)`, or below a `down`.
- `a` and `c`, if one of these cases lies between them, although it finds `a ≡ b` and `b ≡ c`. An annotation with `b` helps. No method can find all equalities and
  always end.

Equalities such as `x + y ≡ y + x` do not come from evaluation. The comparison finds them with the rule (sum).

### Rules for later fast paths

- A fast path may not change an answer. It may only use less fuel.
- A test counts the steps on the slow path. For ordinary code the count must be **zero**.
- Proofs are never compared or unfolded.

### Limits

- Each unfolding, comparison, stored term and digit of a large number is charged to the checker's work limit, for elaborator and kernel separately. Today's limits are 65,536 types and 20 million steps.
- Nesting is bounded or handled with an explicit stack. The host never overflows.
- Dependent code can be valid and still run out of work. The message names the definition that used most of it. Marking a function opaque, or writing the type with `the`, are the ways out.
- Which dependent program still fits the limit can change between versions of ragwort. For ordinary code it does not, as its work is linear.

**Targets, not measurements:** the kernel takes at most half the time of the elaborator on ordinary code, and both together at most 10% of a compile. Stage 1 ends with real numbers.

## 9. How soundness is checked

1. **Hostile kernel programs.** Tests hand the kernel explicit programs that no elaborator would make, one for each row of section 11. Such tests need no help from the elaborator.
2. **Damaged programs.** Take an accepted program, change one node, and check that the kernel refuses it, or that the program still runs without a type fault.
3. **Planted bugs in the elaborator.** The script for this exists for today's checker. Now each planted bug must be stopped by the kernel, unless it only affects inference.
4. **Proofs as text** (user, 2026-12-31). `plugins/typed-ragwort/proofs` reads S-expressions, and `Checker.lean` checks them with a proof of `Ok` for each answer. The files in
   `plugins/typed-ragwort/proofs/examples` also run on the Rust kernel, and both give the same verdicts. The Lean checker covers only the total part.
   For programs, Lean writes its proven examples to `examples/programs.txt` (`Export.lean`), and the Rust kernel has to agree with each verdict.
   **The rules have the same names** in Rust and Lean. A test in `plugins/typed-ragwort/kernel/tests/rules.rs` fails if a rule in Lean is neither in the Rust kernel nor listed
   there as not needed for a check, rules for declarations included.
   **Nonsense in one place.** The tests replace each part of each example, one at a time, by a term that has no type. The kernel has to refuse all of them.
   **Comparison with Lean.** Export `total:` definitions and compare the verdicts. Two differences need care: equality of sums needs explicit proofs in Lean, and Lean accepts some things that this kernel refuses.
5. **Fast paths off.** Run all tests a second time with only the slow rules. The verdicts must match.
6. **A written proof**, best checked by a machine. See below.

### What is known, and what is not

| Part | Known result |
|---|---|
| Use counts with dependent types | Quantitative Type Theory (Atkey 2018), used in [Idris 2](https://arxiv.org/abs/2104.00480) |
| Erasure, consistency and normalization with such counts | [Abel, Danielsson and Eriksson 2023](https://research.chalmers.se/en/publication/537991), formalized in Agda. Erasure is proven with limits: the context must be consistent, and matches on erased data are restricted |
| Proof-irrelevant equality in a predicative theory | [Pujet and Tabareau 2022](https://hal.archives-ouvertes.fr/hal-03367052v1) prove decidability and consistency for a related system. Its transport rule may differ from the one here, which has to be compared |
| Lean's kernel | [Lean4Lean](https://arxiv.org/html/2403.14064v3): even there the full soundness proof is not finished, and the work found a soundness bug |
| **All of it together, with `prog` code, `Any`, subtyping, sums in type equality, effects and `call/cc`** | **No proof that I know of** |

I know these papers from abstracts and summaries. The exact statements must be read before anything is built on them.

### Proof policy

The user decided on 2026-12-30 to keep one master version of the rules in Lean, from now on, and to change it along with them.

- A promise without a proof is marked, and the build of the Lean project fails if the list of proven promises is wrong.
- The compiler may trust a rule only after S1 is proven for it. Until then types only report errors, and all checks at run time stay.
- If no proof is found for a rule, the compiler does not rely on it.
- The proof is about the rules and not about the Rust code, so the tests above stay necessary. Later, both can run the same programs, and the answers are compared.

A proof of everything is a research project. S2 has to come before S1, because narrowing trusts erased proofs. The order is:

1. S2 without data types and definitions. **Proven on 2026-12-30.** It covers functions, `let`, `if`, subtyping, narrowing and the primitives in the Lean rules.
2. S1 and S3 for the same part. **Proven on 2026-12-30.** It also covers `Any`, untyped calls, `assert-type`, `raise`, `guard` and `call/cc`. It says that a program never goes wrong in the machine of the Lean project, so an overflow or another ordinary error can still happen.
3. The heap: `letrec`, `set!` and boxes. **Proven on 2026-12-30.** It includes typed functions that call themselves.
4. Data types, `match`, fields and the test `S?`. **Proven on 2026-12-30.** Generic types such as `(Pair a b)` and mutable fields are included.
5. Data types that contain themselves. **Proven on 2026-12-30** for lists, trees and types below other types, as in `(struct: (a) Tree ([value a] [children (List (Tree a))]))`. Callbacks and mutable fields with the type itself are included, as in `(struct: Button ([on-click (-> (Button) Void) #:mutable]))`, and so are boxes. Total functions that return the type itself are included, as in `(enum: Choice (Leaf [value Int]) (Node [next (=> (Bool) Choice)]))`, and so are types that refer to each other, as in `Folder` with a list of `Entry` and `Entry` with a `Folder`. Not allowed: a total function that takes the type itself or another type of its group, and a type that mentions a field which contains the type itself, as in `(struct: Chain ([next Chain?] [same (= next next)]))`. With these two limits, S1 to S3 hold for **every** module that the rules accept.
6. Definitions. **Proven on 2026-12-30** for S1 to S3. A module is a chain of `let`s around its main program, also with functions that call each other. S2 is about modules in which no definition has to run first: after `(define: x Never (raise 1))` there is a proof of `False`, but nothing after that definition ever runs. A definition with open levels or modes is checked once for each level and mode that is used. That needs no rule (`identity_each_level`, `call_each_mode`).
7. Effects and handlers. **Proven on 2026-12-30** for S1 and S3. A handler may resume `k` once, drop it, or keep it for later. A second use of `k` and an effect without a handler are ordinary errors. S2 needed nothing new, since total code cannot perform. `effect/copy` and `effect/cancel` are included. The Lean machine does not run `after` thunks by itself, see section 5a.

8. Untyped code. **Proven on 2026-12-30** for S1 and S3, see section 5, with `table-copy`. Not covered: that Rust and the runtime behave as section 10 says.
9. Containers, forms of functions, single variants, `#:symbols` enums, wider lists and signatures of basic operations. **Proven on 2026-12-30** for S1 to S3. Most of them are definitions, see section 5a.
10. Recursion in total code, and effects whose answer has a type that depends on the request. **Proven on 2026-12-31** for S1 to S3.
11. Typed equality (section 4.7), with types as relations between terms instead of sets of terms. **Proven on 2026-12-31** for S1 to S3 and all rules above, also for whole modules and untyped code. All examples and attacks of the Lean project use these rules now. The first version of the rules and its proofs were removed on the same day. They are in git up to `5a87505`.

12. The comparison that the kernel runs (section 8). **Proven on 2026-12-31**: its "yes" is right, and S1 to S3 hold for rules that use it. It is not proven that it finds
    everything, and some equalities it does not find.

13. Constructors for untyped code (section 10, Gate A). **Proven on 2026-12-31**: no untyped code goes wrong with constructors that check each field. No new rule was needed.

14. `set!` on local variables in total code (section 7). **Proven on 2026-12-31** for a small language with two variables, `if` and nested loops.

**What `Any` promises about data.** A value of a `struct:` or `enum:` without parameters keeps the types of its fields when it enters `Any`, so `(S? x)` gives them back. The result has the mode `prog`, since types only know that an `Any` is some value and not what its fields are. For a type with parameters, `(S? x)` gives the type with all parameters `Any`, if each one is covariant or exact. No test can tell what the parameters were.

**Comparing two types does not always end, so the kernel needs its limit.** In code that takes a proof of something false as an argument, such as `(Int = (=> (Int) Int))`, a total term can evaluate in a circle (`loop_accepted` and `loop_circle` in Lean). No closed program can give such a proof, but the kernel also checks code that nobody can call. Closed total terms are different: each one has a result (`closed_ends`, `closed_data_ends`). Running out of fuel refuses the program, so it cannot break S1 to S3.

## 10. When the compiler may trust types

Gates A to C of SPEC.md section 6 stay. This plan adds:

- **Gate D:** the code comes from a program that the kernel accepted, and its erasure matched.
- **Gate E:** an operation that is unchecked because of a test must not be moved above that test. In `(if (int? x) (+ x 1) 0)`, the unchecked `+` is valid only inside the branch. Inlining, CSE and loop-invariant code motion must respect this. The same holds for a function with an erased proof parameter: its body is valid only when it is called.
- Use count `1` never justifies leaving out a check.

### What the runtime must keep true

A `struct:` is a sealed, strict table at run time, but the proofs know only constructors with a fixed number of fields. They apply because of the following. A change to tables must keep it, or the proofs say nothing about real programs.

| The proofs assume | What the runtime does |
|---|---|
| A value keeps its fields | `table-set!` with a new key, `table-delete!` and `table-clear!` on a typed table are errors |
| An immutable field never changes | Its key is read-only, also for `table-set!` |
| A value keeps its type | The type and the meta table of a typed table cannot change. Copies and frozen tables keep the type |
| `S?` is true only for values of `S` | It compares the type and not the keys |
| Only the typed constructor makes a value | **Gate A.** A type of typed code has the mark `CHECKED` since 2026-12-31. `make-typed-table`, `struct-copy` and `push_shaped_table` refuse such a type. See below |
| Untyped code finds no erased field | They do not exist at run time, so `table-ref` gives what it gives for any unknown key |
| Resuming a coroutine twice at the same place is an error | A coroutine that runs, waits for an effect or has ended cannot be resumed |
| The number of arguments picks the clause of a `case-lambda`, and the rest arguments become a new list | It does. This has to stay the same as in section 5a |
| Native containers behave like their definitions | Tests have to compare them, see section 5a |
| An operation of the runtime gives a result of its declared type, or raises an error | Each signature in `builtins.rgt` is trusted. A test has to call each one |
| `+`, `-` and `*` on `Int` give an `Int` or an error | **Not needed since 2026-12-31**, see below. **Gate C.** Untyped `+` gives a big number when the result needs more than 63 bits. Where an `Int` is expected, typed code tests the result, see below. Where a `BigInt` is expected, it uses the untyped ones |
| Numbers are computed as in `Numbers.lean` | Tests compare them. On 2026-12-31, 180,000 random cases of `runtime/common/num` gave the same, to the last bit. They cover `+`, `-`, `*`, `/`, `<` and `=` for all kinds of numbers |
| `(int? x)` is true only for an `Int` | It is the test `exact-integer?`. `integer?` is true for `2.0` |
| A host function gives a result of its declared type, or an error | **Gate B.** Its result is an `Any`, which typed code checks. A host function with a typed result needs a check in the code that calls it |
| `k` takes only answers, and `effect/copy` and `effect/cancel` are operations of their own | Not yet: `effect.rg` calls `k` with the secret symbols `%copy` and `%cancel`. This is right as long as every value has the same form. It has to change before the compiler gives `k` an unboxed answer, such as a raw `f64` |
| Only `k` answers a `perform` | The coroutine of a `handle` is hidden: `co/running` never returns it, and `co/yield` passes through it |

**Programs see one kind of integer** (user, 2026-12-31: "i want to drop fixnums altogether as a user-visible concept in ragwort"). The `Int` of a program is the kernel's `BigInt`, an integer
of any size, so its arithmetic is that of untyped code and needs no check. The kernel's own `Int` has at most 63 bits. No program can name it, and the elaborator makes only literals of it,
which it widens at once. The rules and their proofs did not change. An optimizer could later use it where it proves that numbers stay small.

**Gate C needs no new operation**, if it is ever needed. The elaborator would write `(let ((r (+ a b))) (if (fixnum? r) r (out-of-range '+ a b)))` for an `Int` result, with intrinsics that exist. The error names `+` and
its arguments. The same form is right for every operation whose result can need more than 63 bits, such as `quotient`, where only `MIN / -1` does, `abs` and `arithmetic-shift`.
A test runs `+`, `-`, `*` and `quotient` at both limits, in compiled code and in bytecode.

**What Gate A needs.** Lean cannot check what the runtime does, but it proves that the following is enough (`CheckedConstructors.lean`):

1. **The types of `struct:` and `enum:` get a mark, and `make-typed-table` and `push_shaped_table` refuse a marked type at run time** (user, 2026-12-31). This one check is
   enough: a program that gets hold of such a type can only ask whether a table has it. So no part of the runtime has to keep these types secret.
   - **Built on 2026-12-31.** `Tables::make_checked_type` and `make_checked_enum` make marked types, and variants, frozen tables and copies keep the mark. The error is `wrong-type`.
   - The compiler replaces some calls of `make-typed-table` by code that allocates the table in place, or by no table at all. `Intrinsic::makes_table_of` decides this in every
     place, and says no for a marked type.
   - `struct-copy` expands to `make-typed-table`, so it is refused for these types until it uses the new form.
   - `struct:` binds no `P-type`. Then the usual mistake is an unbound variable, before the program runs. Safety does not depend on it.
   - Typed code has its own form: **`(make-typed-table: T v ...)`** (user, 2026-12-31). `T` is a type that is known at compile time, such as `Handler` or
     `(Pair Int String)`. The kernel checks each value against the type of its field, so nothing is checked at run time. For the kernel, it is a call of the
     constructor and needs no new rule. `(Handler f)` means the same.
   - Typed code cannot use the untyped `make-typed-table`, also not as a value. `typechk` refuses it since 2026-12-31 (`untyped-only` in `builtins.rgt`). A plain
     `define` can still call it and hand the result to typed code as an `Any`. This is why the check at run time is needed: `assert-type` would take a fake struct
     for a real one.
   - **Plain code may use the new form too, and it is checked there** (user, 2026-12-31). `Any` is the mark for a value that nobody checked: the kernel never lets an
     `Any` into a field with another type. So the elaborator looks at each value. If its type is known, as for a literal, a wrong one is an error at compile time.
     If it is an `Any`, the elaborator adds the check of point 2, and a wrong one is an error at run time. The kernel then checks the result like typed code, so a
     check that the elaborator forgets is refused. `T` has to be known at compile time here as well. This is the checked constructor written in place, and needs no new
     rule.
   - A `typed-lambda` in a plain `define` has to be checked before its body may contain the form. `typechk` skips such a body today.
   - **What the form compiles to must not be a standard intrinsic**: any module can call those with `rg/intr`, which is by design. It has to be an operation of the
     compiler that only code which the kernel accepted can contain. **This is `make-checked-table`**, built on 2026-12-31. It is marked as compiler-only, so `rg/intr` does not find it.
     It is as fast as `make-typed-table`: the table is allocated in place, or not made at all. No form uses it yet, since that is the elaborator's part.
2. For untyped code, the typed module exports a constructor that takes `Any` for each field and checks it: `assert-type` for a basic type, `S?` for another struct, and
   a test for `#nil` for a type with `?`. A wrong field is an ordinary error.
3. **Functions are checked at each call**, since no test can tell in advance what one returns. In a struct that untyped code may see, a field of the type
   `(-> (Int) Int)` is stored as a `(-> (Any) Any)`. When typed code reads the field, the elaborator wraps the function so that each result is checked. When typed code
   stores a function of its own there, the wrapper checks the arguments. So untyped code may put any function into the field and call any that it finds. A wrong
   function is an error at the call.
   - A call through such a wrapper costs one check for each argument or result. A struct that untyped code never sees stores its functions directly, without checks.
   - A wrapped function is a new object, so `eq?` tells it apart from the original.
   - A field with a total function (`=>`) stays closed to untyped code. No check at run time shows that a function always returns, and proofs rely on that.
     The struct has to use `->` there.

`make-typed-table` may also run these checks itself and accept a marked type. That is the same program.

`table-freeze!` can make a mutable field read-only, also when untyped code calls it. So **a typed write keeps its check**, and only reads can do without one. This is in the Lean machine (`Prim.freeze`), which freezes a whole struct. Freezing a single key only makes fewer writes fail.

## 11. Known ways to break it

Each row becomes a hostile test before the rule it belongs to is written.

| Attack | What stops it |
|---|---|
| Erased proof that loops: `(total: (lie) -> (= Int String) (lie))` | Each call of itself needs a proof that something gets smaller, and erased positions accept total terms only |
| Total function that calls itself with the argument it got | Nothing is smaller than itself (`not_smaller`) |
| Total function that calls itself with something from inside of an `Any` | A field of type `Any` is smaller than its value, but in types it has nothing inside, so no call can go on from there |
| Function that hands out its own view of itself, which takes one more argument | The argument is a proof that only a smaller call has. At run time, a wrong number of arguments is an ordinary error |
| Handler that answers a request with the type for another request | The type of the answer mentions the request, and only a test of the request changes it |
| `Type : Type` | Universe levels |
| Definition that proves `False` by naming itself: `(theorem: p False p)` | A definition is checked with only the earlier ones |
| Data type with itself to the left of a total arrow | Positivity |
| The same in two steps, through another type of the group | Positivity counts all types of the group |
| A struct that claims to be AnySafe and hides a typed function in a generic field, as in `(Wrap (=> (Int) Int))` | All arguments of the generic type have to be AnySafe too. The Lean rules missed this until 2026-12-30 |
| Untyped code writes a string into a `(Vector Int)` | The parameter of `Vector` is `exact`, so only a `(Vector Any)` enters `Any` |
| A `(Vector Int)` is used as a `(Vector Number)`, which then gets a float | `Vector` is not covariant. A mutable field may not mention a covariant parameter |
| A `case-lambda` with one typed clause enters `Any` | All clauses have to be AnySafe |
| Untyped code reads or writes a field with `table-ref` or `table-set!` | Fields are AnySafe, and only `Any` fields of an AnySafe type are mutable |
| Untyped code makes a `struct:` with wrong fields | Gate A |
| Proof about a mutable field, which then changes | A `match` on data with mutable fields is `prog` and gives no proof |
| The same through `Any` and a struct predicate | Section 5: `=>` functions do not survive `Any` |
| The same through a mutable cell | Reading a cell is `prog` |
| Total function that calls itself through `letrec` or a later module variable | Reading such a variable is `prog` |
| Type that mentions a variable which `set!` changes | Reading it is `prog`, so types cannot mention it |
| `call/cc` returns twice with different values for one type | Types mention the bound value and not the call |
| Predicate over the contents of a mutable table, then a write | Reading the table is `prog`, so `Where` cannot use it |
| `eq?` in a type: equal terms, different objects | `eq?` is `prog` for everything that is allocated |
| `m + 1 = 0` for sizes | `Nat` |
| Overflow makes a size wrong | Typed arithmetic traps |
| Call with too few arguments, so that a proof is never given | Functions take all arguments at once |
| Program that returns a proof it never finished | Terms with a type in `Prop` must be total |
| Comparing `prog` functions by evaluating their bodies, which drops an effect | Only calls and `let`s that are marked as total are evaluated |
| `0.0`, `-0.0` and `NaN` as equal or unequal type arguments | Float literals are equal if their bits are. No float arithmetic in types |
| Kernel computes something other than the runtime | Few primitives compute in types. Each has a test against the runtime |
| Untyped code calls a function without its proof | Erased parameters are not `AnySafe` |
| Untyped code builds a `Vec` with a wrong size | Gate A |
| Untyped code freezes a struct, and typed code writes to it | A typed write keeps its check |
| Two uses of `k` through `call/cc` or `effect/copy` | The runtime check stays |
| `effect/copy` or `effect/cancel` on an ordinary function. The library calls `k` with a marker symbol, so `(-> (Int) Int)` would get a symbol | They take a `(Resume R B)`, which only a handler makes. It costs nothing at run time. `Any` cannot be turned back into a `Resume` |
| Unchecked operation moved above its test | Gate E |
| Elaborator checks one program and compiles another | Erasure must match the source |
| Program that is small but expands exponentially | Work limit |

## 12. Stages

Each stage is useful by itself. The format of kernel programs holds modes, use counts, levels and erased parameters **from stage 1**, since they touch every rule.

**Stage 1: a kernel for today's types.** Explicit programs, the rules of section 4 marked [1], and the erasure comparison. Types do not mention values yet, except in the evidence for `down`.
Done when: all tests of `plugins/typed-ragwort/checker` pass with the kernel on, planted elaborator bugs are caught, and the cost is measured.

**Stage 2: dependent functions.** `total:`, `=>`, modes, universes, structural recursion, evaluation in types, type functions, effects whose answer depends on the request, generics over containers and arguments that are generic themselves.
Done when: the `Api` example works, ordinary code takes no slow step, and the comparison with Lean runs.

**Sizes work before stage 3** (Lean, 2026-12-31, `SizedLists.lean`): `(Where [xs (List Int)] (= (length xs) n))` is `{x : A | test}`, which has a rule already. So a type can say how long
a list is, and `first` can refuse the empty list without a check at run time. The length exists only in types.

**The rule for sums is proven too** (user, 2026-12-31; `Sums.lean`, `Append.lean`). `append` takes a list of `m` and a list of `n` elements and gives one of `m + n`, for each
type of the elements in `Type 0`. It needed three rules:
- (sum): two terms of type `Int` are equal if their standard forms are. For `BigInt`, both must also be calculations with `+`, `-` or `*`, or literals in their simplest form.
- From a proof that the test `(= a b)` gives `#t`, a proof that `a` and `b` are equal, for `Int`s.
- The other way round.

Notes for the Rust version:
- The comparison evaluates each side of a `+` before it collects the parts. Otherwise `(length (Cons 5 xs))` would not be `(+ (length xs) 1)`.
- First it looks for parts that are written in the same way, by sorting them. Each step costs fuel, and so do large factors. Lean compares each part with all others, which is too
  slow for long sums.
- Only the parts that are left are compared with the full comparison, each with each other in the worst case. This finds `(f (+ x 1))` and `(f (+ 1 x))`. Each pair must be asked once: asking
  twice doubled the time with each level of nesting.
- The rule is only about types. The compiler may not regroup sums with it, since `(m + n) - n` can overflow where `m` does not.
- Products are multiplied out, also of unknown numbers: `(* m (+ n 1))` is `(+ (* m n) m)`. This can make a term much larger, so one multiplication may make at most 100 products in Lean
  (`mostParts`). Above that, the product is one part. The limit decides which programs are accepted, so it has to be the same everywhere, and Rust must also charge fuel.
- The same term can stand in several products, so equal terms get one name first (`represent`), and then the products are compared by name.

**Stage 3: indexed types.** Indices, dependent `match`, `Nat`, sums in type equality, `Where`, unification.
Done when: `vappend` works, and impossible arms can be left out.

**Stage 4: proofs.** User-written statements, proofs of inequalities, equality of functions if wanted.
Done when: an index into a vector can be proven to be in range, and `sort` can be shown to keep the length.

The kernel can be built and tested without the adapter from the real expander. Nothing reaches users without it. It belongs to `ragwort-optimizer` (section 7).

## 13. What changes in SPEC.md

Nothing yet. If the stages are built:

- Principle 5 ("zero function coloring") gets one exception: total or not. It shows only in code that types or proofs use. Which effects a function performs stays out of its type.
- `(Effect Req Res)` becomes the simple case of `(Effect [r Req] Res)`.
- `narrow` becomes the elaborator's way to find evidence, and is no longer trusted.
- Generic types are no longer limited to rank 1.
- `Nat` joins the numeric types.
- **Use of `k` twice becomes an error** where the checker can see it. The test "Resuming twice" in `tests/effects.rs` accepts `(append (k #t) (k #f))` today, and the effects runtime being built raises `continuation-used` for it. With `effect/copy` it is correct.

## 14. Costs

- Three more concepts for those who write types and proofs: total code, use counts, evidence. Ordinary typed code shows none of them.
- Dependent code has no linear bound, and its errors are harder to read.
- Inference is weaker through type functions: from `(value-of a) = Float` nothing follows about `a`.
- Two implementations of subtyping and `AnySafe` must be kept in step. That is the price of an independent kernel.
- Typed code is checked twice, which costs time and memory at each load.
- Proofs about mutable data are not possible. Freeze or copy it first.

## 15. Open questions

Decided: total functions are written `total:` and `=>` (2026-12-30).

1. **Kernel for library code:** check libraries once when ragwort is built, and trust the stored result at load?
2. **More rules for equality**, such as for the variants of an enum: typed equality makes them possible, and each one needs a proof first.
3. **Equality of functions** that agree on all arguments: the kernel sees it when it can compare the two calls by itself. When it needs a proof by the programmer, a new rule is necessary. Stage 4 decides.
4. **Order of proofs and code:** does stage 2 wait for the proof of stage 1?
