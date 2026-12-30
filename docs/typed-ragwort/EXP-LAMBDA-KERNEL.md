# Experimental plan: a dependently typed kernel for typed ragwort

Status: **plan of 2026-12-30, nothing is built.** [SPEC.md](SPEC.md) still describes what the checker does. Where this plan differs from it, section 13 says so.

Typed ragwort gets one core language in which types are ordinary terms, as in Lean 4, and in which each variable says how often it may be used, as in Idris 2. A small **kernel** checks fully explicit programs in that language. Today's checker becomes the **elaborator**: it infers what the source leaves out and hands an explicit program to the kernel. Ordinary code keeps today's linear path.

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
  │  elaborator       runtime/typechk: inference, unification, messages
  ▼
kernel program        every type argument, cast, proof and use count written out
  │  kernel           runtime/typekernel: checks only, infers nothing
  ▼
accepted ──► erase ──► must equal the resolved terms ──► compiler
```

1. **The kernel is a crate of its own** and shares no code with the elaborator, not even `ty.rs`. A mistake must then be made twice to get through.
2. **The kernel checks the program that runs.** Erasing the kernel program must give back the resolved terms of the source. This is one linear comparison. Without it, a bug in the elaborator could get a different program checked than the one that is compiled.
3. **The kernel never guesses.** It has no metavariables, no overloads and no search. If something is missing, the program is rejected as an internal error of the elaborator.
4. **The kernel runs on all typed code by default.** It can become optional later if measurements ask for it, but not for code whose types the compiler trusts.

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
       | Π(π x : A) →ε B              function type, B may mention x
       | λ(π x : A). t | t u
       | let π x : A = t in u
       | D ā | C ā                    declared type, constructor
       | match | if
       | fix                          recursion, see 3.5
       | a =_A b | refl | transport P p t
       | False | absurd A p
       | up B t                       to a wider type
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

`Type 0 : Type 1 : Type 2 …`. Without levels, `Type : Type` would make `False` provable. Users do not write levels; the elaborator finds them, and moves between levels are explicit in the kernel.

`Prop ℓ` holds statements. Any two proofs of one statement are equal, and proofs are always erased. Two differences from Lean:

- **`Prop` is predicative**, so a statement about all types of level ℓ lives above ℓ. An impredicative `Prop` together with proof-irrelevant equality breaks normalization ([Abel and Coquand 2020](https://arxiv.org/abs/1911.08174)). They leave open whether the predicative case is safe. If it is not, checking can run out of work, but `False` does not become provable by that.
- **Only `False` and equality can be used to make non-proofs.** Lean also allows this for termination proofs (`Acc`), and Carneiro names that kind of elimination as the reason why Lean's type equality is undecidable ([slides](https://www.math.uwo.ca/faculty/kapulkin/seminars/hottestfiles/Carneiro-2025-02-06-HoTTEST.pdf)).

There are no user axioms. A program that cannot prove something uses `assert-type` or an ordinary test.

### 3.5 Recursion in total code

1. **Structural.** The function names one decreasing parameter. A recursive call must pass a variable that a `match` on that parameter bound, directly or through further matches. The kernel looks at nothing else: no reduction, no calls through other functions. Such functions unfold in types.
2. **By measure.** The function gives a term of type `Nat`, and each recursive call carries a proof that the measure got smaller. Such functions **do not unfold in types**. The elaborator gets an equation for one step as a theorem instead.

The first rule is deliberately weak, so that it is easy to get right. Everything it refuses can use the second.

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
- Sums are kept in a sorted standard form (`2·n + m + 1`), and that form is part of type equality. So `n + 1` and `1 + n` are the same type index without a proof. This is a rule of the language and not a fast path, since it decides which programs are accepted.
- Inequalities are never part of type equality. The elaborator finds the proof (which facts to add up, with which factors), and the kernel checks the sum.
- `Float` arithmetic does not compute in types. The kernel would have to match the runtime bit for bit, including `NaN`.

## 4. Kernel rules for stages 1 and 2

`Γ ⊢ε t : A ▹ U` reads: `t` has type `A`, running it has mode `ε`, and it uses the variables of `Γ` as `U` says. `Γ ⊢0 t : A` is the same with mode `total` and `U` ignored. `≡` is type equality, `≤` is subtyping.

```text
(Var)     x :π A ∈ Γ
          ─────────────────────────   prog instead of total if a `set!` assigns x
          Γ ⊢total x : A ▹ {x: 1}

(Sort)    Type ℓ : Type (ℓ+1)         Prop ℓ : Type (ℓ+1)

(Pi)      Γ ⊢0 A : s₁ ℓ₁     Γ, x :0 A ⊢0 B : s₂ ℓ₂
          ─────────────────────────────────────────────
          Γ ⊢0 Π(π x : A) →ε B : s₂ (max ℓ₁ ℓ₂)

(Lam)     Γ, x :π A ⊢ε t : B ▹ (U, x: ρ)     ρ ≤ π
          ─────────────────────────────────────────────
          Γ ⊢total λ(π x : A). t : Π(π x : A) →ε B ▹ U

(App)     Γ ⊢δ f : Π(π x : A) →ε B ▹ U     Γ ⊢total a : A ▹ V
          ───────────────────────────────────────────────────   if π = 0: Γ ⊢0 a : A
          Γ ⊢(δ ⊔ ε) f a : B[a/x] ▹ U + π·V

(App-P)   Γ ⊢δ f : Π(π x : A) →ε B ▹ U     Γ ⊢prog a : A ▹ V     x not in B     π ≠ 0
          ─────────────────────────────────────────────────────────────────────────────
          Γ ⊢prog f a : B ▹ U + π·V

(Let)     Γ ⊢total t : A ▹ U     Γ, x :π A := t ⊢ε u : B ▹ (V, x: ρ)     ρ ≤ π
          ────────────────────────────────────────────────────────────────────
          Γ ⊢ε let π x : A = t in u : B[t/x] ▹ π·U + V

(Let-P)   Γ ⊢prog t : A ▹ U     Γ, x :π A ⊢ε u : B ▹ (V, x: ρ)
          ρ ≤ π     π ≠ 0     x not in B
          ────────────────────────────────────────────────────────────────────
          Γ ⊢prog let π x : A = t in u : B ▹ π·U + V

(Eq)      Γ ⊢ε t : A ▹ U     A ≡ B     Γ ⊢0 B : s ℓ
          ─────────────────────────────────────────
          Γ ⊢ε t : B ▹ U

(Up)      Γ ⊢ε t : A ▹ U     A ≤ B
          ─────────────────────────
          Γ ⊢ε up B t : B ▹ U

(If)      Γ ⊢total b : Bool ▹ U
          Γ, p :0 (b = #t) ⊢ε t : P #t ▹ V      Γ, q :0 (b = #f) ⊢ε u : P #f ▹ W
          ───────────────────────────────────────────────────────────────────────
          Γ ⊢ε if b t u : P b ▹ U + (V ⊔ W)

(Down)    x not assigned     Γ ⊢0 p̄ : results of tests on x     the test table allows A to B with p̄
          ─────────────────────────────────────────────────────────────────────────────────────────
          Γ ⊢total down B x p̄ : B ▹ {x: 1}

(Transp)  Γ ⊢0 p : a =_A b     Γ ⊢0 P : Π(x : A) →total Type ℓ     Γ ⊢ε t : P a ▹ U
          ──────────────────────────────────────────────────────────────────────────
          Γ ⊢ε transport P p t : P b ▹ U          and  transport P p t ≡ t  if  a ≡ b

(Absurd)  Γ ⊢0 p : False
          ───────────────────────────
          Γ ⊢total absurd A p : A ▹ 0

(Perform) Γ ⊢δ f : Effect (r : Q) (R r) ▹ U     Γ ⊢total a : Q ▹ V
          ─────────────────────────────────────────────────────────
          Γ ⊢prog perform f a : R[a/r] ▹ U + V

(Handle)  Γ ⊢prog body : B ▹ U
          Γ ⊢total fᵢ : Effect (r : Qᵢ) (Rᵢ r) ▹ Vᵢ
          Γ, v :ω Qᵢ, k :πᵢ (Π(ω a : Rᵢ[v/r]) →prog B) ⊢prog armᵢ : B ▹ (Wᵢ, k: ρᵢ)     ρᵢ ≤ πᵢ
          ─────────────────────────────────────────────────────────────────────────────
          Γ ⊢prog handle body [(fᵢ v k) armᵢ]… : B ▹ ω·(U + ΣVᵢ + ΣWᵢ)
```

- If the test of an `if` is `prog`, the branches get no evidence and the type does not mention the test. `match` follows the same pattern: each arm gets the fields and an erased proof that the value equals that constructor.
- `handle` counts everything as `ω`, since an arm can run again for the next `perform`.
- Equality on functions includes `(λx. f x) ≡ f`. Struct values without mutable fields are equal if their fields are.
- **Subtyping stays out of type equality.** It is looked at only where an `up` stands. The kernel has its own version of the rules in SPEC.md section 4, plus `→total ≤ →prog` and `Nat ≤ Int`.
- **Narrowing becomes evidence.** Today `narrow.rs` is trusted. In the kernel, `down` names the test that justifies it, so a wrong narrowing is refused.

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
| `#:measure e` | Recursion by measure |

- **Inferred variables must be listed**, as `[a n m]` above. Letting unknown names become variables would turn a misspelt type into a generic function without an error.
- `Type`, `Prop` and `(= a b)` have meaning only inside types and proofs. No type exists at run time, so code cannot ask what `a` is.
- There is no search for something like `Ord a`. It is passed as an ordinary value. A search can be added to the elaborator later without a change to the kernel.

`Partial` and `keyof` become total functions over a list of fields, together with a type `(Record fields)` for plain tables. That needs typed plain tables, which the SPEC does not have yet. They are a separate piece of work, and Discord data needs them whether or not this plan is built.

## 7. The elaborator

1. **Ordinary code takes today's path.** Generic calls with simple types keep the two-phase inference. Real unification is used only if a callee has a dependent parameter that must be inferred.
2. **Unification solves only cases with one answer** (a variable applied to different variables). Others wait until more is known. If one is left at the end, it is an error that asks for a type.
3. **`match` on an indexed enum** solves the equations of the indices. An arm that cannot happen is left out, and the elaborator gives the kernel the proof.
4. **Facts for inequalities** come from the tests around the code. The search is linear arithmetic with a limit, and gives a checkable proof.
5. **Messages never show kernel terms** unless asked. When two types differ, the message shows the first place where they differ, with the unfolded and the written form.

## 8. Speed and limits

### Fast cases, in the order they are tried

| Case | Work |
|---|---|
| Same id | None. Terms without free variables are stored once |
| Both sides marked simple | Today's comparison |
| Same function on both sides | Compare the arguments first, unfold only if that fails |
| Sums | Compare the standard forms |
| Anything else | Unfold the newer definition first, lazily, and remember the result |

A type is **simple** if it has no parameter that a type mentions, no type function, no proof and no sort. The mark is computed once, when the type is stored, in both the elaborator and the kernel.

The slow path evaluates to closures and compares the results, instead of substituting into terms.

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
4. **Comparison with Lean.** Export `total:` definitions and compare the verdicts. Two differences need care: equality of sums needs explicit proofs in Lean, and Lean accepts some things that this kernel refuses.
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

A machine-checked proof of everything is a research project. A useful smaller goal is a proof of S1 and S3 for the stage 1 rules, then of S2 for the `total` part. If a stage has no proof, its document says so.

## 10. When the compiler may trust types

Gates A to C of SPEC.md section 6 stay. This plan adds:

- **Gate D:** the code comes from a program that the kernel accepted, and its erasure matched.
- **Gate E:** an operation that is unchecked because of a test must not be moved above that test. In `(if (int? x) (+ x 1) 0)`, the unchecked `+` is valid only inside the branch. Inlining, CSE and loop-invariant code motion must respect this. The same holds for a function with an erased proof parameter: its body is valid only when it is called.
- Use count `1` never justifies leaving out a check.

## 11. Known ways to break it

Each row becomes a hostile test before the rule it belongs to is written.

| Attack | What stops it |
|---|---|
| Erased proof that loops: `(total: (lie) -> (= Int String) (lie))` | Termination check, and erased positions accept total terms only |
| `Type : Type` | Universe levels |
| Data type with itself to the left of a total arrow | Positivity |
| The same through `Any` and a struct predicate | Section 5: `=>` functions do not survive `Any` |
| The same through a mutable cell | Reading a cell is `prog` |
| Total function that calls itself through `letrec` or a later module variable | Reading such a variable is `prog` |
| Type that mentions a variable which `set!` changes | Reading it is `prog`, so types cannot mention it |
| `call/cc` returns twice with different values for one type | Types mention the bound value and not the call |
| Predicate over the contents of a mutable table, then a write | Reading the table is `prog`, so `Where` cannot use it |
| `eq?` in a type: equal terms, different objects | `eq?` is `prog` for everything that is allocated |
| `m + 1 = 0` for sizes | `Nat` |
| Overflow makes a size wrong | Typed arithmetic traps |
| `0.0`, `-0.0` and `NaN` as equal or unequal type arguments | Float literals are equal if their bits are. No float arithmetic in types |
| Kernel computes something other than the runtime | Few primitives compute in types. Each has a test against the runtime |
| Untyped code calls a function without its proof | Erased parameters are not `AnySafe` |
| Untyped code builds a `Vec` with a wrong size | Gate A |
| Two uses of `k` through `call/cc` or `effect/copy` | The runtime check stays |
| Unchecked operation moved above its test | Gate E |
| Elaborator checks one program and compiles another | Erasure must match the source |
| Program that is small but expands exponentially | Work limit |

## 12. Stages

Each stage is useful by itself. The format of kernel programs holds modes, use counts, levels and erased parameters **from stage 1**, since they touch every rule.

**Stage 1: a kernel for today's types.** Explicit programs, the rules of section 4 for simple types, `up` and `down`, the erasure comparison, and `1` for `k`.
Done when: all tests of `runtime/typechk` pass with the kernel on, planted elaborator bugs are caught, and the cost is measured.

**Stage 2: dependent functions.** `total:`, `=>`, modes, universes, structural recursion, evaluation in types, type functions, effects whose answer depends on the request, generics over containers and arguments that are generic themselves.
Done when: the `Api` example works, ordinary code takes no slow step, and the comparison with Lean runs.

**Stage 3: indexed types.** Indices, dependent `match`, `Nat`, sums in type equality, `Where`, unification.
Done when: `vappend` works, and impossible arms can be left out.

**Stage 4: proofs.** User-written statements, recursion by measure, proofs of inequalities, equality of functions if wanted.
Done when: an index into a vector can be proven to be in range, and `sort` can be shown to keep the length.

The kernel can be built and tested without the adapter from the real expander. Nothing reaches users without it, so the adapter comes first or alongside stage 1.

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
2. **Equality of functions** that agree on all arguments: useful in proofs, and one more thing to prove sound. Stage 4 decides.
3. **Machine-checked proof:** which system, and does stage 2 wait for the proof of stage 1?
