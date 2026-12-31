import Typekernel.Script

/-!
# Proofs as text, checked

The files in `examples` are checked with each build. `CheckFile.lean` checks any other file.
-/

namespace Typekernel.Core.Script

/-- Stops the build with the message if the text is refused. -/
def expect (name text : String) : IO Unit :=
  match run text with
  | .ok _ => pure ()
  | .error message => throw (.userError s!"{name}: {message}")

#eval expect "numbers.scm" (include_str "../examples/numbers.scm")
#eval expect "append.scm" (include_str "../examples/append.scm")
#eval expect "pairs.scm" (include_str "../examples/pairs.scm")
#eval expect "programs.scm" (include_str "../examples/programs.scm")
#eval expect "first.scm" (include_str "../examples/first.scm")
#eval expect "attacks.scm" (include_str "../examples/attacks.scm")

/-! The tests notice when something is accepted by mistake, or refused by mistake. -/

#guard message "(define: x Int 1)" = "accepted"
#guard message "\n(refused (define: x Int 1))" = "line 2: this is accepted"
#guard message "(theorem: x (= 1 2) refl)" = "line 1: these terms are not equal:\n  1\n  2"
#guard !accepts "(run (+ 1 2) 4)" && accepts "(run (+ 1 2) 3)"
#guard !accepts "(equal (+ 1 2) 4)" && !accepts "(not-equal (+ 1 2) 3)"

/-! ## The reader -/

#guard message "(define: x Int 1" = "line 1: this list is not closed"
#guard message "(define: x Int 1]" = "line 1: expected `)` for the list from line 1"
#guard message ")" = "line 1: there is no list to close"
#guard message "(define: x String \"a" = "a string is not closed"
#guard accepts "; a comment with ( and \"\n(define: x String \"a \\\" ) ; \\n\")"
-- Deep nesting does not stop the reader.
#guard (Sexpr.parse (String.ofList (List.replicate 100000 '(') ++ String.ofList (List.replicate 100000 ')'))) matches .ok [_]

end Typekernel.Core.Script
