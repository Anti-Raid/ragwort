/-!
# S-expressions

A small reader for proofs that are written as text. It reads one character after the other, keeps the open lists on a stack and never looks ahead.
-/

namespace Typekernel

inductive Sexpr where
  /-- A name or a number -/
  | word (text : String)
  | string (text : String)
  /-- `line` is where the list starts. -/
  | list (line : Nat) (items : List Sexpr)
  deriving Repr, Inhabited

namespace Sexpr

/-- A list that is not closed yet. The items are in reverse. -/
structure Open where
  close : Char
  line : Nat
  items : List Sexpr := []

/-- What the reader is in the middle of -/
inductive Inside where
  | nothing
  | comment
  | word (text : String)
  | string (text : String)
  /-- After a `\` in a string -/
  | escape (text : String)

structure Reader where
  line : Nat := 1
  inside : Inside := .nothing
  /-- The items outside of all lists, in reverse -/
  top : List Sexpr := []
  /-- The innermost list comes first. -/
  lists : List Open := []

def Reader.add (r : Reader) (item : Sexpr) : Reader :=
  match r.lists with
  | [] => { r with inside := .nothing, top := item :: r.top }
  | l :: rest => { r with inside := .nothing, lists := { l with items := item :: l.items } :: rest }

/-- Ends the current word. -/
def Reader.endWord (r : Reader) : Reader :=
  match r.inside with
  | .word text => r.add (.word text)
  | _ => { r with inside := .nothing }

/-- A character outside of strings and comments -/
def Reader.plain (r : Reader) (c : Char) : Except String Reader :=
  match c with
  | '(' => .ok { r.endWord with lists := { close := ')', line := r.line } :: r.endWord.lists }
  | '[' => .ok { r.endWord with lists := { close := ']', line := r.line } :: r.endWord.lists }
  | ')' | ']' =>
    let r := r.endWord
    match r.lists with
    | [] => .error s!"line {r.line}: there is no list to close"
    | l :: rest =>
      if l.close = c then .ok ({ r with lists := rest }.add (.list l.line l.items.reverse))
      else .error s!"line {r.line}: expected `{l.close}` for the list from line {l.line}"
  | ';' => .ok { r.endWord with inside := .comment }
  | '"' => .ok { r.endWord with inside := .string "" }
  | c =>
    if c.isWhitespace then .ok r.endWord
    else match r.inside with
      | .word text => .ok { r with inside := .word (text.push c) }
      | _ => .ok { r with inside := .word (String.singleton c) }

def Reader.step (r : Reader) (c : Char) : Except String Reader := do
  let r ← match r.inside with
    | .comment => if c = '\n' then pure { r with inside := .nothing } else pure r
    | .string text =>
      if c = '"' then pure (r.add (.string text))
      else if c = '\\' then pure { r with inside := .escape text }
      else pure { r with inside := .string (text.push c) }
    | .escape text =>
      match c with
      | 'n' => pure { r with inside := .string (text.push '\n') }
      | '"' | '\\' => pure { r with inside := .string (text.push c) }
      | _ => throw s!"line {r.line}: unknown escape `\\{c}`"
    | _ => r.plain c
  return if c = '\n' then { r with line := r.line + 1 } else r

/-- All expressions of a text -/
def parse (text : String) : Except String (List Sexpr) := do
  let r ← text.toList.foldlM Reader.step {}
  match r.inside, r.endWord with
  | .string _, _ | .escape _, _ => throw "a string is not closed"
  | _, r =>
    match r.lists with
    | [] => return r.top.reverse
    | l :: _ => throw s!"line {l.line}: this list is not closed"

end Sexpr
end Typekernel
