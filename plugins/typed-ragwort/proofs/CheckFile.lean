import Typekernel.Script

/-! Checks files with proofs: `lake env lean --run CheckFile.lean examples/append.scm`. -/

open Typekernel.Core

def main (files : List String) : IO UInt32 := do
  let mut code := 0
  for file in files do
    match Script.run (← IO.FS.readFile file) with
    | .ok names => IO.println s!"{file}: accepted ({", ".intercalate names})"
    | .error message =>
      IO.println s!"{file}: refused, {message}"
      code := 1
  return code
