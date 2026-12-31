import Typekernel.Export

/-- Writes the programs for the Rust kernel: `lake env lean --run ExportPrograms.lean examples/programs.txt` -/
def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | [path] => IO.FS.writeFile path Typekernel.Core.Export.text; return 0
  | _ => IO.eprintln "usage: ExportPrograms.lean FILE"; return 1
