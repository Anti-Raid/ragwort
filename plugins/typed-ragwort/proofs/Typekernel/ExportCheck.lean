import Typekernel.Export

/-! If this fails, run `lake env lean --run ExportPrograms.lean examples/programs.txt`, and then the tests of `plugins/typed-ragwort/kernel`. -/

#guard Typekernel.Core.Export.text = include_str "../examples/programs.txt"
