import LeanExport.Basic

/-! Write the same proof format as leanexport, taking target names from
a file to avoid command-line length limits. This driver does not elaborate
any project source or introduce declarations into the exported environment.
-/

open Lean LeanExport

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "Expected one path to a list of names"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `AllProofs }] {}
  let names ← (← IO.FS.lines file).toList.mapM fun line ↦ do
    let some name := Syntax.decodeNameLit ("`" ++ line)
      | throw <| IO.userError s!"Invalid declaration name {line}"
    unless env.contains name do
      throw <| IO.userError s!"No such declaration {name}"
    pure name
  dumpEnv env (some names) []
