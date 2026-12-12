import Lake.Check.Compare

/-! Compare the requested proposition and its dependencies with an export.

Both streams are parsed as data, without importing either of their
environments. Proof checking of the submitted stream is a separate step.
-/

open Lean LeanExport

private def readEnv (file : String) : IO ExportedEnv :=
  IO.FS.withFile file .read fun h => parseStream (.ofHandle h)

private def reference (spec sol : ExportedEnv) : IO (Array Name) := do
  let target := `ExplicitRIP.Statement.answer
  if spec.constMap.contains target then
    throw <| IO.userError "The specification already contains the claimed result"
  let some (.thmInfo goal) := spec.constMap[`RipCheck.expected]?
    | throw <| IO.userError "Missing reference proposition"
  let some (.thmInfo result) := sol.constMap[target]?
    | throw <| IO.userError "Missing solution theorem"
  let .forallE _ requested returned _ := goal.type
    | throw <| IO.userError "Expected a reference identity function"
  unless goal.levelParams.isEmpty && result.levelParams.isEmpty &&
      requested == returned && requested == result.type do
    throw <| IO.userError "The theorem type differs from the requested proposition"
  return requested.getUsedConstants

private def finite (spec sol : ExportedEnv) (goal target : Name) : IO Unit := do
  if spec.constMap.contains target then
    throw <| IO.userError s!"The specification already contains {target}"
  let some (.defnInfo challenge) := spec.constMap[goal]?
    | throw <| IO.userError s!"Missing definition {goal}"
  let some (.thmInfo result) := sol.constMap[target]?
    | throw <| IO.userError s!"Missing theorem {target}"
  unless challenge.levelParams.isEmpty && challenge.type == mkSort .zero &&
      result.levelParams.isEmpty && result.type == mkConst goal do
    throw <| IO.userError s!"The type of {target} is not {goal}"

def main (args : List String) : IO Unit := do
  let mode :: expectedFile :: solutionFile :: prims := args
    | throw <| IO.userError "Expected a mode, two exports and primitive names"
  unless mode == "all" || mode == "machines" do
    throw <| IO.userError "Expected all or machines"
  let spec ← readEnv expectedFile
  let sol ← readEnv solutionFile
  let col := `ExplicitRIP.Statement.BitGoal
  let row := `ExplicitRIP.Statement.BitRowsGoal
  let numeric := `ExplicitRIP.Statement.NumericGoal
  finite spec sol col `ExplicitRIP.Statement.bit_answer
  finite spec sol row `ExplicitRIP.Statement.bit_rows_answer
  finite spec sol numeric `ExplicitRIP.Statement.numeric_answer
  let more ← if mode == "all" then do
    let counterCol := `ExplicitRIP.Statement.MachineGoal
    let counterRow := `ExplicitRIP.Statement.RowsGoal
    finite spec sol counterCol `ExplicitRIP.Statement.machine_answer
    finite spec sol counterRow `ExplicitRIP.Statement.machine_rows_answer
    pure (#[counterCol,counterRow] ++ (← reference spec sol))
  else pure #[]
  -- Compare the actual definitions as well as the names in the types.
  let names := #[col,row,numeric] ++ more ++ (prims.map String.toName).toArray
  if let .error msg := Lake.Check.compareAt spec sol #[] #[] names then
    throw <| IO.userError msg
  let extra := if mode == "all" then "answer, machine_answer, machine_rows_answer, " else ""
  IO.println s!"MATCH {extra}bit_answer, bit_rows_answer, numeric_answer, dependencies and {prims.length} primitives"
