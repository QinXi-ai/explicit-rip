import MinskyCompiler

/-! # Execute the emitted finite instruction tables on small inputs

Both the source evaluator and the compiled output are checked against
an independent arithmetic formula. Execution fails if the machine has
not reached a halt by the linear bound of Counter.compile_linear.
-/

open ExplicitRIP.Bounded

namespace ExplicitRIP.Examples.MachineSmoke

structure Trial where
  program : Counter
  expected : ℕ → ℕ → ℕ → ℕ

def trials : List Trial :=
  [⟨.zero, fun _ _ _ ↦ 0⟩,
   ⟨.read 0, fun n _ _ ↦ n⟩,
   ⟨.read 1, fun _ i _ ↦ i⟩,
   ⟨.read 2, fun _ _ j ↦ j⟩,
   ⟨.read 3, fun _ _ _ ↦ 0⟩,
   ⟨.read 17, fun _ _ _ ↦ 0⟩,
   ⟨.inc (.read 1), fun _ i _ ↦ i+1⟩,
   ⟨.dec (.read 2), fun _ _ j ↦ j-1⟩,
   ⟨.ifZero (.read 0) (.inc (.read 1)) (.read 2), fun n i j ↦ if n = 0 then i+1 else j⟩,
   ⟨.up (.read 0), fun _ _ j ↦ j⟩,
   ⟨.up (.read 1), fun _ _ _ ↦ 0⟩,
   ⟨.loop (.read 0) (.read 1) (.inc (.read 1)), fun n i _ ↦ i+n⟩,
   ⟨.loop (.read 0) (.read 1) (.ifZero (.read 0) (.up (.read 2)) (.dec (.read 1))),
     fun n i j ↦ if n = 0 then i else j-(n-1)⟩,
   ⟨.loop (.read 0) (.read 1) (.loop (.up (.read 2)) (.read 1) (.inc (.read 1))),
     fun n i j ↦ i+n*j⟩]

def check (trial : Trial) (n i j : ℕ) : Bool :=
  let p := trial.program
  let M := p.compile.finite
  let answer := trial.expected n i j
  let source := p.run (input n i j)
  let limit := (p.factor+2) * source.2 + n + 2
  let rec go (a : Fin M.labels) (s : M.Bank) : ℕ → Bool
    | 0 => match M.code a with
      | .halt => s M.output == answer
      | _ => false
    | t+1 => match M.code a with
      | .halt => s M.output == answer
      | _ => match M.step (some (a,s)) with
        | some (b,u) => go b u t
        | none => false
  source.1 == answer && go M.start (M.initial n i j) limit

def inputs := List.range 4
def caseCount := trials.length * inputs.length ^ 3

#guard caseCount == 896
#guard trials.all fun p ↦ inputs.all fun n ↦ inputs.all fun i ↦ inputs.all fun j ↦ check p n i j

end ExplicitRIP.Examples.MachineSmoke
