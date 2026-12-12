import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Iterate

/-!
# A machine with a finite instruction table and a finite register bank

Registers zero through two hold the inputs. The output is read from
register zero. The program starts at instruction zero and takes one step
per increment or decrement-and-branch. Reaching a halt ends the count.
-/

namespace ExplicitRIP.Bounded

inductive FiniteInstruction (slots labels : ℕ)
  | inc (r : Fin slots) (next : Fin labels)
  | dec (r : Fin slots) (z pos : Fin labels)
  | halt

structure FiniteMachine where
  slots : ℕ
  labels : ℕ
  inputs : 3 ≤ slots
  nonempty : 0 < labels
  code : Fin labels → FiniteInstruction slots labels

namespace FiniteMachine

abbrev Bank (F : FiniteMachine) := Fin F.slots → ℕ
abbrev State (F : FiniteMachine) := Fin F.labels × F.Bank

def start (F : FiniteMachine) : Fin F.labels := ⟨0,F.nonempty⟩

def output (F : FiniteMachine) : Fin F.slots := ⟨0,lt_of_lt_of_le (by decide) F.inputs⟩

def initial (F : FiniteMachine) (n i j : ℕ) : F.Bank :=
  fun r ↦ match r.val with
    | 0 => n
    | 1 => i
    | 2 => j
    | _ + 3 => 0

def set {F : FiniteMachine} (s : F.Bank) (r : Fin F.slots) (v : ℕ) : F.Bank :=
  fun i ↦ if i.val = r.val then v else s i

def step (F : FiniteMachine) : Option F.State → Option F.State
  | none => none
  | some (a,s) =>
    match F.code a with
    | .inc r b => some (b,set s r (s r+1))
    | .dec r z b => if s r = 0 then some (z,s) else some (b,set s r (s r-1))
    | .halt => none

def outputs (F : FiniteMachine) (n i j t out : ℕ) : Prop :=
  ∃ a s, F.step^[t] (some (F.start,F.initial n i j)) = some (a,s) ∧
    F.code a = .halt ∧ s F.output = out

end FiniteMachine
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.FiniteMachine.outputs
