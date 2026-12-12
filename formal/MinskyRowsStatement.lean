import MinskyStatement

/-! # The specification when the number of rows is supplied

Only signs and the two integer sizes require computation. The common
factor is the inverse square root of the prescribed number of rows.
The precision field of Guarantee gives rational approximations.
-/

open ExplicitRIP.Bounded

namespace ExplicitRIP.Statement

structure ImplementationRows (P : FiniteMachine) (d : ℕ) (N K : ℕ → ℕ)
    (s : ∀ m, Fin m → Fin (N m) → Bool) : Prop where
  size : ∀ m, N m ≤ (m+1)^2
  total : ∀ m, (m*N m+2) * (m+2)^d ≤ (m+2)^(d+4)
  columns : ∀ m, RunBound P d m 0 0 (N m)
  order : ∀ m, RunBound P d m 0 1 (K m)
  entries : ∀ m (i : Fin m) (j : Fin (N m)),
    RunBound P d m (i.val+1) j.val (if s m i j then 1 else 0)

def RowsGoal : Prop :=
  (2/3:ℝ) < 640077/960100 ∧
  ∃ (P : FiniteMachine) (d : ℕ) (N K : ℕ → ℕ)
    (s : ∀ m, Fin m → Fin (N m) → Bool) (C : ℝ),
    0 < C ∧ ImplementationRows P d N K s ∧
    Guarantee (Real.log ∘ Real.log) C id N K s

end ExplicitRIP.Statement
