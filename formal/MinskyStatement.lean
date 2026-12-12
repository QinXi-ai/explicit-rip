import MinskyFinite
import RipStatement

/-! # An independent finite-machine specification of explicit RIP

The only local imports define a finite program with three natural
inputs and the mathematical guarantee. No construction is imported.
The first input is the prescribed number of columns. In the second
input, zero selects metadata and r+1 selects matrix row r.
-/

open ExplicitRIP.Bounded

namespace ExplicitRIP.Statement

/-- A deterministic run, with bounds on both transitions and the contents
of every register after each prefix of the execution. -/
def RunBound (P : FiniteMachine) (d n i j out : ℕ) : Prop :=
  ∃ t ≤ (n+2)^d, P.outputs n i j t out ∧
    ∀ u ≤ t, ∃ a s, P.step^[u] (some (P.start,P.initial n i j)) = some (a,s) ∧
      ∀ r, s r ≤ n+i+j+u

/-- The same machine gives all integer data. The scalar is an exact
dyadic number. The total bound includes all three header requests
and every one of the M n times n entry requests, each with fresh input. -/
structure Implementation (P : FiniteMachine) (d : ℕ) (M K w : ℕ → ℕ)
    (s : ∀ n, Fin (M n) → Fin n → Bool) : Prop where
  size : ∀ n, M n ≤ 4*(n+1)
  total : ∀ n, (M n*n+3) * (n+2)^d ≤ (n+2)^(d+4)
  rows : ∀ n, RunBound P d n 0 0 (M n)
  order : ∀ n, RunBound P d n 0 1 (K n)
  scale : ∀ n, RunBound P d n 0 2 (w n)
  entries : ∀ n (i : Fin (M n)) (j : Fin n),
    RunBound P d n (i.val+1) j.val (if s n i j then 1 else 0)
  dyadic : ∀ n, M n = 4^w n ∧ ∀ i j,
    matrix (s n) i j = if s n i j then ((2:ℂ)^w n)⁻¹ else -((2:ℂ)^w n)⁻¹

/-- A single finite deterministic instruction table, fixed exponent
and fixed constant, valid for all column requests. The distortion,
ratio and sparsity assertions in Guarantee are asymptotic. -/
def MachineGoal : Prop :=
  (2/3:ℝ) < 640077/960100 ∧
  ∃ (P : FiniteMachine) (d : ℕ) (M K w : ℕ → ℕ)
    (s : ∀ n, Fin (M n) → Fin n → Bool) (C : ℝ),
    0 < C ∧ Implementation P d M K w s ∧
    Guarantee (Real.log ∘ Real.log) C M id K s

end ExplicitRIP.Statement
