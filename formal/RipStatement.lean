import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Sqrt

/-! # A standalone specification of the quantitative answer

This file imports only Mathlib. The sign programs are parameters of
the specification. RipSolution.lean supplies four fixed programs and
proves the specifications simultaneously, without hypotheses.
-/

open Filter Finset Real Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

namespace ExplicitRIP.Statement
noncomputable section

variable {m n : ℕ}

/-- The input to normalization is a table of bits. -/
def matrix (s : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if s i j then ((√(m:ℝ):ℂ))⁻¹ else -((√(m:ℝ):ℂ))⁻¹

/-- Maximum Euclidean operator norm over all supports of size at most k. -/
def delta (A : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) : ℝ :=
  let sets := (univ : Finset (Finset (Fin n))).filter fun I ↦ I.card ≤ k
  sets.sup' ⟨∅, by simp [sets]⟩ fun I ↦
    let B : Matrix (Fin m) I ℂ := A.submatrix id Subtype.val
    ‖Bᴴ * B - 1‖

/-- Integer numerator at dyadic precision p. -/
def scaled (s : Fin m → Fin n → Bool) (p : ℕ) (i : Fin m) (j : Fin n) : ℤ :=
  let a : ℤ := Nat.sqrt ((2^p)^2/m)
  if s i j then a else -a

/-- A quantitative guarantee for a family indexed by one natural number.
L is log or log composed with log. All statements use the same sign table.
The energy inequalities use the actual maximum, with no additional constant. -/
structure Guarantee (L : ℝ → ℝ) (C : ℝ) (M N K : ℕ → ℕ)
    (s : ∀ x, Fin (M x) → Fin (N x) → Bool) : Prop where
  rows : Tendsto M atTop atTop
  columns : Tendsto N atTop atTop
  ratio : Tendsto (fun x ↦ (M x : ℝ) / N x) atTop (𝓝 0)
  rip : Tendsto (fun x ↦ delta (matrix (s x)) (K x)) atTop (𝓝 0)
  exponent : Tendsto (fun x ↦ log (K x : ℝ) / log (M x : ℝ)) atTop (𝓝 (640077 / 960100))
  below : ∀ᶠ x : ℕ in atTop, K x ^ 960100 ≤ M x ^ 640077
  above : ∀ᶠ x : ℕ in atTop, ⌈(M x:ℝ)^(2/3 + 1/100000 : ℝ)⌉₊ ≤ K x
  precision : ∀ x p i j, ‖(scaled (s x) p i j : ℂ) / 2^p - matrix (s x) i j‖ < ((2:ℝ)^p)⁻¹
  bounds : ∀ᶠ x : ℕ in atTop,
    let A := matrix (s x)
    let ε := delta A (K x)
    (L (M x:ℝ))^(1/16:ℝ) / 2^32 ≤ (N x:ℝ) / M x ∧
    (N x:ℝ) / M x ≤ 2 * (L (M x:ℝ))^(1/16:ℝ) ∧
    ε ≤ C * (L (M x:ℝ))^(-1/224:ℝ) ∧ ε ≤ 1/2 ∧
    (∀ j, (∑ i, ‖A i j‖^2) = 1) ∧
    ∀ v : Fin (N x) → ℂ, (univ.filter fun i ↦ v i ≠ 0).card ≤ K x →
      (1-ε) * (∑ j, ‖v j‖^2) ≤ ∑ i, ‖∑ j, A i j * v j‖^2 ∧
      (∑ i, ‖∑ j, A i j * v j‖^2) ≤ (1+ε) * (∑ j, ‖v j‖^2)

/-- The prescribed-column version needs only a common binary exponent. -/
def Dyadic (M : ℕ → ℕ) (s : ∀ n, Fin (M n) → Fin n → Bool) : Prop :=
  ∀ n, ∃ w : ℕ, M n = 4^w ∧ ∀ i j,
    matrix (s n) i j = if s n i j then ((2:ℂ)^w)⁻¹ else -((2:ℂ)^w)⁻¹

end
end ExplicitRIP.Statement
