import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Flat restricted isometries over the complex numbers -/

namespace ExplicitRIP

/-- Normalized real sign entries, tested on complex vectors with at most k
nonzero coordinates. The distortion concerns squared Euclidean norms. -/
structure FlatRIP {M N : Type} [Fintype M] [Fintype N]
    (Ψ : M → N → ℂ) (k : ℕ) (δ : ℝ) : Prop where
  flat : ∀ r c, Ψ r c = ((Real.sqrt (Fintype.card M : ℝ) : ℂ))⁻¹ ∨
    Ψ r c = -((Real.sqrt (Fintype.card M : ℝ) : ℂ))⁻¹
  bounds : ∀ I : Finset N, I.card ≤ k → ∀ x : N → ℂ, (∀ i ∉ I, x i = 0) →
    |(∑ r, ‖∑ i, Ψ r i * x i‖^2) - ∑ i, ‖x i‖^2| ≤ δ * ∑ i, ‖x i‖^2

end ExplicitRIP
