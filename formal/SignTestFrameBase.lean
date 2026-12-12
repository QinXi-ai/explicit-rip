import SignTestBase
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod

/-! # Coordinate formulas for the second seed -/

open Finset

namespace ExplicitRIP.SignTest
noncomputable section

variable {I R N : Type} [Fintype I] [Fintype R] [Fintype N]

/-- Applying one block to a real vector. -/
def block (Z : N → I × R → ℝ) (i : I) (u : R → ℝ) (n : N) : ℝ :=
  ∑ k, Z n (i,k) * u k

/-- Masked sum of inner products. A mask is identified with its edge set. -/
def cross (Z Y : N → I × R → ℝ) (M : Finset (I × I)) (u v : I → R → ℝ) : ℝ :=
  ∑ e ∈ M, ∑ n, block Z e.1 (u e.1) n * block Y e.2 (v e.2) n

/-- The finite cross tests also include the vacuous empty masks. -/
def CrossTests (A : Finset (R → ℝ)) (ℓ : ℝ) (Z Y : N → I × R → ℝ) : Prop :=
  ∀ (P S : Finset I) (M : Finset (I × I)), M ⊆ P ×ˢ S →
    ∀ (u v : I → R → ℝ), (∀ i ∈ P, u i ∈ A) → (∀ j ∈ S, v j ∈ A) →
    |cross Z Y M u v| ≤ 256 * Real.sqrt ((M.card : ℝ) / Fintype.card N *
      (((P.card : ℝ) + S.card) * Fintype.card R + M.card * ℓ))

end
end ExplicitRIP.SignTest
