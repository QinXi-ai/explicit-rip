import CubicBase

/-! # Four simultaneous list constraints -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

/-- The uniform loss for the additive doubling and multiplicative overlap bounds. -/
def popL (W : ℝ) := (2 : ℝ)^12 * W^3

variable {F : Type} [Field F] [DecidableEq F]

/-- All admissible pairs, with the two nonzero factors required explicitly. -/
def fourPairs (A B C D : Finset F) (α β θ : F) : Finset (F × F) :=
  (A ×ˢ B).filter fun x ↦ α*x.1 + β*x.2 ∈ C ∧
    (1-θ*x.2)/x.1 ∈ D ∧ x.1*(1-θ*x.2) ≠ 0

@[simp] lemma mem_fourPairs {A B C D : Finset F} {α β θ a b : F} :
    (a,b) ∈ fourPairs A B C D α β θ ↔
      a ∈ A ∧ b ∈ B ∧ α*a + β*b ∈ C ∧ (1-θ*b)/a ∈ D ∧ a*(1-θ*b) ≠ 0 := by
  simp only [fourPairs, mem_filter, mem_product, and_assoc]

/-- Uniform four-list estimate for later application to exceptional points. -/
def FourLists (F : Type) [Field F] [DecidableEq F] (N : ℕ) (W : ℝ) : Prop :=
  ∀ (A B C D : Finset F), A.card ≤ N → B.card ≤ N → C.card ≤ N → D.card ≤ N →
  ∀ (α β θ : F), α ≠ 0 → β ≠ 0 → θ ≠ 0 →
    ((fourPairs A B C D α β θ).card : ℝ) < (N : ℝ)^2/W

/-- Explicit size hypotheses for the finite four-list estimate. -/
structure FourListSizes (F : Type) [Field F] [Fintype F] (N : ℕ) (W : ℝ) : Prop where
  hN : 0 < N
  hW : 1 ≤ W
  hlarge : 2 * 4^4 * (popL W)^28 < (N : ℝ)/(4*W)
  hp : 2 * 4^4 * (popL W)^20 * N < (Fintype.card F : ℝ)
  hsub : ∀ K : Subfield F, K ≠ ⊤ → (Nat.card K : ℝ) < (N : ℝ)/(4*W*popL W)

end
end ExplicitRIP.Slope
