import SlopeAdvancePair

/-!
# Combining independently chosen retained weights

The previous witness can be intersected pointwise with the two new
deletion remainders. Only the lost mass is added across the two paths.
The first deletion is independent of the second seed.
-/

open Finset

namespace ExplicitRIP.Slope

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]

theorem advance_loss {μ : Ω → ℝ} {ξ μ₁ ν : I → J → Ω → ℝ} {μ₀ : I → Ω → ℝ}
    {L A B ε : ℝ} (hξ : ∀ i j x, ξ i j x ≤ μ x)
    (h₁ : ∀ i j x, μ₁ i j x ≤ μ x)
    (hl : ∑ i, ∑ j, ∑ x, (μ x - ξ i j x) ≤ L)
    (ha : ∑ i, ∑ x, (μ x - μ₀ i x) ≤ A)
    (hb : ∀ i, ∑ j, ∑ x, (μ₀ i x - μ₁ i j x) ≤ B)
    (he : ∀ i j, ∑ x, (min (ξ i j x) (μ₁ i j x) - ν i j x) ≤ ε) :
    ∑ i, ∑ j, ∑ x, (μ x - ν i j x) ≤ L + (Fintype.card J : ℝ) * A +
      (Fintype.card I : ℝ) * B + (Fintype.card I : ℝ) * Fintype.card J * ε := by
  have h (i : I) (j : J) : ∑ x, (μ x - ν i j x) ≤
      (∑ x, (μ x - ξ i j x)) + (∑ x, (μ x - μ₀ i x)) +
      (∑ x, (μ₀ i x - μ₁ i j x)) + ε := by
    refine le_trans ?_ (add_le_add le_rfl (he i j))
    simp only [← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    rw [min_def]
    split <;> linarith only [hξ i j x, h₁ i j x]
  have hi (i : I) : ∑ j, ∑ x, (μ x - ν i j x) ≤
      (∑ j, ∑ x, (μ x - ξ i j x)) + (Fintype.card J : ℝ) * (∑ x, (μ x - μ₀ i x)) +
      B + (Fintype.card J : ℝ) * ε := by
    refine (sum_le_sum fun j _ ↦ h i j).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    exact add_le_add (add_le_add le_rfl (hb i)) le_rfl
  refine (sum_le_sum fun i _ ↦ hi i).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [mul_assoc (Fintype.card I : ℝ) (Fintype.card J : ℝ) ε]
  exact add_le_add (add_le_add
    (add_le_add hl (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))) le_rfl) le_rfl

end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.advance_loss

