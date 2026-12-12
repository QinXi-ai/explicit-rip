import SignTestMask

/-! # Tail probability for a fixed nonempty mask -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I R N : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [Fintype N] [DecidableEq N] [Nonempty N]

def cost (R : Type) [Fintype R] (p q E : ℕ) (ℓ : ℝ) : ℝ :=
  ((p : ℝ) + q) * Fintype.card R + E * ℓ

def cutoff (N R : Type) [Fintype N] [Fintype R] (p q E : ℕ) (ℓ : ℝ) : ℝ :=
  256 * √((E : ℝ) / Fintype.card N * cost R p q E ℓ)

theorem cross_tail {Y : N → I × R → ℝ} (hY : Bounded Y)
    {M : Finset (I × I)} (hM : M.Nonempty) (u v : I → R → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1) (hv : ∀ i, ∑ k, v i k ^ 2 ≤ 1)
    (p q : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    avg (fun σ : N → I × R → Bool ↦
      if cutoff N R p q M.card ℓ ≤ |cross (seed σ) Y M u v| then (1 : ℝ) else 0) ≤
      2 * exp (-8192 * cost R p q M.card ℓ) := by
  have he : 0 < (M.card : ℝ) := by exact_mod_cast card_pos.mpr hM
  have hn : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 ≤ cost R p q M.card ℓ := by unfold cost; positivity
  have ht : 0 ≤ cutoff N R p q M.card ℓ := by unfold cutoff; positivity
  have hh := linear_tail (coef Y M u v) (by positivity) ht (coef_sq hY M u v hu hv)
  have hx : -(cutoff N R p q M.card ℓ ^ 2) / (2 * (4 * M.card / (Fintype.card N : ℝ))) =
      -8192 * cost R p q M.card ℓ := by
    rw [cutoff, mul_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hx] at hh
  simp_rw [cross_score]
  rw [avg_equiv (Equiv.curry N (I × R) Bool).symm
    (fun σ ↦ if cutoff N R p q M.card ℓ ≤ |score (coef Y M u v) σ| then (1 : ℝ) else 0)]
  exact hh

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.cross_tail
