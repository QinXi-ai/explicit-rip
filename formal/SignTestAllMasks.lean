import SignTestMaskCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Summing over every mask and every earlier matrix

The edge weight factorizes. Its sum over all subsets is bounded by e
since there are L² potential edges and each has weight at most 1/L².
-/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I R N G : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] in
lemma ell_one {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) : 1 ≤ ℓ := by
  have hi : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  exact (le_add_of_nonneg_right (log_nonneg hi)).trans hℓ

theorem sum_maskWeight {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    ∑ M : Finset (I × I), maskWeight ℓ M ≤ exp 1 := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card (I × I) : ℝ) * exp (-8192 * ℓ) ≤ 1 := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have he : (Fintype.card I : ℝ) * Fintype.card I =
        exp (log (Fintype.card I : ℝ) + log (Fintype.card I : ℝ)) := by
      rw [exp_add, exp_log hp]
    rw [he, ← exp_add, exp_le_one_iff]
    linarith only [hℓ, ell_one hℓ]
  have h := Fintype.prod_add (fun _ : I × I ↦ exp (-8192 * ℓ)) (fun _ ↦ (1 : ℝ))
  simp only [prod_const, card_univ, one_pow, mul_one] at h
  simp only [maskWeight, prod_const]
  rw [← h]
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
  rwa [← exp_natCast_mul, exp_le_exp]

variable [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N] [Nonempty N]

theorem cross_failure {Y : N → I × R → ℝ} (hY : Bounded Y)
    {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    avg (fun σ : N → I × R → Bool ↦ fail (CrossTests (net R) ℓ (seed σ) Y)) ≤
      2 * exp (-8127 * Fintype.card R) * exp 1 := by
  have hl : 0 ≤ ℓ := zero_le_one.trans (ell_one hℓ)
  let p (σ : N → I × R → Bool) (M : Finset (I × I)) := MaskPass ℓ (seed σ) Y M
  refine (avg_mono (g := fun σ ↦ fail (∀ M, p σ M)) (fun _ ↦
    fail_mono crossTests_of_maskPass)).trans ((avg_fail_forall p).trans ?_)
  refine (sum_le_sum (fun M _ ↦ mask_failure hY M hl)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_maskWeight hℓ) (by positivity)

variable [Fintype G] [Nonempty R]

theorem all_cross_failure (Y : G → N → I × R → ℝ) (hY : ∀ g, Bounded (Y g))
    (hg : (Fintype.card G : ℝ) ≤ exp (Fintype.card R))
    {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    avg (fun σ : N → I × R → Bool ↦ fail (∀ g, CrossTests (net R) ℓ (seed σ) (Y g))) < 1/4 := by
  refine lt_of_le_of_lt (avg_fail_forall_le _ (fun g ↦ cross_failure (hY g) hℓ)) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hg (by positivity)) ?_
  have hr : (1 : ℝ) ≤ Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  rw [mul_assoc 2, mul_left_comm _ 2, ← exp_add, ← exp_add]
  rw [show (Fintype.card R : ℝ) + (-8127 * Fintype.card R + 1) =
    -(8126 * Fintype.card R - 1) by ring, exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _)]
  linarith only [hr, add_one_le_exp (8126 * (Fintype.card R : ℝ) - 1)]

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.sum_maskWeight
#print axioms ExplicitRIP.SignTest.all_cross_failure
