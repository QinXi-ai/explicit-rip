import SignTestSupports
import SignTestUnion

/-! # Counting all vector assignments on both projections of a fixed mask -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I R N : Type} [DecidableEq I] [Fintype R] [DecidableEq R] [Fintype N]

def maskWeight (ℓ : ℝ) (M : Finset (I × I)) : ℝ :=
  ∏ _ ∈ M, exp (-8192 * ℓ)

omit [DecidableEq I] in
private lemma weight_eq (ℓ : ℝ) (M : Finset (I × I)) :
    maskWeight ℓ M = exp ((M.card : ℝ) * (-8192 * ℓ)) := by
  rw [maskWeight, prod_const, exp_natCast_mul]

private lemma count_assignments (P : Finset I) :
    (Fintype.card (↥P → ↥(net R)) : ℝ) ≤ exp ((P.card : ℝ) * (65 * Fintype.card R)) := by
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Nat.cast_pow, exp_natCast_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (net_card R) _

private lemma count_bound (P S : Finset I) (hP : P.Nonempty) (M : Finset (I × I)) (ℓ : ℝ) :
    (Fintype.card (↥P → ↥(net R)) : ℝ) * ((Fintype.card (↥S → ↥(net R)) : ℝ) *
      (2 * exp (-8192 * cost R P.card S.card M.card ℓ))) ≤
      2 * exp (-8127 * Fintype.card R) * maskWeight ℓ M := by
  have hp : 1 ≤ (P.card : ℝ) := by exact_mod_cast card_pos.mpr hP
  have hq := Nat.cast_nonneg (α := ℝ) S.card
  have hh := mul_le_mul_of_nonneg_right (show 1 ≤ (P.card : ℝ) + S.card by linarith only [hp, hq])
    (Nat.cast_nonneg (α := ℝ) (Fintype.card R))
  refine le_trans (mul_le_mul (count_assignments (R := R) P)
    (mul_le_mul_of_nonneg_right (count_assignments (R := R) S) (by positivity))
    (by positivity) (exp_pos _).le) ?_
  rw [weight_eq, mul_left_comm _ 2, mul_left_comm _ 2, mul_assoc 2]
  simp only [← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  unfold cost
  linarith only [hh]

variable [Fintype I] [DecidableEq N] [Nonempty N]

theorem mask_failure {Y : N → I × R → ℝ} (hY : Bounded Y)
    (M : Finset (I × I)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    avg (fun σ : N → I × R → Bool ↦ fail (MaskPass ℓ (seed σ) Y M)) ≤
      2 * exp (-8127 * Fintype.card R) * maskWeight ℓ M := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · simp_rw [fun σ ↦ fail_true (maskPass_empty ℓ (seed σ) Y)]
    rw [avg_const, weight_eq]
    positivity
  let p (σ : N → I × R → Bool) (u : ↥(M.image Prod.fst) → ↥(net R))
      (v : ↥(M.image Prod.snd) → ↥(net R)) :=
    |cross (seed σ) Y M (pad u) (pad v)| ≤
      cutoff N R (M.image Prod.fst).card (M.image Prod.snd).card M.card ℓ
  refine le_trans ?_ (count_bound (R := R) _ (M.image Prod.snd) (hM.image Prod.fst) M ℓ)
  refine avg_fail_forall_le (fun σ u ↦ ∀ v, p σ u v) fun u ↦ ?_
  refine avg_fail_forall_le (fun σ v ↦ p σ u v) fun v ↦ ?_
  refine le_trans ?_ (cross_tail hY hM (pad u) (pad v) (pad_sq u) (pad_sq v) _ _ hℓ)
  exact avg_mono fun σ ↦ fail_abs _ _

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.mask_failure
