import SignListMaximum

/-!
# Exponential control of the largest coordinate

For a list of size K the Euclidean norm is at most √K times the
largest coordinate. Summing the two signed exponential moments of
each coordinate bounds the mean without a tail integral.
-/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

def loss (K : ℕ) := 1 + log K

lemma loss_pos {K : ℕ} (hK : 0 < K) : 0 < loss K := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  exact add_pos_of_pos_of_nonneg one_pos (log_nonneg hk)

private lemma exp_avg_le {α : Type} [Fintype α] [Nonempty α] (F : α → ℝ) (u : ℝ) :
    exp (u * avg F) ≤ avg (fun σ ↦ exp (u * F σ)) := by
  have h := avg_mono fun σ ↦ exp_tangent (u * F σ) (exp_pos (u * avg F))
  rw [log_exp, avg_mul, avg_add, avg_sub, avg_mul, avg_const, avg_const,
    sub_self, zero_add, mul_one] at h
  exact h

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y]
variable {A : Y → ι → ℝ} {K : ℕ} {l u : ℝ}

private lemma coord_mgf (z : ι → ℝ) (hz : (K : ℝ) * ∑ i, z i ^ 2 ≤ l) (u : ℝ) :
    avg (fun σ ↦ exp (u * √(K : ℝ) * score z σ)) ≤ exp (u^2*l/2) := by
  refine (linear_mgf z _).trans (exp_le_exp.mpr ?_)
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (sq_nonneg _)) (by norm_num)

theorem maximum_mgf (hrow : ∀ y, (K : ℝ) * ∑ i, (A y i)^2 ≤ l) (hu : 0 ≤ u) :
    avg (fun σ ↦ exp (u * maxNorm A K σ)) ≤
      2 * (Fintype.card Y : ℝ) * exp (u^2*l/2) := by
  let Z (y : Y) (σ : ι → Bool) := exp (u * √(K : ℝ) * score (A y) σ) +
    exp (-u * √(K : ℝ) * score (A y) σ)
  have hpt (σ : ι → Bool) : exp (u * maxNorm A K σ) ≤ ∑ y, Z y σ := by
    obtain ⟨y,hy⟩ := maxNorm_coordinate A K σ
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hu)).trans ?_
    refine le_trans ?_ (single_le_sum (f := fun y ↦ Z y σ)
      (fun _ _ ↦ by unfold Z; positivity) (mem_univ y))
    unfold Z
    rcases le_total 0 (score (A y) σ) with h | h
    · rw [abs_of_nonneg h, ← mul_assoc]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h, ← mul_assoc, mul_neg, neg_mul, neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  have hz (y : Y) : avg (Z y) ≤ 2 * exp (u^2*l/2) := by
    have hh := coord_mgf (A y) (hrow y) (-u)
    rw [neg_sq] at hh
    unfold Z
    rw [avg_add, two_mul]
    exact add_le_add (coord_mgf _ (hrow y) u) hh
  refine (avg_mono hpt).trans ?_
  rw [avg_sum univ Z]
  refine (sum_le_sum fun y _ ↦ hz y).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

private lemma dimension_bound {n K : ℕ} (hK : 0 < K) (hn : n ≤ K^2) :
    2 * (n : ℝ) ≤ exp (2*loss K) := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [loss, mul_add, mul_one, exp_add, two_mul (log _), exp_add, exp_log hk, ← sq]
  exact mul_le_mul (by linarith only [add_one_le_exp 2]) (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (exp_pos _).le

theorem mean_maximum (hrow : ∀ y, (K : ℝ) * ∑ i, (A y i)^2 ≤ l)
    (hK : 0 < K) (hY : Fintype.card Y ≤ K^2) (hl : 0 < l) :
    avg (maxNorm A K) ≤ 3 * √(l * loss K) := by
  have ha := loss_pos hK
  let u := loss K / √(l * loss K)
  have hu : 0 < u := by unfold u; positivity
  have hu₂ : u^2 * l = loss K := by
    unfold u
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
  apply le_of_mul_le_mul_left _ hu
  apply exp_le_exp.mp
  refine (exp_avg_le _ u).trans ((maximum_mgf hrow hu.le).trans ?_)
  refine (mul_le_mul_of_nonneg_right (dimension_bound hK hY) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, hu₂]
  have he : u * √(l * loss K) = loss K := div_mul_cancel₀ _ (by positivity)
  linarith only [he,ha]

/-- The signed-support test with the input entries left unnormalized. -/
theorem maximum_tail (hA : DualBound A) (hrow : ∀ y, (K : ℝ) * ∑ i, (A y i)^2 ≤ l)
    (hK : 0 < K) (hY : Fintype.card Y ≤ K^2) (hl : 0 < l) :
    avg (fun σ ↦ if 11 * √(l * loss K) < maxNorm A K σ then (1 : ℝ) else 0) ≤
      exp (-8 * l * loss K) := by
  have hh := mean_maximum hrow hK hY hl
  have ha := loss_pos hK
  have ht := (hA.supported K).concentration one_pos
    (show 0 < 8 * √(l * loss K) by positivity)
  rw [mul_pow, sq_sqrt (by positivity)] at ht
  refine le_trans ?_ (ht.trans_eq (by congr 1; ring))
  refine avg_mono fun σ ↦ ?_
  split
  · next h =>
      rw [ite_eq_left (by linarith only [h,hh] :
        avg (maxNorm A K) + 8 * √(l * loss K) ≤ maxNorm A K σ)]
  · split <;> norm_num

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.mean_maximum
#print axioms ExplicitRIP.SignList.maximum_tail

