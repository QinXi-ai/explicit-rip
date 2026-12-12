import RipBudgetsFrame
import FramePairScale

/-! # Summing the ordinary contributions over group pairs -/

open Real ExplicitRIP.Frame

namespace ExplicitRIP.RipSize
noncomputable section

def ordinary (c : ℝ) (j : ℕ) : ℝ :=
  ordinaryFactor (h j) (ell j) (rF j) (NF j) (c / (batch j : ℝ)^3 * L j)

def ordinaryConst (c : ℝ) : ℝ := 8192 * (2*√c+c) * 281

lemma degree_scale (c : ℝ) (j : ℕ) :
    c / (batch j : ℝ)^3 * L j = c * rF j := by
  have hj : 0 < (batch j : ℝ) := by exact_mod_cast batch_pos j
  rw [L, rF, Nat.cast_pow, Nat.cast_pow]
  field_simp

/-- Before absorbing the logarithm there are five powers of 2^j to spare. -/
lemma ordinary_pair_bound {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    Q j * ordinary c j ≤ 8192 * (2*√c+c) * ell j / root j ^ 5 := by
  rw [ordinary, degree_scale]
  refine (mul_le_mul_of_nonneg_left (ordinaryFactor_le (ell_one j) hc (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans_eq ?_
  have hp := root_pos j
  rw [root_Q, root_rF, sqrt_h, sqrt_NF]
  field_simp

lemma ordinaryConst_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ ordinaryConst c := by
  unfold ordinaryConst
  positivity

theorem ordinary_budget {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    Q j * ordinary c j ≤ ordinaryConst c / (4 : ℝ)^j := by
  have hp := root_pos j
  have hr : root j ≤ root j ^ 3 := le_self_pow₀ (root_one j) (by decide)
  have he : ell j ≤ 281 * root j ^ 3 :=
    (ell_le j).trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  refine (ordinary_pair_bound hc j).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)).trans_eq ?_
  rw [ordinaryConst, ← root_sq]
  field_simp

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.ordinary_budget
