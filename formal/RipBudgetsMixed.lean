import RipBudgetsFrame
import AssemblyMixed

/-! # The batch compression and restoration terms -/

open Real ExplicitRIP.SignList ExplicitRIP.Assembly

namespace ExplicitRIP.RipSize
noncomputable section

def mix (c : ℝ) (j : ℕ) : ℝ :=
  mixedCost (listBound (K j)) (c / batch j) (2*(b j : ℝ)+2) (batch j) (Q j)

def mixConst (c : ℝ) : ℝ :=
  2*121*81^2 * (1 + 2*c + 12800004) + 12800004

def special (c : ℝ) (j : ℕ) : ℝ :=
  fullFactor j * (2 + 2*√2*√(2*(b j : ℝ)) + 2*√2*√(mix c j))

def specialConst (c : ℝ) : ℝ :=
  8 * (2 + 2*√2*√6400000 + 2*√2*√(mixConst c))

lemma mixConst_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ mixConst c := by
  unfold mixConst; positivity

lemma mix_nonneg {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ mix c j := by
  have := listBound_nonneg (K j)
  unfold mix mixedCost
  positivity

private lemma batch_hits (c : ℝ) (j : ℕ) :
    2 * (Q j : ℝ) * (c/batch j) = 2*c * root j ^ 40 := by
  have hp := root_pos j
  rw [root_Q,root_batch]
  field_simp

private lemma restored (j : ℕ) :
    2 * (2 * (b j : ℝ) + 2) ≤ 12800004 * root j ^ 40 := by
  rw [root_b]
  linarith only [one_le_pow₀ (root_one j) (n := 40)]

theorem mix_budget {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    mix c j ≤ mixConst c * root j ^ 42 := by
  have hp := root_pos j
  have ht : (batch j : ℝ) + 2*(Q j : ℝ)*(c / batch j) + 2 * (2 * (b j : ℝ) + 2) ≤
      (1 + 2*c + 12800004) * root j ^ 40 := by
    rw [batch_hits,root_batch]
    linarith only [restored j]
  have hb : 2 * (2 * (b j : ℝ) + 2) ≤ 12800004 * root j ^ 42 :=
    (restored j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (root_one j) (by decide)) (by norm_num))
  unfold mix mixedCost
  refine (add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left (listBound_le j) (by norm_num : (0 : ℝ) ≤ 2))
    ht (by positivity) (by positivity)) hb).trans_eq ?_
  unfold mixConst
  ring

lemma mix_root {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    √(mix c j) ≤ √(mixConst c) * root j ^ 21 := by
  refine (sqrt_le_sqrt (mix_budget hc j)).trans_eq ?_
  rw [sqrt_mul (mixConst_nonneg hc), show root j ^ 42 = (root j ^ 21)^2 by rw [← pow_mul],
    sqrt_sq (pow_nonneg (root_pos j).le _)]

lemma recorded_root (j : ℕ) :
    √(2 * (b j : ℝ)) ≤ √6400000 * root j ^ 21 := by
  rw [root_b, ← mul_assoc, show (2 : ℝ)*3200000 = 6400000 by norm_num,
    sqrt_mul (by norm_num), show root j ^ 40 = (root j ^ 20)^2 by rw [← pow_mul],
    sqrt_sq (pow_nonneg (root_pos j).le _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (root_one j) (by decide)) (sqrt_nonneg _)

theorem special_budget {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    special c j ≤ specialConst c / (4 : ℝ)^j := by
  have hp := root_pos j
  have h₂ : (2 : ℝ) ≤ 2 * root j ^ 21 :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (root_one j))
  unfold special
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₂
    (mul_le_mul_of_nonneg_left (recorded_root j) (by positivity)))
    (mul_le_mul_of_nonneg_left (mix_root hc j) (by positivity)))
    (by unfold fullFactor; positivity)).trans_eq ?_
  rw [fullFactor, sqrt_h, specialConst, ← root_sq]
  field_simp

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.mix_budget
#print axioms ExplicitRIP.RipSize.special_budget
