import RipBudgetsDimensions
import SignListTotal
import Mathlib.Data.Nat.Log

/-! # Frame dimensions as powers of x = 2^j -/

open Real ExplicitRIP.SignList

namespace ExplicitRIP.RipSize
noncomputable section

def root (j : ℕ) : ℝ := 2^j
def ell (j : ℕ) : ℝ := 1 + (Nat.clog 2 (L j) : ℝ)
def fullFactor (j : ℕ) : ℝ := 8 / √(h j : ℝ)
def gramCost (j : ℕ) : ℝ := 4/3 * (256 * √((mF j : ℝ)/NF j))

lemma root_one (j : ℕ) : 1 ≤ root j := one_le_pow₀ (by norm_num)
lemma root_pos (j : ℕ) : 0 < root j := zero_lt_one.trans_le (root_one j)
lemma root_ge (j : ℕ) : (j : ℝ) ≤ root j := by
  unfold root
  exact_mod_cast (Nat.lt_two_pow_self (n := j)).le

lemma root_sq (j : ℕ) : root j ^ 2 = (4 : ℝ)^j := by
  rw [root, ← pow_mul, mul_comm j, pow_mul]; norm_num

lemma root_batch (j : ℕ) : (batch j : ℝ) = root j ^ 40 := by
  rw [batch, root, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm j]
lemma root_Q (j : ℕ) : (Q j : ℝ) = root j ^ 80 := by
  rw [Q_bits, root, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm j]
lemma root_h (j : ℕ) : (h j : ℝ) = root j ^ 46 := by
  rw [h, root, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm j]
lemma root_NF (j : ℕ) : (NF j : ℝ) = root j ^ 444 := by
  rw [NF, root, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm j]
lemma root_rF (j : ℕ) : (rF j : ℝ) = root j ^ 160 := by
  rw [rF_bits, root, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm j]
lemma root_mF (j : ℕ) : (mF j : ℝ) = root j ^ 440 := by
  rw [mF, L, rF, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, root_batch, ← pow_mul,
    ← pow_mul, ← pow_add]
lemma root_b (j : ℕ) : (b j : ℝ) = 3200000 * root j ^ 40 := by
  rw [b, Slope.samplerB, Nat.cast_mul, root_batch]
  norm_num

private lemma sqrt_even (j n : ℕ) : √(root j ^ (n*2)) = root j ^ n := by
  rw [pow_mul, sqrt_sq (pow_nonneg (root_pos j).le _)]

lemma sqrt_h (j : ℕ) : √(h j : ℝ) = root j ^ 23 := by
  rw [root_h]; exact sqrt_even j 23
lemma sqrt_NF (j : ℕ) : √(NF j : ℝ) = root j ^ 222 := by
  rw [root_NF]; exact sqrt_even j 222

lemma ell_one (j : ℕ) : 1 ≤ ell j := le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma ell_le (j : ℕ) : ell j ≤ 281 * root j := by
  rw [ell, L_bits, Nat.clog_pow _ _ (by decide)]
  push_cast
  linarith only [root_ge j, root_one j]

lemma listBound_le (j : ℕ) : listBound (K j) ≤ 121 * (81 * root j)^2 := by
  have hp : 0 < K j := by rw [K_bits]; positivity
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (loss_pos hp).le ?_ _) (by norm_num)
  rw [loss, K_bits, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hl : log 2 ≤ 1 := (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j), root_ge j, root_one j]

theorem gram_exact (j : ℕ) : gramCost j = (4/3*256)/(4 : ℝ)^j := by
  have hp := root_pos j
  rw [gramCost, sqrt_div (Nat.cast_nonneg _), sqrt_NF, root_mF, sqrt_even j 220, ← root_sq]
  field_simp

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.gram_exact
#print axioms ExplicitRIP.RipSize.listBound_le
