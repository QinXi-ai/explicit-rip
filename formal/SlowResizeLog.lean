import SlowResizeShape
import RipLog

/-! # Iterated logarithms, support size and distortion -/

open Real

namespace ExplicitRIP.RipSize.Algorithm.Slow

variable {j E M n : ℕ}

lemma Shape.pos (h : Shape j E M n) : 0 < (M:ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (by positivity) h.lower)

theorem Shape.sparsity (h : Shape j E M n) : targetK M ≤ baseK E := by
  have hm : (M : ℝ) ≤ (2 : ℝ)^(960101*E) := by exact_mod_cast h.sparse
  rw [targetK, Nat.ceil_le, baseK, Nat.cast_pow, Nat.cast_ofNat,
    ← rpow_natCast (2 : ℝ) (640077*E)]
  refine (rpow_le_rpow h.pos.le hm (by norm_num)).trans ?_
  rw [← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) E]

private lemma half_log_two : (1:ℝ)/2 ≤ log 2 := by
  have hk := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at hk
  linarith only [hk]

lemma Shape.first_lower (h : Shape j E M n) :
    (2:ℝ)^(minimum j) ≤ log (M:ℝ) := by
  have hm : (2:ℝ)^(2^(minimum j+1) : ℕ) ≤ M := by exact_mod_cast h.lower
  have hl := log_le_log (by positivity) hm
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left half_log_two
    (by positivity : 0 ≤ (2:ℝ)^(minimum j))]

lemma Shape.first_upper (h : Shape j E M n) :
    log (M:ℝ) ≤ (2:ℝ)^(2^(448*j+469) : ℕ) := by
  have hm : (M:ℝ) ≤ (2:ℝ)^(2^(2^(448*j+469)) : ℕ) := by exact_mod_cast h.upper
  have hl := log_le_log h.pos hm
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat] at hl
  exact hl.trans (mul_le_of_le_one_right (by positivity)
    ((log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)))

lemma Shape.log_lower (h : Shape j E M n) :
    (2:ℝ)^(448*j) ≤ 2 * log (log (M:ℝ)) := by
  have hl := log_le_log (by positivity) h.first_lower
  rw [log_pow,minimum,Nat.cast_pow,Nat.cast_ofNat] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left half_log_two
    (by positivity : 0 ≤ (2:ℝ)^(448*j))]

lemma Shape.log_pos (h : Shape j E M n) : 0 < log (log (M:ℝ)) := by
  linarith only [h.log_lower,show 0 < (2:ℝ)^(448*j) by positivity]

lemma Shape.log_upper (h : Shape j E M n) :
    log (log (M:ℝ)) ≤ (2:ℝ)^(448*j+469) := by
  have hp : 0 < log (M:ℝ) := lt_of_lt_of_le (by positivity) h.first_lower
  have hl := log_le_log hp h.first_upper
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat] at hl
  exact hl.trans (mul_le_of_le_one_right (by positivity)
    ((log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)))

private lemma root_upper {a b : ℕ} (ha : 0 < a) (hx : 448*j+469 ≤ b*a)
    (h : Shape j E M n) :
    log (log (M : ℝ)) ^ (1/(a : ℝ)) ≤ (2 : ℝ)^b := by
  rw [one_div, rpow_inv_le_iff_of_pos h.log_pos.le (by positivity) (by positivity),
    rpow_natCast, ← pow_mul]
  exact h.log_upper.trans (pow_le_pow_right₀ (by norm_num) hx)

lemma Shape.sixteenth_upper (h : Shape j E M n) :
    log (log (M : ℝ)) ^ (1/16 : ℝ) ≤ (2 : ℝ)^30 * 2^(28*j) := by
  rw [← pow_add]
  exact_mod_cast root_upper (a := 16) (b := 30+28*j) (by decide) (by omega) h

lemma Shape.sixteenth_lower (h : Shape j E M n) :
    (2 : ℝ)^(28*j) ≤ 2 * log (log (M : ℝ)) ^ (1/16 : ℝ) := by
  have hl := h.log_pos
  have h₁ : (2 : ℝ)^(28*j) ≤ (2 * log (log (M : ℝ))) ^ (1/16 : ℝ) := by
    rw [one_div, le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      rpow_ofNat, ← pow_mul, show 28*j*16 = 448*j by omega]
    exact h.log_lower
  rw [mul_rpow (by norm_num) hl.le] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (1/16 : ℝ) ≤ 1)).trans_eq (rpow_one _)

lemma Shape.decay (h : Shape j E M n) {B : ℝ} (hb : 0 ≤ B) :
    B / 4^j ≤ 8 * B * log (log (M : ℝ))^(-1/224 : ℝ) := by
  have hu : log (log (M : ℝ)) ^ (1/224 : ℝ) ≤ (8 : ℝ) * 4^j := by
    rw [show (8 : ℝ) * 4^j = 2^(3+2*j) by rw [pow_add, pow_mul]; norm_num]
    exact_mod_cast root_upper (a := 224) (b := 3+2*j) (by decide) (by omega) h
  have hl := h.log_pos
  rw [neg_div, rpow_neg hl.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu hb]

end ExplicitRIP.RipSize.Algorithm.Slow

#print axioms ExplicitRIP.RipSize.Algorithm.Slow.Shape.sparsity
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.Shape.sixteenth_upper
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.Shape.sixteenth_lower
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.Shape.decay
