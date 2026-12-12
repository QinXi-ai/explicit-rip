import RipBudgetsRoom
import MissedPair

/-! # The missed-line cost and the total contribution of the small blocks -/

open Real ExplicitRIP.Geometry

namespace ExplicitRIP.RipSize

variable {j E : ℕ}

lemma lineRate_bin (E : ℕ) : lineRate (T E : ℝ) = bin (-320099*E) := by
  rw [lineRate, T_bin, bin_rpow, bin_pow, bin_mul, bin_div]
  congr 1
  push_cast
  ring

theorem Admissible.line_budget (a : Admissible j E) :
    (G j : ℝ) * slot E ^ 2 * lineRate (T E : ℝ) * baseK E / q E < δ E := by
  rw [G_bin, slot_bin, lineRate_bin, baseK_bin, q_bin, δ_bin, bin_pow, bin_mul, bin_mul,
    bin_mul, bin_div]
  apply bin_lt
  push_cast
  linarith only [a.class_cost,a.large]

private lemma two_bin (x : ℝ) : 2 * bin x = bin (1+x) := by rw [bin_one, bin_mul]

private lemma sqrt_error (a : Admissible j E) :
    √(δ E + slot E * (1/(T E : ℝ))) ≤ bin (-2*E) := by
  rw [sqrt_le_iff]
  refine ⟨(bin_pos _).le, ?_⟩
  have he : slot E * (1/(T E : ℝ)) ≤ δ E := by
    rw [slot_bin, T_bin, bin_inv, bin_mul, δ_bin]
    apply bin_le
    linarith only [a.large]
  refine (add_le_add le_rfl he).trans ?_
  rw [← two_mul, δ_bin, two_bin, bin_pow]
  apply bin_le
  push_cast
  linarith only [a.large]

private lemma small_first (a : Admissible j E) :
    (G j : ℝ)^2 * ((Z j E : ℝ)^2 * 4 * (T E : ℝ)^(-8/1000 : ℝ)) ≤
      bin (-2*j - 1) := by
  rw [bin_two, G_bin, Z_bin, T_bin, bin_rpow, bin_pow, bin_pow, bin_mul, bin_mul, bin_mul]
  apply bin_le
  push_cast
  linarith only [a.class_cost,a.z_cost,a.large,Nat.cast_nonneg (α := ℝ) j]

private lemma small_second (a : Admissible j E) :
    (G j : ℝ)^2 * (4 * √(δ E + slot E * (1/(T E : ℝ)))) ≤ bin (-2*j - 1) := by
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sqrt_error a) (by norm_num : (0 : ℝ) ≤ 4))
    (sq_nonneg (G j : ℝ))).trans ?_
  rw [bin_two, G_bin, bin_pow, bin_mul, bin_mul]
  apply bin_le
  push_cast
  linarith only [a.class_cost,a.large,Nat.cast_nonneg (α := ℝ) j]

theorem Admissible.small_error (a : Admissible j E) :
    (G j : ℝ)^2 * ((Z j E : ℝ)^2 * 4 * (T E : ℝ)^(-8/1000 : ℝ) +
      4 * √(δ E + slot E * (1/(T E : ℝ)))) ≤ 1/(4 : ℝ)^j := by
  rw [mul_add]
  refine (add_le_add (small_first a) (small_second a)).trans_eq ?_
  rw [← two_mul, bin_two, bin_pow, bin_inv, two_bin]
  congr 1
  ring

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Admissible.line_budget
#print axioms ExplicitRIP.RipSize.Admissible.small_error
