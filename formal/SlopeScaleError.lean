import SlopeScaleLists

/-!
# Three charges in the grid estimate

We reserve two bits for adding the three bounds. The rounded list size
costs two bits in the quadratic term, and the exceptional N term costs
one more.
-/

open Real

namespace ExplicitRIP.Slope
noncomputable section

private lemma pair_cost {h w : ℝ} (hh : 0 ≤ h) (hw : w ≤ h) :
    (⌈(2 : ℝ)^h⌉₊ : ℝ)^2 / (2 : ℝ)^w + ⌈(2 : ℝ)^h⌉₊ ≤
      (2 : ℝ)^(2*h - w + 3) := by
  have h₁ : (⌈(2 : ℝ)^h⌉₊ : ℝ)^2 / (2 : ℝ)^w ≤ (2 : ℝ)^(2*h - w + 2) := by
    apply le_trans (b := ((2 : ℝ)^(h+1))^2 / (2 : ℝ)^w)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (list_ceil_le hh) 2)
        (by positivity))
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← rpow_sub (by norm_num : (0 : ℝ) < 2)]
    push_cast
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h₂ : (⌈(2 : ℝ)^h⌉₊ : ℝ) ≤ (2 : ℝ)^(2*h - w + 2) :=
    (list_ceil_le hh).trans (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  apply (add_le_add h₁ h₂).trans_eq
  rw [← mul_two, show 2*h - w + 3 = (2*h - w + 2) + 1 by ring,
    rpow_add (by norm_num : (0 : ℝ) < 2) _ 1, rpow_one]

private lemma row_cost (l' : ℕ) : 2 * (2 : ℝ)^l' + 1 ≤ (2 : ℝ)^((l' : ℝ) + 2) := by
  rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_natCast]
  have h : 1 ≤ (2 : ℝ)^l' := one_le_pow₀ (by norm_num)
  norm_num
  linarith

private lemma three_charges {a b c t : ℝ}
    (ha : a ≤ (2 : ℝ)^(t-2)) (hb : b ≤ (2 : ℝ)^(t-2)) (hc : c ≤ (2 : ℝ)^(t-2)) :
    a+b+c ≤ (2 : ℝ)^t := by
  apply (add_le_add (add_le_add ha hb) hc).trans
  rw [rpow_sub (by norm_num : (0 : ℝ) < 2)]
  norm_num
  linarith only [show 0 ≤ (2 : ℝ)^t by positivity]

/-- Three linear margins on the exponents suffice for the full weighted
grid error with N = ceil(2^h) and W = 2^w. -/
theorem step_error_of_margins {l l' m : ℕ} {r c h w : ℝ} (hh : 0 ≤ h) (hw : w ≤ h)
    (h₁ : 3*(l : ℝ) + 2*(l' : ℝ) + (2*h-w+3) + -r*m ≤ -c*m-2)
    (h₂ : (l' : ℝ) + 2 + -slopeSigma*l ≤ -c*m-2)
    (h₃ : 1 + -slopeSigma*l' ≤ -c*m-2) :
    (2 : ℝ)^(3*l + 2*l') * ((⌈(2 : ℝ)^h⌉₊ : ℝ)^2/(2 : ℝ)^w + ⌈(2 : ℝ)^h⌉₊) *
        (2 : ℝ)^(-r * m) +
      (2 * (2 : ℝ)^l' + 1) * (2 : ℝ)^(-slopeSigma * l) +
      2 * (2 : ℝ)^(-slopeSigma * l') ≤ (2 : ℝ)^(-c * m) := by
  have hp : (0 : ℝ) < 2 := by norm_num
  apply three_charges
  · apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pair_cost hh hw) (by positivity)) (by positivity))
    rw [← rpow_natCast 2 (3*l + 2*l'), ← rpow_add hp, ← rpow_add hp]
    push_cast
    exact rpow_le_rpow_of_exponent_le (by norm_num) h₁
  · apply le_trans (mul_le_mul_of_nonneg_right (row_cost l') (by positivity))
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le (by norm_num) h₂
  · have h := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h₃
    rwa [rpow_add hp, rpow_one] at h

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.step_error_of_margins
