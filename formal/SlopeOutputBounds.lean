import SlopeOutputBase

/-! # Quantitative estimates for truncation and conditioning -/

namespace ExplicitRIP.Slope
noncomputable section

lemma samplerM₁_pos (B : ℕ) : 0 < samplerM₁ B := by
  unfold samplerM₁ blockFactor slopeSplit
  positivity

lemma samplerM₂_pos (B : ℕ) : 0 < samplerM₂ B :=
  Nat.mul_pos (samplerM₁_pos B) (by decide)

/-- Sufficient room for both indices and for exponential errors. -/
lemma sampler_length {J n₀ M : ℕ} (h : J^5 ≤ n₀) (hM : 0 < M) (hMJ : M ≤ J) :
    J^4 ≤ n₀/M := by
  apply (Nat.le_div_iff_mul_le hM).mpr
  exact (Nat.mul_le_mul_left _ hMJ).trans (by rw [← pow_succ]; exact h)

lemma sampler_length_large {J t : ℕ} (hJ : 25600000 ≤ J) (ht : J^4 ≤ t) :
    25600000 * J ≤ t := by
  have hj : 0 < J := by omega
  have h : J * J ≤ J^4 := by
    rw [← sq]
    exact Nat.pow_le_pow_right hj (by decide)
  exact (Nat.mul_le_mul_right _ hJ).trans (h.trans ht)

lemma sampler_rounding {B t m C : ℕ} (h : 2^B*t ≤ 2^B*m)
    (h' : 2^B*m ≤ 2^B*t+C) : t ≤ m ∧ m-t ≤ C := by
  have hb : 0 < 2^B := by positivity
  have h'' : m ≤ t + C := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [Nat.mul_add]
    exact h'.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left C hb) _)
  exact ⟨Nat.le_of_mul_le_mul_left h hb, by omega⟩

private lemma inverse_cube {J : ℕ} (hJ : 0 < J) :
    (2:ℝ)^(-(3:ℝ)*J) ≤ 1 / (J:ℝ)^3 := by
  have hj : (J:ℝ) ≤ 2^J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
  rw [neg_mul, mul_comm (3:ℝ), Real.rpow_neg (by norm_num),
    Real.rpow_natCast_mul (by norm_num), one_div]
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hj _)

/-- Bound the mass of every lifted list after the final deletions. -/
lemma sampler_lift {J t m : ℕ} {r : ℝ} (hr : 1 - targetLoss ≤ r) (hJ : 0 < J)
    (ht : 25600000 * J ≤ t) (hm : t ≤ m) (hc : m-t ≤ J) :
    ((2:ℝ)^t)^(1-3*targetLoss/2) * (2:ℝ)^(m-t) * atom r m ≤ 1 / (J:ℝ)^3 := by
  have htm : (t:ℝ) ≤ m := by exact_mod_cast hm
  have hct : ((m-t:ℕ):ℝ) ≤ J := by exact_mod_cast hc
  have ht' : (25600000:ℝ)*J ≤ t := by exact_mod_cast ht
  have hr' := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) m)
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast _ (m-t), atom,
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ?_).trans
    (inverse_cube hJ)
  unfold targetLoss at *
  linarith

lemma sampler_first_atom (n₀ : ℕ) : atom slopeGamma n₀ ≤ atom slopeInput n₀ := by
  unfold atom slopeInput slopeGamma
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [Nat.cast_nonneg (α := ℝ) n₀]

/-- Even after paying two bits per side-information bit the second table
has enough min-entropy for the stage bound. -/
lemma sampler_second_atom {J : ℕ} (hJ : 2 ≤ J) (n₀ : ℕ) :
    atom slopeGamma (samplerB J*n₀) ≤ atom 2 n₀ * atom slopeInput (samplerB J*n₀) := by
  unfold atom samplerB slopeInput slopeGamma
  rw [← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
  linarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) n₀),
    Nat.cast_nonneg (α := ℝ) n₀]

lemma sampler_exceptional {J n₀ a : ℕ} (hJ : 0 < J) (hn : 3*J ≤ n₀) (ha : a ≤ 2^n₀) :
    (a:ℝ) * atom 2 n₀ ≤ 1 / (J:ℝ)^3 := by
  have ha' : (a:ℝ) ≤ 2^n₀ := by exact_mod_cast ha
  have hn' : (3:ℝ)*J ≤ n₀ := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right ha' (atom_pos _ _).le).trans ?_
  rw [← Real.rpow_natCast, atom, ← Real.rpow_add (by norm_num)]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : (n₀:ℝ) + -2*n₀ ≤ -3*J)).trans (inverse_cube hJ)

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.sampler_lift
#print axioms ExplicitRIP.Slope.sampler_second_atom
#print axioms ExplicitRIP.Slope.sampler_exceptional
