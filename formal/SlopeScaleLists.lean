import SlopeScaleDegree

/-!
# Verifying the finite four-list inequalities

Write h and w for the base-two logarithms of the unrounded list size
and the loss. Clearing all constants reduces the three strict conditions
to linear comparisons of exponents. The ceiling costs at most one bit.
-/

open Real

namespace ExplicitRIP.Slope
noncomputable section

lemma list_ceil_le {h : ℝ} (hh : 0 ≤ h) :
    (⌈(2 : ℝ)^h⌉₊ : ℝ) ≤ (2 : ℝ)^(h+1) := by
  have h1 := one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hh
  have hn := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ)^h)
  rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one]
  linarith

private lemma popL_exp (w : ℝ) : popL ((2 : ℝ)^w) = (2 : ℝ)^(12 + 3*w) := by
  rw [popL, ← rpow_natCast 2 12, ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← rpow_add (by norm_num : (0 : ℝ) < 2)]
  push_cast
  congr 1
  ring

private lemma four_exp (w : ℝ) : 4 * (2 : ℝ)^w = (2 : ℝ)^(2+w) := by
  rw [rpow_add (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma prefactor_exp : (2 : ℝ) * 4^4 = (2 : ℝ)^(9 : ℝ) := by norm_num

private lemma list_large {h w : ℝ} (hg : 347 + 85*w < h) :
    2 * 4^4 * (popL ((2 : ℝ)^w))^28 < (⌈(2 : ℝ)^h⌉₊ : ℝ)/(4 * (2 : ℝ)^w) := by
  apply (lt_div_iff₀ (by positivity)).mpr
  apply lt_of_lt_of_le _ (Nat.le_ceil _)
  rw [prefactor_exp, popL_exp, four_exp, ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← rpow_add (by norm_num : (0 : ℝ) < 2), ← rpow_add (by norm_num : (0 : ℝ) < 2)]
  push_cast
  exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

private lemma field_large {h w v : ℝ} (hh : 0 ≤ h) (hg : 250 + 60*w + h < v) :
    2 * 4^4 * (popL ((2 : ℝ)^w))^20 * (⌈(2 : ℝ)^h⌉₊ : ℝ) < (2 : ℝ)^v := by
  rw [prefactor_exp, popL_exp, ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (list_ceil_le hh) (by positivity))
  rw [← rpow_add (by norm_num : (0 : ℝ) < 2), ← rpow_add (by norm_num : (0 : ℝ) < 2)]
  push_cast
  exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

private lemma subfield_small {h w v : ℝ} (hg : v + 14 + 4*w < h) :
    (2 : ℝ)^v < (⌈(2 : ℝ)^h⌉₊ : ℝ)/(4 * (2 : ℝ)^w * popL ((2 : ℝ)^w)) := by
  rw [popL_exp, four_exp]
  apply (lt_div_iff₀ (by positivity)).mpr
  apply lt_of_lt_of_le _ (Nat.le_ceil _)
  rw [← rpow_add (by norm_num : (0 : ℝ) < 2), ← rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- All finite size conditions hold uniformly in the field as soon as
eν reaches 400. -/
theorem SlopeDegree.list_sizes {m ν : ℕ} (hd : SlopeDegree m ν) {r e : ℝ}
    (hr : slopeInitial ≤ r) (he : 0 < e) (hlo : 200*e ≤ r) (hhi : r + 140*e ≤ 1)
    (hn : 400 ≤ e * ν)
    (F : Type) [Field F] [Fintype F] [CharP F 2] (hf : Fintype.card F = 2^ν) :
    FourListSizes F ⌈(2 : ℝ)^((r + 21*e/20) * ν)⌉₊ ((2 : ℝ)^((11*e/5) * ν)) := by
  have hr' := slopeInitial_pos.trans_le hr
  have hν := Nat.cast_nonneg (α := ℝ) ν
  have h₁ := mul_le_mul_of_nonneg_right hlo hν
  have h₂ := mul_le_mul_of_nonneg_right hhi hν
  have h₃ := mul_le_mul_of_nonneg_right hr hν
  refine ⟨Nat.ceil_pos.mpr (by positivity), one_le_rpow (by norm_num) (by positivity),
    list_large (by linarith only [h₁, hn]), ?_, ?_⟩
  · rw [hf, Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast 2 ν]
    apply field_large
    · positivity
    · linarith only [h₂, hn]
  · intro K hK
    exact (hd.proper_card hf K hK).trans_lt
      (subfield_small (by linarith only [h₁, h₃, hn]))

/-- The rounded list can contain every atom above the next rate threshold. -/
theorem list_heavy {r e : ℝ} (he : 0 < e) (ν : ℕ) :
    1 ≤ (⌈(2 : ℝ)^((r + 21*e/20) * ν)⌉₊ : ℝ) * (2 : ℝ)^(-(r+e) * ν) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  rw [← rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact one_le_rpow (by norm_num) (by linarith only [show 0 ≤ e * (ν : ℝ) by positivity])

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.SlopeDegree.list_sizes
#print axioms ExplicitRIP.Slope.list_heavy
