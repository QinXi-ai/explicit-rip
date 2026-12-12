import RipBudgetsRoom

/-! # Integer support counts and both list budgets -/

open ExplicitRIP.Slope

namespace ExplicitRIP.RipSize

variable {j E : ℕ}

lemma heavy_budget (E : ℕ) :
    2 * (baseK E : ℝ) / cutoff E ≤ heavyMax E := by
  rw [baseK_bin, cutoff_bin, heavyMax_bin, bin_one, bin_mul, bin_div]
  apply bin_le
  linarith

lemma Admissible.slot_budget (a : Admissible j E) :
    2 * (H₁ j E : ℝ) * H₂ j E * pop E ≤ slot E := by
  rw [bin_one, H₁_bin, H₂_bin, pop_bin, slot_bin, bin_mul, bin_mul, bin_mul]
  apply bin_le
  linarith only [a.h₁_cost,a.h₂_cost,a.large]

/-- Both samplers use the same numerical thresholds for their input lists. -/
structure ListBudget (j E H : ℕ) : Prop where
  total : (H : ℝ) * A j E * W j E * heavyMax E ≤ (T E : ℝ)^3200 * (T E : ℝ)^(-9/1000 : ℝ)
  overlap : (H : ℝ) * A j E * (W j E : ℝ)^2 ≤ pop E * (T E : ℝ)^(-9/1000 : ℝ)

private lemma list_budget (a : Admissible j E) {H : ℕ} {s : ℝ}
    (hH : (H : ℝ) = bin s) (hs : s ≤ E/100) : ListBudget j E H := by
  constructor
  · rw [hH, A_bin, a.W_bin, heavyMax_bin, T_bin, bin_pow, bin_rpow, bin_mul, bin_mul,
      bin_mul, bin_mul]
    apply bin_le
    push_cast
    linarith only [a.a_cost,hs,a.large]
  · rw [hH, A_bin, a.W_bin, pop_bin, T_bin, bin_pow, bin_rpow, bin_mul, bin_mul, bin_mul]
    apply bin_le
    push_cast
    linarith only [a.a_cost,hs,a.large]

theorem Admissible.list₁ (a : Admissible j E) : ListBudget j E (H₁ j E) :=
  list_budget a (H₁_bin j E) a.h₁_cost

theorem Admissible.list₂ (a : Admissible j E) : ListBudget j E (H₂ j E) :=
  list_budget a (H₂_bin j E) a.h₂_cost

lemma Admissible.relative_alphabet (a : Admissible j E) :
    (H₂ j E : ℝ) ≤ (H₁ j E : ℝ)^(2*targetLoss) := by
  have hr : h₁Bits j E = h₂Bits j E * 3200000 := by
    unfold h₁Bits h₂Bits
    exact_mod_cast a.color_ratio
  have hz : 0 ≤ h₂Bits j E := Nat.cast_nonneg _
  rw [H₂_bin, H₁_bin, bin_rpow, hr, targetLoss]
  apply bin_le
  linarith only [hz]

lemma Admissible.union_alphabet (a : Admissible j E) :
    (K j : ℝ) * (H₂ j E : ℝ)^(1-2*targetLoss) ≤
      (H₂ j E : ℝ)^(1-3*targetLoss/2) := by
  rw [K_bin, H₂_bin, bin_rpow, bin_rpow, bin_mul, targetLoss]
  apply bin_le
  linarith only [a.color_cost]

lemma Admissible.ordinary_budget (a : Admissible j E) :
    (A j E : ℝ) * heavyMax E ≤ atom slopeGamma (samplerB (batch j)*n₀ j E) * q E := by
  rw [A_bin, heavyMax_bin, q_bin]
  change bin _ * bin _ ≤ bin (-slopeGamma * ((b j * n₀ j E : ℕ) : ℝ)) * bin _
  rw [a.d_eq, d, slopeGamma, bin_mul, bin_mul]
  apply bin_le
  push_cast
  linarith only [a.a_cost,a.large]

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Admissible.list₁
#print axioms ExplicitRIP.RipSize.Admissible.list₂
#print axioms ExplicitRIP.RipSize.Admissible.union_alphabet
#print axioms ExplicitRIP.RipSize.Admissible.ordinary_budget
