import RipBudgetsBits

/-! # Room for the class, alphabet and occupancy costs -/

open ExplicitRIP.Slope

namespace ExplicitRIP.RipSize

variable {j E : ℕ}

lemma Admissible.low_cost (a : Admissible j E) :
    160 * (j : ℝ) * b j ≤ E/100 := by
  have hx : 16000 * j * b j ≤ E := by
    refine le_trans ?_ a.size
    calc
      16000 * j * b j = (16000*3200000) * j * 2^(40*j) := by
        unfold b samplerB batch; ring
      _ ≤ 2^36 * 2^j * 2^(40*j) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le)
      _ ≤ _ := by
        rw [← pow_add, ← pow_add, minimum]
        exact Nat.pow_le_pow_right (by decide) (by have := a.pos; omega)
  have hr : 16000 * (j : ℝ) * b j ≤ E := by exact_mod_cast hx
  linarith only [hr]

lemma Admissible.class_cost (a : Admissible j E) : 440 * (j : ℝ) ≤ E/100 := by
  have hb : 3 ≤ (b j : ℝ) := by
    exact_mod_cast (show 3 ≤ b j from
      (by decide : 3 ≤ 3200000).trans (Nat.le_mul_of_pos_right _ (batch_pos j)))
  have hj := Nat.cast_nonneg (α := ℝ) j
  linarith only [a.low_cost, hj, mul_le_mul_of_nonneg_left hb hj]

lemma Admissible.length_cost (a : Admissible j E) : (n₀ j E : ℝ) ≤ E/100 := by
  have hb : 10 ≤ batch j := (by decide : 10 ≤ 2^4).trans
    (Nat.pow_le_pow_right (by decide) (by have := a.pos; omega))
  have hs : 100 * n₀ j E ≤ E :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hb)).trans_eq a.n₀_mul
  have hr : 100 * (n₀ j E : ℝ) ≤ E := by exact_mod_cast hs
  linarith only [hr]

lemma Admissible.color_cost (a : Admissible j E) :
    512000000 * (j : ℝ) ≤ h₂Bits j E := by
  have hu : 512000000 * j ≤ n₀ j E / samplerM₂ 4459 := by
    refine le_trans ?_ a.color_bits
    calc
      _ ≤ 2^29 * 2^j := Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← pow_add, batch, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by have := a.pos; omega)
  unfold h₂Bits
  exact_mod_cast hu

lemma Admissible.h₁_cost (a : Admissible j E) : h₁Bits j E ≤ E/100 :=
  (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans a.length_cost

lemma Admissible.h₂_cost (a : Admissible j E) : h₂Bits j E ≤ E/100 :=
  (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans a.length_cost

lemma Admissible.z_cost (a : Admissible j E) : zBits j E ≤ E/50 := by
  unfold zBits
  linarith only [a.h₁_cost,a.h₂_cost]

lemma Admissible.a_cost (a : Admissible j E) : aBits j E ≤ E/20 := by
  unfold aBits
  linarith only [a.class_cost,a.z_cost]

lemma Admissible.large (a : Admissible j E) : 100 ≤ (E : ℝ) := by
  have hj : 1 ≤ (j : ℝ) := by exact_mod_cast a.pos
  linarith only [a.class_cost,hj]

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Admissible.a_cost
#print axioms ExplicitRIP.RipSize.Admissible.color_cost
