import RipBudgetsRoom

/-! # Occupancy at the rounded projection threshold -/

open ExplicitRIP.Slope

namespace ExplicitRIP.RipSize

variable {j E : ℕ}

lemma R₀_lower (j E : ℕ) :
    bin ((1-slopeGamma)*(n₀ j E : ℝ)) ≤ R₀ j E := by
  unfold R₀
  refine le_trans ?_ (Nat.le_ceil _)
  change bin _ ≤ bin (-slopeGamma*(n₀ j E : ℝ)) * U j E
  rw [U_bin, bin_mul]
  exact le_of_eq (by congr 1; ring)

lemma R₀_pos (j E : ℕ) : 0 < R₀ j E := by
  exact_mod_cast lt_of_lt_of_le (bin_pos _) (R₀_lower j E)

lemma R₀_upper (j E : ℕ) :
    ((R₀ j E : ℝ) - 1) ≤ atom slopeGamma (n₀ j E) * U j E := by
  have hu : 0 < (U j E : ℝ) := by rw [U_bin]; exact bin_pos _
  have hh := Nat.ceil_lt_add_one (mul_pos (atom_pos slopeGamma (n₀ j E)) hu).le
  unfold R₀
  linarith only [hh]

lemma Admissible.occupancy_power (a : Admissible j E) :
    bin (639998*E) ≤ (R₀ j E : ℝ) ^ (2*b j) := by
  refine le_trans ?_ (pow_le_pow_left₀ (bin_pos _).le (R₀_lower j E) _)
  have h : (b j : ℝ) * n₀ j E = 320000*E := by exact_mod_cast a.d_eq
  rw [bin_pow, slopeGamma]
  apply bin_le
  push_cast
  linarith only [h]

theorem Admissible.occupancy (a : Admissible j E) (n : ℕ)
    (hn : n ≤ A j E * heavyMax E * q E) :
    n * Q j ^ (2*b j) < R₀ j E ^ (2*b j) := by
  have h : ((A j E * heavyMax E * q E : ℕ) : ℝ) * (Q j : ℝ)^(2*b j) <
      (R₀ j E : ℝ)^(2*b j) := by
    refine lt_of_lt_of_le ?_ a.occupancy_power
    rw [Nat.cast_mul, Nat.cast_mul, A_bin, heavyMax_bin, q_bin, Q_bin,
      bin_pow, bin_mul, bin_mul, bin_mul]
    apply bin_lt
    push_cast
    linarith only [a.a_cost,a.low_cost,a.large]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by exact_mod_cast h)

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Admissible.occupancy
