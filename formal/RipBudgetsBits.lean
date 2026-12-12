import RipBudgetsInputs

/-! # Binary exponents for the numerical assembly estimates -/

open Real ExplicitRIP.Slope

namespace ExplicitRIP.RipSize
noncomputable section

/-- Binary exponential with a real exponent, including the fractional losses. -/
def bin (x : ℝ) : ℝ := (2 : ℝ)^x

lemma bin_pos (x : ℝ) : 0 < bin x := by unfold bin; positivity

lemma bin_le {x y : ℝ} (h : x ≤ y) : bin x ≤ bin y :=
  rpow_le_rpow_of_exponent_le (by norm_num) h

lemma bin_lt {x y : ℝ} (h : x < y) : bin x < bin y :=
  rpow_lt_rpow_of_exponent_lt (by norm_num) h

lemma bin_mul (x y : ℝ) : bin x * bin y = bin (x+y) := (rpow_add (by norm_num) _ _).symm
lemma bin_div (x y : ℝ) : bin x / bin y = bin (x-y) := (rpow_sub (by norm_num) _ _).symm
lemma bin_inv (x : ℝ) : 1 / bin x = bin (-x) := by rw [one_div, bin, bin, rpow_neg (by norm_num)]
lemma bin_rpow (x y : ℝ) : bin x ^ y = bin (x*y) := (rpow_mul (by norm_num) _ _).symm
lemma bin_pow (x : ℝ) (n : ℕ) : bin x ^ n = bin (x*n) :=
  (rpow_mul_natCast (by norm_num) _ _).symm
lemma bin_nat (n : ℕ) : (2 : ℝ)^n = bin n := (rpow_natCast _ _).symm
lemma bin_one : (2 : ℝ) = bin 1 := (rpow_one _).symm
lemma bin_two : (4 : ℝ) = bin 2 := by norm_num [bin]

lemma Q_bin (j : ℕ) : (Q j : ℝ) = bin (80*j) := by rw [Q_bits]; push_cast; rw [bin_nat]; push_cast; rfl
lemma K_bin (j : ℕ) : (K j : ℝ) = bin (80*j) := Q_bin j
lemma G_bin (j : ℕ) : (G j : ℝ) = bin (440*j) := by rw [G_bits]; push_cast; rw [bin_nat]; push_cast; rfl
lemma T_bin (E : ℕ) : (T E : ℝ) = bin (100*E) := by rw [T]; push_cast; rw [bin_nat]; push_cast; rfl
lemma q_bin (E : ℕ) : (q E : ℝ) = bin (320000*E) := by rw [q,d]; push_cast; rw [bin_nat]; push_cast; rfl
lemma baseK_bin (E : ℕ) : (baseK E : ℝ) = bin (640077*E) := by
  rw [baseK]; push_cast; rw [bin_nat]; push_cast; rfl
lemma heavyMax_bin (E : ℕ) : (heavyMax E : ℝ) = bin (319997*E + 1) := by
  rw [heavyMax]; push_cast; rw [bin_nat]; push_cast; rfl
lemma pop_bin (E : ℕ) : (pop E : ℝ) = bin (2*E) := by
  rw [pop]; push_cast; rw [bin_nat]; push_cast; rfl
lemma slot_bin (E : ℕ) : slot E = bin (4*E) := by rw [slot, bin_nat]; push_cast; rfl
lemma δ_bin (E : ℕ) : δ E = bin (-5*E) := by rw [δ, bin_nat, bin_inv]; push_cast; rw [neg_mul]
lemma U_bin (j E : ℕ) : (U j E : ℝ) = bin (n₀ j E) := by rw [U]; push_cast; rw [bin_nat]

def h₁Bits (j E : ℕ) : ℝ := ↑(n₀ j E / samplerM₁ 4459 : ℕ)
def h₂Bits (j E : ℕ) : ℝ := ↑(n₀ j E / samplerM₂ 4459 : ℕ)
def zBits (j E : ℕ) : ℝ := h₁Bits j E + h₂Bits j E
def aBits (j E : ℕ) : ℝ := 440*j + 2*zBits j E

lemma H₁_bin (j E : ℕ) : (H₁ j E : ℝ) = bin (h₁Bits j E) := by
  rw [H₁, Nat.cast_pow, Nat.cast_ofNat, bin_nat, h₁Bits]
lemma H₂_bin (j E : ℕ) : (H₂ j E : ℝ) = bin (h₂Bits j E) := by
  rw [H₂, Nat.cast_pow, Nat.cast_ofNat, bin_nat, h₂Bits]
lemma Z_bin (j E : ℕ) : (Z j E : ℝ) = bin (zBits j E) := by
  rw [Z, Nat.cast_mul, H₁_bin, H₂_bin, zBits, bin_mul]
lemma A_bin (j E : ℕ) : (A j E : ℝ) = bin (aBits j E) := by
  rw [A, Nat.cast_mul, Nat.cast_pow, G_bin, Z_bin, bin_pow, bin_mul, aBits, Nat.cast_ofNat,
    mul_comm (zBits _ _)]

lemma Admissible.W_bin {j E : ℕ} (a : Admissible j E) : (W j E : ℝ) = bin (E/10 : ℝ) := by
  rw [W, Nat.cast_pow, U_bin, bin_pow]
  congr 1
  have he : 10 * (batch j : ℝ) * n₀ j E = E := by exact_mod_cast a.n₀_mul
  linarith only [he]

lemma cutoff_bin (E : ℕ) : cutoff E = bin (320080*E) := by
  rw [cutoff, T_bin, bin_pow, bin_rpow, bin_mul]
  congr 1
  push_cast
  ring

lemma baseK_real (E : ℕ) : (baseK E : ℝ) = (q E : ℝ)^2 * (T E : ℝ)^(77/100 : ℝ) := by
  rw [baseK_bin, q_bin, T_bin, bin_pow, bin_rpow, bin_mul]
  congr 1
  push_cast
  ring

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.baseK_real
#print axioms ExplicitRIP.RipSize.Admissible.W_bin
