import SlopeCosts

/-! # Length and seed-capacity invariants at a fixed iteration -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


open Real Filter

lemma block_pos (B : ℕ) : 0 < blockFactor B := by
  unfold blockFactor slopeSplit
  positivity

lemma block_step (B : ℕ) :
    blockFactor (B+1) = blockFactor B * 640000 * 640000 := by
  unfold blockFactor slopeSplit
  rw [Nat.mul_add, pow_add, Nat.mul_one, sq, ← mul_assoc]

lemma block_step_dvd (B : ℕ) : blockFactor B ∣ blockFactor (B+1) := by
  rw [block_step]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma primary_length {l₀ w k : ℕ}
    (hw : 0 < w) (hk : 0 < k) (hd : k ∣ w) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ w ∧ a * (k*l₀) = w*l₀ := by
  obtain ⟨a, rfl⟩ := hd
  have ha : 1 ≤ a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hw
  exact ⟨a, ha, Nat.le_mul_of_pos_left _ hk, by ring⟩

lemma ceiling_length {b l A : ℕ} (hl : 0 < l) (h : l ≤ b) (hA : b ≤ A*l) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ A ∧ b ≤ l*d ∧ d*l ≤ 2*b := by
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  let d := ⌈(b:ℝ)/l⌉₊
  have h' : (l:ℝ) ≤ b := by exact_mod_cast h
  have ha : (b:ℝ) ≤ (A:ℝ)*l := by exact_mod_cast hA
  have hb : (b:ℝ) ≤ (d:ℝ)*l := (div_le_iff₀ hl').mp (Nat.le_ceil _)
  have hc := (lt_div_iff₀ hl').mp
    (show (d:ℝ)-1 < (b:ℝ)/l by
      have hh := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg b) hl'.le)
      unfold d
      linarith)
  have hd : (d:ℝ)*l ≤ 2*(b:ℝ) := by linarith
  have hdl : b ≤ l*d := by rw [mul_comm]; exact_mod_cast hb
  refine ⟨d, ?_, Nat.ceil_le.mpr ((div_le_iff₀ hl').mpr ha), hdl, ?_⟩
  · exact Nat.pos_of_ne_zero fun he ↦ by rw [he, mul_zero] at hdl; omega
  · exact_mod_cast hd

lemma secondary_length {m l₀ l k K b A : ℕ} {c : ℝ}
    (hA : (k:ℝ)*K ≤ (A:ℝ)*c) (hb : b ≤ k*l₀)
    (hm : l₀ ≤ K*m) (hl : c*m ≤ (l:ℝ)) :
    b ≤ A*l := by
  have h : (b:ℝ) ≤ (k:ℝ)*l₀ := by exact_mod_cast hb
  have h' : (l₀:ℝ) ≤ (K:ℝ)*m := by exact_mod_cast hm
  have h'' : (b:ℝ) ≤ (A:ℝ)*l := by
    calc
      _ ≤ (k:ℝ)*l₀ := h
      _ ≤ (k:ℝ)*((K:ℝ)*m) := by gcongr
      _ = (k:ℝ)*K*m := by ring
      _ ≤ (A:ℝ)*c*m := mul_le_mul_of_nonneg_right hA (by positivity)
      _ ≤ (A:ℝ)*l := by rw [mul_assoc]; gcongr
  exact_mod_cast h''

lemma second_capacity (K : ℕ) (hK : 0 < K) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ l₀ : ℕ in atTop, ∀ m : ℕ, l₀ ≤ K*m → (l₀:ℝ) ≤ (2:ℝ)^(c*m) := by
  filter_upwards [eventually_bits_pay 1 (div_pos hc (show (0:ℝ) < K from
    Nat.cast_pos.mpr hK))] with l₀ h
  rw [pow_one] at h
  intro m hm
  refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hm' : (l₀:ℝ) ≤ (K:ℝ)*m := by exact_mod_cast hm
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hm' hc.le).trans_eq (by ring)

lemma seed_capacity {l₀ m l j : ℕ} {c : ℝ} (hj : j ≤ l₀)
    (h : (l₀:ℝ) ≤ (2:ℝ)^(c*m)) (hl : c*m ≤ (l:ℝ)) : j ≤ 2^l := by
  have h' := (Nat.cast_le.mpr hj).trans
    (h.trans (rpow_le_rpow_of_exponent_le (by norm_num) hl))
  rw [rpow_natCast] at h'
  exact_mod_cast h'

lemma residual {l₀ m j : ℕ} {c : ℝ} (hj : j ≤ l₀)
    (h : (l₀:ℝ) ≤ (2:ℝ)^(c*m)) : (j:ℝ) * atom c m ≤ 1 := by
  rw [atom, neg_mul, rpow_neg (by norm_num : (0:ℝ)≤2), ← div_eq_mul_inv,
    div_le_one (by positivity)]
  exact (Nat.cast_le.mpr hj).trans h

lemma secondary_coeff (k K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℕ, (k:ℝ)*K ≤ (A:ℝ)*c := by
  exact ⟨⌈(k:ℝ)*K/c⌉₊, (div_le_iff₀ hc).mp (Nat.le_ceil _)⟩

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.primary_length
#print axioms ExplicitRIP.Slope.ceiling_length
#print axioms ExplicitRIP.Slope.secondary_length
#print axioms ExplicitRIP.Slope.second_capacity
