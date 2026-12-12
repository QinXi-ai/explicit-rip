import SlopeStages

/-! # Evaluation costs in both rounds of the sampler -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


open Filter Real

lemma gamma_pos : 0 < slopeGamma := by norm_num [slopeGamma]

/-- A fixed positive exponent absorbs every fixed power of the block length. -/
lemma eventually_bits_pay (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^d ≤ (2:ℝ)^(r*n) := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one d
    (rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-r))
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hr))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n h
  change (n : ℝ)^d * ((2:ℝ)^(-r))^n < 1 at h
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), neg_mul, rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← div_eq_mul_inv, div_lt_iff₀ (by positivity), one_mul] at h
  exact h.le

/-- A sufficient exponent comparison in terms of prefix length s, seed
count, input atom and evaluation threshold. -/
theorem cost_budget (I P : Type) [Fintype I] [Fintype P]
    {a s n l : ℕ} {r τ p : ℝ} (ha : 1 ≤ a)
    (hs : Fintype.card P ≤ 2^s) (hp : (Fintype.card I:ℝ)^(a+1) ≤ (2:ℝ)^p)
    (h : (s:ℝ) + p + τ*l*a ≤ r*n) :
    evalCost I P a (atom r n) (atom τ l) ≤ (a:ℝ) := by
  have hs' : (Fintype.card P : ℝ) ≤ (2:ℝ)^(s:ℝ) := by
    rw [rpow_natCast]
    exact_mod_cast hs
  have hτ : (atom τ l)⁻¹^a = (2:ℝ)^(τ*l*a) := by
    rw [atom, neg_mul, rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_inv,
      ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have hex : (Fintype.card P : ℝ) * (Fintype.card I:ℝ)^(a+1) *
      ((atom τ l)⁻¹^a) * atom r n ≤ 1 := by
    rw [hτ, atom]
    calc
      _ ≤ (2:ℝ)^(s:ℝ) * (2:ℝ)^p * (2:ℝ)^(τ*l*a) * (2:ℝ)^(-r*n) := by gcongr
      _ ≤ _ := by
        simp only [← rpow_add (by norm_num : (0:ℝ)<2)]
        exact rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  rw [evalCost, Nat.cast_sub ha, Nat.cast_one, mul_pow]
  rw [pow_succ] at hex
  linarith only [hex]

theorem first_cost (I : Type) [Fintype I] {a b w n l₀ : ℕ}
    (hl : 1 ≤ l₀) (hI : Fintype.card I ≤ l₀)
    (ha : 1 ≤ a) (hw : a ≤ w) (hN : a*b = n) (hb : l₀ ≤ b)
    (hp : (l₀:ℝ)^2 ≤ (2:ℝ)^((slopeGamma/8)*l₀)) :
    evalCost I Unit a (atom slopeInput n) (atom slopeInitial b) ≤ (w:ℝ) := by
  have hq : (Fintype.card I:ℝ)^(a+1) ≤ (2:ℝ)^((slopeGamma/8)*l₀*a) := by
    calc
      _ ≤ (l₀:ℝ)^(a+1) := pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hI) _
      _ ≤ (l₀:ℝ)^(2*a) := pow_le_pow_right₀ (by exact_mod_cast hl) (by omega)
      _ = ((l₀:ℝ)^2)^a := pow_mul _ _ _
      _ ≤ _ := by
        rw [rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
        exact pow_le_pow_left₀ (by positivity) hp _
  refine (cost_budget I Unit (s := 0) ha (by simp) hq ?_).trans (Nat.cast_le.mpr hw)
  rw [← hN, Nat.cast_mul]
  have hm : (l₀:ℝ) * a ≤ (b:ℝ)*a :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)
  unfold slopeInput slopeInitial slopeGamma
  linarith only [hm]

theorem second_cost (I : Type) [Fintype I] {a A s l b l₀ : ℕ}
    (hl : 1 ≤ l₀) (hI : Fintype.card I ≤ l₀)
    (ha : 1 ≤ a) (hA : a ≤ A) (hN : a*l ≤ 2*b) (hb : l₀ ≤ b)
    (hs : 8*s*640000 ≤ 9*b)
    (hp : (l₀:ℝ)^(A+1) ≤ (2:ℝ)^((slopeGamma/8)*l₀)) :
    evalCost I (Fin (2^s)) a (atom slopeInitial b) (atom slopeSigma l) ≤ (A:ℝ) := by
  have hq : (Fintype.card I:ℝ)^(a+1) ≤ (2:ℝ)^((slopeGamma/8)*l₀) := by
    refine le_trans ?_ hp
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hI) _).trans
      (pow_le_pow_right₀ (by exact_mod_cast hl) (by omega))
  refine (cost_budget I (Fin (2^s)) (s := s) ha (by simp) hq ?_).trans (Nat.cast_le.mpr hA)
  have hs' : 8*(s:ℝ)*640000 ≤ 9*(b:ℝ) := by exact_mod_cast hs
  have hb' : (l₀:ℝ) ≤ b := by exact_mod_cast hb
  have hN' : (a:ℝ)*l ≤ 2*(b:ℝ) := by exact_mod_cast hN
  unfold slopeInitial slopeSigma slopeGamma
  linarith only [hs',hb',hN']

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.eventually_bits_pay
#print axioms ExplicitRIP.Slope.cost_budget
#print axioms ExplicitRIP.Slope.first_cost
#print axioms ExplicitRIP.Slope.second_cost
