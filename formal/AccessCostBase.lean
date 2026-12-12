import RipBudgetsDimensions
import SlowResizeLog

/-! # The exponential and polynomial factors in the entry-cost estimate

The quantity `charge a j E` is an assumed budget. It does not assert
that any particular implementation runs within that budget. The
following results convert this expression into powers of the number of
rows or its logarithm. All powers in the budget itself are integral.
-/

open Filter Real

namespace ExplicitRIP.RipSize.Algorithm.Access

def setup (a j : ℕ) : ℕ := 2^(a * batch j^11)

def charge (a j E : ℕ) : ℕ := setup a j * (d E)^a

structure Bounds (a j E M : ℕ) (X Y : ℝ) : Prop where
  degree : (d E : ℝ) ≤ log (M:ℝ)
  length : log (M:ℝ) ≤ 4 * d E
  exponential : (setup a j : ℝ) ≤ X
  total : (charge a j E : ℝ) ≤ Y

variable {a j E M n : ℕ} {c X Y : ℝ}

lemma Bounds.of_le (h : Bounds a j E M X Y) {cost : ℕ} (hc : cost ≤ charge a j E) :
    (cost:ℝ) ≤ Y :=
  (Nat.cast_le.mpr hc).trans h.total

lemma degree_le (h : 2^(2*d E) ≤ M) : (d E : ℝ) ≤ log (M:ℝ) := by
  have hr : (2:ℝ)^(2*d E) ≤ M := by exact_mod_cast h
  have hl := log_le_log (by positivity) hr
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat] at hl
  have hk := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at hk
  have hh : (1:ℝ)/2 ≤ log 2 := by linarith only [hk]
  linarith only [hl,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (d E))]

lemma log_le_degree (hp : 0 < (M:ℝ)) (h : M ≤ 2^(960101*E)) :
    log (M:ℝ) ≤ 4*d E := by
  have hm : (M:ℝ) ≤ (2:ℝ)^(960101*E) := by exact_mod_cast h
  have hl := log_le_log hp hm
  rw [log_pow] at hl
  have ht : log 2 ≤ 1 :=
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  refine hl.trans ((mul_le_of_le_one_right (by positivity) ht).trans ?_)
  exact_mod_cast (show 960101*E ≤ 4*d E by unfold d; omega)

lemma frame_bits (j : ℕ) : batch j ^ 11 = 2^(440*j) := by
  rw [batch,← pow_mul]
  congr 1
  omega

/-- The gap 448j - 440j absorbs every fixed multiplicative constant. -/
theorem setup_power (a : ℕ) (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, ∀ x : ℝ, (2:ℝ)^(minimum j) ≤ x → (setup a j : ℝ) ≤ x^c := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((a:ℝ)/c)
  filter_upwards [eventually_ge_atTop k] with j hj
  intro x hx
  have h₁ : k ≤ 2^(8*j) :=
    hj.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have h₂ : (a:ℝ) ≤ (2:ℝ)^(8*j)*c :=
    (div_le_iff₀ hc).mp (hk.trans (by exact_mod_cast h₁))
  have hm : minimum j = 2^(440*j) * 2^(8*j) := by
    rw [minimum,← pow_add]
    congr 1
    omega
  refine le_trans ?_ (rpow_le_rpow (by positivity) hx hc.le)
  rw [setup,frame_bits,Nat.cast_pow,Nat.cast_ofNat,
    ← rpow_natCast,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [hm]
  push_cast
  calc
    _ ≤ ((2:ℝ)^(8*j)*c)*2^(440*j) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by ring

private lemma absorb_poly (a : ℕ) (hs : Shape j E M n) (hd : (d E:ℝ) ≤ log (M:ℝ)) :
    charge a j E ≤ setup (918*a) j := by
  have he : d E ≤ 2^(448*j+469) := by exact_mod_cast hd.trans hs.log_upper
  have hj : j ≤ batch j ^ 11 := by
    rw [frame_bits]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : 0 < batch j ^ 11 := pow_pos (batch_pos j) _
  have hh : 448*j+469 ≤ 917*(batch j ^ 11) := by omega
  unfold charge setup
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he a)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ a*batch j^11 + 917*batch j^11*a := Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _
    _ = _ := by ring

theorem main_bound (a : ℕ) (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, ∀ E M n : ℕ, Shape j E M n → 2^(2*d E) ≤ M →
      Bounds a j E M ((M:ℝ)^c) ((M:ℝ)^c) := by
  filter_upwards [setup_power a hc,setup_power (918*a) hc] with j h₁ h₂
  intro E M n hs hd
  have hm : (2:ℝ)^(minimum j) ≤ M := by exact_mod_cast hs.lower
  have hl := degree_le hd
  exact ⟨hl,log_le_degree hs.pos hs.sparse,h₁ _ hm,
    (Nat.cast_le.mpr (absorb_poly a hs hl)).trans (h₂ _ hm)⟩

theorem slow_bound (a : ℕ) (hc : 0 < c) :
    ∀ᶠ j : ℕ in atTop, ∀ E M n : ℕ, Slow.Shape j E M n → 2^(2*d E) ≤ M →
      Bounds a j E M (log (M:ℝ)^c) (log (M:ℝ)^(c+a)) := by
  filter_upwards [setup_power a hc] with j hj
  intro E M n hs hd
  have hl := degree_le hd
  have hp : 0 < log (M:ℝ) := lt_of_lt_of_le (by positivity) hs.first_lower
  have h := hj _ hs.first_lower
  refine ⟨hl,log_le_degree hs.pos hs.sparse,h,?_⟩
  rw [charge,Nat.cast_mul,Nat.cast_pow,rpow_add hp,rpow_natCast]
  exact mul_le_mul h (pow_le_pow_left₀ (by positivity) hl _) (by positivity) (by positivity)

end ExplicitRIP.RipSize.Algorithm.Access

#print axioms ExplicitRIP.RipSize.Algorithm.Access.degree_le
#print axioms ExplicitRIP.RipSize.Algorithm.Access.setup_power
#print axioms ExplicitRIP.RipSize.Algorithm.Access.main_bound
#print axioms ExplicitRIP.RipSize.Algorithm.Access.slow_bound
