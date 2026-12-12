import KernelLengths
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The logarithmic exponent of the structural kernel threshold -/

open Filter Real Topology

namespace ExplicitRIP.RipSize.KernelRate

variable {j E c n : ℕ}

lemma Band.bounds (h : Band j E c n) (hj : 0 < j) (hE : minimum j ≤ E) :
    (c:ℝ) ≤ log (n:ℝ) / ((E:ℝ)*log 2) ∧
    log (n:ℝ) / ((E:ℝ)*log 2) ≤ c + (j:ℝ)⁻¹ := by
  have hp : 0 < E := lt_of_lt_of_le (by unfold minimum; positivity) hE
  have hl : (2:ℝ)^(c*E) ≤ n := by exact_mod_cast h.lower
  have hu : (n:ℝ) ≤ (2:ℝ)^(c*E + allowance j) := by exact_mod_cast h.upper
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hlo := log_le_log (by positivity) hl
  have hhi := log_le_log hn hu
  rw [log_pow,Nat.cast_mul] at hlo
  rw [log_pow,Nat.cast_add,Nat.cast_mul] at hhi
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hb : 0 < (E:ℝ)*log 2 := by positivity
  have ht : (allowance j : ℝ) ≤ (j:ℝ)⁻¹ * E := by
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < (j:ℝ)),mul_comm]
    exact_mod_cast (small j).trans hE
  rw [le_div_iff₀ hb,div_le_iff₀ hb]
  refine ⟨by rwa [← mul_assoc],hhi.trans ?_⟩
  rw [← mul_assoc,add_mul (c:ℝ) (j:ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_right (add_le_add_right ht _) h₂.le

variable {α : Type*} {l : Filter α} {J V Z M : α → ℕ}

theorem band_limit (hj : Tendsto J l atTop) (hv : ∀ᶠ i in l, minimum (J i) ≤ V i)
    (h : ∀ᶠ i in l, Band (J i) (V i) c (Z i)) :
    Tendsto (fun i ↦ log (Z i:ℝ) / ((V i:ℝ)*log 2)) l (𝓝 (c:ℝ)) := by
  have ht : Tendsto (fun i ↦ (J i:ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hj)
  have hu : Tendsto (fun i ↦ (c:ℝ)+(J i:ℝ)⁻¹) l (𝓝 (c:ℝ)) := by
    simpa only [add_zero] using ht.const_add (c:ℝ)
  have hs := ((hj.eventually (eventually_ge_atTop 1)).and (hv.and h)).mono
    (fun i hi ↦ hi.2.2.bounds hi.1 hi.2.1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hs.mono fun _ hi ↦ hi.1) (hs.mono fun _ hi ↦ hi.2)

theorem ratio_limit (hj : Tendsto J l atTop) (hv : ∀ᶠ i in l, minimum (J i) ≤ V i)
    (hz : ∀ᶠ i in l, Band (J i) (V i) c (Z i))
    (hm : ∀ᶠ i in l, Band (J i) (V i) 960100 (M i)) :
    Tendsto (fun i ↦ log (Z i:ℝ) / log (M i:ℝ)) l (𝓝 ((c:ℝ)/960100)) := by
  have hd := (band_limit hj hv hz).div (band_limit hj hv hm) (by norm_num)
  rw [show ((960100:ℕ):ℝ) = 960100 by norm_num] at hd
  refine hd.congr' ?_
  filter_upwards [hv] with i hi
  have hp : 0 < V i := lt_of_lt_of_le (by unfold minimum; positivity) hi
  have hl : 0 < log 2 := log_pos (by norm_num)
  exact div_div_div_cancel_right₀ (by positivity : (V i:ℝ)*log 2 ≠ 0) _ _

theorem kernel_limit (hj : Tendsto J l atTop) (hv : ∀ᶠ i in l, minimum (J i) ≤ V i)
    (hm : ∀ᶠ i in l, Band (J i) (V i) 960100 (M i)) :
    Tendsto (fun i ↦ log (kernelK (J i) (V i):ℝ) / log (M i:ℝ)) l (𝓝 (6401/9601)) := by
  have h := ratio_limit (Z:=fun i ↦ kernelK (J i) (V i)) hj hv
    (Eventually.of_forall fun i ↦ kernel _ _) hm
  rw [show ((640100:ℕ):ℝ)/960100 = 6401/9601 by norm_num] at h
  exact h

theorem sparsity_limit (hj : Tendsto J l atTop) (hv : ∀ᶠ i in l, minimum (J i) ≤ V i)
    (hm : ∀ᶠ i in l, Band (J i) (V i) 960100 (M i)) :
    Tendsto (fun i ↦ log (baseK (V i):ℝ) / log (M i:ℝ)) l (𝓝 (640077/960100)) := by
  have hb (i) : Band (J i) (V i) 640077 (baseK (V i)) :=
    ⟨le_rfl,Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)⟩
  have h := ratio_limit (Z:=fun i ↦ baseK (V i)) hj hv (Eventually.of_forall hb) hm
  rw [show ((640077:ℕ):ℝ) = 640077 by norm_num] at h
  exact h

theorem strict_exponents :
    (2/3+1/100000:ℝ) < 640077/960100 ∧
    (640077/960100:ℝ) < 6401/9601 ∧
    (6401/9601:ℝ) = 2/3 + 1/(3*(3*3200+1)) := by norm_num

end ExplicitRIP.RipSize.KernelRate

#print axioms ExplicitRIP.RipSize.KernelRate.kernel_limit
#print axioms ExplicitRIP.RipSize.KernelRate.sparsity_limit
#print axioms ExplicitRIP.RipSize.KernelRate.strict_exponents
