import RipConsequencesPoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The aspect ratio and distortion along either prescribed dimension -/

open Filter Real Topology

namespace ExplicitRIP.RipSize

variable {α : Type*} {l : Filter α} {C : ℝ} {M n : α → ℕ}

theorem rows_of_columns (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, n i ≤ M i ^ 2) :
    Tendsto M l atTop := by
  refine tendsto_atTop.mpr fun k ↦ ?_
  filter_upwards [hn.eventually (eventually_ge_atTop (k^2)),h] with i hi he
  exact le_of_not_gt fun hk ↦ (Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)).not_ge (hi.trans he)

theorem log_rows (hM : Tendsto M l atTop) :
    Tendsto (fun i ↦ log (M i : ℝ)) l atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hM)

theorem distortion_zero (C : ℝ) (hM : Tendsto M l atTop) :
    Tendsto (fun i ↦ distortion C (M i)) l (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/224 by norm_num)).comp (log_rows hM)
  simpa only [distortion,Function.comp_apply,neg_div,mul_zero] using h.const_mul (8*(2*C+1))

theorem compression_diverges (hM : Tendsto M l atTop)
    (h : ∀ᶠ i in l, Result C (M i) (n i)) :
    Tendsto (fun i ↦ (n i : ℝ)/M i) l atTop := by
  have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 1/16 by norm_num)).comp (log_rows hM)
  exact tendsto_atTop_mono' l (h.mono fun _ hi ↦ hi.lower)
    (hr.atTop_div_const (by positivity : (0 : ℝ) < 2^32))

/-- Limits along an arbitrary filter. Either dimension may be prescribed. -/
structure Limits {α : Type*} (l : Filter α) (C : ℝ) (M n : α → ℕ) : Prop where
  rows : Tendsto M l atTop
  columns : Tendsto n l atTop
  expansion : Tendsto (fun i ↦ (n i : ℝ)/M i) l atTop
  ratio : Tendsto (fun i ↦ (M i : ℝ)/n i) l (𝓝 0)
  decay : Tendsto (fun i ↦ distortion C (M i)) l (𝓝 0)
  small : ∀ᶠ i in l, distortion C (M i) ≤ 1/2

theorem limits (hg : Tendsto M l atTop ∨ Tendsto n l atTop)
    (h : ∀ᶠ i in l, Result C (M i) (n i)) : Limits l C M n := by
  have hM := hg.elim id (fun hn ↦ rows_of_columns hn (h.mono fun _ hi ↦ hi.growth))
  have hr := compression_diverges hM h
  have hn : Tendsto n l atTop := by
    refine tendsto_atTop_mono' l ?_ hM
    filter_upwards [h,hr.eventually (eventually_ge_atTop 1)] with i hi he
    have hp : 0 < (M i : ℝ) := by exact_mod_cast hi.positive
    exact Nat.cast_le (α:=ℝ) |>.mp ((one_le_div hp).mp he)
  have hz := distortion_zero C hM
  refine ⟨hM,hn,hr,?_,hz,(hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).mono
    (fun _ hi ↦ hi.le)⟩
  simpa only [Pi.inv_def,inv_div] using hr.inv_tendsto_atTop

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.rows_of_columns
#print axioms ExplicitRIP.RipSize.distortion_zero
#print axioms ExplicitRIP.RipSize.compression_diverges
#print axioms ExplicitRIP.RipSize.limits
