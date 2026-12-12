import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic cost of a jump in an integer level count -/

open Real

namespace ExplicitRIP.SignTest
noncomputable section

/-- Zero is a separate case since a level may contain only isolated vertices. -/
def layerCost (m : ℕ) : ℝ := if m = 0 then 0 else 1 + log m

private lemma sqrt_increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((√(x+y) - √x) / √y)^2 ≤ log (x+y) - log x := by
  have hp : 0 < x+y := by positivity
  have hxy := sqrt_le_sqrt (le_add_of_nonneg_right hy.le (a := x))
  have hinc : (√(x+y) - √x) * √(x+y) ≤ y := by
    rw [sub_mul, mul_self_sqrt hp.le]
    have h := mul_le_mul_of_nonneg_left hxy (sqrt_nonneg x)
    rw [mul_self_sqrt hx.le] at h
    linarith only [h]
  calc
    _ ≤ y / (x+y) := by
      rw [div_pow, sq_sqrt hy.le, div_le_div_iff₀ hy hp]
      have h := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hxy) (sqrt_nonneg _)) hinc 2
      rw [mul_pow, sq_sqrt hp.le, sq y] at h
      exact h
    _ = 1 - ((x+y)/x)⁻¹ := by rw [inv_div]; field_simp; ring
    _ ≤ _ := by
      rw [← log_div hp.ne' hx.ne']
      exact one_sub_inv_le_log_of_pos (div_pos hp hx)

/-- A whole group of d identical copies can enter the level filtration at
once. Its normalized square-root increment pays exactly one logarithmic jump. -/
theorem layer_increment (m d : ℕ) :
    ∃ z : ℝ, z * √(d:ℝ) = √((m+d:ℕ):ℝ) - √(m:ℝ) ∧
      layerCost m + z^2 ≤ layerCost (m+d) := by
  by_cases hd : d=0
  · exact ⟨0, by simp [hd], by simp [hd]⟩
  have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  by_cases hm : m=0
  · have hl := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast Nat.pos_of_ne_zero hd)
    refine ⟨1, by simp [hm], ?_⟩
    simp [layerCost, hm, hd, hl]
  have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hmd : m+d ≠ 0 := by omega
  refine ⟨(√((m:ℝ)+d) - √(m:ℝ)) / √(d:ℝ), ?_, ?_⟩
  · rw [div_mul_cancel₀ _ (sqrt_pos.2 hd').ne', Nat.cast_add]
  · rw [layerCost, layerCost, ite_eq_right hm, ite_eq_right hmd, Nat.cast_add]
    linarith only [sqrt_increment hm' hd']

/-- A mask on L by L indices has at most L² edges. This also covers the
unweighted count L, so both layer estimates can use the same factor. -/
lemma layerCost_bound {m L : ℕ} {ℓ : ℝ} (hm : m ≤ L^2)
    (hℓ : 1 + log (L:ℝ) ≤ ℓ) : layerCost m ≤ 2*ℓ := by
  by_cases h : m=0
  · have hL : 0 ≤ log (L:ℝ) := by
      by_cases hL : L=0
      · simp [hL]
      exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hL)
    simp only [layerCost, h, ↓reduceIte]
    linarith
  have h' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h
  have ht := log_le_log h' (show (m:ℝ) ≤ (L:ℝ)^2 by exact_mod_cast hm)
  rw [log_pow, Nat.cast_ofNat] at ht
  rw [layerCost, ite_eq_right h]
  linarith

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.layer_increment
