import RipScale
import Mathlib.Data.Nat.Log

/-! # Fitting a base instance to the prescribed dimension

The free exponent E runs through multiples of the sampling increment.
At level j the entire overhead, including one such increment in the row
exponent, costs at most 2^(448j). Rounding down to an admissible E
therefore loses at most one part in 960101 in the final row exponent.
-/

open Filter

namespace ExplicitRIP.RipSize

private lemma overhead {D j : ℕ} (hd : D ≤ j) (hj : 0 < j) :
    80*j*batch j + 520*j + 960100*increment D j ≤ minimum j := by
  have hu : j ≤ 2^j := Nat.lt_two_pow_self.le
  have hd' := hd.trans hu
  have hp : 1 ≤ (2 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hb : 1 ≤ batch j := Nat.one_le_pow _ _ (by decide)
  have he : 2^j * 2^j * batch j = 2^(42*j) := by
    rw [batch, ← pow_add, ← pow_add]
    congr 1
    omega
  have h₁ : D*j*batch j ≤ 2^(42*j) := by rw [← he]; gcongr
  have h₂ : j*batch j ≤ 2^(42*j) := by
    rw [← he]
    exact Nat.mul_le_mul_right _ (hu.trans (Nat.le_mul_of_pos_left _ hp))
  have h₃ : j ≤ 2^(42*j) := (Nat.le_mul_of_pos_right _ hb).trans h₂
  calc
    _ ≤ 2^30 * 2^(42*j) := by unfold increment; linarith only [h₁,h₂,h₃]
    _ ≤ _ := by rw [← pow_add, minimum]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The lower bound on t leaves room for a complete base instance. -/
theorem choose_exponent {D j t : ℕ} (hD : 0 < D) (hd : D ≤ j) (ht : 2^(448*j+21) ≤ t) :
    ∃ E : ℕ, minimum j ≤ E ∧ increment D j ∣ E ∧
      colBits j E ≤ t ∧ t+1 ≤ 960101*E := by
  have hj := hD.trans_le hd
  let s := increment D j
  let z := 80*j*batch j + 520*j
  have hs : 0 < 960100*s := by unfold s increment batch; positivity
  have hz : z + 960100*s ≤ minimum j := overhead hd hj
  have ht' : minimum j * 2097152 ≤ t := by rw [pow_add] at ht; exact ht
  let q := (t-z)/(960100*s)
  let E := q*s
  have he : 960100*E + (t-z) % (960100*s) = t-z := by
    rw [show 960100*E = q*(960100*s) by unfold E; ring]
    exact Nat.div_add_mod' _ _
  have hr := Nat.mod_lt (t-z) hs
  have hlo : minimum j ≤ E := by omega
  refine ⟨E, hlo, ⟨q, Nat.mul_comm q s⟩, ?_, by omega⟩
  rw [colBits, rowBits]
  unfold z at *
  omega

/-- The conditions retained after choosing a base. -/
structure Fit (m j E : ℕ) : Prop where
  pos : 0 < m
  level : 0 < j
  large : 2^(448*j+21) ≤ Nat.log 2 m
  small : Nat.log 2 m < 2^(448*j+469)
  fits : colBits j E ≤ Nat.log 2 m
  tight : Nat.log 2 m + 1 ≤ 960101*E

/-- A single choice rule works for either prescribed side of a matrix. -/
theorem BaseFamily.fit {D : ℕ} {C : ℝ} (h : BaseFamily D C) (hD : 0 < D) :
    ∀ᶠ m : ℕ in atTop, ∃ j E : ℕ, Fit m j E ∧ BaseAt C j E := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  let j₀ := max a D
  filter_upwards [eventually_ge_atTop (2^(2^(448*j₀+21)) : ℕ)] with m hm
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hm
  have ht' : 0 < Nat.log 2 m := lt_of_lt_of_le (by positivity) ht
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) ht
  let j := (Nat.log 2 (Nat.log 2 m) - 21) / 448
  have hj : j₀ ≤ j := by unfold j; omega
  have hd : D ≤ j := (le_max_right a D).trans hj
  have ha' : a ≤ j := (le_max_left a D).trans hj
  have hlow : 2^(448*j+21) ≤ Nat.log 2 m :=
    Nat.pow_le_of_le_log ht'.ne' (by unfold j; omega)
  have hupp : Nat.log 2 m < 2^(448*j+469) :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) ht'.ne').mp (by unfold j; omega)
  obtain ⟨E,hE,hs,hf,hg⟩ := choose_exponent hD hd hlow
  exact ⟨j,E,⟨hm',hD.trans_le hd,hlow,hupp,hf,hg⟩,ha j ha' E hE hs⟩

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.choose_exponent
#print axioms ExplicitRIP.RipSize.BaseFamily.fit
