import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar inequalities for entropy on the sign cube

The supporting affine inequality proves joint midpoint convexity of
x log(x/y). The exponential tangent inequality also gives the exact
one-sided two-point constant needed for concentration.
-/

open Real

namespace ExplicitRIP.SignList
noncomputable section

def relative (x y : ℝ) := x * log x - x * log y

lemma exp_tangent (x : ℝ) {a : ℝ} (ha : 0 < a) :
    a * (x - log a + 1) ≤ exp x := by
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) ha.le).trans_eq ?_
  rw [exp_sub, exp_log ha, mul_div_cancel₀ _ ha.ne']

private lemma relative_affine {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℝ) :
    x * (1+s) - y * exp s ≤ relative x y := by
  have h := exp_tangent (s + log y) hx
  rw [exp_add, exp_log hy] at h
  unfold relative
  linarith only [h]

theorem relative_midpoint {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) :
    relative ((x+z)/2) ((y+w)/2) ≤ (relative x y + relative z w)/2 := by
  let a := (x+z)/2
  let b := (y+w)/2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  let s := log a - log b
  have he : relative a b = a*(1+s) - b*exp s := by
    unfold s relative
    rw [exp_sub, exp_log ha, exp_log hb, mul_div_cancel₀ _ hb.ne']
    ring
  change relative a b ≤ _
  rw [he]
  unfold a b
  linarith only [relative_affine hx hy s, relative_affine hz hw s]

private lemma exp_gap {x y : ℝ} (h : y ≤ x) :
    (exp x - exp y) * (x-y) ≤ exp x * (x-y)^2 := by
  have ht := exp_tangent y (exp_pos x)
  rw [log_exp] at ht
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (sub_nonneg.mpr h)

/-- Sum of the two local entropy contributions. Only the positive
part of the increment from each endpoint enters the right side. -/
theorem relative_pair (x y : ℝ) :
    relative (exp x) ((exp x + exp y)/2) + relative (exp y) ((exp x + exp y)/2) ≤
      (exp x * (max (x-y) 0)^2 + exp y * (max (y-x) 0)^2)/2 := by
  have hm : 0 < (exp x + exp y)/2 := by positivity
  refine le_trans (b := (exp x - exp y) * (x-y)/2) ?_ ?_
  · unfold relative
    rw [log_exp, log_exp]
    linarith only [exp_tangent x hm, exp_tangent y hm]
  · rcases le_total y x with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      linarith only [exp_gap h]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      linarith only [exp_gap h]

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.relative_midpoint
#print axioms ExplicitRIP.SignList.relative_pair

