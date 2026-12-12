import SignTestBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Two-sided Chernoff and the linear sign test -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- Two-sided Chernoff with a common log-MGF upper bound at both arguments. -/
theorem chernoff (f : α → ℝ) {u t b : ℝ} (hu : 0 ≤ u)
    (hp : avg (fun a ↦ exp (u * f a)) ≤ exp b)
    (hm : avg (fun a ↦ exp (-u * f a)) ≤ exp b) :
    avg (fun a ↦ if t ≤ |f a| then (1 : ℝ) else 0) ≤ 2 * exp (b - u*t) := by
  have hh : avg (fun a ↦ exp (u*t) * (if t ≤ |f a| then (1 : ℝ) else 0)) ≤
      avg (fun a ↦ exp (u * f a) + exp (-u * f a)) := by
    refine avg_mono fun a ↦ ?_
    split
    next h =>
      rw [mul_one]
      rcases le_abs.mp h with h | h
      · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu))
          (exp_pos _).le
      · rw [neg_mul, ← mul_neg]
        exact le_add_of_nonneg_of_le (exp_pos _).le
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu))
    next => rw [mul_zero]; positivity
  rw [avg_mul, avg_add] at hh
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _), mul_comm]
  exact hh.trans ((add_le_add hp hm).trans_eq (two_mul _).symm)

lemma sign_mgf (y : ℝ) : avg (fun b ↦ exp (sign b * y)) ≤ exp (y^2/2) := by
  have h := cosh_le_exp_half_sq y
  rw [cosh_eq] at h
  simpa [avg, Fintype.sum_bool, sign] using h

theorem linear_mgf (x : ι → ℝ) (u : ℝ) :
    avg (fun σ : ι → Bool ↦ exp (u * score x σ)) ≤ exp (u^2 * (∑ i, x i^2) / 2) := by
  have he (σ : ι → Bool) :
      exp (u * score x σ) = ∏ i, exp (sign (σ i) * (u * x i)) := by
    rw [score, mul_sum, ← exp_sum]
    congr 1
    exact sum_congr rfl (fun i _ ↦ mul_left_comm _ _ _)
  have he' : u^2 * (∑ i, x i^2) / 2 = ∑ i, (u*x i)^2 / 2 := by
    simp only [mul_sum, div_eq_mul_inv, sum_mul, mul_pow]
  simp_rw [he]
  rw [avg_prod (fun i b ↦ exp (sign b * (u * x i))), he', exp_sum]
  apply prod_le_prod₀
  · intro i _
    unfold avg
    exact div_nonneg (sum_nonneg (fun _ _ ↦ (exp_pos _).le)) (Nat.cast_nonneg _)
  · exact fun i _ ↦ sign_mgf _

/-- A non-strict tail for every coefficient vector of squared norm at most v. -/
theorem linear_tail (x : ι → ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hx : ∑ i, x i ^ 2 ≤ v) :
    avg (fun σ : ι → Bool ↦ if t ≤ |score x σ| then (1 : ℝ) else 0) ≤
      2 * exp (-(t^2)/(2*v)) := by
  have h (u : ℝ) : avg (fun σ ↦ exp (u * score x σ)) ≤ exp (u^2 * v / 2) :=
    (linear_mgf x u).trans (exp_le_exp.mpr (by gcongr))
  have hm := h (-(t/v))
  rw [neg_sq] at hm
  have h' := chernoff (score x) (t := t) (div_nonneg ht hv.le) (h (t/v)) hm
  rw [show (t/v)^2 * v / 2 - t/v*t = -(t^2)/(2*v) by field_simp; ring] at h'
  exact h'

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.chernoff
#print axioms ExplicitRIP.SignTest.linear_mgf
#print axioms ExplicitRIP.SignTest.linear_tail
