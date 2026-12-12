import SignTestLinear

/-! # Splitting off one independent sign and bounding the resulting pair -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def flipAt (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun σ j := if j = i then !(σ j) else σ j
  invFun σ j := if j = i then !(σ j) else σ j
  left_inv σ := by funext j; by_cases h : j = i <;> simp [h]
  right_inv σ := by funext j; by_cases h : j = i <;> simp [h]

/-- Deleting a coordinate in the score leaves two translates of the same average.
The ambient probability space is unchanged, including all unused coordinates. -/
lemma split_score (x : ι → ℝ) (f : ℝ → ℝ) {i : ι} {A : Finset ι} (hi : i ∉ A) :
    avg (fun σ : ι → Bool ↦ f (∑ j ∈ insert i A, sign (σ j) * x j)) =
    (avg (fun σ : ι → Bool ↦ f (x i + ∑ j ∈ A, sign (σ j) * x j)) +
      avg (fun σ : ι → Bool ↦ f (-x i + ∑ j ∈ A, sign (σ j) * x j))) / 2 := by
  let g (σ : ι → Bool) := f (∑ j ∈ insert i A, sign (σ j) * x j)
  have hp (σ : ι → Bool) : g σ + g (flipAt i σ) =
      f (x i + ∑ j ∈ A, sign (σ j) * x j) +
      f (-x i + ∑ j ∈ A, sign (σ j) * x j) := by
    have he : (∑ j ∈ A, sign (flipAt i σ j) * x j) = ∑ j ∈ A, sign (σ j) * x j := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [flipAt, hji]
    unfold g
    rw [sum_insert hi, sum_insert hi, he]
    cases hσ : σ i <;> simp [sign, hσ, flipAt, add_comm]
  have h := congrArg (avg (α := ι → Bool)) (funext hp)
  rw [avg_add, avg_equiv (flipAt i) g, avg_add] at h
  change avg g = _
  linarith only [h]

private lemma coeff_sq {u s : ℝ} (hu : |u| ≤ 1/8) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    2 * (u + 8*u^2*s)^2 ≤ 8*u^2 := by
  have h₁ : |8*u*s| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), abs_of_nonneg hs]
    calc
      _ ≤ 8 * (1/8 : ℝ) * 1 := by gcongr
      _ = 1 := by norm_num
  have h₂ := abs_le.mp h₁
  have h₃ : (1 + 8*u*s)^2 ≤ 4 := by
    nlinarith only [h₂.1, h₂.2]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg u)
  linarith only [h₄]

/-- A quadratic upper bound is stable under averaging two translates.
It applies to both signs of the Laplace parameter. -/
lemma gram_pair {u s : ℝ} (hu : |u| ≤ 1/8) (hs : 0 ≤ s) (hs' : s ≤ 1) (a b : ℝ) :
    (exp (-u*b^2) * exp ((u+8*u^2*s)*(a+b)^2 + 4*u^2*s^2) +
     exp (-u*b^2) * exp ((u+8*u^2*s)*(a + -b)^2 + 4*u^2*s^2)) / 2 ≤
      exp ((u+8*u^2*(b^2+s))*a^2 + 4*u^2*(b^2+s)^2) := by
  let d := (u+8*u^2*s)*a^2 + 4*u^2*s^2 + 8*u^2*s*b^2
  let z := 2*(u+8*u^2*s)*a*b
  have he : (exp (-u*b^2) * exp ((u+8*u^2*s)*(a+b)^2 + 4*u^2*s^2) +
      exp (-u*b^2) * exp ((u+8*u^2*s)*(a + -b)^2 + 4*u^2*s^2)) / 2 =
      exp d * cosh z := by
    rw [cosh_eq, ← mul_div_assoc, mul_add]
    simp only [← exp_add]
    unfold d z
    ring_nf
  rw [he]
  refine (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq z) (exp_pos d).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have h := mul_le_mul_of_nonneg_right (coeff_sq hu hs hs') (sq_nonneg (a*b))
  unfold d z
  linarith only [h, sq_nonneg (u*b^2)]

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.split_score
#print axioms ExplicitRIP.SignTest.gram_pair
