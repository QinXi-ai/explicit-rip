import SignTestPair

/-! # Direct Laplace bound for a centered square

We keep the deterministic translate as a parameter throughout the induction.
The translate enables a two-point estimate without integration or moment sums.
-/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma shifted_mgf (x : ι → ℝ) {u : ℝ} (hu : |u| ≤ 1/8) (A : Finset ι)
    (hx : ∑ i ∈ A, x i ^ 2 ≤ 1) (a : ℝ) :
    avg (fun σ : ι → Bool ↦
      exp (u * ((a + ∑ i ∈ A, sign (σ i) * x i)^2 - ∑ i ∈ A, x i^2))) ≤
      exp ((u+8*u^2*(∑ i ∈ A, x i^2))*a^2 + 4*u^2*(∑ i ∈ A, x i^2)^2) := by
  induction A using Finset.induction_on generalizing a with
  | empty => simp [avg_const]
  | @insert i A hi ih =>
    rw [sum_insert hi] at hx
    let s := ∑ i ∈ A, x i^2
    have hs : 0 ≤ s := sum_nonneg fun i _ ↦ sq_nonneg (x i)
    have hs' : s ≤ 1 := (le_add_of_nonneg_left (sq_nonneg (x i))).trans hx
    let f (z : ℝ) := exp (u * ((a+z)^2 - (x i^2+s)))
    have hc (b : ℝ) : avg (fun σ : ι → Bool ↦ f (b + ∑ j ∈ A, sign (σ j) * x j)) ≤
        exp (-u*x i^2) * exp ((u+8*u^2*s)*(a+b)^2 + 4*u^2*s^2) := by
      have he (z : ℝ) : f (b + z) =
          exp (-u*x i^2) * exp (u*((a+b+z)^2-s)) := by
        unfold f
        rw [← exp_add]
        congr 1
        ring
      simp_rw [he]
      rw [avg_mul]
      exact mul_le_mul_of_nonneg_left (ih hs' (a+b)) (exp_pos _).le
    rw [sum_insert hi (f := fun j ↦ x j ^ 2)]
    rw [split_score x f hi]
    exact (div_le_div_of_nonneg_right (add_le_add (hc (x i)) (hc (-x i)))
      (by norm_num : (0 : ℝ) ≤ 2)).trans (gram_pair hu hs hs' a (x i))

theorem row_mgf (x : ι → ℝ) (hx : ∑ i, x i^2 ≤ 1) {u : ℝ} (hu : |u| ≤ 1/8) :
    avg (fun σ : ι → Bool ↦ exp (u * ((score x σ)^2 - ∑ i, x i^2))) ≤
      exp (4*u^2) := by
  have h := shifted_mgf x hu univ hx 0
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at h
  refine h.trans (exp_le_exp.mpr ?_)
  have hs : 0 ≤ ∑ i, x i^2 := sum_nonneg fun i _ ↦ sq_nonneg _
  simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hx 2)
    (show 0 ≤ 4*u^2 by positivity)

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.shifted_mgf
#print axioms ExplicitRIP.SignTest.row_mgf
