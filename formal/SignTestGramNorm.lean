import SignTestGram

/-! # The centered quadratic form and its supremum on the unit ball -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {ι N : Type} [Fintype ι] [Fintype N]

/-- Operator norm at most two, stated with squared norms. -/
def Bounded (Z : N → ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, ∑ n, mv Z x n ^ 2 ≤ 4 * ∑ i, x i ^ 2

def gramValues (Z : N → ι → ℝ) : Set ℝ :=
  {a | ∃ x : ι → ℝ, (∑ i, x i ^ 2 ≤ 1) ∧ a = |gram Z x|}

def gramNorm (Z : N → ι → ℝ) : ℝ := sSup (gramValues Z)

lemma gramValues_nonempty (Z : N → ι → ℝ) : (gramValues Z).Nonempty :=
  ⟨_, (fun _ ↦ 0), by simp, rfl⟩

lemma gramNorm_nonneg (Z : N → ι → ℝ) : 0 ≤ gramNorm Z := by
  refine Real.sSup_nonneg fun a ha ↦ ?_
  obtain ⟨x, _, rfl⟩ := ha
  exact abs_nonneg _

lemma gramValues_bdd (Z : N → ι → ℝ) : BddAbove (gramValues Z) := by
  refine ⟨(∑ n, ∑ i, Z n i ^ 2) + 1, fun a ha ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := ha
  rw [gram]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _),
      abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine add_le_add (sum_le_sum fun n _ ↦ ?_) hx
  exact (sum_mul_sq_le_sq_mul_sq univ (Z n) x).trans
    (mul_le_of_le_one_right (sum_nonneg fun _ _ ↦ sq_nonneg _) hx)

omit [Fintype N] in
lemma mv_linear (Z : N → ι → ℝ) (x y : ι → ℝ) (a b : ℝ) (n : N) :
    mv Z (fun i ↦ a*x i + b*y i) n = a*mv Z x n + b*mv Z y n := by
  simp only [mv, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)

lemma gram_mul (Z : N → ι → ℝ) (x : ι → ℝ) (a : ℝ) :
    gram Z (fun i ↦ a*x i) = a^2 * gram Z x := by
  have he (n : N) : mv Z (fun i ↦ a*x i) n = a*mv Z x n := by
    simpa using mv_linear Z x x a 0 n
  simp only [gram, he, mul_pow, mul_sub, mul_sum]

/-- Homogeneous extension from the closed ball. -/
lemma gram_le_norm (Z : N → ι → ℝ) (x : ι → ℝ) :
    |gram Z x| ≤ gramNorm Z * ∑ i, x i ^ 2 := by
  have hs : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hs.eq_or_lt with h | h
  · have he : x = fun _ ↦ 0 := by
      funext i
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        h.symm i (mem_univ i))
    simp [he, gram, mv]
  · let c := (√(∑ i, x i ^ 2))⁻¹
    have hc : c^2 = (∑ i, x i ^ 2)⁻¹ := by
      unfold c
      rw [inv_pow, sq_sqrt hs]
    have hx : ∑ i, (c*x i)^2 ≤ 1 := by
      simp only [mul_pow, ← mul_sum, hc, inv_mul_cancel₀ h.ne', le_refl]
    have hu : |gram Z (fun i ↦ c*x i)| ≤ gramNorm Z :=
      le_csSup (gramValues_bdd Z) ⟨_, hx, rfl⟩
    rwa [gram_mul, abs_mul, abs_of_nonneg (sq_nonneg _), hc, inv_mul_eq_div,
      div_le_iff₀ h] at hu

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.gram_le_norm
