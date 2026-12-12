import SignTestGramNorm

/-! # Regrouping a mask and estimating the squared norm of its coefficients -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I R N : Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype N]

def neighbors (M : Finset (I × I)) (i : I) := univ.filter fun j ↦ (i,j) ∈ M

lemma sum_mask (M : Finset (I × I)) (f : I × I → ℝ) :
    ∑ e ∈ M, f e = ∑ i, ∑ j ∈ neighbors M i, f (i,j) := by
  have h := sum_ite_mem univ M f
  rw [univ_inter, Fintype.sum_prod_type] at h
  simpa only [neighbors, sum_filter] using h.symm

lemma neighbors_card (M : Finset (I × I)) :
    ∑ i, ((neighbors M i).card : ℝ) = M.card := by
  simpa using (sum_mask M (fun _ ↦ 1)).symm

/-- A selection of blocks as a vector in the domain of the earlier matrix. -/
def selectVec (S : Finset I) (v : I → R → ℝ) (a : I × R) : ℝ :=
  if a.1 ∈ S then v a.1 a.2 else 0

omit [Fintype N] in
lemma mv_select (Y : N → I × R → ℝ) (S : Finset I) (v : I → R → ℝ) (n : N) :
    mv Y (selectVec S v) n = ∑ j ∈ S, block Y j (v j) n := by
  rw [mv, Fintype.sum_prod_type]
  simp only [selectVec, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_mem,
    univ_inter, block]

lemma selectVec_sq (S : Finset I) (v : I → R → ℝ) (hv : ∀ j, ∑ k, v j k ^ 2 ≤ 1) :
    ∑ a, selectVec S v a ^ 2 ≤ S.card := by
  have he : ∑ a, selectVec S v a ^ 2 = ∑ j ∈ S, ∑ k, v j k ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [selectVec, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  rw [he]
  simpa using sum_le_sum (s := S) (fun j _ ↦ hv j)

lemma cross_regroup (Z Y : N → I × R → ℝ) (M : Finset (I × I)) (u v : I → R → ℝ) :
    cross Z Y M u v =
    ∑ i, ∑ n, block Z i (u i) n * mv Y (selectVec (neighbors M i) v) n := by
  rw [cross, sum_mask]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp only [mv_select, mul_sum]

/-- Coefficient of the unnormalized entry sign indexed by (n,i,k). -/
def coef (Y : N → I × R → ℝ) (M : Finset (I × I)) (u v : I → R → ℝ)
    (a : N × I × R) : ℝ :=
  u a.2.1 a.2.2 * mv Y (selectVec (neighbors M a.2.1) v) a.1 / √(Fintype.card N : ℝ)

lemma cross_score (σ : N → I × R → Bool) (Y : N → I × R → ℝ)
    (M : Finset (I × I)) (u v : I → R → ℝ) :
    cross (seed σ) Y M u v = score (coef Y M u v) ((Equiv.curry N (I × R) Bool).symm σ) := by
  rw [cross_regroup, sum_comm, score, Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [block, sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [seed, coef, Equiv.curry_symm_apply, Function.uncurry]
  ring

theorem coef_sq {Y : N → I × R → ℝ} (hY : Bounded Y)
    (M : Finset (I × I)) (u v : I → R → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1) (hv : ∀ i, ∑ k, v i k ^ 2 ≤ 1) :
    ∑ a, coef Y M u v a ^ 2 ≤ 4 * M.card / (Fintype.card N : ℝ) := by
  have h (i : I) : (∑ n, ∑ k, (u i k * mv Y (selectVec (neighbors M i) v) n)^2) ≤
      4 * (neighbors M i).card := by
    simp only [mul_pow, ← sum_mul, ← mul_sum]
    refine (mul_le_of_le_one_left (sum_nonneg fun n _ ↦ sq_nonneg _) (hu i)).trans ?_
    exact (hY _).trans (mul_le_mul_of_nonneg_left (selectVec_sq _ v hv) (by norm_num))
  simp only [coef, div_pow, sq_sqrt (Nat.cast_nonneg _)]
  simp only [div_eq_mul_inv, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := I)]
  rw [sum_comm, ← neighbors_card, mul_sum]
  exact sum_le_sum (fun i _ ↦ h i)

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.cross_score
#print axioms ExplicitRIP.SignTest.coef_sq
