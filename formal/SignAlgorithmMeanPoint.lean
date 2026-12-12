import SignAlgorithmMeanGram
import SignAlgorithmWeights

/-! # A single masked test and the sum over its two lattice assignments -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {N I R : Type} [Fintype N] [Fintype I] [Fintype R]
  [LinearOrder N] [LinearOrder I] [LinearOrder R] [Nonempty N] [Nonempty R]
  {y : Seeds N I R} (l : ℕ) {P S : Finset I}

omit [Fintype I] [Nonempty R] in
lemma extend_sq (u : Assignment R P) (i : I) :
    ∑ k, (point ∘ extend u) i k ^ 2 ≤ 1 := by
  by_cases hi : i ∈ P
  · simp only [Function.comp_apply,extend,dite_eq_left hi]
    apply net_sq
    have hz := (u ⟨i,hi⟩).property
    exact mem_image_of_mem _ ((grid_eq R).subset hz)
  · simp [extend,hi,point]

lemma point_failure (hy : Bounded (seed y)) (u : Assignment R P) (v : Assignment R S)
    (M : Finset (I × I)) :
    avg (fun x : Seeds N I R ↦ (failuresAt l y x P S u v M : ℝ)) ≤
      2 * exp (-8192 * cost R P.card S.card M.card l) := by
  rcases M.eq_empty_or_nonempty with rfl|hm
  · have he (x : Seeds N I R) : failuresAt l y x P S u v ∅ = 0 := by
      simp [failuresAt,edgeLoss,crossInt,crossOK,miss]
    simp only [he,Nat.cast_zero,avg_const]
    positivity
  refine le_trans (avg_mono fun x : Seeds N I R ↦ miss_bound
    (crossOK_iff x y M (extend u) (extend v) P.card S.card l)) ?_
  exact cross_tail hy hm _ _ (extend_sq u) (extend_sq v) _ _ (Nat.cast_nonneg _)

lemma meanPoint (hy : Bounded (seed y)) (P S : Finset I) (M : Finset (I × I)) :
    (∑ u : Assignment R P, ∑ v : Assignment R S,
      avg (fun x : Seeds N I R ↦ (failuresAt l y x P S u v M : ℝ))) ≤
        2 * exp (-8100 * Fintype.card R) * price R P * price R S * maskWeight l M := by
  rcases P.eq_empty_or_nonempty with rfl|hp
  · have he (u : Assignment R (∅ : Finset I)) (v : Assignment R S) (x : Seeds N I R) :
        failuresAt l y x ∅ S u v M = 0 := by
      rw [failuresAt,edgeLoss,miss_zero,crossOK,decide_eq_true_eq]
      simp only [crossInt,blockInt,dot,extend,notMem_empty,dite_eq_right,
        mul_zero,sum_const_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      positivity
    simp only [he,Nat.cast_zero,avg_const,sum_const_zero]
    unfold price maskWeight
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ (exp_pos _).le)
  refine le_trans (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ point_failure l hy u v M) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul]
  exact assignments_price hp S M l

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.point_failure
#print axioms ExplicitRIP.SignAlgorithm.meanPoint
