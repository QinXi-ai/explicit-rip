import SignListClass

/-! # Exact energy decomposition into batches and ordered pairs -/

open Finset
open scoped ComplexConjugate

namespace ExplicitRIP.SignList
noncomputable section

variable {K B I Y X L : Type} [Fintype K] [Fintype B] [Fintype I] [Fintype Y]

lemma sum_pair_groups (v : K → Y → ℂ) :
    (↑(∑ y, ‖∑ a, v a y‖^2) : ℂ) =
      ∑ g, ∑ a, ∑ y, conj (v a y) * v g y := by
  rw [sum_norm_complex]
  simp only [map_sum,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

lemma sum_pair_classes [Fintype X] [Fintype L] (v w : X → L → Y → ℂ) :
    (∑ y, conj (∑ s, ∑ τ, v s τ y) * (∑ r, ∑ σ, w r σ y)) =
      ∑ s, ∑ τ, ∑ r, ∑ σ, ∑ y, conj (v s τ y) * w r σ y := by
  simp only [map_sum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

variable [DecidableEq B]

lemma sum_same_batch (e : K ≃ B × I) (v : K → ℂ) (c : B) :
    (∑ a with (e a).1 = c, v a) = ∑ i, v (e.symm (c,i)) := by
  rw [sum_filter, ← e.symm.sum_comp (fun a ↦ if (e a).1 = c then v a else 0),
    Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [sum_eq_single c]
  · simp
  · exact fun b _ h ↦ by simp [h]
  · simp

lemma split_pairs (e : K ≃ B × I) (P : K → K → ℂ) :
    (∑ g, ∑ a, P a g) =
      (∑ c, ∑ j, ∑ i, P (e.symm (c,i)) (e.symm (c,j))) +
        ∑ g, ∑ a with (e a).1 ≠ (e g).1, P a g := by
  have he (g : K) : (∑ a, P a g) =
      (∑ i, P (e.symm ((e g).1,i)) g) + ∑ a with (e a).1 ≠ (e g).1, P a g := by
    rw [← sum_same_batch e (fun a ↦ P a g)]
    exact (sum_filter_add_sum_filter_not univ (fun a ↦ (e a).1 = (e g).1) _).symm
  simp_rw [he]
  rw [sum_add_distrib, ← e.symm.sum_comp
    (fun g ↦ ∑ i, P (e.symm ((e g).1,i)) g), Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]

/-- There is no factor of two. Both orders of every cross-batch pair occur. -/
theorem batch_split (e : K ≃ B × I) (v : K → Y → ℂ) :
    (∑ y, ‖∑ a, v a y‖^2) =
      (∑ c, ∑ y, ‖∑ i, v (e.symm (c,i)) y‖^2) +
        (∑ g, ∑ a with (e a).1 ≠ (e g).1, ∑ y, conj (v a y) * v g y).re := by
  have h : (↑(∑ y, ‖∑ a, v a y‖^2) : ℂ) =
      (↑(∑ c, ∑ y, ‖∑ i, v (e.symm (c,i)) y‖^2) : ℂ) +
        ∑ g, ∑ a with (e a).1 ≠ (e g).1, ∑ y, conj (v a y) * v g y := by
    rw [sum_pair_groups, split_pairs e, Complex.ofReal_sum]
    exact congrArg (· + _) (sum_congr rfl fun c _ ↦
      (sum_pair_groups (fun i ↦ v (e.symm (c,i)))).symm)
  simpa only [Complex.add_re, Complex.ofReal_re] using congrArg Complex.re h

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.sum_pair_classes
#print axioms ExplicitRIP.SignList.batch_split

