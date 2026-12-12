import SignAlgorithmCross
import SignAlgorithmLinear

/-! # Reindexing all sign completions and masks by independent left blocks -/

open Finset ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {I R N : Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype N]

abbrev Choice (N I R : Type) := Finset I × (N × R → Bool)

def unpack (N I R : Type) [Fintype I] [DecidableEq I] :
    (I → Choice N I R) ≃ (Seeds N I R × Finset (I × I)) where
  toFun w := (fun n p ↦ (w p.1).2 (n,p.2), univ.filter fun p ↦ p.2 ∈ (w p.1).1)
  invFun p i := (neighbors p.2 i, fun a ↦ p.1 a.1 (i,a.2))
  left_inv w := by
    funext i
    apply Prod.ext
    · ext j
      simp [neighbors]
    · rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · ext e
      simp [neighbors]

lemma crossInt_rows (s t : Seeds N I R) (M : Finset (I × I)) (u v : I → R → ℤ) :
    crossInt s t M u v =
      ∑ i, dot (weight t (neighbors M i) (u i) v) (fun a ↦ s a.1 (i,a.2)) := by
  let f (e : I × I) := ∑ n, blockInt s e.1 (u e.1) n * blockInt t e.2 (v e.2) n
  have h : ∑ e ∈ M, f e = ∑ i, ∑ j ∈ neighbors M i, f (i,j) := by
    have he := sum_ite_mem univ M f
    rw [univ_inter,Fintype.sum_prod_type] at he
    simpa only [neighbors,sum_filter] using he.symm
  refine h.trans ?_
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dot,Fintype.sum_prod_type]
  unfold f
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [← mul_sum,blockInt,dot,sum_mul]
  exact sum_congr rfl fun k _ ↦ mul_assoc _ _ _

lemma count_rows (M : Finset (I × I)) : ∑ i, (neighbors M i).card = M.card := by
  exact_mod_cast neighbors_card M

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.crossInt_rows
#print axioms ExplicitRIP.SignAlgorithm.count_rows
