import SignAlgorithmPass

/-! # Bounding the expected number of individual Gram failures -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

lemma miss_bound {a b : ℝ} {ok : Bool} (h : ok = true ↔ |a| ≤ b) :
    (miss ok : ℝ) ≤ if b ≤ |a| then 1 else 0 := by
  by_cases hp : ok = true
  · rw [miss_zero.mpr hp]
    split <;> norm_num
  · have ht : b ≤ |a| := le_of_not_ge (mt h.mpr hp)
    simp [miss,hp,ht]

variable {N I R : Type} [Fintype N] [Fintype I] [Fintype R]
  [LinearOrder N] [LinearOrder I] [LinearOrder R] [Nonempty N] [Nonempty I] [Nonempty R]

theorem meanGram (hn : 65536 * Fintype.card (I × R) ≤ Fintype.card N) :
    avg (fun x : Seeds N I R ↦ (gramErrors x : ℝ)) < 1/4 := by
  let X := I × R
  let t := gramCut N X
  have ht : 0 ≤ t := by unfold t gramCut; positivity
  have h (z : I × R → ℤ) (hz : z ∈ pairGrid I R) :
      avg (fun x : Seeds N I R ↦ (gramLoss N I R (gramInt x z) : ℝ)) ≤
        2 * exp (-(Fintype.card N : ℝ)*t^2/256) := by
    rw [pairGrid_eq] at hz
    have hp : point z ∈ net (I × R) := mem_image_of_mem _ hz
    refine le_trans (avg_mono fun x : Seeds N I R ↦ miss_bound (gramOK_iff x z)) ?_
    exact gram_tail N _ (net_sq hp) ht (gramCut_le_one hn)
  simp only [gramErrors,Nat.cast_sum]
  rw [avg_sum _ (fun z (x : Seeds N I R) ↦ (gramLoss N I R (gramInt x z) : ℝ))]
  refine lt_of_le_of_lt (sum_le_sum h) ?_
  rw [pairGrid_eq,sum_const,nsmul_eq_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (lattice_card (I × R)) (by positivity)) ?_
  have hn' : 0 < (Fintype.card N : ℝ) := by positivity
  have hm : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α:=X)
  rw [mul_left_comm,← exp_add]
  have he : 65 * (Fintype.card X : ℝ) + -(Fintype.card N : ℝ) * t^2/256 =
      -(191 * Fintype.card X) := by
    rw [show t = gramCut N X from rfl,gramCut,mul_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  rw [he,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith only [hm,add_one_le_exp (191 * (Fintype.card X : ℝ))]

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.miss_bound
#print axioms ExplicitRIP.SignAlgorithm.meanGram
