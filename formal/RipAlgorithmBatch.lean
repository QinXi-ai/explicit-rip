import RipAlgorithmField
import RipBudgetsData

/-! # An explicit scalar field and the batch order used by the frame -/

namespace ExplicitRIP.RipSize.Algorithm

abbrev Scalar (j : ℕ) := Binary.Scalar (80*j)

theorem scalar_card (j : ℕ) : Fintype.card (Scalar j) = Q j := by
  rw [Binary.card, Q_bits]

/-- High 40j bits give the batch and low 40j bits give the position. -/
def batches (j : ℕ) : Scalar j ≃ BatchIndex j × BatchIndex j :=
  ((Binary.code (80*j)).trans
    (finCongr (show 2^(80*j) = batch j * batch j by rw [← Q_bits, Q, sq]))).trans
      finProdFinEquiv.symm

theorem batches_code (j : ℕ) (a : Scalar j) :
    (batches j a).1.val = (Binary.code (80*j) a).val / batch j ∧
    (batches j a).2.val = (Binary.code (80*j) a).val % batch j := ⟨rfl,rfl⟩

/-- Every batch has the prescribed size. -/
theorem batch_size (j : ℕ) (i : BatchIndex j) :
    Fintype.card {a : Scalar j // (batches j a).1 = i} = batch j := by
  let e : {a : Scalar j // (batches j a).1 = i} ≃ BatchIndex j :=
    { toFun := fun a ↦ (batches j a.val).2
      invFun := fun x ↦ ⟨(batches j).symm (i,x), by rw [Equiv.apply_symm_apply]⟩
      left_inv := fun a ↦ by
        apply Subtype.ext
        change (batches j).symm (i, (batches j a.val).2) = a.val
        apply (batches j).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext a.property.symm rfl
      right_inv := fun x ↦ by
        change (batches j ((batches j).symm (i,x))).2 = x
        rw [Equiv.apply_symm_apply] }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem data {j E : ℕ} [NeZero j] {c : ℝ} (s : Sources c j E) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (d : Data (Scalar j) ι c j E),
      d.frame.e = batches j ∧ ∀ a, (d.frame.batch a).val = (Binary.code (80*j) a).val / batch j := by
  obtain ⟨ι,_,_,d,he⟩ := s.data_for (scalar_card j) (batches j)
  refine ⟨ι,inferInstance,inferInstance,d,he,fun a ↦ ?_⟩
  rw [SignList.FrameData.batch,he]
  exact (batches_code j a).1

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.scalar_card
#print axioms ExplicitRIP.RipSize.Algorithm.batches_code
#print axioms ExplicitRIP.RipSize.Algorithm.batch_size
#print axioms ExplicitRIP.RipSize.Algorithm.data
