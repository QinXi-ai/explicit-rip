import TracePencilMatrix
import Mathlib.FieldTheory.PrimitiveElement

/-! # Lifting a symmetric matrix through a power basis

The same polynomial representative is used at every entry, so symmetry
holds over F[X] and is preserved by specialization to every element of F.
-/

open Module Polynomial

namespace ExplicitRIP.TracePencil
noncomputable section

variable {F E : Type} [Field F] [Field E] [Algebra F E] {m : ℕ}

lemma sum_degree_lt {ι : Type} [Fintype ι] {R : Type} [Field R] {d : ℕ}
    (hd : 0 < d) (f : ι → R[X]) (hf : ∀ i, (f i).natDegree < d) :
    (∑ i, f i).natDegree < d := by
  have h : (∑ i, f i).natDegree ≤ d-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact Nat.le_sub_one_of_lt (hf i)
  omega

/-- Write a field element in the polynomial coordinates of a power basis. -/
def representative (pb : PowerBasis F E) (x : E) : F[X] :=
  ∑ i : Fin pb.dim, C (pb.basis.repr x i) * X^i.val

theorem representative_degree (pb : PowerBasis F E) (x : E) :
    (representative pb x).natDegree < pb.dim := by
  unfold representative
  apply sum_degree_lt pb.dim_pos
  intro i
  exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_X_pow _).trans_lt i.isLt)

theorem representative_eval (pb : PowerBasis F E) (x : E) :
    aeval pb.gen (representative pb x) = x := by
  simp only [representative, map_sum, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def]
  simpa only [PowerBasis.coe_basis] using pb.basis.sum_repr x

theorem representative_unique (pb : PowerBasis F E) (x : E) (f : F[X])
    (hd : f.natDegree < pb.dim) (he : aeval pb.gen f = x) : f = representative pb x := by
  apply sub_eq_zero.mp
  by_contra h
  have hroot : aeval pb.gen (f - representative pb x) = 0 := by
    rw [map_sub, he, representative_eval, sub_self]
  exact (not_le.mpr ((natDegree_sub_le _ _).trans_lt
    (max_lt hd (representative_degree pb x)))) (pb.dim_le_natDegree_of_root h hroot)

variable {L : Type} [Field L] [Algebra F L] [Algebra L E] [Finite L]

/-- A power basis generator cannot come from an intermediate field of
strictly smaller degree. -/
theorem gen_avoids [IsScalarTower F L E] (pb : PowerBasis F E)
    (h : finrank F L < finrank F E) : pb.gen ∉ Set.range (algebraMap L E) := by
  rintro ⟨x, hx⟩
  have he := minpoly.algebraMap_eq (A := F) (algebraMap L E).injective x
  have hle := minpoly.natDegree_le (A := F) x
  rw [hx] at he
  rw [← he, pb.natDegree_minpoly, ← pb.finrank] at hle
  exact h.not_ge hle

variable [Fintype F]

/-- The symmetric matrix of polynomial entries over F. -/
def pencil (b : Basis (Fin m) F L) (pb : PowerBasis F E) :
    Matrix (Fin m) (Fin m) F[X] :=
  (transfer b pb.gen).map (representative pb)

theorem pencil_degree (b : Basis (Fin m) F L) (pb : PowerBasis F E)
    (hE : finrank F E = 2*m) (i j : Fin m) : (pencil b pb i j).natDegree < 2*m := by
  rw [← hE, pb.finrank]
  exact representative_degree pb _

theorem pencil_symm (b : Basis (Fin m) F L) (pb : PowerBasis F E) :
    (pencil b pb).IsSymm :=
  (transfer_symm b pb.gen).map _

theorem pencil_eval (b : Basis (Fin m) F L) (pb : PowerBasis F E) :
    (pencil b pb).map (aeval pb.gen) = transfer b pb.gen := by
  ext i j
  exact representative_eval pb _

theorem pencil_eval_symm (b : Basis (Fin m) F L) (pb : PowerBasis F E) (z : F) :
    ((pencil b pb).map (eval z)).IsSymm :=
  (pencil_symm b pb).map _

end
end ExplicitRIP.TracePencil
