import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # The Frobenius matrices for symmetric interpolation

The columns of the two Moore matrices are dual under the usual dot
product. Thus multiplication by the diagonal of Frobenius conjugates of
θ gives a symmetric matrix after the inverse change of coordinates.
-/

open Module Matrix

namespace ExplicitRIP.TracePencil
noncomputable section

variable {F L : Type} [Field F] [Fintype F] [Field L] [Algebra F L] {m : ℕ}

/-- Embed each basis element into E and put its Frobenius conjugates in
successive rows. This is the matrix R' of the interpolation argument. -/
def moore (E : Type) [Field E] [Algebra L E] (b : Basis (Fin m) F L) :
    Matrix (Fin m) (Fin m) E :=
  Matrix.of fun i j ↦ (algebraMap L E (b j))^(Fintype.card F ^ i.val)

variable [Finite L] {E : Type} [Field E] [Algebra L E]

/-- The row-column product is the relative trace of the corresponding
pair of dual basis elements. -/
theorem dual_left (b : Basis (Fin m) F L) :
    (moore E b.traceDual)ᵀ * moore E b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congrArg (algebraMap L E)
    (FiniteField.algebraMap_trace_eq_sum_pow F L (b.traceDual i * b j))
  rw [b.trace_traceDual_mul, Module.finrank_eq_card_basis b, Fintype.card_fin,
    ← Fintype.card_eq_nat_card, Finset.sum_range] at h
  simp only [map_sum, map_pow, map_mul, mul_pow] at h
  by_cases hij : j = i
  · simpa [moore, hij] using h.symm
  · simpa [moore, hij, Ne.symm hij] using h.symm

theorem dual_right (b : Basis (Fin m) F L) :
    moore E b * (moore E b.traceDual)ᵀ = 1 :=
  mul_eq_one_comm.mp (dual_left b)

theorem moore_isUnit (b : Basis (Fin m) F L) : IsUnit (moore E b) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse (dual_left b))

theorem moore_inv (b : Basis (Fin m) F L) :
    (moore E b)⁻¹ = (moore E b.traceDual)ᵀ :=
  Matrix.inv_eq_left_inv (dual_left b)

/-- The matrix D' is obtained from the dual Moore matrix by row scaling. -/
def scaledDual (b : Basis (Fin m) F L) (θ : E) : Matrix (Fin m) (Fin m) E :=
  diagonal (fun i : Fin m ↦ θ^(Fintype.card F ^ i.val)) * moore E b.traceDual

theorem scaledDual_apply (b : Basis (Fin m) F L) (θ : E) (i j : Fin m) :
    scaledDual b θ i j =
      (θ * algebraMap L E (b.traceDual j))^(Fintype.card F ^ i.val) := by
  rw [scaledDual, diagonal_mul, mul_pow]
  rfl

theorem scaledDual_mul_transpose (b : Basis (Fin m) F L) (θ : E) :
    scaledDual b θ * (moore E b)ᵀ = diagonal (fun i : Fin m ↦ θ^(Fintype.card F ^ i.val)) := by
  have h := congrArg Matrix.transpose (dual_right (E := E) b)
  rw [transpose_mul, transpose_transpose, transpose_one] at h
  rw [scaledDual, Matrix.mul_assoc, h, Matrix.mul_one]

/-- The value at θ of the symmetric matrix pencil. -/
def transfer (b : Basis (Fin m) F L) (θ : E) : Matrix (Fin m) (Fin m) E :=
  (moore E b)⁻¹ * scaledDual b θ

theorem transfer_symm (b : Basis (Fin m) F L) (θ : E) :
    (transfer b θ).IsSymm := by
  rw [transfer, moore_inv, scaledDual, Matrix.IsSymm, transpose_mul,
    transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

theorem moore_transfer (b : Basis (Fin m) F L) (θ : E) :
    moore E b * transfer b θ = scaledDual b θ := by
  rw [transfer, moore_inv, ← Matrix.mul_assoc, dual_right, Matrix.one_mul]

end
end ExplicitRIP.TracePencil
