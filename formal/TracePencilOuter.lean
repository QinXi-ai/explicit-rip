import TracePencilBaseChange
import TracePencilHit

/-! # The original list projection over a smaller ground field -/

open Finset Module Polynomial
open scoped Matrix

namespace ExplicitRIP.TracePencil
noncomputable section

variable {K F E : Type} [Field K] [Field F] [Fintype F] [Algebra K F]
  {d m j r : ℕ}

/-- Coordinates of the original input under the fixed shift and scaling. -/
def changeInput (P : (Fin d → K) ≃ₗ[K] (Fin m → F))
    (f : (Fin d → K) → (Fin d → K)) (t : K) (x : Point K d) : Point F m :=
  (t⁻¹ • dualCoordinates P x.1, P (x.2 + f x.1))

theorem changeInput_injective (P : (Fin d → K) ≃ₗ[K] (Fin m → F))
    (f : (Fin d → K) → (Fin d → K)) (t : K) (ht : t ≠ 0) :
    Function.Injective (changeInput P f t) := by
  intro x y h
  obtain ⟨hy, hp⟩ := Prod.mk.inj h
  have he : x.1 = y.1 :=
    (dualCoordinates P).injective (smul_right_injective _ (inv_ne_zero ht) hy)
  rw [he] at hp
  exact Prod.ext he (add_right_cancel (P.injective hp))

namespace Realization

variable [Field E] [Algebra F E] (A : Realization F E m)

/-- The same coordinate equivalence P is used for every node z. -/
def matrixOver (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (z : F) :
    Matrix (Fin d) (Fin d) K := descend P (A.B.map (eval z))

theorem matrixOver_symm (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (z : F) :
    (A.matrixOver P z).IsSymm := descend_symm P _ (A.base_symm z)

theorem project_changeInput (P : (Fin d → K) ≃ₗ[K] (Fin m → F))
    (f : (Fin d → K) → (Fin d → K)) (t : K) (x : Point K d) (z : F) :
    P (x.2 + f x.1 + t⁻¹ • (A.matrixOver P z *ᵥ x.1)) = project A.B z (changeInput P f t x) := by
  rw [map_add, map_smul, matrixOver, descend_apply]
  simp only [project, changeInput, Matrix.mulVec_smul]

/-- The unnormalized projection estimate in the original coordinates.
Neither the coordinate map nor its trace dual depends on f, t or the lists. -/
theorem matrixOver_bound [DecidableEq K] (P : (Fin d → K) ≃ₗ[K] (Fin m → F))
    (f : (Fin d → K) → (Fin d → K)) (t : K) (ht : t ≠ 0)
    (S : Finset (Point K d)) (D : F → Finset (Fin d → K))
    (hj : j ≤ m) (hr : 0 < r) (hrH : r ≤ Fintype.card F)
    (hA : (∑ z, (D z).card) < r^(j+1)) :
    ∑ z, (S.filter fun x ↦ x.2 + f x.1 + t⁻¹ • (A.matrixOver P z *ᵥ x.1) ∈ D z).card ≤
      Fintype.card F ^ j * Fintype.card F + S.card * ((1+2*m*j)*(r-1)) :=
  A.projection_bound (changeInput P f t) (changeInput_injective P f t ht)
    (fun x z ↦ x.2 + f x.1 + t⁻¹ • (A.matrixOver P z *ᵥ x.1)) P
    (A.project_changeInput P f t) S D hj hr hrH hA

end Realization
end
end ExplicitRIP.TracePencil

#print axioms ExplicitRIP.TracePencil.Realization.matrixOver_symm
#print axioms ExplicitRIP.TracePencil.Realization.matrixOver_bound
