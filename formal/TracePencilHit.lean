import TracePencil
import Interpolation

/-! # List hits of projections from a symmetric polynomial pencil -/

open Finset Polynomial
open scoped Matrix

namespace ExplicitRIP.TracePencil.Realization
noncomputable section

variable {F E : Type} [Field F] [Fintype F] [Field E] [Algebra F E]
  {m j r : ℕ} (A : Realization F E m)

/-- An input change must be injective. The output change only needs to
send each projected point to the correct F-vector. In particular, the
lists may be kept in their original coordinates. -/
theorem projection_bound {T Y : Type} [DecidableEq Y]
    (g : T → Point F m) (hg : Function.Injective g)
    (π : T → F → Y) (out : Y → Fin m → F)
    (he : ∀ x z, out (π x z) = project A.B z (g x))
    (S : Finset T) (D : F → Finset Y)
    (hj : j ≤ m) (hr : 0 < r) (hrH : r ≤ Fintype.card F)
    (hA : (∑ z, (D z).card) < r^(j+1)) :
    ∑ z, (S.filter fun x ↦ π x z ∈ D z).card ≤
      Fintype.card F ^ j * Fintype.card F + S.card * ((1+2*m*j)*(r-1)) := by
  classical
  have hθ (z : F) (_ : z ∈ univ) : algebraMap F E z ≠ A.θ :=
    fun h ↦ A.hθ ⟨z, h⟩
  have h := Interpolation.hit_bound_projection univ (algebraMap F E)
    (algebraMap F E).injective A.θ card_univ hθ D hr hrH hA S (A.α ∘ g)
    (A.parameter_injective g hg) (A.polynomials g hj)
    (fun x i ↦ (A.polynomials_degree g hj x i).le) (A.polynomials_special g hj)
    π (fun y i ↦ encode A.R (out y) (Fin.castLE hj i)) (by
      intro x z
      funext i
      rw [A.polynomials_base, he])
  simp only [card_filter] at h ⊢
  rwa [sum_comm] at h

/-- The original shifted projection in the case where all coordinates
already lie in F. The trace change of coordinates can use projection_bound
directly over a smaller ground field. -/
theorem shifted_bound [DecidableEq F] (f : (Fin m → F) → (Fin m → F)) (t : F)
    (ht : t ≠ 0) (S : Finset (Point F m)) (D : F → Finset (Fin m → F))
    (hj : j ≤ m) (hr : 0 < r) (hrH : r ≤ Fintype.card F)
    (hA : (∑ z, (D z).card) < r^(j+1)) :
    ∑ z, (S.filter fun x ↦ x.2 + f x.1 + t⁻¹ • (A.B.map (eval z) *ᵥ x.1) ∈ D z).card ≤
      Fintype.card F ^ j * Fintype.card F + S.card * ((1+2*m*j)*(r-1)) := by
  refine A.projection_bound (normalize f t) (normalize_injective f t ht)
    (fun x z ↦ x.2 + f x.1 + t⁻¹ • (A.B.map (eval z) *ᵥ x.1)) id ?_ S D hj hr hrH hA
  intro x z
  simp only [id, project, normalize, Matrix.mulVec_smul]

end
end ExplicitRIP.TracePencil.Realization

#print axioms ExplicitRIP.TracePencil.Realization.projection_bound
#print axioms ExplicitRIP.TracePencil.Realization.shifted_bound
