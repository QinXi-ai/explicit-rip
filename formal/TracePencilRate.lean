import TracePencilTower
import TracePencilOuter
import InterpolationRate

/-! # The normalized projection estimate in the original coordinate space

Write H for the cardinality of F and q for H^m. For every ground-field
coordinate space K^d of size q the matrices are chosen before the shift,
scalar, input set and lists. Neither auxiliary extension is an assumption.
-/

open Module ExplicitRIP.Interpolation
open scoped Matrix

namespace ExplicitRIP.TracePencil
noncomputable section

variable {K F E : Type} [Field K] [DecidableEq K] [Field F] [Fintype F] [Algebra K F]
  {d m : ℕ}

/-- The matrices constructed from a realization satisfy the normalized
projection inequality at the list budget min(q,|S|) T^(-.009). -/
theorem Realization.matrixOver_rate [Field E] [Algebra F E] (A : Realization F E m)
    (P : (Fin d → K) ≃ₗ[K] (Fin m → F))
    (f : (Fin d → K) → (Fin d → K)) (t : K) (ht : t ≠ 0)
    (S : Finset (Point K d)) (hS : S.Nonempty) (D : F → Finset (Fin d → K))
    (hm : 2 ≤ m) {T : ℝ} (hT : 0 ≤ T) (he : T^3200 = (Fintype.card F : ℝ)^m)
    (hsize : 2 + 2*(m : ℝ)^2 ≤ (Fintype.card F : ℝ)^(2*projectionGamma))
    (hA : (↑(∑ z, (D z).card) : ℝ) ≤ min (T^3200) (S.card : ℝ) * T^(-(9 : ℝ)/1000)) :
    (↑(∑ z, (S.filter fun x ↦ x.2 + f x.1 + t⁻¹ • (A.matrixOver P z *ᵥ x.1) ∈ D z).card) :
      ℝ) / ((Fintype.card F : ℝ) * S.card) ≤ (Fintype.card F : ℝ)^(-(4*projectionGamma)) :=
  projection_rate_at_T (m := m) (U := Point K d) (F := F) (Y := Fin d → K)
    (fun x z ↦ x.2 + f x.1 + t⁻¹ • (A.matrixOver P z *ᵥ x.1))
    S hS D hm hT he hsize hA
    (fun j r hj hr hrH ha ↦ A.matrixOver_bound (j := j) (r := r) P f t ht S D hj hr hrH ha)

/-- Symmetric matrices for the list-projection part of the color maps.
Only the relation between the two coordinate dimensions and the explicit
numerical bounds remain as hypotheses. -/
theorem exists_symmetric_projection (K F : Type) [Field K] [DecidableEq K]
    [Field F] [Fintype F] [Algebra K F] {d m : ℕ}
    (hd : d = m * finrank K F) (hm : 2 ≤ m) :
    ∃ B : F → Matrix (Fin d) (Fin d) K, (∀ z, (B z).IsSymm) ∧
      ∀ (T : ℝ), 0 ≤ T → T^3200 = (Fintype.card F : ℝ)^m →
        2 + 2*(m : ℝ)^2 ≤ (Fintype.card F : ℝ)^(2*projectionGamma) →
      ∀ (f : (Fin d → K) → (Fin d → K)) (t : K), t ≠ 0 →
      ∀ (S : Finset (Point K d)), S.Nonempty → ∀ (D : F → Finset (Fin d → K)),
        (↑(∑ z, (D z).card) : ℝ) ≤ min (T^3200) (S.card : ℝ) * T^(-(9 : ℝ)/1000) →
        (↑(∑ z, (S.filter fun x ↦ x.2 + f x.1 + t⁻¹ • (B z *ᵥ x.1) ∈ D z).card) : ℝ) /
          ((Fintype.card F : ℝ) * S.card) ≤ (Fintype.card F : ℝ)^(-(4*projectionGamma)) := by
  obtain ⟨E, _, _, _, _, ⟨A⟩⟩ := exists_realization F (show 0 < m by omega)
  let P := coordinates K F d m hd
  refine ⟨A.matrixOver P, A.matrixOver_symm P, ?_⟩
  intro T hT he hsize f t ht S hS D hA
  exact A.matrixOver_rate P f t ht S hS D hm hT he hsize hA

end
end ExplicitRIP.TracePencil

#print axioms ExplicitRIP.TracePencil.Realization.matrixOver_rate
#print axioms ExplicitRIP.TracePencil.exists_symmetric_projection
