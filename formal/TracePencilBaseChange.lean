import TracePencil

/-! # Symmetric descent along a finite field extension

For an arbitrary K-linear coordinate equivalence from K^d to F^m, the
trace pairing determines its second, dual change of coordinates. These
two changes carry symmetric matrices over F to symmetric matrices over K.
-/

open Module
open scoped Matrix

namespace ExplicitRIP.TracePencil
noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {d m : ℕ}

/-- The trace of the coordinate dot product. -/
def traceDot (K F : Type) [Field K] [Field F] [Algebra K F] (m : ℕ) :
    LinearMap.BilinForm K (Fin m → F) :=
  LinearMap.mk₂ K (fun x y ↦ Algebra.trace K F (x ⬝ᵥ y))
    (fun x y z ↦ by rw [add_dotProduct, map_add])
    (fun a x y ↦ by rw [smul_dotProduct, map_smul])
    (fun x y z ↦ by rw [dotProduct_add, map_add])
    (fun a x y ↦ by rw [dotProduct_smul, map_smul])

theorem traceDot_nondegenerate [Finite F] : (traceDot K F m).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    apply (traceForm_nondegenerate K F).1
    intro y
    have h := hx (Pi.single i y)
    change Algebra.trace K F (x ⬝ᵥ Pi.single i y) = 0 at h
    rwa [Algebra.traceForm_apply, ← dotProduct_single]
  · intro y hy
    funext i
    apply (traceForm_nondegenerate K F).2
    intro x
    have h := hy (Pi.single i x)
    change Algebra.trace K F (Pi.single i x ⬝ᵥ y) = 0 at h
    rwa [Algebra.traceForm_apply, ← single_dotProduct]

variable [Finite F]

private theorem dot_nondegenerate :
    (dotProductBilin K K : LinearMap.BilinForm K (Fin d → K)).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    exact (dotProduct_single_one x i).symm.trans (hx (Pi.single i 1))
  · intro y hy
    funext i
    exact (single_one_dotProduct i y).symm.trans (hy (Pi.single i 1))

/-- The unique trace-dual coordinate map G corresponding to the chosen P. -/
def dualCoordinates (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) :
    (Fin d → K) ≃ₗ[K] (Fin m → F) :=
  ((LinearMap.BilinForm.toDual (dotProductBilin K K) dot_nondegenerate).trans
    P.symm.dualMap).trans ((traceDot K F m).toDual traceDot_nondegenerate).symm

theorem dualCoordinates_pair (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (p y : Fin d → K) :
    p ⬝ᵥ y = Algebra.trace K F (P p ⬝ᵥ dualCoordinates P y) := by
  rw [dotProduct_comm, dotProduct_comm (P p)]
  change y ⬝ᵥ p = traceDot K F m (dualCoordinates P y) (P p)
  rw [dualCoordinates, LinearEquiv.trans_apply, LinearMap.BilinForm.apply_toDual_symm_apply,
    LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem dualCoordinates_unique (P G : (Fin d → K) ≃ₗ[K] (Fin m → F))
    (h : ∀ p y, p ⬝ᵥ y = Algebra.trace K F (P p ⬝ᵥ G y)) :
    G = dualCoordinates P := by
  apply LinearEquiv.ext
  intro y
  apply sub_eq_zero.mp
  apply (traceDot_nondegenerate (K := K) (F := F) (m := m)).2
  intro w
  obtain ⟨p, rfl⟩ := P.surjective w
  rw [map_sub]
  change Algebra.trace K F (P p ⬝ᵥ G y) -
    Algebra.trace K F (P p ⬝ᵥ dualCoordinates P y) = 0
  rw [← h, ← dualCoordinates_pair, sub_self]

/-- Coordinate equivalence of the prescribed dimension. -/
def coordinates (K F : Type) [Field K] [Field F] [Algebra K F] [Finite F]
    (d m : ℕ) (hd : d = m * finrank K F) : (Fin d → K) ≃ₗ[K] (Fin m → F) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi, Module.finrank_pi_fintype]
    simpa using hd)

/-- Matrix of P^{-1} M G on the original K-coordinate space. -/
def descend (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (M : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin d) (Fin d) K :=
  LinearMap.toMatrix' (P.symm.toLinearMap.comp
    ((M.mulVecLin.restrictScalars K).comp (dualCoordinates P).toLinearMap))

theorem descend_apply (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (M : Matrix (Fin m) (Fin m) F)
    (x : Fin d → K) : P (descend P M *ᵥ x) = M *ᵥ dualCoordinates P x := by
  rw [descend, LinearMap.toMatrix'_mulVec]
  exact P.apply_symm_apply _

theorem descend_symm (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (M : Matrix (Fin m) (Fin m) F)
    (hM : M.IsSymm) : (descend P M).IsSymm := by
  have he (x y : Fin d → K) :
      (descend P M *ᵥ x) ⬝ᵥ y = (descend P M *ᵥ y) ⬝ᵥ x := by
    rw [dualCoordinates_pair P, dualCoordinates_pair P (descend P M *ᵥ y),
      descend_apply, descend_apply, dotProduct_comm, dotProduct_comm _ (dualCoordinates P x),
      hM.dotProduct_mulVec_comm]
  apply Matrix.ext
  intro i j
  simpa only [Matrix.transpose_apply, Matrix.mulVec_single_one, dotProduct_single_one,
    Matrix.col_apply] using he (Pi.single i 1) (Pi.single j 1)

end
end ExplicitRIP.TracePencil

#print axioms ExplicitRIP.TracePencil.dualCoordinates_pair
#print axioms ExplicitRIP.TracePencil.dualCoordinates_unique
#print axioms ExplicitRIP.TracePencil.coordinates
#print axioms ExplicitRIP.TracePencil.descend_symm
