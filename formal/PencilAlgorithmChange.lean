import PencilAlgorithmTrace
import TracePencilBaseChange

/-! # Computable change of coordinates and descent of symmetric matrices -/

open Finset Module ExplicitRIP.TracePencil
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm.Pencils

variable {K F : Type} [Field K] [Field F] [Algebra K F] {d m n : ℕ}

/-- Cut the d coordinates into m consecutive vectors and evaluate each one in
the same power basis. The order of the coordinates is independent of the node. -/
def reshape (e : (Fin n → K) ≃ₗ[K] F) (hd : d = m*n) :
    (Fin d → K) ≃ₗ[K] (Fin m → F) := by
  let ι : Fin d ≃ Fin m × Fin n := (finCongr hd).trans finProdFinEquiv.symm
  exact
    { toFun := fun p i ↦ e fun j ↦ p (ι.symm (i,j))
      invFun := fun q i ↦ e.symm (q (ι i).1) (ι i).2
      left_inv := fun p ↦ by
        funext i
        simp only [e.symm_apply_apply,Prod.mk.eta,ι.symm_apply_apply]
      right_inv := fun q ↦ by
        funext i
        simp only [ι.apply_symm_apply,e.apply_symm_apply]
      map_add' := fun x y ↦ by
        funext i
        exact e.map_add (fun j ↦ x (ι.symm (i,j))) (fun j ↦ y (ι.symm (i,j)))
      map_smul' := fun a x ↦ by
        funext i
        exact e.map_smul a (fun j ↦ x (ι.symm (i,j))) }

variable [Fintype K] [Fintype F] [DecidableEq F]

/-- The trace dual is computed a vector at a time. There are |F|^m candidates
and |K|^d checks per candidate, both equal to q for the actual dimensions. -/
def adjoint (Y : Listing F) (n : ℕ) (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (y : Fin d → K) :=
  (Y.words m).pick fun z ↦ ∀ p : Fin d → K,
    traceSum K n (P p ⬝ᵥ z) = algebraMap K F (p ⬝ᵥ y)

theorem adjoint_eq (Y : Listing F) (hn : finrank K F = n)
    (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (y : Fin d → K) :
    adjoint Y n P y = dualCoordinates P y := by
  have he (p : Fin d → K) :
      traceSum K n (P p ⬝ᵥ dualCoordinates P y) = algebraMap K F (p ⬝ᵥ y) := by
    rw [traceSum_eq hn,← dualCoordinates_pair]
  refine (Y.words m).pick_eq _ he fun z hz ↦ ?_
  apply sub_eq_zero.mp
  apply (traceDot_nondegenerate (K:=K) (F:=F) (m:=m)).2
  intro w
  obtain ⟨p,rfl⟩ := P.surjective w
  rw [map_sub]
  apply sub_eq_zero.mpr
  change Algebra.trace K F (P p ⬝ᵥ z) = Algebra.trace K F (P p ⬝ᵥ dualCoordinates P y)
  apply (algebraMap K F).injective
  rw [← traceSum_eq hn,← traceSum_eq hn]
  exact (hz p).trans (he p).symm

def lowerMatrix (Y : Listing F) (n : ℕ)
    (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (B : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦ P.symm (B *ᵥ adjoint Y n P (Pi.single j 1)) i

theorem lowerMatrix_eq (Y : Listing F) (hn : finrank K F = n)
    (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (B : Matrix (Fin m) (Fin m) F) :
    lowerMatrix Y n P B = descend P B := by
  ext i j
  rw [lowerMatrix,Matrix.of_apply,adjoint_eq Y hn,← descend_apply,
    LinearEquiv.symm_apply_apply,Matrix.mulVec_single_one]
  rfl

end ExplicitRIP.RipSize.Algorithm.Pencils

#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.reshape
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.adjoint_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.lowerMatrix_eq
