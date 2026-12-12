import RipAlgorithmBatch

/-! # A coordinate system for the actual restricted frequencies -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


open Module ExplicitRIP.Marking

section Coordinates
variable {F κ : Type} [Field F] [Fintype κ] {s r : ℕ}
    (φ : Blocks s κ F ≃ₗ[F] V F r) (hs : 0 < s) (g : F)

/-- Evaluate on the standard columns of the Vandermonde map. -/
noncomputable def dirCoordinates :
    Freq (dirSpace φ g) ≃ (κ → F) :=
  let e := LinearEquiv.ofInjective (dirBasis φ g) (dirBasis_injective φ hs g)
  (((Pi.basisFun F κ).map e).constr F).symm.toEquiv

theorem dirCoordinates_apply [DecidableEq κ] (x : V F r) (k : κ) :
    dirCoordinates φ hs g (resFreq (dirSpace φ g) x) k =
      dirBasis φ g (Pi.single k 1) ⬝ᵥ x := by
  let e := LinearEquiv.ofInjective (dirBasis φ g) (dirBasis_injective φ hs g)
  refine (Basis.constr_symm_apply ((Pi.basisFun F κ).map e) F
    (M' := F) (resFreq (dirSpace φ g) x) k).trans ?_
  rw [Basis.map_apply, Pi.basisFun_apply]
  rfl

end Coordinates

def vectorIndex (j r : ℕ) : V (Scalar j) r ≃ Fin (Q j ^ r) :=
  (Equiv.arrowCongr (Equiv.refl _) ((Binary.code _).trans
    (finCongr (Q_bits j).symm))).trans finFunctionFinEquiv

variable {j E : ℕ} [NeZero j] (a : Admissible j E)

def shortIndex : V (Scalar j) (m j E / b j) ≃ Alphabet j E :=
  (vectorIndex _ _).trans (finCongr a.restriction_card)

def longIndex : V (Scalar j) (m j E) ≃ Fin (2^(b j*n₀ j E)) :=
  (vectorIndex _ _).trans (finCongr a.q_sampler)

noncomputable def freqIndex (g : Scalar j) :
    Freq (dirSpace (a.coordinates (Scalar j)) g) ≃ Alphabet j E :=
  (dirCoordinates _ (b_pos j) g).trans (shortIndex a)

/-- Coordinates of a direction vector in the order used by the geometry. -/
def dirColumn (g : Scalar j) (k : Fin (m j E / b j)) (i : Fin (m j E)) : Scalar j :=
  let p := finProdFinEquiv.symm ((finCongr (Nat.mul_div_cancel' a.blocks_dvd)).symm i)
  g^(2*p.1.val) * (Pi.single k 1 : V (Scalar j) (m j E / b j)) p.2

def restriction (g : Scalar j) (x : V (Scalar j) (m j E)) : Alphabet j E :=
  shortIndex a (fun k ↦ dirColumn a g k ⬝ᵥ x)

theorem restriction_eq (g : Scalar j) (x : V (Scalar j) (m j E)) :
    freqIndex a g (resFreq (dirSpace (a.coordinates (Scalar j)) g) x) =
      restriction a g x := by
  unfold freqIndex restriction
  rw [Equiv.trans_apply]
  apply congrArg (shortIndex a)
  funext k
  rw [dirCoordinates_apply]
  rfl

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.dirCoordinates_apply
#print axioms ExplicitRIP.RipSize.Algorithm.vectorIndex
#print axioms ExplicitRIP.RipSize.Algorithm.restriction_eq
