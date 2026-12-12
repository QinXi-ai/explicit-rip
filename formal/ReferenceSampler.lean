import ReferenceField
import SlopeAlgorithmField

/-! # Preparing the same sampler by column elimination

A degree-s tensor stores s² products as s-bit words. The reduction
is selected once per tensor and the table is filled before the first
Horner evaluation. Its entries agree with the original finite search.
-/

open ExplicitRIP.RipSize.Algorithm Finset
open Binary.Reference

namespace ExplicitRIP.Slope.Algorithm

/-- Each product of basis vectors uses at most s shifts. -/
def basisProduct {s : ℕ} (hs : 0 < s) (r : Binary.Word s) (i j : Fin s) : Word s :=
  Binary.index s (unpack ((advanceColumn hs r)^[i.val] (Binary.Reference.pack (basis j))))

theorem basisProduct_eq {s : ℕ} (hs : 0 < s) (r : Binary.Word s) (i j : Fin s) :
    basisProduct hs r i j =
      Binary.index s (packedProd r (Pi.single i 1) (Pi.single j 1)) := by
  rw [basisProduct,advanceColumn_iterate,unpack_pack,packedProd_eq,Binary.prod,sum_eq_single i]
  · simp [basis]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,zero_smul]
  · simp

/-- Store the basis products in a rectangular array. -/
def preparedTensor (s : ℕ) : Tensor s :=
  if hs : 0 < s then
    let r := selectReduction hs
    let t := Vector.ofFn (fun i ↦ Vector.ofFn (basisProduct hs r i))
    fun i j ↦ t[i.val][j.val]
  else fun _ _ ↦ word s 0

theorem preparedTensor_eq (s : ℕ) : preparedTensor s = canonicalTensor s := by
  funext i j
  simp only [preparedTensor,canonicalTensor]
  split
  · rename_i hs
    simp [selectReduction_eq,chooseReduction_eq,basisProduct_eq]
  · rfl

def preparedLibrary : Library := fromTensor preparedTensor

theorem preparedLibrary_eq : preparedLibrary = canonical := by
  rw [preparedLibrary,funext preparedTensor_eq,canonical]

theorem preparedLibrary_valid : Valid preparedLibrary := by
  rw [preparedLibrary_eq]
  exact canonical_valid

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.basisProduct_eq
#print axioms ExplicitRIP.Slope.Algorithm.preparedTensor_eq
#print axioms ExplicitRIP.Slope.Algorithm.preparedLibrary_eq
#print axioms ExplicitRIP.Slope.Algorithm.preparedLibrary_valid
