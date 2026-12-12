import RipAlgorithmBatch
import EntryAlgorithmBinary
import PencilAlgorithmTrace

/-! # The scalar cubic factor computed in a binary power basis -/

open Finset Real ExplicitRIP.Frame ExplicitRIP.SignTest

namespace ExplicitRIP.RipSize.Algorithm

def scalarLabel (j : ℕ) : ScalarRow j ≃ Binary.Scalar (46*j) := (Binary.code _).symm

def injectBatch (j : ℕ) : BatchIndex j ↪ Binary.Scalar (46*j) :=
  let h : batch j ≤ RipSize.h j := Nat.pow_le_pow_right (by decide) (by omega)
  (⟨Fin.castLE h, Fin.castLE_injective h⟩ : BatchIndex j ↪ ScalarRow j).trans
    (scalarLabel j).toEmbedding

variable (j : ℕ) [NeZero j]

/-- Evaluate the trace within the field using the sum of Frobenius powers. -/
def scalarBit (a : BatchIndex j × BatchIndex j) (x : ScalarRow j) : Bool :=
  let t := injectBatch j a.1
  let w := injectBatch j a.2
  let z := scalarLabel j x
  decide (Pencils.traceSum (ZMod 2) (46*j) (t*z^3 + w*z) = 0)

noncomputable def scalarFactor :=
  scalarRows (injectBatch j) (injectBatch j) (scalarLabel j)

theorem scalarFactor_spec : ScalarFrame (scalarFactor j) :=
  scalarRows_spec _ _ _

theorem scalarBit_eq (a : BatchIndex j × BatchIndex j) (x : ScalarRow j) :
    scalarFactor j a x = sign (scalarBit j a x) / √(h j : ℝ) := by
  rw [scalarFactor,scalarRows,scalar,Binary.card,scalarBit]
  dsimp only
  rw [Pencils.traceSum_eq (Binary.dimension _)]
  have he (u : ZMod 2) : algebraMap (ZMod 2) (Binary.Scalar (46*j)) u = 0 ↔ u = 0 := by
    rw [← map_zero (algebraMap (ZMod 2) (Binary.Scalar (46*j)))]
    exact (algebraMap (ZMod 2) (Binary.Scalar (46*j))).injective.eq_iff
  simp only [traceSign,sign,decide_eq_true_eq,he,h,div_eq_mul_inv,mul_comm]

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.scalarFactor_spec
#print axioms ExplicitRIP.RipSize.Algorithm.scalarBit_eq
