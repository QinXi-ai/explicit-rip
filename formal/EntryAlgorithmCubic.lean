import EntryAlgorithmBinary
import CubicModulation
import CrossGeometryMixed

/-! # Zero extension and coefficient extraction in the cubic modulation -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


open Module
local notation "𝔽" => ZMod 2

namespace Binary

def cubicDegree (l : ℕ) : ℕ := 2 * ((6400*l+2)/6)+1

instance (l : ℕ) : NeZero (cubicDegree l) :=
  ⟨by unfold cubicDegree; omega⟩

abbrev Triple (l : ℕ) := Fin 3 → Scalar (cubicDegree l)

variable {n r l : ℕ} [NeZero n]

/-- Concatenate the two free coordinates, fill with zeros, then split
the resulting bit string into three equally long field elements. -/
def intoTriple (h : n*r + n*r = 6400*l) :
    Free (Scalar n) r →ₗ[𝔽] Triple l :=
  let e := ((pack r n).prodCongr (pack r n)).trans (join _ _)
  let hp : r*n + r*n ≤ 3*cubicDegree l := by
    rw [mul_comm r]
    exact h.trans_le (Cubic.degree_spec l).2.1
  (pack 3 (cubicDegree l)).symm.toLinearMap.comp ((pad hp).comp e.toLinearMap)

theorem intoTriple_injective (h : n*r + n*r = 6400*l) : Function.Injective (intoTriple h) :=
  (pack 3 (cubicDegree l)).symm.injective.comp
    ((pad_injective (show r*n + r*n ≤ 3*cubicDegree l by
        rw [mul_comm r]
        exact h.trans_le (Cubic.degree_spec l).2.1)).comp
      (((pack r n).prodCongr (pack r n)).trans (join _ _)).injective)

def poly3 {K : Type} [Field K] (x : Fin 3 → K) : K :=
  x 0*x 1*x 2 + x 0^17 + x 1^9 + x 2^5

lemma room (l : ℕ) : 224*l ≤ cubicDegree l := by
  have h : 6400*l ≤ 3*cubicDegree l := (Cubic.degree_spec l).2.1
  omega

variable [NeZero l]

def coefficients (h : n*r + n*r = 6400*l) (x : Free (Scalar n) r) : Fin 224 → Scalar l :=
  readBlocks (room l) (poly3 (intoTriple h x))

def parity (h : n*r + n*r = 6400*l) (x : Free (Scalar n) r) (i : Scalar l) : 𝔽 :=
  firstBit l (∑ t : Fin 224, coefficients h x t * i ^ t.val)

noncomputable def modulation (h : n*r + n*r = 6400*l) :
    Free (Scalar n) r → Scalar l → ℝ := Walsh.seedSigns (coefficients h) (firstBit l)

theorem modulation_bias (h : n*r + n*r = 6400*l) {t : ℝ}
    (ht : (Fintype.card (Scalar l) : ℝ) = t) (ht' : (2:ℝ)^21 ≤ t) :
    Walsh.SignBias (modulation h) 224 (t^3200 / t^39) (t^118)⁻¹ := by
  obtain ⟨ho,h₁,h₂⟩ := Cubic.degree_spec l
  have hd : finrank 𝔽 (Scalar (cubicDegree l)) = Cubic.degree l := dimension _
  have hl := NeZero.pos l
  have hb : Cubic.CubicBias (Scalar (cubicDegree l)) :=
    Cubic.cubic_bias (by rw [hd]; exact ho) (by omega)
  have hm := hb.linearBias (intoTriple_injective h) ht ht'
    (by rw [dimension l,hd]; exact h₁) (by rw [dimension l,hd]; exact h₂)
  exact (hm.comp_surjective (readBlocks_surjective (room l))).seedSigns (firstBit_ne l)

end Binary

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.intoTriple_injective
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.modulation_bias
