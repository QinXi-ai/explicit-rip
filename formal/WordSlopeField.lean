import WordFieldArithmetic
import BoundedPick
import SlopeAlgorithmField
import SlopeAlgorithmRun

/-! # The exact field interpretation of the canonical sampler

The existential validity certificate does not specify the coding map.
Here the canonical tensor is interpreted by the actual binary decoder.
This lets an arithmetic expression in the field serve as a bounded
program for the original packed-word routine.
-/

open ExplicitRIP.RipSize.Algorithm ExplicitRIP.Slope.Algorithm

namespace ExplicitRIP.Bounded.Sampler

section Model

variable (s : ℕ) [NeZero s]

private def interpret : Binary.Word s ≃ₗ[ZMod 2] Binary.Scalar s where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' u a := by
    let z : Binary.Scalar s := a
    have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases h u with rfl | rfl
    · exact (zero_smul (ZMod 2) a).trans (zero_smul (ZMod 2) z).symm
    · exact (one_smul (ZMod 2) a).trans (one_smul (ZMod 2) z).symm

private lemma basis (i j : Fin s) :
    interpret s ((Binary.index s).symm (canonicalTensor s i j)) =
      interpret s (Pi.single i 1) * interpret s (Pi.single j 1) := by
  simp only [canonicalTensor, dite_eq_left (NeZero.pos s), chooseReduction_eq, packedProd_eq,
    Equiv.symm_apply_apply, Binary.mul_eq]
  rfl

def model : Model (canonical s) (Binary.Scalar s) where
  code := (Binary.code s).symm
  zero := decode_zero s
  add x y := by
    change (Binary.index s).symm (add x y) = (Binary.index s).symm x + (Binary.index s).symm y
    rw [add, Equiv.symm_apply_apply]
  mul := mul_eq (interpret s) (canonicalTensor s) (basis s)
  div x y := by
    change interpret s ((Binary.index s).symm (mul (canonicalTensor s) x
      (inverse (canonicalTensor s) y))) = _ / _
    rw [mul_eq (interpret s) _ (basis s), inverse_eq (interpret s) _ (basis s) (NeZero.pos s),
      div_eq_mul_inv]
    rfl

end Model

variable {I : Type} {x s : I → ℕ} {v : ∀ i, Word (s i)}

/-- A zero-degree output can only be the all-zero word. -/
theorem positive (hs : Degree x s)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (∀ j, NeZero (s (r j))) → PT y (fun j ↦ (v (r j)).val)) :
    PT x (fun i ↦ (v i).val) := by
  refine PT.byTest ((PT.const x 0).lt hs.bits) ?_ ?_
  · exact h Subtype.val (PT.input _) (fun i ↦ ⟨i.property.ne'⟩)
  · refine (PT.const _ 0).congr fun i ↦ ?_
    have he : s i.val = 0 := Nat.eq_zero_of_not_pos i.property
    have hv : (v i.val).val < 1 := (v i.val).isLt.trans_eq (by rw [he, pow_zero])
    omega

theorem pack {f : I → ℕ} (hs : Degree x s) (hf : PT x f) :
    PT x (fun i ↦ (word (s i) (f i)).val) :=
  hf.mod hs.size

variable [∀ i, NeZero (s i)]

theorem decode (hv : PT x (fun i ↦ (v i).val)) :
    PF x (fun i ↦ (model (s i)).code (v i)) :=
  PF.decode (s := s) (t := v) hv

theorem encode (hv : PF x (fun i ↦ (model (s i)).code (v i))) :
    PT x (fun i ↦ (v i).val) :=
  hv.pt.congr fun i ↦ congrArg Fin.val ((Binary.code (s i)).apply_symm_apply (v i))

end ExplicitRIP.Bounded.Sampler

#print axioms ExplicitRIP.Bounded.Sampler.model
#print axioms ExplicitRIP.Bounded.Sampler.positive
#print axioms ExplicitRIP.Bounded.Sampler.encode
