import SlopeAlgorithmTensor
import RipAlgorithmField

/-! # An unconditional executable binary field library

For a self-contained fallback we test at most 2^s candidate reductions,
each on tuples of at most three s-bit words. Packing the result of each
shift prevents a chain of nested vector functions. The library is a
deterministic reference implementation with exponential setup. The
polynomial-time setup in the manuscript may instead supply any certified
basis tensor directly to `fromTensor`.
-/

open Finset ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Slope.Algorithm

variable {s : ℕ}

def pack (x : Binary.Word s) : Binary.Word s := (Binary.index s).symm (Binary.index s x)

lemma pack_eq : (pack (s:=s)) = id :=
  funext fun _ ↦ Equiv.symm_apply_apply _ _

def packedProd (r a b : Binary.Word s) : Binary.Word s :=
  pack (∑ i, a i • (pack ∘ Binary.shift r)^[i.val] b)

lemma packedProd_eq (r : Binary.Word s) : packedProd r = Binary.prod r := by
  funext a b
  simp only [packedProd,pack_eq,Function.id_comp,id_eq,Binary.prod]

def check (hs : 0 < s) (r : Binary.Word s) : Prop :=
  let P := packedProd r
  (∀ a b c, P (P a b) c = P a (P b c)) ∧
  (∀ a b, P a b = P b a) ∧
  (∀ a, P (Binary.unit hs) a = a) ∧
  (∀ a b c, P a (b+c) = P a b + P a c) ∧
  (∀ a, P 0 a = 0) ∧
  (∀ a b, P a b = 0 → a = 0 ∨ b = 0)

set_option synthInstance.maxSize 512 in
instance (hs : 0 < s) (r : Binary.Word s) : Decidable (check hs r) := by
  unfold check
  infer_instance

def chooseReduction (hs : 0 < s) : Binary.Word s :=
  ((Binary.trials s).find? (fun r ↦ decide (check hs r))).getD 0

lemma chooseReduction_eq (hs : 0 < s) : chooseReduction hs = Binary.reduction hs := by
  have he : (fun r ↦ decide (check hs r)) = (fun r ↦ decide (Binary.Valid hs r)) := by
    funext r
    exact decide_eq_decide.mpr (by simp only [check,packedProd_eq,Binary.Valid])
  rw [chooseReduction,Binary.reduction,he]

def canonicalTensor (s : ℕ) : Tensor s :=
  if hs : 0 < s then
    let r := chooseReduction hs
    fun i j ↦ Binary.index s (packedProd r (Pi.single i 1) (Pi.single j 1))
  else fun _ _ ↦ word s 0

private lemma bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have ha := ZMod.val_lt a
  have h := ZMod.natCast_zmod_val a
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with hh|hh
  · left; simpa [hh] using h.symm
  · right; simpa [hh] using h.symm

theorem canonicalTensor_certified (s : ℕ) (hs : 0 < s) : Certified (canonicalTensor s) := by
  let : NeZero s := ⟨hs.ne'⟩
  let e : Binary.Word s ≃ₗ[ZMod 2] Binary.Scalar s :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro a x
        let y : Binary.Scalar s := x
        rcases bit_cases a with rfl|rfl
        · exact (zero_smul (ZMod 2) x).trans (zero_smul (ZMod 2) y).symm
        · exact (one_smul (ZMod 2) x).trans (one_smul (ZMod 2) y).symm }
  refine ⟨Binary.Scalar s,inferInstance,inferInstance,inferInstance,inferInstance,e,?_⟩
  intro i j
  simp only [canonicalTensor,dite_eq_left hs,chooseReduction_eq,packedProd_eq,
    Equiv.symm_apply_apply,Binary.mul_eq]
  rfl

def canonical : Library := fromTensor canonicalTensor

theorem canonical_valid : Valid canonical :=
  fromTensor_valid _ canonicalTensor_certified

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.chooseReduction_eq
#print axioms ExplicitRIP.Slope.Algorithm.canonical_valid
