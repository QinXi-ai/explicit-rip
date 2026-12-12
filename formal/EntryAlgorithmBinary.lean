import RipAlgorithmField

/-! # Executable binary coordinate maps for power-basis fields -/

open Finset

namespace ExplicitRIP.RipSize.Algorithm


namespace Binary
local notation "𝔽" => ZMod 2

variable {n r s : ℕ}

def asBits (n : ℕ) [NeZero n] : Scalar n ≃ₗ[𝔽] Word n where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    let f : Scalar n → Word n := fun y ↦ y
    change f (a • x) = a • f x
    rcases (show ∀ b : 𝔽, b = 0 ∨ b = 1 by decide) a with rfl|rfl
    · rw [zero_smul, zero_smul]
      rfl
    · rw [one_smul, one_smul]

theorem dimension (n : ℕ) [NeZero n] : Module.finrank 𝔽 (Scalar n) = n := by
  rw [(asBits n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- The outer index is the block number and the inner index is a bit position. -/
def pack (r n : ℕ) [NeZero n] : (Fin r → Scalar n) ≃ₗ[𝔽] Word (r*n) :=
  (LinearEquiv.piCongrRight (fun _ : Fin r ↦ asBits n)).trans
    ((LinearEquiv.curry 𝔽 𝔽 (Fin r) (Fin n)).symm.trans
      (LinearEquiv.funCongrLeft 𝔽 𝔽 finProdFinEquiv.symm))

def join (r s : ℕ) : (Word r × Word s) ≃ₗ[𝔽] Word (r+s) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) 𝔽 𝔽).symm.trans
    (LinearEquiv.funCongrLeft 𝔽 𝔽 finSumFinEquiv.symm)

def pad (_h : r ≤ s) : Word r →ₗ[𝔽] Word s where
  toFun x i := if h : i.val < r then x ⟨i.val,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i.val < r <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i.val < r <;> simp [hi]

theorem pad_injective (h : r ≤ s) : Function.Injective (pad h) := by
  intro x y hxy
  funext i
  simpa [pad,i.isLt] using congrFun hxy (Fin.castLE h i)

def readBlocks [NeZero n] [NeZero s] (h : r*n ≤ s) : Scalar s →ₗ[𝔽] (Fin r → Scalar n) :=
  (pack r n).symm.toLinearMap.comp
    ((LinearMap.funLeft 𝔽 𝔽 (Fin.castLE h)).comp (asBits s).toLinearMap)

theorem readBlocks_surjective [NeZero n] [NeZero s] (h : r*n ≤ s) :
    Function.Surjective (readBlocks h) :=
  (pack r n).symm.surjective.comp
    ((LinearMap.funLeft_surjective_of_injective 𝔽 𝔽 _ (Fin.castLE_injective h)).comp
      (asBits s).surjective)

def firstBit (n : ℕ) [NeZero n] : Scalar n →ₗ[𝔽] 𝔽 :=
  (LinearMap.proj (R := 𝔽) (φ := fun _ : Fin n ↦ 𝔽) ⟨0,NeZero.pos n⟩).comp
    (asBits n).toLinearMap

theorem firstBit_ne (n : ℕ) [NeZero n] : firstBit n ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h ((asBits n).symm (fun _ ↦ 1))
  exact one_ne_zero (show (1:𝔽) = 0 from he)

end Binary

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.dimension
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.pad_injective
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.readBlocks_surjective
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.firstBit_ne
