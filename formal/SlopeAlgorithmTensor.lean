import SlopeAlgorithmWord
import RipAlgorithmWord

/-! # Binary arithmetic using a multiplication table for basis pairs

An s-dimensional field presentation needs s² products, each packed into
s bits. An inversion uses at most 2s multiplications by repeated squaring.
No loop in these operations enumerates all 2^s elements.
-/

open Finset ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Slope.Algorithm

abbrev Tensor (s : ℕ) := Fin s → Fin s → Word s

variable {s : ℕ}

def add (x y : Word s) : Word s :=
  Binary.index s ((Binary.index s).symm x + (Binary.index s).symm y)

def mul (T : Tensor s) (x y : Word s) : Word s :=
  let d := (Binary.index s).symm
  Binary.index s (∑ i, d x i • ∑ j, d y j • d (T i j))

/-- The exponent is 2^(k+1)-1. Intermediate results are packed words. -/
def mersenne (T : Tensor s) (x : Word s) : ℕ → Word s
  | 0 => x
  | k+1 =>
    let z := mersenne T x k
    mul T (mul T z z) x

def inverse (T : Tensor s) (x : Word s) : Word s :=
  if s ≤ 1 then x else
    let z := mersenne T x (s-2)
    mul T z z

def ops (T : Tensor s) : Ops s :=
  ⟨add, mul T, fun x y ↦ mul T x (inverse T y)⟩

def Certified (T : Tensor s) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (_ : Algebra (ZMod 2) F)
    (e : Binary.Word s ≃ₗ[ZMod 2] F), ∀ i j, e ((Binary.index s).symm (T i j)) =
      e (Pi.single i 1) * e (Pi.single j 1)

lemma decode_zero (s : ℕ) : (Binary.index s).symm (word s 0) = 0 := by
  apply (Binary.index s).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change 0 % 2^s = ∑ i : Fin s, ((ZMod.finEquiv 2).symm 0).val * 2^i.val
  simp

section

variable {F : Type} [Field F] [Algebra (ZMod 2) F]
  (e : Binary.Word s ≃ₗ[ZMod 2] F) (T : Tensor s)
  (he : ∀ i j, e ((Binary.index s).symm (T i j)) = e (Pi.single i 1) * e (Pi.single j 1))

private lemma expand (v : Binary.Word s) : e v = ∑ i, v i • e (Pi.single i 1) := by
  simp only [← map_smul,← map_sum]
  apply congrArg e
  funext i
  refine Eq.trans ?_ (Finset.sum_apply i univ
    (fun j : Fin s ↦ (v j • Pi.single j 1 : Fin s → ZMod 2))).symm
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm,smul_zero]
  · simp

include he

lemma mul_eq (x y : Word s) :
    e ((Binary.index s).symm (mul T x y)) =
      e ((Binary.index s).symm x) * e ((Binary.index s).symm y) := by
  unfold mul
  simp only [Equiv.symm_apply_apply,map_sum,map_smul,he]
  rw [expand e ((Binary.index s).symm x),expand e ((Binary.index s).symm y)]
  rw [sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc,mul_sum]
  simp only [mul_smul_comm]

lemma mersenne_eq (x : Word s) (k : ℕ) :
    e ((Binary.index s).symm (mersenne T x k)) =
      e ((Binary.index s).symm x) ^ (2^(k+1)-1) := by
  induction k with
  | zero => simp [mersenne]
  | succ k ih =>
    simp only [mersenne,mul_eq e T he,ih,← pow_add,← pow_succ]
    have hp : 0 < 2^(k+1) := by positivity
    rw [pow_succ 2 (k+1)]
    congr 1
    omega

variable [Fintype F]

lemma inverse_eq (hs : 0 < s) (x : Word s) :
    e ((Binary.index s).symm (inverse T x)) = (e ((Binary.index s).symm x))⁻¹ := by
  have hcard : Fintype.card F = 2^s :=
    (Fintype.card_congr (e.symm.toEquiv.trans (Binary.index s))).trans (Fintype.card_fin _)
  unfold inverse
  split
  · rename_i h
    rw [show s = 1 by omega] at hcard
    by_cases hx : e ((Binary.index s).symm x) = 0
    · rw [hx,inv_zero]
    have heq := FiniteField.pow_card_sub_one_eq_one _ hx
    rw [hcard] at heq
    norm_num at heq
    rw [heq,inv_one]
  · rename_i h
    simp only [mul_eq e T he,mersenne_eq e T he,← pow_add]
    have hs' : 1 < 2^(s-2+1) := one_lt_pow₀ (by decide) (by omega)
    by_cases hx : e ((Binary.index s).symm x) = 0
    · rw [hx,inv_zero,zero_pow (by omega)]
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_succ']
    have heq := FiniteField.pow_card_sub_one_eq_one _ hx
    rw [hcard] at heq
    have h₂ : 2^s = 2^(s-2+1)*2 := by rw [← pow_succ, show s-2+1+1 = s by omega]
    convert heq using 2
    omega

end

def fromTensor (T : ∀ s, Tensor s) : Library := fun s ↦ ops (T s)

theorem fromTensor_valid (T : ∀ s, Tensor s) (hT : ∀ s, 0 < s → Certified (T s)) :
    Valid (fromTensor T) := by
  intro s hs
  obtain ⟨F,_,_,_,_,e,he⟩ := hT s hs
  refine ⟨F,inferInstance,inferInstance,inferInstance,
    ⟨(Binary.index s).symm.trans e.toEquiv,?_,?_,mul_eq e (T s) he,?_⟩⟩
  · change e ((Binary.index s).symm (word s 0)) = 0
    rw [decode_zero,map_zero]
  · intro x y
    change e ((Binary.index s).symm (add x y)) = _ + _
    rw [add, Equiv.symm_apply_apply,map_add]
    rfl
  · intro x y
    change e ((Binary.index s).symm (mul (T s) x (inverse (T s) y))) = _ / _
    rw [mul_eq e (T s) he,inverse_eq e (T s) he hs,div_eq_mul_inv]
    rfl

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.inverse_eq
#print axioms ExplicitRIP.Slope.Algorithm.fromTensor_valid
