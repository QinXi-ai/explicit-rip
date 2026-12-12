import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

/-! # Binary word arithmetic for the scalar field

A trial word r gives the reduction of X^n in the power basis. Multiplication
uses successive shifts with that reduction. A power basis of the abstract
finite field certifies existence of a suitable word for the finite search.
-/

open Finset Function

namespace ExplicitRIP.RipSize.Algorithm.Binary

abbrev Word (n : ℕ) := Fin n → ZMod 2

def index (n : ℕ) : Word n ≃ Fin (2^n) :=
  (Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv 2).symm.toEquiv).trans finFunctionFinEquiv

variable {n : ℕ}

def unit (hn : 0 < n) : Word n := Pi.single ⟨0,hn⟩ 1

def shift (r a : Word n) : Word n :=
  ∑ i, a i • (if h : i.val + 1 < n then Pi.single (⟨i.val+1,h⟩ : Fin n) 1 else r)

def prod (r a b : Word n) : Word n := ∑ i, a i • (shift r)^[i.val] b

/-- The tests quantify over at most three words at once. -/
def Valid (hn : 0 < n) (r : Word n) : Prop :=
  (∀ a b c, prod r (prod r a b) c = prod r a (prod r b c)) ∧
  (∀ a b, prod r a b = prod r b a) ∧
  (∀ a, prod r (unit hn) a = a) ∧
  (∀ a b c, prod r a (b+c) = prod r a b + prod r a c) ∧
  (∀ a, prod r 0 a = 0) ∧
  (∀ a b, prod r a b = 0 → a = 0 ∨ b = 0)

set_option synthInstance.maxSize 512 in
instance (hn : 0 < n) (r : Word n) : Decidable (Valid hn r) := by
  unfold Valid
  infer_instance

section
variable {F : Type} [Field F] [Algebra (ZMod 2) F]
  (e : Word n ≃ₗ[ZMod 2] F) (α : F)
  (he : ∀ a : Word n, e a = ∑ i, a i • α^i.val)
include he

lemma map_single (i : Fin n) : e (Pi.single i 1) = α^i.val := by
  rw [he, sum_eq_single i]
  · simp
  · intro u _ hu
    rw [Pi.single_eq_of_ne hu, zero_smul]
  · simp

lemma map_shift (a : Word n) : e (shift (e.symm (α^n)) a) = e a * α := by
  rw [shift,map_sum,he a,sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,smul_mul_assoc,← pow_succ]
  split
  · exact congrArg (fun z ↦ a i • z) (map_single e α he _)
  · rename_i hi
    rw [e.apply_symm_apply, show i.val + 1 = n by omega]

lemma map_prod (a b : Word n) : e (prod (e.symm (α^n)) a b) = e a * e b := by
  have hit (k : ℕ) : e ((shift (e.symm (α^n)))^[k] b) = α^k * e b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply',map_shift e α he,ih,pow_succ]
      ac_rfl
  rw [prod,map_sum,he a,sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [map_smul,hit,smul_mul_assoc]

lemma valid_of_power_basis (hn : 0 < n) : Valid hn (e.symm (α^n)) := by
  have hu : e (unit hn) = 1 := by rw [unit,map_single e α he]; exact pow_zero _
  have hm := map_prod e α he
  refine ⟨fun a b c ↦ e.injective ?_, fun a b ↦ e.injective ?_, fun a ↦ e.injective ?_,
    fun a b c ↦ e.injective ?_, fun a ↦ e.injective ?_, ?_⟩
  · rw [hm,hm,hm,hm,mul_assoc]
  · rw [hm,hm,mul_comm]
  · rw [hm,hu,one_mul]
  · rw [hm,map_add,map_add,hm,hm,mul_add]
  · rw [hm,map_zero,zero_mul]
  · intro a b h
    have hz := congrArg e h
    rw [hm,map_zero,mul_eq_zero] at hz
    simpa only [map_eq_zero_iff _ e.injective] using hz

end

theorem valid_exists (hn : 0 < n) : ∃ r : Word n, Valid hn r := by
  let F := GaloisField 2 n
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) F
  have hd : pb.dim = n := pb.finrank.symm.trans (GaloisField.finrank 2 hn.ne')
  let B := pb.basis.reindex (finCongr hd)
  refine ⟨_, valid_of_power_basis B.equivFun.symm pb.gen ?_ hn⟩
  intro a
  rw [Module.Basis.equivFun_symm_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show B i = pb.gen^i.val by unfold B; rw [Module.Basis.reindex_apply,pb.basis_eq_pow]; rfl]

end ExplicitRIP.RipSize.Algorithm.Binary

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.map_prod
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.valid_exists
