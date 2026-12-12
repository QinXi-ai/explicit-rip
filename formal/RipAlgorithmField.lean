import RipAlgorithmWord

/-! # A deterministic finite search and the resulting field on binary words -/

namespace ExplicitRIP.RipSize.Algorithm.Binary

variable {n : ℕ}

def trials (n : ℕ) := (List.finRange (2^n)).map (index n).symm

lemma trials_size (n : ℕ) : (trials n).length = 2^n := by simp [trials]

/-- First valid reduction word, in increasing binary order. -/
def reduction (hn : 0 < n) : Word n :=
  ((trials n).find? (fun r ↦ decide (Valid hn r))).getD 0

theorem valid_reduction (hn : 0 < n) : Valid hn (reduction hn) := by
  unfold reduction
  cases h : (trials n).find? (fun r ↦ decide (Valid hn r)) with
  | none =>
    obtain ⟨r,hr⟩ := valid_exists hn
    have hmem : r ∈ trials n :=
      List.mem_map.mpr ⟨index n r, List.mem_finRange _, (index n).symm_apply_apply r⟩
    exact ((List.find?_eq_none.mp h) r hmem (decide_eq_true hr)).elim
  | some r =>
    have hr := List.find?_some h
    exact of_decide_eq_true hr

/-- A separate type prevents the pointwise multiplication instance from
being used in place of the power-basis product. -/
def Scalar (n : ℕ) := Word n

instance (n : ℕ) : Fintype (Scalar n) := inferInstanceAs (Fintype (Word n))
instance (n : ℕ) : DecidableEq (Scalar n) := inferInstanceAs (DecidableEq (Word n))

/-- The arithmetic is computed on words. Nonconstructive finite-field
existence is used solely to show that the trial list contains a valid entry. -/
@[instance_reducible]
def field (hn : 0 < n) : Field (Scalar n) := by
  let r := reduction hn
  have h : Valid hn r := valid_reduction hn
  have hr (a b c : Word n) : prod r (a+b) c = prod r a c + prod r b c := by
    rw [h.2.1,h.2.2.2.1,h.2.1 c a,h.2.1 c b]
  letI : AddCommGroup (Scalar n) := inferInstanceAs (AddCommGroup (Word n))
  letI : Mul (Scalar n) := ⟨prod r⟩
  letI : One (Scalar n) := ⟨unit hn⟩
  letI : CommRing (Scalar n) :=
    { (inferInstance : AddCommGroup (Scalar n)) with
      mul_assoc := h.1
      mul_comm := h.2.1
      one_mul := h.2.2.1
      mul_one := fun a ↦ (h.2.1 a _).trans (h.2.2.1 a)
      left_distrib := h.2.2.2.1
      right_distrib := hr
      zero_mul := h.2.2.2.2.1
      mul_zero := fun a ↦ (h.2.1 a _).trans (h.2.2.2.2.1 a) }
  letI : Nontrivial (Scalar n) := by
    refine ⟨unit hn, 0, ?_⟩
    intro he
    change unit hn = (0 : Word n) at he
    have hx := congrFun he ⟨0,hn⟩
    simp [unit] at hx
  letI : NoZeroDivisors (Scalar n) := ⟨fun {a b} ↦ h.2.2.2.2.2 a b⟩
  letI := NoZeroDivisors.to_isDomain (Scalar n)
  exact Fintype.fieldOfDomain _

def code (n : ℕ) : Scalar n ≃ Fin (2^n) := index n

theorem card (n : ℕ) : Fintype.card (Scalar n) = 2^n :=
  (Fintype.card_congr (code n)).trans (Fintype.card_fin _)

instance (n : ℕ) [NeZero n] : Field (Scalar n) := field (NeZero.pos n)

theorem mul_eq [NeZero n] (a b : Scalar n) :
    a * b = (prod (reduction (NeZero.pos n)) a b : Scalar n) := rfl

instance (n : ℕ) [NeZero n] : CharP (Scalar n) 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [Nat.cast_two,one_add_one_eq_two.symm]
  change (unit (NeZero.pos n) + unit (NeZero.pos n) : Word n) = 0
  funext i
  exact CharTwo.add_self_eq_zero _

instance (n : ℕ) [NeZero n] : Algebra (ZMod 2) (Scalar n) := ZMod.algebra _ _

end ExplicitRIP.RipSize.Algorithm.Binary

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.trials_size
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.valid_reduction
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.field
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.card
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.mul_eq
