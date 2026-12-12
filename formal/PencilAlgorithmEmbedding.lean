import PencilAlgorithmSearch

/-! # Computing an embedding by the image of one generator

For a binary source field of degree s there are 2^s coefficient words.
Each candidate for the image of the generator belongs to the target field,
and checking a candidate uses pairs of source elements.
-/

open Finset Module

namespace ExplicitRIP.RipSize.Algorithm.Pencils

variable {F E : Type} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E]

def Preserves (f : F → E) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x+y) = f x + f y) ∧ (∀ x y, f (x*y) = f x * f y)

instance (f : F → E) : Decidable (Preserves f) := by unfold Preserves; infer_instance

variable [Algebra (ZMod 2) F] [Algebra (ZMod 2) E] {s t : ℕ}

def trial (X : Listing F) (s : ℕ) (a : E) (x : F) :=
  value a (expand Listing.prime s (generator (ZMod 2) s X) x)

omit [DecidableEq E] [Fintype E] in
theorem trial_eq (X : Listing F) (hs : finrank (ZMod 2) F = s) (f : F →ₐ[ZMod 2] E) :
    trial X s (f (generator (ZMod 2) s X)) = f := by
  funext x
  have he := congrArg f (value_expand Listing.prime (generator_ok X hs) x)
  simpa only [trial, value, map_sum, map_smul, map_pow] using he

omit [DecidableEq E] in
theorem trial_exists (X : Listing F) (hs : finrank (ZMod 2) F = s)
    (hd : s ∣ finrank (ZMod 2) E) :
    ∃ a : E, Preserves (trial X s a) := by
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (hs.symm ▸ hd)
  refine ⟨f (generator (ZMod 2) s X),?_⟩
  rw [trial_eq X hs f]
  exact ⟨map_zero f,map_one f,map_add f,map_mul f⟩

def embedding (X : Listing F) (Y : Listing E) (hs : finrank (ZMod 2) F = s)
    (hd : s ∣ finrank (ZMod 2) E) : F →+* E := by
  let p := fun a : E ↦ Preserves (trial X s a)
  let a := Y.pick p
  have h : Preserves (trial X s a) := Y.pick_spec p (trial_exists X hs hd)
  exact
    { toFun := trial X s a
      map_zero' := h.1
      map_one' := h.2.1
      map_add' := h.2.2.1
      map_mul' := h.2.2.2 }

lemma scalar_rank (s : ℕ) [NeZero s] :
    finrank (ZMod 2) (Binary.Scalar s) = s := by
  have hc := Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Binary.Scalar s)
  rw [ZMod.card,Binary.card] at hc
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp hc.symm

/-- The actual binary extension embedding. -/
def inclusion [NeZero s] [NeZero t] (hd : s ∣ t) : Binary.Scalar s →+* Binary.Scalar t :=
  embedding (.bits s) (.bits t) (scalar_rank s) (by rw [scalar_rank]; exact hd)

theorem degree [NeZero s] [NeZero t] [Algebra (Binary.Scalar s) (Binary.Scalar t)]
    {n : ℕ} (h : s*n = t) : finrank (Binary.Scalar s) (Binary.Scalar t) = n := by
  have hcard := Module.card_eq_pow_finrank (K := Binary.Scalar s) (V := Binary.Scalar t)
  rw [Binary.card,Binary.card,← pow_mul] at hcard
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos s)
    ((Nat.pow_right_injective (by decide : 1 < 2)) (hcard.symm.trans (by rw [h])))

end ExplicitRIP.RipSize.Algorithm.Pencils

#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.trial_exists
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.embedding
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.inclusion
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.degree
