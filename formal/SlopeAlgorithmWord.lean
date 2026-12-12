import SlopeCode

/-! # A binary-word interface for finite fields

An arithmetic implementation is needed only at positive lengths. The
verification uses a field interpretation, never an enumeration of its
elements. The all-zero word is the additive identity.
-/

open Finset

namespace ExplicitRIP.Slope.Algorithm

abbrev Word (n : ℕ) := Fin (2^n)

def word (n x : ℕ) : Word n := ⟨x % 2^n,Nat.mod_lt _ (by positivity)⟩

@[simp] lemma word_val (n x : ℕ) : (word n x).val = x % 2^n := rfl

lemma word_eq {n x : ℕ} (h : x < 2^n) : (word n x).val = x := Nat.mod_eq_of_lt h

lemma word_inj {s k : ℕ} (hk : k ≤ 2^s) :
    Function.Injective (fun i : Fin k ↦ word s i.val) := by
  intro i j he
  exact Fin.ext ((word_eq (i.isLt.trans_le hk)).symm.trans
    ((congrArg Fin.val he).trans (word_eq (j.isLt.trans_le hk))))

/-- Zero-extend a word to twice the field length and split it into two
consecutive coefficients. Lower indexed bits occupy the low places. -/
def pair {m : ℕ} (s : ℕ) (x : Word m) : Word s × Word s :=
  (word s x.val, word s (x.val / 2^s))

lemma pair_inj {m s : ℕ} (hp : m ≤ 2*s) : Function.Injective (pair (m:=m) s) := by
  have h (x : Word m) : x.val / 2^s < 2^s := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^s), ← pow_add, ← two_mul]
    exact x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hp)
  intro x y he
  have h₁ : x.val % 2^s = y.val % 2^s := congrArg (fun z ↦ z.1.val) he
  have h₂ := (word_eq (h x)).symm.trans
    ((congrArg (fun z ↦ z.2.val) he).trans (word_eq (h y)))
  exact Fin.ext ((Nat.mod_add_div x.val (2^s)).symm.trans
    (by rw [h₁,h₂,Nat.mod_add_div]))

structure Ops (s : ℕ) where
  add : Word s → Word s → Word s
  mul : Word s → Word s → Word s
  div : Word s → Word s → Word s

abbrev Library := (s : ℕ) → Ops s

structure Model {s : ℕ} (A : Ops s) (F : Type) [Field F] where
  code : Word s ≃ F
  zero : code (word s 0) = 0
  add : ∀ x y, code (A.add x y) = code x + code y
  mul : ∀ x y, code (A.mul x y) = code x * code y
  div : ∀ x y, code (A.div x y) = code x / code y

def Valid (D : Library) : Prop :=
  ∀ s, 0 < s → ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2),
    Nonempty (Model (D s) F)

lemma Model.card {s : ℕ} {A : Ops s} {F : Type} [Field F] [Fintype F]
    (h : Model A F) : Fintype.card F = 2^s :=
  (Fintype.card_congr h.code).symm.trans (Fintype.card_fin _)

/-- Algebraic realizability for every binary degree. Runtime choices of
field presentation can be supplied independently of this existence lemma. -/
theorem library_exists : ∃ D : Library, Valid D := by
  classical
  have H (s : ℕ) : ∃ A : Ops s, 0 < s →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2), Nonempty (Model A F) := by
    by_cases hs : 0 < s
    · let F := GaloisField 2 s
      let : Fintype F := Fintype.ofFinite F
      have hF : Fintype.card F = 2^s := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, GaloisField.finrank 2 hs.ne']
      let e : Word s ≃ F := Fintype.equivOfCardEq ((Fintype.card_fin _).trans hF.symm)
      let f := e.trans (Equiv.swap (e (word s 0)) 0)
      refine ⟨⟨fun x y ↦ f.symm (f x + f y),fun x y ↦ f.symm (f x * f y),
        fun x y ↦ f.symm (f x / f y)⟩,fun _ ↦ ?_⟩
      exact ⟨F,inferInstance,inferInstance,inferInstance,
        ⟨f,by simp [f],fun _ _ ↦ f.apply_symm_apply _,fun _ _ ↦ f.apply_symm_apply _,
          fun _ _ ↦ f.apply_symm_apply _⟩⟩
    exact ⟨⟨fun x _ ↦ x,fun x _ ↦ x,fun x _ ↦ x⟩,fun h ↦ (hs h).elim⟩
  choose D hD using H
  exact ⟨D,hD⟩

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.pair_inj
#print axioms ExplicitRIP.Slope.Algorithm.library_exists
